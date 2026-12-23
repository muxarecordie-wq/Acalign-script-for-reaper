package main

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	_ "embed"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"time"
)

//go:embed index.html
var page string

//go:embed acalign.lua
var bundled []byte
var base, home, script, backup string
var candidate []byte
var lock sync.Mutex
var versionRE = regexp.MustCompile(`(?m)^-- @version[ \t]+([0-9]+\.[0-9]+\.[0-9]+)[ \t]*\r?$`)

func version(b []byte) string {
	m := versionRE.FindSubmatch(b)
	if len(m) < 2 || !bytes.Contains(bytes.ToLower(b), []byte("@description acalign")) {
		return ""
	}
	return string(m[1])
}
func hash(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }
func read(p string) []byte { b, _ := os.ReadFile(p); return b }
func exists(p string) bool { i, e := os.Stat(p); return e == nil && !i.IsDir() }
func put(p string, b []byte) error {
	f, e := os.CreateTemp(home, "stage-*")
	if e != nil {
		return e
	}
	defer os.Remove(f.Name())
	_, e = f.Write(b)
	ec := f.Close()
	if e != nil {
		return e
	}
	if ec != nil {
		return ec
	}
	return os.Rename(f.Name(), p)
}
func install(b []byte) error {
	if version(b) == "" {
		return fmt.Errorf("Нет проверенного файла Acalign")
	}
	if exists(script) {
		old, e := os.ReadFile(script)
		if e != nil {
			return e
		}
		if bytes.Equal(old, b) {
			return fmt.Errorf("Уже установлено")
		}
		if version(old) == "" {
			return fmt.Errorf("Неизвестный файл на месте скрипта")
		}
		if e = put(backup, old); e != nil {
			return e
		}
	}
	return put(script, b)
}

var client = http.Client{Timeout: 22 * time.Second, CheckRedirect: func(r *http.Request, via []*http.Request) error {
	if r.URL.Scheme != "https" || len(via) > 6 {
		return fmt.Errorf("Недопустимый переход")
	}
	return nil
}}

func get(s string) ([]byte, error) {
	u, e := url.Parse(s)
	if e != nil || u.Scheme != "https" || u.Host == "" || u.User != nil {
		return nil, fmt.Errorf("Нужен HTTPS")
	}
	r, e := client.Get(s)
	if e != nil {
		return nil, fmt.Errorf("Сайт %s недоступен", u.Hostname())
	}
	defer r.Body.Close()
	if r.StatusCode != 200 {
		return nil, fmt.Errorf("%s: HTTP %d", u.Hostname(), r.StatusCode)
	}
	b, e := io.ReadAll(io.LimitReader(r.Body, 4<<20))
	if e != nil || len(b) >= 4<<20 {
		return nil, fmt.Errorf("Ошибка чтения или файл слишком большой")
	}
	return b, nil
}
func newer(a, b string) bool {
	if b == "" {
		return a != ""
	}
	x, y := strings.Split(a, "."), strings.Split(b, ".")
	if len(x) != 3 || len(y) != 3 {
		return false
	}
	for i := range x {
		n, _ := strconv.Atoi(x[i])
		m, _ := strconv.Atoi(y[i])
		if n != m {
			return n > m
		}
	}
	return false
}
func fetch(s string) ([]byte, error) {
	if s == "" {
		return bundled, nil
	}
	if filepath.IsAbs(s) {
		list, e := os.ReadDir(s)
		if e != nil {
			return nil, fmt.Errorf("Папка недоступна")
		}
		var best []byte
		for _, f := range list {
			if strings.HasPrefix(strings.ToLower(f.Name()), "acalign") && strings.HasSuffix(f.Name(), ".lua") {
				i, e := f.Info()
				if e == nil && i.Mode().IsRegular() && i.Size() < 4<<20 {
					b := read(filepath.Join(s, f.Name()))
					if newer(version(b), version(best)) {
						best = b
					}
				}
			}
		}
		if best == nil {
			return nil, fmt.Errorf("Не найден acalign*.lua с @version")
		}
		return best, nil
	}
	s = strings.TrimSuffix(strings.TrimSuffix(strings.TrimPrefix(s, "https://github.com/"), "/"), ".git")
	if regexp.MustCompile(`^[a-zA-Z0-9_-]+/[a-zA-Z0-9_][a-zA-Z0-9_.-]*$`).MatchString(s) {
		s = "https://github.com/" + s + "/releases/latest/download/acalign.json"
	}
	data, e := get(s)
	if e != nil {
		return nil, e
	}
	var m struct{ Version, URL, SHA256 string }
	if json.Unmarshal(data, &m) != nil || len(m.SHA256) != 64 {
		return nil, fmt.Errorf("Не найден манифест acalign.json")
	}
	b, e := get(m.URL)
	if e != nil {
		return nil, e
	}
	if version(b) == "" || version(b) != m.Version || hash(b) != strings.ToLower(m.SHA256) {
		return nil, fmt.Errorf("Версия или SHA-256 не совпадает. Установка отменена")
	}
	return b, nil
}

type Row struct{ Name, Local, Remote, Link string }

func runtimeDir() (string, string) {
	for _, n := range []string{"AI21Offline", "AI21"} {
		d := filepath.Join(base, n)
		p := "runtime/python.exe"
		if n == "AI21" {
			p = "venv/Scripts/python.exe"
		}
		if exists(filepath.Join(d, p)) && exists(filepath.Join(d, "words.py")) && exists(filepath.Join(d, "backend.txt")) {
			return d, n
		}
	}
	return "", ""
}
func rows(check bool) []Row {
	d, n := runtimeDir()
	lib := ""
	if d != "" {
		p := "runtime"
		if n == "AI21" {
			p = "venv"
		}
		lib = filepath.Join(d, p, "Lib", "site-packages")
	}
	files, _ := os.ReadDir(lib)
	out := []Row{{"Whisper large-v3", "Не найдена", "—", "https://huggingface.co/Systran/faster-whisper-large-v3"}}
	model := filepath.Join(d, "large-v3", "model.bin")
	if d != "" && exists(model) {
		out[0].Local = "Есть на диске"
	}
	for _, pkg := range []string{"faster-whisper", "ctranslate2", "nvidia-cuda-runtime-cu12", "nvidia-cublas-cu12", "nvidia-cudnn-cu12", "onnxruntime", "numpy", "soundfile", "soxr", "tokenizers", "huggingface-hub", "av"} {
		v := "—"
		prefix := strings.ReplaceAll(pkg, "-", "_") + "-"
		for _, f := range files {
			a := strings.ToLower(f.Name())
			if strings.HasPrefix(a, prefix) && strings.HasSuffix(a, ".dist-info") {
				v = strings.TrimSuffix(strings.TrimPrefix(a, prefix), ".dist-info")
			}
		}
		out = append(out, Row{pkg, v, "—", "https://pypi.org/project/" + pkg + "/"})
	}
	if !check {
		return out
	}
	var wg sync.WaitGroup
	for j := range out {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			r := &out[i]
			r.Remote = "Недоступно"
			if i == 0 {
				b, e := get("https://huggingface.co/api/models/Systran/faster-whisper-large-v3/tree/main")
				var files []struct {
					Path string
					Lfs  struct{ Oid string }
				}
				if e != nil || json.Unmarshal(b, &files) != nil {
					return
				}
				for _, f := range files {
					if f.Path == "model.bin" && len(f.Lfs.Oid) == 64 {
						r.Remote = "На сайте"
						if d == "" {
							return
						}
						fp, e := os.Open(model)
						if e != nil {
							return
						}
						defer fp.Close()
						h := sha256.New()
						if _, e = io.Copy(h, fp); e != nil {
							r.Remote = "Ошибка чтения"
							return
						}
						r.Local = fmt.Sprintf("%x", h.Sum(nil))[:12]
						r.Remote = "SHA отличается"
						if fmt.Sprintf("%x", h.Sum(nil)) == f.Lfs.Oid {
							r.Remote = "SHA совпадает"
						}
						return
					}
				}
				return
			}
			b, e := get("https://pypi.org/pypi/" + r.Name + "/json")
			var p struct{ Info struct{ Version string } }
			if e == nil && json.Unmarshal(b, &p) == nil && p.Info.Version != "" {
				r.Remote = p.Info.Version
			}
		}(j)
	}
	wg.Wait()
	return out
}
func gpu() string {
	p := filepath.Join(os.Getenv("SystemRoot"), "System32", "nvidia-smi.exe")
	if !exists(p) {
		return "nvidia-smi не найден"
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	c := exec.CommandContext(ctx, p, "--query-gpu=name,driver_version", "--format=csv,noheader")
	hide(c)
	b, e := c.Output()
	if e != nil {
		return "Нет данных NVIDIA"
	}
	return strings.TrimSpace(string(b))
}
func main() {
	base = filepath.Join(os.Getenv("LOCALAPPDATA"), "Acalign")
	home = filepath.Join(base, "Center")
	if os.MkdirAll(home, 0700) != nil {
		return
	}
	script = filepath.Join(home, "acalign.lua")
	backup = script + ".bak"
	cfg := filepath.Join(home, "source.txt")
	ln, e := net.Listen("tcp4", "127.0.0.1:0")
	if e != nil {
		return
	}
	origin := "http://" + ln.Addr().String()
	token := rand.Text()
	start := origin + "/" + token
	quit := make(chan bool, 1)
	pulse := make(chan bool, 1)
	mux := http.NewServeMux()
	mux.HandleFunc("/", func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Cache-Control", "no-store")
		w.Header().Set("Referrer-Policy", "no-referrer")
		w.Header().Set("Content-Security-Policy", "default-src 'none'; script-src 'unsafe-inline'; style-src 'unsafe-inline'; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'")
		if r.Host != ln.Addr().String() || r.URL.Path != "/"+token {
			http.NotFound(w, r)
			return
		}
		if r.Method == "GET" {
			w.Header().Set("Content-Type", "text/html; charset=utf-8")
			io.WriteString(w, page)
			return
		}
		if r.Method != "POST" || r.Header.Get("Origin") != origin || r.Header.Get("X-Center") != "1" {
			http.Error(w, "Forbidden", 403)
			return
		}
		select {
		case pulse <- true:
		default:
		}
		var req struct{ Action, Source, Hash string }
		if json.NewDecoder(io.LimitReader(r.Body, 8192)).Decode(&req) != nil {
			return
		}
		if req.Action == "ping" {
			io.WriteString(w, "{}")
			return
		}
		lock.Lock()
		defer lock.Unlock()
		res := map[string]any{}
		var err error
		switch req.Action {
		case "check":
			candidate = nil
			s := strings.TrimSpace(req.Source)
			err = put(cfg, []byte(s))
			if err == nil {
				candidate, err = fetch(s)
			}
		case "install":
			if req.Hash != hash(candidate) {
				err = fmt.Errorf("Повторите проверку")
			} else {
				err = install(candidate)
			}
		case "undo":
			err = install(read(backup))
		case "folder":
			err = exec.Command(filepath.Join(os.Getenv("SystemRoot"), "explorer.exe"), home).Start()
		case "quit":
			select {
			case quit <- true:
			default:
			}
		case "init":
			res["gpu"] = gpu()
			res["rows"] = rows(false)
		case "libs":
			res["rows"] = rows(true)
		}
		d, n := runtimeDir()
		if d != "" {
			res["ai"] = n + "  /  " + strings.ToUpper(strings.TrimSpace(string(read(filepath.Join(d, "backend.txt")))))
		}
		if err != nil {
			res["error"] = err.Error()
		}
		old := read(script)
		res["installed"] = version(old)
		res["backup"] = version(read(backup))
		res["source"] = string(read(cfg))
		res["path"] = script
		res["available"] = version(candidate)
		res["hash"] = hash(candidate)
		res["same"] = bytes.Equal(old, candidate)
		w.Header().Set("Content-Type", "application/json")
		json.NewEncoder(w).Encode(res)
	})
	go http.Serve(ln, mux)
	openUI(start)
	for {
		select {
		case <-pulse:
		case <-time.After(4 * time.Minute):
			return
		case <-quit:
			time.Sleep(time.Second)
			return
		}
	}
}
