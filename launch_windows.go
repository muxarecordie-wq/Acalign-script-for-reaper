package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"syscall"
)

func hide(c *exec.Cmd) { c.SysProcAttr = &syscall.SysProcAttr{HideWindow: true} }
func openUI(url string) {
	for _, v := range []string{"ProgramFiles(x86)", "ProgramFiles"} {
		if os.Getenv(v) == "" {
			continue
		}
		p := filepath.Join(os.Getenv(v), "Microsoft/Edge/Application/msedge.exe")
		if exists(p) && exec.Command(p, "--app="+url, "--window-size=1080,820").Start() == nil {
			return
		}
	}
	exec.Command(filepath.Join(os.Getenv("SystemRoot"), "System32/rundll32.exe"), "url.dll,FileProtocolHandler", url).Start()
}
