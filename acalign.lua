-- @description acalign - Vocal editor 0.21.0 - Waveform / Spectrum / Both
-- @version 0.21.0
-- @author acalign
-- Words RU beta: install the optional Windows AI package. Local offline
-- recognition on selected WAV ranges only. Review word labels and Report.
-- Word timestamps are estimates; words cut across items can be missed.
-- Multi-take items: analyze only the active take of each selected item.
-- Native item splits, moves, edges and fades stay shared across takes.
-- Only the active take receives offset / playback-rate / pitch-preserve
-- writes. No crop, track, working copy, mute or background recut on switch.
-- Spectrum (default): align local changes of colour inside connected phrases.
-- Teal ticks in Wave + Spectrum: reference / matched in time; amber: offset.
-- Marks exist only in this window. Inspect Preview and Report before Align.
-- On equal-length events Spectrum avoids a redundant central cut. Both
-- combines this local alignment with legacy wave+FFT event matching.
-- No stretch markers are written. Short matched syllables are single
-- pitch-preserved take-rate regions, with real overlaps at adjoining cuts.
-- Dynamic Split: Off (default), + Align (clean between matched/unmatched
-- phrases), Split only (gate on selected backing items without any retiming).
-- Settings: threshold relative to each item's peak, minimum quiet duration,
-- leading/trailing pads, edge fade. No ripple, no master edits, no WAV writes.
-- Gaps use separate fades to/from silence, not fake crossfades across silence.
-- Multi-back: top selected item track is reference. Extra header-only tracks
-- require confirmation, even when selected in REAPER. Time Selection scopes
-- automatic suggestions for headers only; edits always apply to entire items.
-- Optional MCP: install uv and run the matching TwelveTake 1.14.x bridge
-- in REAPER. Only the MCP button, after confirmation, runs uv and its
-- read-only helper. Analyze / Align never require Python, MCP or a network.
-- Select plain mono/stereo WAV items on the lead and backing tracks.
-- Preview is visual. Align edits selected backing items in place. Source files are never written.
-- Short syllable: continuous expansion with Preserve Pitch (Rate ON);
-- Rate OFF: onset shift only, no rate or pitch writes, even in pauses.
-- Longer: trim via crossfades away from consonants. Short: no internal cuts.
-- Start with original rate-1 takes. Undo before reprocessing a stretched result.
-- Right rail: Match = Waveform, Spectrum, or Both (equal weighting).
-- Top bar: Wave only (initial view) or Wave + Spectrum (40% transparent).
-- The overlay never changes matching, project settings or media.
-- Brightness is relative to each item's peak, not an absolute level meter.
local R,G=reaper,gfx
local min,max,abs,floor=math.min,math.max,math.abs,math.floor
local function clamp(x,a,b) return max(a,min(b,x)) end
local function check(x,msg) if not x then error(msg,0) end return x end
local dt=.005
local major,minor=R.GetAppVersion():match('^(%d+)%.(%d+)')
local modern=tonumber(major or 0)>7 or (tonumber(major)==7 and tonumber(minor)>=81)
local function shapeKeys(side)
 local k='D_FADE'..side..'DIR'
 if modern then return {k..'_NEW',k..'2_NEW'} end
 return {'C_FADE'..side..'SHAPE',k}
end
local cfg={100,200,15,70}
local editMode,splitOn='Align',false
local gateCfg={-45,300,40,80,5}
local mode,protect=2,true
local matchMode,rateEnabled,showSpec='Spectrum',true,false
local matchNames={'Waveform','Spectrum','Both'}
local overlayAlpha=.60
local fadeMax=120 -- ms; voiced internal splices remain capped at 60 ms
local data,plans,project,revision,preview,focus={}, {},nil,nil,false,2
local lastMaster,lastProj
local status='Выдели WAV-айтемы. Верхний трек — мастер. Align запускает анализ и монтаж.'
local latched,pending,report,applied=false,false,nil,nil
local function resetUI()
 latched,pending,report,applied=false,false,nil,nil
end
local job,activeAA,activeFile,jobProject,jobRev,deadline,progress
-- Only GetActiveTake is used to read audio. I_CURTAKE is the zero-based
-- lane for display and staleness checks, never a guess about a source file.
local Active={}
function Active.label(it,tk)
 local n=R.CountTakes(it)
 if n<2 or not tk then return '' end
 return ('Take %d/%d'):format(R.GetMediaItemInfo_Value(it,'I_CURTAKE')+1,n)
end
function Active.watch()
 local watch={}
 for i=0,R.CountSelectedMediaItems(0)-1 do
  local it=R.GetSelectedMediaItem(0,i)
  if R.CountTakes(it)>1 then
   watch[#watch+1]={it=it,take=R.GetActiveTake(it),index=R.GetMediaItemInfo_Value(it,'I_CURTAKE')}
  end
 end
 return watch
end
function Active.current(watch)
 for _,w in ipairs(watch or {}) do
  if (R.ValidatePtr2 and not R.ValidatePtr2(0,w.it,'MediaItem*')) or
      R.GetActiveTake(w.it)~=w.take or R.GetMediaItemInfo_Value(w.it,'I_CURTAKE')~=w.index then return false end
 end
 return true
end
function Active.check(t)
 local it=t.item
 check((not R.ValidatePtr2 or R.ValidatePtr2(0,it,'MediaItem*')) and R.GetActiveTake(it)==t.take
    and R.CountTakes(it)==t.takeCount and R.GetMediaItemInfo_Value(it,'I_CURTAKE')==t.takeIndex,
    'Активный тейк изменился. Повтори Analyze.')
 local src=R.GetMediaItemTake_Source(t.take)
 check(src and R.GetMediaSourceFileName(src,'')==t.path and
    math.abs(R.GetMediaItemTakeInfo_Value(t.take,'D_STARTOFFS')-t.off)<1e-7 and
    R.GetMediaItemTakeInfo_Value(t.take,'D_PLAYRATE')==1,
    'Источник или параметры активного тейка изменились. Повтори Analyze.')
end
function Active.details(t)
 local name=(t.takeName or ''):gsub('[\r\n]',' ')
 if #name>110 then name=utf8.offset(name,-38) and ('…'..name:sub(utf8.offset(name,-38))) or name end
 return ('T%d   %.3f s   ·   Take %d/%d   %s'):format(t.num,t.p,t.takeIndex+1,t.takeCount,name)
end
function Active.summary(groups,r)
 local list={}
 for i,g in ipairs(groups) do
  for _,t in ipairs(g.items) do
   if t.takeCount>1 then
    list[#list+1]=(i==1 and 'Мастер    ' or 'Бэк    ')..Active.details(t)
   end
  end
 end
 if #list>0 then
  r.text=r.text..'\n\nАктивные тейки на момент анализа:\n'..table.concat(list,'\n')..
   '\nРазрезы, границы и фейды общие для всех тейков. Индивидуальные правки — только на активном.'
 end
end
-- Only while applying a user-requested edit. Do not monitor or change
-- the active take on output fragments after the undo block is closed.
function Active.fragment(t,it,repair)
 local tk=R.GetActiveTake(it)
 if t.takeCount>1 then
  check(R.CountTakes(it)==t.takeCount,
    'После Split изменилось число тейков на T'..t.num..'. Монтаж прерван.')
  -- Split may assign fresh take GUIDs on the right. Follow the slot
  -- captured on this particular item, not the top take or a filename.
  local target=R.GetTake(it,t.takeIndex)
  check(target,'После разреза пропал активный тейк на T'..t.num)
  if tk~=target and repair then
   R.SetActiveTake(target)
   tk=R.GetActiveTake(it)
  end
  check(tk==target and R.GetMediaItemInfo_Value(it,'I_CURTAKE')==t.takeIndex,
        'После Split не совпал номер активного тейка на T'..t.num)
  local source=R.GetMediaItemTake_Source(tk)
  check(source and R.GetMediaSourceFileName(source,'')==t.path,
       'После Split изменился источник активного тейка на T'..t.num)
 end
 return check(tk,'Нет активного тейка.')
end

local function release()
 if activeAA then R.DestroyAudioAccessor(activeAA) activeAA=nil end
 if activeFile then activeFile:close();activeFile=nil end
end
local AI={}
function AI.on() return matchMode=='Words RU' and editMode~='Split only' end
function AI.clear()
 if AI.base then
  for _,ext in ipairs({'.in','.out','.progress','.tmp'}) do os.remove(AI.base..ext) end
  AI.base=nil
 end
end
function AI.run()
 if not AI.on() or data[1].backend then return end
 local dir=(os.getenv('LOCALAPPDATA') or '')..'/Acalign/AI21/'
 local exe,worker=dir..'venv/Scripts/python.exe',dir..'words.py'
 local alt=(os.getenv('LOCALAPPDATA') or '')..'/Acalign/AI21Offline/'
 if R.file_exists(alt..'backend.txt') and R.file_exists(alt..'runtime/python.exe') and R.file_exists(alt..'words.py') then
   dir,exe,worker=alt,alt..'runtime/python.exe',alt..'words.py'
 end
 check(R.file_exists(exe) and R.file_exists(worker) and R.file_exists(dir..'backend.txt'),
       'Words RU: установите Acalign AI Setup для Windows или выберите Spectrum.')
 local id=R.genGuid(''):gsub('[^%x]','')
 check(#id==32 and not dir:find('["\r\n]'),'AI: недопустимый путь.')
 local files,request={},{}
 for _,g in ipairs(data) do
  for _,t in ipairs(g.items) do
   t.words={}
   if #t.env>0 then
    check(not t.path:find('[\r\n\t]'),'Некорректное имя WAV')
    files[#files+1]=t
    request[#request+1]=('%.10f\t%.10f\t%s'):format(t.off+t.audioStart,t.audioFinish-t.audioStart,t.path)
   end
  end
 end
 AI.base=dir..'job'..id
 local out=check(io.open(AI.base..'.in','wb'),'AI: не удалось записать задание.')
 local wrote=out:write(table.concat(request,'\n'))
 check(out:close() and wrote,'AI: ошибка записи задания.')
 local cmd=('"%s" -I -X utf8 "%s" %s'):format(exe,worker,id)
 local ret=R.ExecProcess(cmd,-2)
 check(ret~=nil,'AI: ошибка запуска Python.')
 local start=R.time_precise()
 local nextPoll=start
 local function fetch(ext)
  local f=io.open(AI.base..ext,'rb')
  if f then local body=f:read('*a');f:close();return body end
 end
 progress='Words RU   /   Запуск…'
 local body
 while not body do
  coroutine.yield()
  local now=R.time_precise()
  if now>=nextPoll then
   nextPoll=now+.2
   body=fetch('.out')
   if not body then
    local msg=fetch('.progress')
    check(now-start<(msg and 3600 or 45),'AI не отвечает. Повтори установку или выбери Spectrum.')
    if msg then progress='Words RU   /   '..msg end
   end
  end
 end
 AI.clear()
 local dev=body:match('^OK (%a+)\n')
 check(dev and body:match('\nEND\n$'),'Words RU: '..body:sub(1,300))
 for line in body:gmatch('[^\n]+') do
  if line~='OK '..dev and line~='END' then
   local id,x,z,p,w=line:match('^(%d+) ([%d.]+) ([%d.]+) ([%d.]+) (%S+)$')
   local t=check(files[tonumber(id)],'AI: неизвестный айтем.')
   x,z,p=tonumber(x),tonumber(z),tonumber(p)
   check(x and z and p and p<=1 and x>=0 and z>x and z<=t.audioFinish-t.audioStart+.001,'AI: неверные границы слова.')
   local prev=t.words[#t.words]
   check(not prev or prev.z<=x+.0001,'AI: пересечение слов.')
   t.words[#t.words+1]={x=x,z=z,p=p,word=w}
  end
 end
 data[1].backend=dev
end

local function cancel(msg)
 AI.clear();release()
 job=nil data={} plans={} preview=false pending=false
 status=msg
end
local function pause(text)
 if job and R.time_precise()>deadline then
  progress=text
  coroutine.yield()
 end
end
local function launch(fn)
 jobProject=R.EnumProjects(-1,'')
 jobRev=R.GetProjectStateChangeCount(0)
 Active.jobWatch=Active.watch()
 progress='Preparing...'
 job=coroutine.create(fn)
end
local function tick()
 if R.EnumProjects(-1,'')~=jobProject or R.GetProjectStateChangeCount(0)~=jobRev or R.GetPlayState()~=0 then
  cancel('Project changed or transport running. Stop and Analyze again.')
  return
 end
 if not Active.current(Active.jobWatch) then
  resetUI();cancel('Активный тейк изменился. Повтори Analyze.');return
 end
 deadline=R.time_precise()+.028
 local ok,msg=coroutine.resume(job)
 if not ok then
  cancel(tostring(msg):match('[^\n]+') or 'Analyze failed.')
  R.MB(tostring(msg),'acalign',0)
 elseif coroutine.status(job)=='dead' then
  release()
  job=nil
 end
end

-- 5 ms Hann frames, 32 kHz, padded to 256 samples. Sum stereo powers.
local win,band={},{}
for i=1,160 do win[i]=.5-.5*math.cos(2*math.pi*(i-1)/159) end
for k=1,127 do
 local j=1
 for _,edge in ipairs({500,1500,3000,4500,6000,8000,11000}) do
  if k*125>=edge then j=j+1 end
 end
 band[k]=j
end
local fft=R.new_array(256)
local function spectrum(a,base,ch)
 local v={0,0,0,0,0,0,0,0}
 for c=1,ch do
  fft.clear()
  for i=1,160 do fft[i]=win[i]*a[base+(i-1)*ch+c] end
  fft.fft_real(256,true)
  local z=fft.table(1,256)
  for k=1,127 do
   local j=band[k]
   local x,y=z[2*k+1],z[2*k+2]
   v[j]=v[j]+x*x+y*y
  end
 end
 local sum=1e-30
 for j=1,8 do sum=sum+v[j] end
 for j=1,8 do v[j]=math.sqrt(v[j]/sum) end
 return v
end
-- Compact signed waveform for time-domain correlation: 20 averaged samples
-- per 5 ms, using the stronger channel so anti-phase stereo cannot cancel.
-- This is analysis-only. No decimation or quantization is applied to media.
local function timeSlice(samples,base,ch)
 local v,peak={},0
 local channel=1
 if ch==2 then
  local ll,rr=0,0
  for i=base+1,base+320,2 do ll=ll+samples[i]^2;rr=rr+samples[i+1]^2 end
  if rr>ll then channel=2 end
 end
 local i=base+channel
 for j=1,20 do
  local sum=0
  for k=1,8 do sum=sum+samples[i];i=i+ch end
  v[j]=sum;peak=max(peak,abs(sum))
 end
 if peak<1e-10 then return '' end
 for j=1,20 do v[j]=128+floor(127*v[j]/peak+.5) end
 return string.char(table.unpack(v))
end
local function features(t,k)
 local v=t.spec[k];local hi=0
 for j=4,8 do hi=hi+v[j]^2 end
 t.bright[k]=hi
end
-- High-band runs contribute only to the spectral matcher. The independent
-- consonant protection still guards destructive middle cuts in all modes.
local function describe(t,b)
 local h={0,0,0,0,0}
 for k=b.i,min(b.last-1,b.i+19) do
  if t.bright[k]>.50 and t.bright[k+1]>.45 and t.env[k]>.001 then
   b.sib=b.sib or k
   for j=4,8 do h[j-3]=h[j-3]+t.spec[k][j] end
  end
 end
 if b.sib then
  local ss=1e-24
  for j=1,5 do ss=ss+h[j]^2 end
  for j=1,5 do h[j]=h[j]/math.sqrt(ss) end
  b.profile=h
 end
end

-- Compare evolution, not just the first attack. The five regions follow local
-- duration; the first/last regions never exceed 45 ms. For an event already
-- cut across items, count an existing overlap once, switching at its midpoint.
local function dot(a,b)
 local s=0
 for k=1,8 do s=s+a[k]*b[k] end
 return clamp(s,0,1)
end
local function fingerprint(b)
 if b.fp then return b.fp end
 local finish=b.masterEnd or b.crossEnd or b.src.p+b.fin
 local dur=max(.00001,finish-b.time)
 local edge=min(.045,dur*.20)
 local v={}
 for j=1,5 do v[j]={0,0,0,0,0,0,0,0} end
 local seq=b.sequence or {b}
 for j,q in ipairs(seq) do
  local t=q.src
  local prev,nxt=seq[j-1],seq[j+1]
  local lo=prev and (prev.src.p+prev.fin+q.time)/2 or b.time
  local hi=nxt and (t.p+q.fin+nxt.time)/2 or finish
  for k=q.i,q.last do
   local pos=t.p+min(q.fin-.0000001,t.audioStart+(k-.5)*dt)
   if pos>=lo and pos<hi then
    local u=pos-b.time
    local zone=u<edge and 1 or u>=dur-edge and 5 or
                clamp(2+floor(3*(u-edge)/(dur-2*edge)),2,4)
    local row,spec=v[zone],t.spec[k]
    for m=1,8 do row[m]=row[m]+spec[m] end
   end
  end
 end
 for i,row in ipairs(v) do
  local ss=0
  for k=1,8 do ss=ss+row[k]^2 end
  if ss<=1e-20 then v[i]=false
  else
   local scale=1/math.sqrt(ss)
   for k=1,8 do row[k]=row[k]*scale end
  end
 end
 b.fp=v
 return v
end
local zoneWeight={.25,.15,.18,.15,.27}
local function shapeScore(a,b)
 local x,y=fingerprint(a),fingerprint(b)
 local sim,total,body,weight=0,0,0,0
 local tail
 for j=1,5 do
  if x[j] and y[j] then
   local d=dot(x[j],y[j])
   local w=zoneWeight[j]
   sim=sim+w*d;total=total+w
   if j>=2 and j<=4 then body=body+w*d;weight=weight+w end
   if j==5 then tail=d end
  end
 end
 if total<.45 then return nil end
 if weight>.20 and body/weight<.58 and tail and tail<.62 then return 0 end
 return sim/total
end

local function checkItem(t,ok,reason)
 if ok then return end
 local where=string.format('Дорожка %d «%s», позиция %s.',t.num,t.name,R.format_timestr_pos(t.p,'',0))
 local name=t.take and R.GetTakeName(t.take) or 'без тейка'
 local details=string.format('Айтем «%s», длина %.6f с.',name,t.len)
 if t.sourceLen and t.off then
  details=details..string.format('\nStart in source %.6f с. Длина WAV %.6f с.',t.off,t.sourceLen)
 end
 error(reason..'\n\n'..where..'\n'..details,0)
end
-- Only plain, single-take, unit-rate WAV sources approved by read() reach this
-- reader. All direct file handles are read-only and closed on cancel/exit.
local function parseWave(f,t)
 local function need(ok,msg) if not ok then error(msg,0) end end
 local size=f:seek('end'); need(size and size>=12,'короткий заголовок WAV')
 f:seek('set',0)
 local h=f:read(12)
 local kind=h:sub(1,4)
 need((kind=='RIFF' or kind=='RF64' or kind=='BW64') and h:sub(9,12)=='WAVE',
      'прямое чтение поддерживает RIFF/RF64/BW64 WAV (PCM или IEEE float)')
 local pos,ds,fmt,off,bytes=12
 while pos+8<=size and not (fmt and off) do
  need(f:seek('set',pos),'не удалось перейти к блоку WAV')
  h=f:read(8); need(h and #h==8,'не удалось прочесть заголовок блока WAV')
  local id,n=h:sub(1,4),string.unpack('<I4',h,5)
  pos=pos+8
  if n==0xffffffff and id=='data' and ds then n=ds end
  need(n>=0 and n<=size-pos,'размер блока WAV выходит за конец файла')
  if id=='ds64' and n>=28 then
   local d=f:read(16); need(d and #d==16,'неполный блок ds64')
   ds=string.unpack('<I8',d,9)
  elseif id=='fmt ' and not fmt then
   fmt=f:read(min(n,40)); need(fmt and #fmt>=16,'неполный блок fmt')
  elseif id=='data' and not off then
   off,bytes=pos,n
  end
  pos=pos+n+(n%2)
 end
 need(fmt and off,'нет блоков fmt и data')
 local tag,ch,hz,_,stride,bits=string.unpack('<I2I2I4I4I2I2',fmt)
 if tag==0xfffe then
  need(#fmt>=40 and string.unpack('<I2',fmt,17)>=22,'неполный WAV Extensible')
  need(fmt:sub(29,40)==string.char(0,0,16,0,128,0,0,170,0,56,155,113),
       'неподдерживаемый подтип WAV Extensible')
  tag=string.unpack('<I4',fmt,25)
 end
 local dec=(tag==1 and ({[8]='B',[16]='<i2',[24]='<i3',[32]='<i4'})[bits])
         or (tag==3 and ({[32]='<f',[64]='<d'})[bits])
 need(dec,('прямое чтение не поддерживает кодек 0x%04X / %d бит'):format(tag,bits))
 need(ch==t.ch and hz==t.sr,'заголовок WAV и параметры источника REAPER не совпадают')
 need(stride==ch*bits//8 and bytes%stride==0,'неверное выравнивание PCM-данных')
 local frames=bytes//stride
 need(frames>0 and abs(frames/hz-t.sourceLen)<=max(.001,2/hz),'длина данных WAV и длина источника REAPER не совпадают')
 return {f=f,ch=ch,sr=hz,frames=frames,off=off,stride=stride,dec=dec,
         scale=tag==1 and 2^(1-bits) or 1,bias=tag==1 and bits==8 and 128 or 0}
end

local function directOpen(t)
 local f,why=io.open(t.path,'rb')
 if not f then return nil,'не удалось открыть файл на чтение: '..tostring(why) end
 local ok,w=pcall(parseWave,f,t)
 if not ok then f:close(); return nil,w end
 activeFile=f
 return w
end

-- Analysis alone uses resampling. At the native rate an integer-aligned
-- single sample is decoded bit-for-bit, without interpolation (splice search).
local function directSamples(w,t,sec,hz,count)
 local ratio=w.sr/hz
 local first=(t.off+sec)*w.sr
 local i0=floor(first+.5)
 local exact=(hz==w.sr and abs(first-i0)<1e-6)
 local cutoff=min(1,hz/w.sr)
 local half=exact and 0 or math.ceil(8/cutoff)
 local lo=max(0,exact and i0 or floor(first)-half)
 local hi=min(w.frames,exact and (i0+count) or (math.ceil(first+(count-1)*ratio)+half+1))
 local a={}
 if hi>lo then
  local nbytes=(hi-lo)*w.stride
  check(w.f:seek('set',w.off+lo*w.stride),'не удалось перейти к позиции в WAV')
  local raw=w.f:read(nbytes)
  check(raw and #raw==nbytes,'неполный блок данных WAV')
  local ix,v=1,0
  for j=1,(hi-lo)*w.ch do
   v,ix=string.unpack(w.dec,raw,ix)
   check(v==v and abs(v)<math.huge,'в WAV есть NaN/Inf')
   a[j]=(v-w.bias)*w.scale
  end
 end
 if exact and i0==lo and hi-lo==count then return a end
 local out,ch={},w.ch
 if exact then
  local delta=(i0-lo)*ch
  for j=1,count*ch do out[j]=a[delta+j] or 0 end
  return out
 end
 -- Polyphase windowed-sinc, normalized for DC; important when downsampling
 -- 48/96 kHz sibilants. Outside the source we pad with zero, never wrap.
 local cache=w.kernels
 if not cache or cache.hz~=hz then cache={hz=hz}; w.kernels=cache end
 local function sinc(x) return abs(x)<1e-10 and 1 or math.sin(math.pi*x)/(math.pi*x) end
 for j=0,count-1 do
  local p=first+j*ratio
  local base=floor(p)
  local phase=floor((p-base)*256+.5)
  if phase==256 then base=base+1;phase=0 end
  local coeff=cache[phase]
  if not coeff then
   coeff={};local sum=0
   for k=1,2*half do
    local x=k-half-phase/256
    local c=cutoff*sinc(x*cutoff)*sinc(x/half)
    coeff[k]=c;sum=sum+c
   end
   for k=1,#coeff do coeff[k]=coeff[k]/sum end
   cache[phase]=coeff
  end
  local idx=(base-half+1-lo)*ch+1
  local left,right=0,0
  for k=1,#coeff do
   local c=coeff[k]
   left=left+(a[idx] or 0)*c
   if ch==2 then right=right+(a[idx+1] or 0)*c end
   idx=idx+ch
  end
  out[j*ch+1]=left
  if ch==2 then out[j*ch+2]=right end
 end
 return out
end

-- Small host reads match the documented per-channel contract for both mono
-- and stereo. A failed block is retried using the untouched original WAV.
local function ioFailure(t,sec,hz,count,reason)
 local fname=t.path:match('[^/\\]+$') or t.path
 checkItem(t,false,('Ошибка чтения WAV: %s\nREAPER: %s\nФайл: %s (%d Гц, %d кан.)\nПозиция в айтеме: %.6f с; запрос: %d сэмплов/кан. при %d Гц.\nПрямое чтение: %s')
  :format(fname,t.hostFailure or 'недоступен',fname,t.sr,t.ch,sec,count,hz,tostring(reason)))
end
local function hostFault(t,h,sec,hz,count,reason)
 t.hostFailure=('%s (%.6f с, %d сэмплов/кан., %d Гц)'):format(reason,sec,count,hz)
end
local function useDirect(t,h,sec,hz,count)
 release()
 h.aa=nil
 local w,why=directOpen(t)
 if not w then ioFailure(t,sec,hz,count,why) end
 h.w=w;t.direct=true
end
local function openReader(t)
 local h={}
 if t.direct then useDirect(t,h,t.audioStart,32000,0);return h end
 local ok,aa=pcall(R.CreateTakeAudioAccessor,t.take)
 if ok and aa then h.aa=aa;activeAA=aa
 else
  hostFault(t,h,t.audioStart,32000,0,ok and 'не удалось открыть тейк' or tostring(aa))
  useDirect(t,h,t.audioStart,32000,0)
 end
 return h
end
local function samplesFor(t,h,hz,sec,count)
 if not h.w then
  local out={}
  local read=0
  while read<count do
   local n=min(1024,count-read)
   if h.bufn~=n then h.buf=R.new_array(n*t.ch);h.bufn=n end
   h.buf.clear()
   local at=sec+read/hz
   local ok,ret=pcall(R.GetAudioAccessorSamples,h.aa,hz,t.ch,at,n,h.buf)
   if not ok or ret~=1 then
    -- A zero here means REAPER supplied no audio, not that the source is
    -- corrupt. Read the actual interval rather than aligning fictitious zeros.
    hostFault(t,h,at,hz,n,ok and ('код '..tostring(ret)) or tostring(ret))
    useDirect(t,h,at,hz,n)
    break
   end
   local part=h.buf.table(1,n*t.ch)
   if n==count then return part end
   for j=1,#part do out[read*t.ch+j]=part[j] end
   read=read+n
  end
  if not h.w then return out end
 end
 local ok,a=pcall(directSamples,h.w,t,sec,hz,count)
 if not ok then ioFailure(t,sec,hz,count,a) end
 return a
end

local function read(item)
 local function iv(k) return R.GetMediaItemInfo_Value(item,k) end
 local take=R.GetActiveTake(item)
 local function tv(k) return R.GetMediaItemTakeInfo_Value(take,k) end
 local tr=R.GetMediaItemTrack(item)
 local t={item=item,p=iv('D_POSITION'),len=iv('D_LENGTH'),audioStart=0,take=take,
  name=select(2,R.GetTrackName(tr,'')),num=R.GetMediaTrackInfo_Value(tr,'IP_TRACKNUMBER'),
  env={},spec={},wave={},bright={},pk={}}
 t.takeCount=R.CountTakes(item)
 t.takeIndex=iv('I_CURTAKE')
 t.takeName=take and R.GetTakeName(take) or ''
 checkItem(t,take and not R.TakeIsMIDI(take),'Выдели айтем с аудиотейком WAV.')
 local src=R.GetMediaItemTake_Source(take)
 checkItem(t,src,'У тейка нет источника. Проверь медиафайл в REAPER.')
 local path=R.GetMediaSourceFileName(src,'')
 t.path=path
 local ch=R.GetMediaSourceNumChannels(src)
 checkItem(t,path:lower():match('%.wav$') and (ch==1 or ch==2) and not R.GetMediaSourceParent(src),
  'Нужен обычный моно/стерео WAV. Для других источников сначала сделай Glue на копии.')
 t.ch,t.sr=ch,R.GetMediaSourceSampleRate(src)
 t.off=tv('D_STARTOFFS')
 local sourceLen,isQN=R.GetMediaSourceLength(src)
 t.sourceLen=sourceLen
 checkItem(t,sourceLen and sourceLen>0 and not isQN,'REAPER не вернул длительность WAV в секундах. Проверь доступность источника.')
 if t.len+1e-12<dt then return t end
 checkItem(t,tv('D_PLAYRATE')==1 and tv('D_PITCH')==0 and tv('I_CHANMODE')==0
  and R.GetTakeNumStretchMarkers(take)==0 and R.TakeFX_GetCount(take)==0 and R.CountTakeEnvelopes(take)==0,
  'Нужен активный тейк без Take FX, огибающих тейка, изменения скорости, высоты и режима каналов. Используй Glue на копии.')
 checkItem(t,t.sr>=8000 and t.sr<=384000,'Частота дискретизации WAV должна быть от 8 до 384 кГц.')
 local audioEnd=t.len
 if iv('B_LOOPSRC')~=0 then
  -- The checkbox alone is valid. Only an item spanning a source edge needs attention.
  local tolerance=max(.0001,1/t.sr)
  checkItem(t,t.off>=-tolerance and t.off+t.len<=sourceLen+tolerance,
   'Включён Loop source, и край айтема выходит за WAV. Чтобы сохранить повтор, сделай Glue items на копии только этого айтема. Если за краем нужна тишина, выключи Loop source в F2.')
 else
  t.audioStart=clamp(-t.off,0,t.len)
  audioEnd=clamp(sourceLen-t.off,0,t.len)
 end
 local audioLength=audioEnd-t.audioStart
 if audioLength+1e-12<dt then return t end
 checkItem(t,audioLength<=600+1e-9,
  'В одном айтеме больше 10 минут аудио. Раздели его в паузах клавишей S на части до 10 минут и выдели эти части вместе.')
 t.fade={}
 for _,s in ipairs({'IN','OUT'}) do
  for _,k in ipairs(shapeKeys(s)) do t.fade[k]=iv(k) end
  local k='D_FADE'..s..'LEN'
  t.fade[k..'_MANUAL']=iv(k) t.fade[k..'_AUTO']=iv(k..'_AUTO')
  t.fade['D_FADE'..s..'LEN']=max(iv('D_FADE'..s..'LEN'),iv('D_FADE'..s..'LEN_AUTO'))
 end
 local h=openReader(t)
 local initialStart=t.audioStart
 local ok,msg=pcall(function()
  local function pass()
   local first,last=initialStart,audioEnd
   if h.aa then
    local as,ae=R.GetAudioAccessorStartTime(h.aa),R.GetAudioAccessorEndTime(h.aa)
    if type(as)~='number' or type(ae)~='number' or
       min(last,ae)-max(first,as)<dt-1e-10 then
     hostFault(t,h,first,32000,0,'REAPER не вернул доступный диапазон тейка')
     useDirect(t,h,first,32000,0)
    else first,last=max(first,as),min(last,ae) end
   end
   t.audioStart=first;t.audioFinish=last
   t.env,t.spec,t.wave,t.bright,t.pk={},{},{},{},{}
   local total=floor((last-first)*32000+1e-7)
   if total<160 then return 0 end
   local frames=math.ceil(total/160)
   local peak=0
   for base=0,frames-1,20 do
    pause(string.format("FFT   /   Track %d     %d%%  %s",t.num,100*base//frames,h.w and 'WAV direct' or ''))
    local n=min(20,frames-base)
    local count=min(n*160,total-base*160)
    local wasHost=h.aa~=nil
    local a=samplesFor(t,h,32000,first+base*dt,count)
    -- If the host failed mid-item, analyze the whole item with one backend.
    -- No mix of host gain/resampling and direct PCM across one take.
    if wasHost and h.w then return nil end
    for j=count*ch+1,n*160*ch do a[j]=0 end
    for i=1,n do
     local e,p=0,0
     for j=(i-1)*160*ch+1,i*160*ch do
      local x=a[j]
      e=e+x*x p=max(p,abs(x))
     end
     t.env[base+i]=math.sqrt(e/(160*ch))
     t.spec[base+i]=spectrum(a,(i-1)*160*ch,ch)
     t.wave[base+i]=timeSlice(a,(i-1)*160*ch,ch)
     t.pk[base+i]=p
     peak=max(peak,p)
    end
   end
   return peak
  end
  local peak=pass()
  if peak==nil then peak=pass() end
  if peak==0 and h.aa then
   -- An accessor can claim success but return only zeroes. Recheck that
   -- particular item against the source, without replacing an audible take.
   release();h.aa=nil
   local w=directOpen(t)
   if w then
    h.w=w;t.direct=true
    peak=pass()
    if peak>0 then t.recovered=true end
   end
  end
  if peak<1e-7 then peak=1 end
  t.peak=peak
  for i=1,#t.pk do
   t.env[i]=t.env[i]/peak t.pk[i]=t.pk[i]/peak
   features(t,i)
  end
 end)
 release()
 check(ok,msg)
 return t
end

-- Recover a quiet continuation of the same colour immediately next to an
-- energy boundary, but never expand through silence or another detected event.
local function extendEdge(t,i,dir,bound,threshold)
 local s=t.spec[i]
 for _=1,5 do
  local k=i+dir
  if (k-bound)*dir>0 or t.env[k]<threshold or dot(s,t.spec[k])<.88 then break end
  i=k
 end
 return i
end
-- Use robust statistics from each take. The previous absolute gate could
-- see the room tone as a whole syllable spanning the full length of the item.
local function levels(t)
 if t.levels then return table.unpack(t.levels) end
 local e=t.env;local a={}
 local stride=max(1,#e//16000)
 for i=1,#e,stride do a[#a+1]=e[i] end
 table.sort(a)
 local floorLevel=a[1+floor((#a-1)*.18)] or 0
 local speech=a[1+floor((#a-1)*.94)] or 0
 -- No evidence for a separate noise floor in very tightly trimmed material.
 if speech<floorLevel*2.7 then floorLevel=0 end
 t.levels={floorLevel,speech,a[1+floor((#a-1)*.10)] or 0}
 return table.unpack(t.levels)
end
local function segments(t)
 local e=t.env
 local noise,strong,quiet=levels(t)
 if matchMode=='Spectrum' then noise=min(noise,quiet*1.35) end
 local base=10^((-24-.24*cfg[4])/20)
 local threshold=max(base,min(noise*(3.45-.012*cfg[4]),strong*.36))
 local hfGate=max(base*.40,noise*2.05)
 local gateFloor=max(base*.42,noise*1.95)
 t.noise=noise;t.threshold=threshold
 local gap=({7,3,2})[mode]
 local span=({22,14,11})[mode]
 local seg,active={},{}
 local function add(i,j)
  if i and j>=i+1 then
   local p=seg[#seg]
   if p and (i-p.last-1<gap or (i-p.i<span and i-p.last-1<9)) then p.last=j
   else seg[#seg+1]={i=i,last=j} end
  end
 end
 for i,v in ipairs(e) do
  active[i]=v>=threshold or (matchMode~='Waveform' and t.bright[i]>.50 and v>=hfGate)
 end
 local start
 for i=1,#e+1 do
  if active[i] then start=start or i
  elseif start then add(start,i-1);start=nil end
 end
 -- Separate adjacent vowel nuclei at a local energy minimum. Smoothed
 -- shoulders avoid reacting to the individual cycles of a low voice.
 local refined={}
 for _,g in ipairs(seg) do
  local first=g.i
  if mode>=2 then
   for k=g.i+span,g.last-span do
    if k-first>=span and e[k]<=e[k-1] and e[k]<e[k+1] then
     local l,r,li,ri=0,0,k,k
     for u=4,10 do
      local a=(e[k-u-1]+e[k-u]+e[k-u+1])/3
      local b=(e[k+u-1]+e[k+u]+e[k+u+1])/3
      if a>l then l=a;li=k-u end
      if b>r then r=b;ri=k+u end
     end
     local shoulder=min(l,r)
     local contrast=matchMode~="Waveform" and dot(t.spec[li],t.spec[ri])<.82
     local fraction=mode==3 and .34 or .23
     if contrast then fraction=fraction+.09 end
     if shoulder>max(.025,threshold*1.6) and e[k]<shoulder*fraction and
        (e[k-1]+e[k]+e[k+1])/3<shoulder*(fraction+.05) then
      local a,b=k,k
      local bottom=max(threshold,shoulder*fraction)
      while a>first+span and e[a-1]<bottom do a=a-1 end
      while b<g.last-span and e[b+1]<bottom do b=b+1 end
      refined[#refined+1]={i=first,last=a-1};first=b+1
     end
    end
   end
  end
  refined[#refined+1]={i=first,last=g.last}
 end
 for j,b in ipairs(refined) do
  if matchMode~='Waveform' then
   local left,right=refined[j-1],refined[j+1]
   local a=left and left.last+2 or 1
   local z=right and right.i-2 or #e
   b.i=extendEdge(t,b.i,-1,a,gateFloor)
   b.last=extendEdge(t,b.last,1,z,gateFloor)
   describe(t,b)
  end
 end
 -- A dark notch of just one to four frames often marks the consonant
 -- between two vowels. Requiring each side to independently return to
 -- identity within that notch blocks both edits. Use it as a time cue;
 -- never merge distinct media items, and keep real pauses for the gate.
 if matchMode=='Spectrum' and editMode~='Split only' then
  local joined={}
  for _,q in ipairs(refined) do
   local p=joined[#joined]
   if p and q.i-p.last-1<=4 and q.i>p.last then
    p.dips=p.dips or {}
    p.dips[#p.dips+1]={i=p.last+1,k=q.i}
    p.last=q.last
   else joined[#joined+1]=q end
  end
  refined=joined
 end

 return refined
end
-- Waveform matching uses the temporal contour of the whole event, not
-- absolute level. Include each frame of an already split syllable only once.
local function waveProfile(b)
 if b.wf then return b.wf end
 local finish=b.masterEnd or b.crossEnd or b.src.p+b.fin
 local dur=max(.00001,finish-b.time)
 local seq=b.sequence or {b}
 local amp,peak,excerpts,dist={},{},{},{}
 for j=1,24 do amp[j]=0;peak[j]=0 end
 for i,q in ipairs(seq) do
  local t=q.src
  local prev,nxt=seq[i-1],seq[i+1]
  local lo=prev and (prev.src.p+prev.fin+q.time)/2 or b.time
  local hi=nxt and (t.p+q.fin+nxt.time)/2 or finish
  for k=q.i,q.last do
   local pos=t.p+min(q.fin-1e-7,t.audioStart+(k-.5)*dt)
   if pos>=lo and pos<hi then
    local f=clamp((pos-b.time)/dur,0,1)
    local half=dt*.5/dur
    local l=clamp(floor(24*(f-half)+1e-7)+1,1,24)
    local r=clamp(math.ceil(24*(f+half)-1e-7),l,24)
    for j=l,r do
     amp[j]=max(amp[j],t.env[k]);peak[j]=max(peak[j],t.pk[k])
    end
    local zone=clamp(floor(f*3)+1,1,3)
    local d=abs(f-(zone-.5)/3)
    if not dist[zone] or d<dist[zone] then
     dist[zone]=d;excerpts[zone]=t.wave[k]
    end
   end
  end
 end
 b.wf={amp=amp,pk=peak,detail=excerpts}
 return b.wf
end
local function temporalCos(x,y)
 local aa,ab,bb=0,0,0
 for k=1,24 do
  aa=aa+x[k]^2;bb=bb+y[k]^2;ab=ab+x[k]*y[k]
 end
 return ab/math.sqrt(aa*bb+1e-30)
end
-- Correlate actual signed time samples, tolerating polarity and small lags.
-- Envelope dominates: separate vocal takes need not be phase-locked.
local function localCorr(x,y)
 if not x or not y or #x<20 or #y<20 then return nil end
 local best=0
 for shift=-5,5 do
  local xx,xy,yy=0,0,0
  for k=max(1,1-shift),min(20,20-shift) do
   local a,b=x:byte(k)-128,y:byte(k+shift)-128
   xx=xx+a*a;xy=xy+a*b;yy=yy+b*b
  end
  best=max(best,abs(xy)/math.sqrt(xx*yy+1e-30))
 end
 return best
end
local function waveScore(a,b)
 local x,y=waveProfile(a),waveProfile(b)
 local contour=.72*temporalCos(x.amp,y.amp)+.28*temporalCos(x.pk,y.pk)
 local sum,n=0,0
 for j=1,3 do
  local corr=localCorr(x.detail[j],y.detail[j])
  if corr then sum=sum+corr;n=n+1 end
 end
 return clamp(n>0 and .80*contour+.20*sum/n or contour,0,1)
end
local Pins={}
function Pins.within(list,a,z)
 if not list then return false end
 local l,r=1,#list+1
 while l<r do
  local m=(l+r)//2
  if list[m].x<a then l=m+1 else r=m end
 end
 for i=l,#list do
  local p=list[i];if p.x>z then break end
  if p.notch or p.kind~=0 or p.s>.32 then return true end
 end
 return false
end
-- Preserve the waveform matcher and broad rejection test. When two
-- candidates look similar, support the one containing the same ordered
-- consonants / colour transitions, not simply the closest RMS onset.
function Pins.support(a,b)
 if b.boundary or b.root then return nil end
 local left,right=Pins.find(a),Pins.find(b)
 if #left==0 or #right==0 then return nil end
 local dur=(a.masterEnd or a.src.p+a.fin)-a.time
 local window=min(.16,cfg[2]/1000)
 local start,score=1,0
 for _,p in ipairs(right) do
  local expect=a.time+(p.time-b.time)*dur/(b.fin-b.on)
  local best,index=0,nil
  while left[start] and left[start].time<expect-window do start=start+1 end
  for i=start,#left do
   local q=left[i]
   if q.time>expect+window then break end
   local s=Pins.sim(p,q)
   if s then
    s=s*(1-.38*abs(q.time-expect)/window)
    if s>best then best=s;index=i end
   end
  end
  if index then start=index+1;score=score+best end
 end
 return 2*score/(#left+#right)
end

local function spectrumScore(a,b)
 local s=shapeScore(a,b)
 if s==nil then s=dot(a.src.spec[a.i],b.src.spec[b.i]) end
 if a.sib and b.sib then
  local h=0
  for k=1,5 do h=h+a.profile[k]*b.profile[k] end
  s=.85*s+.15*h
 elseif a.sib or b.sib then s=.88*s end
 if s>=.58 and matchMode~='Waveform' then
  local support=Pins.support(a,b)
  if support then s=s+.24*support*(1-s) end
 end
 return clamp(s,0,1)
end
local function score(a,b)
 if AI.on() then
  if a.unknown or b.unknown or not a.word or a.word~=b.word then return 0 end
  return .72+.28*min(a.confidence,b.confidence)
 end
 if matchMode=='Waveform' then return waveScore(a,b) end
 local freq=spectrumScore(a,b)
 if matchMode=='Spectrum' then return freq end
 return .5*waveScore(a,b)+.5*freq
end
-- Prefix count of sustained high-band bursts. Look through the removed
-- interior too: two similar vowels can otherwise hide a consonant between them.
local function protectedHF(t,a,b)
 if not protect or b<=a then return false end
 if not t.hfCount then
  local p={[0]=0}
  local function hot(k)
   return (t.bright[k] or 0)>.55 and (t.env[k] or 0)>.004
  end
  for k=1,#t.env do
   p[k]=p[k-1]+((hot(k) and (hot(k-1) or hot(k+1))) and 1 or 0)
  end
  t.hfCount=p
 end
 local i=clamp(floor((a-t.audioStart)/dt+1e-8),0,#t.env)
 local j=clamp(math.ceil((b-t.audioStart)/dt-1e-8),0,#t.env)
 return t.hfCount[j]>t.hfCount[i]
end
-- x,y are the item-relative starts of the outgoing/incoming overlap.
-- The sample-domain phase test below is still mandatory. Never change lag
-- to improve spectral similarity, as this would move the requested end.
local function seamCost(t,x,u,y,w)
 if t==u then
  if protectedHF(t,x,y+w) then return nil end
  if protect and matchMode~='Waveform' and Pins.within(t.colourPins,min(x,y)-.005,max(x,y)+w+.005) then return nil end
 elseif protectedHF(t,x,t.audioFinish) or protectedHF(u,u.audioStart,y+w) then
  return nil
 end
 if matchMode=='Waveform' then return 0 end
 local change,loss,n=0,0,0
 local prevA,prevB
 local steps=max(1,math.ceil(w/dt))
 for j=-1,steps do
  local at=(j+.5)*w/steps
  local i=1+floor((x+at-t.audioStart)/dt)
  local k=1+floor((y+at-u.audioStart)/dt)
  if (t.env[i] or 0)>.002 and (u.env[k] or 0)>.002 then
   local a,b=t.spec[i],u.spec[k]
   if prevA then change=max(change,1-dot(prevA,a),1-dot(prevB,b)) end
   prevA,prevB=a,b
   if j>=0 and j<steps then loss=loss+1-dot(a,b);n=n+1 end
  end
 end
 if n==0 then return 0 end
 loss=loss/n
 if loss>.48 or (protect and change>.6) then return nil end
 return 1.15*loss+.45*change
end
-- Compare both *overlapping* source ranges at the original rate, before edits.
-- First region starts at x+lag and the second at x. Keep the lag fixed.
local function choose(samples,ch,sr,lag,n,peak,cap,inside,metric)
 if inside then cap=min(cap,.06) end
 local minlen=math.ceil(.003*sr)
 local limit=min(n-abs(lag),floor(cap*sr+.5))
 if limit<minlen then return end
 local best,bx,bl=math.huge
 local ranked={}
 local function evaluate(x,len)
  local penalty=0
  if metric then
   penalty=metric(x,len)
   if penalty==nil then return end
  end
  local worst=0
  for c=1,ch do
   local i=x*ch+c
   local j=i+lag*ch
   local aa,bb,ab,delta,edge,transient=0,0,0,0,0,0
   local pa,pb=samples[j],samples[i]
   for k=0,len-1 do
    local a,b=samples[j+k*ch],samples[i+k*ch]
    aa=aa+a*a bb=bb+b*b ab=ab+a*b
    delta=delta+((a-pa)-(b-pb))^2
    transient=max(transient,abs(a),abs(b))
    if k==0 or k==len-1 then edge=edge+abs(a-b)+.2*(abs(a)+abs(b)) end
    pa,pb=a,b
   end
   local level=math.sqrt((aa+bb)/(2*len))/peak
   local corr=clamp(ab/math.sqrt(aa*bb+1e-40),-1,1)
   local mismatch=math.sqrt(max(0,aa+bb-2*ab+.4*delta)/len)/peak
   -- Avoid coherent cancellation and avoid long overlaps on decorrelated material.
   if inside then
    -- Exact lag must not be changed to get a better phase match. On voiced
    -- audio avoid a long notch; allow a brief, cost-ranked overlap instead.
    if level>.004 and corr<.55 and len>sr*.0061 then return end
   else
    if len>sr*.06001 and (level>.004 or transient/peak>.02) then return end
    if level>.06 and corr<-.55 then return end
    if level>.004 and corr<.55 and len>sr*.006 then return end
    if level>.12 and corr<.60 then return end
   end
   local loss=level+.24*transient/peak+1.6*mismatch+.1*edge/peak
        +level*(1-corr)*len/limit
   worst=max(worst,loss)
  end
  local cost=worst+penalty+.0012*(1-len/limit)+.0001*abs((2*x+lag+len-n)/n)
  ranked[#ranked+1]={cost=cost,x=x,len=len}
  if cost<best then best,bx,bl=cost,x,len end
 end
 local prev=0
 for _,ratio in ipairs({1,.72,.48,.3,0}) do
  local len=max(minlen,floor(limit*ratio+.5))
  if len~=prev then
   local l,r=max(0,-lag),n-len-max(0,lag)
   for k=0,16 do evaluate(l+floor((r-l)*k/16),len) end
   prev=len
  end
 end
 if bx then
  local old=bx
  local radius=min(floor(sr*.0015),floor((n-abs(lag)-bl)/2))
  for k=-8,8 do
   local x=clamp(old+floor(radius*k/8),max(0,-lag),n-bl-max(0,lag))
   evaluate(x,bl)
  end
  table.sort(ranked,function(a,b) return a.cost<b.cost end)
  local variants={{offset=0,len=bl/sr}}
  for pass=1,2 do
  for _,v in ipairs(ranked) do
   if #variants>=8 then break end
   local offset=(v.x-bx)/sr
   local length=v.len/sr
   local unique=true
   for _,u in ipairs(variants) do
    if (pass==1 or abs(offset+length/2-u.offset-u.len/2)<.004) and abs(length-u.len)<.0015 then unique=false break end
   end
   if unique and v.cost<=best*2+.002 then
    variants[#variants+1]={offset=offset,len=length}
    if #variants==8 then break end
   end
  end
  end
  return bx,bl,variants
 end
end
local function splice(t,h,lo,hi,diff,inside,wide)
 local sr,ch=t.sr,t.ch
 local lag=floor(diff*sr+.5);local gap=abs(lag)
 local center=(lo+hi)*.5
 local span=gap/sr+(inside and min(.070,max(.015,(hi-lo-gap/sr)*.30)) or .16)
 if wide then span=gap/sr+min(.42,hi-lo-gap/sr) end
 local left=math.ceil(max(lo,center-span/2)*sr)
 local n=floor(min(hi,center+span/2)*sr)-left
 local room=n-gap
 if room<math.ceil(.003*sr) then return end
 local a,virtualLag,virtualN,adjust
 if gap>=room and room>0 then
  -- The omitted middle can be minutes long. Decode only the comparison windows.
  local host=not h.w
  a=samplesFor(t,h,sr,left/sr,room)
  local z=samplesFor(t,h,sr,(left+gap)/sr,room)
  if host and h.w then a=samplesFor(t,h,sr,left/sr,room) end
  for i=1,#z do a[room*ch+i]=z[i] end
  virtualLag=lag>=0 and room or -room;virtualN=2*room;adjust=lag<0 and gap-room or 0
 else
  a=samplesFor(t,h,sr,left/sr,n);virtualLag=lag;virtualN=n;adjust=0
 end
 local metric
 if inside and (protect or matchMode~='Waveform') then
  metric=function(x,len)
   local y=(left+x+adjust)/sr
   return seamCost(t,y+lag/sr,t,y,len/sr)
  end
 end
 local x,len,opts=choose(a,ch,sr,virtualLag,virtualN,t.peak,cfg[3]/1000,inside,metric)
 if x then
  x=x+adjust
  return (left+x)/sr,(left+x+lag+len)/sr,len/sr,lag/sr,opts
 end
end
-- Sparse monotone sequence alignment. Each lead onset can be used once.
local function match(lead,s)
 local tree={}
 local function best(k)
  local cur={v=0}
  while k>0 do
   if tree[k] and tree[k].v>cur.v then cur=tree[k] end
   k=k-(k & -k)
  end
  return cur
 end
 local first=1
 local limit=cfg[2]/1000
 for _,b in ipairs(s) do
  local pending={}
  local function delta(j) return lead[j].time-b.time end
  while first<=#lead and delta(first)<-limit-1e-8 do first=first+1 end
  for j=first,#lead do
   local d=delta(j)
   if d>limit+1e-8 then break end
   local master=lead[j]
   local function compare(ref,last)
    local sim=score(ref,b)
    local de=(ref.masterEnd or ref.src.p+ref.fin)-(b.crossEnd or b.src.p+b.fin)
    b.bestSim=max(b.bestSim or 0,sim)
    if sim>=.58 and (abs(d)<limit*.8 or sim>=.80) then
     local prev=best(j-1)
     local weight=sim-.32*abs(d)/limit
     if AI.on() or matchMode=='Spectrum' then
      weight=weight-.10*min(1,abs(de)/limit)
      if abs(de)>limit+.000001 then weight=weight*.16 end
     end
     pending[#pending+1]={v=prev.v+weight,b=b,d=d,j=last,ref=ref,prev=prev,sim=sim}
    end
   end
   compare(master,j)
   -- The lead may already contain cuts. If ONE connected backing phrase
   -- spans several lead events, permit an aggregate reference only across
   -- small gaps, with local spectral evidence and a plausible final edge.
   -- Reserve all its indices in the DP. Never concatenate media in REAPER.
   if matchMode=='Spectrum' and not b.boundary and b.dips and #Pins.find(b)>=2 then
    local finish=master.masterEnd or master.src.p+master.fin
    local goal=b.src.p+b.fin
    if goal>finish+limit then
     for k=j+1,min(#lead,j+5) do
      local nxt=lead[k]
      if nxt.time<finish-.00001 or nxt.time-finish>.095 or nxt.time>=goal then break end
      finish=nxt.masterEnd or nxt.src.p+nxt.fin
      if finish>goal+limit then break end
      if finish>=goal-limit then
       local ref={time=master.time,src=master.src,i=master.i,on=master.on,fin=master.fin,
              sib=master.sib,profile=master.profile,masterEnd=finish,sequence={},pins={}}
       for u=j,k do
        for _,q in ipairs(lead[u].sequence or {lead[u]}) do ref.sequence[#ref.sequence+1]=q end
        if u>j and lead[u].pickup then ref.pins[#ref.pins+1]=lead[u].pickup end
        for _,p in ipairs(Pins.find(lead[u])) do ref.pins[#ref.pins+1]=p end
       end
       if #ref.pins>=2 and (Pins.support(ref,b) or 0)>.29 then compare(ref,k) end
      end
     end
    end
   end
  end
  if #pending==0 then
   if b.bestSim then
    b.reason='weak';b.detail=(', лучший мэтч %.0f%%'):format(100*b.bestSim)
   elseif #lead>0 then
    local nearest=min(first<=#lead and abs(delta(first)) or math.huge,first>1 and abs(delta(first-1)) or math.huge)
    b.reason='far';b.detail=(', ближайший старт %.0f мс, лимит %d мс'):format(nearest*1000,cfg[2])
   else b.reason='far' end
  end
  for _,node in ipairs(pending) do
   local k=node.j
   while k<=#lead do
    if not tree[k] or node.v>tree[k].v then tree[k]=node end
    k=k+(k & -k)
   end
  end
 end
 local node=best(#lead)
 while node.b do
  node.b.ref=node.ref
  node.b.similarity=node.sim
  node=node.prev
 end
end
-- Endpoints are item-relative seconds; matching uses absolute project time.
local tiny=1e-7
local function laneKey(it)
 local iv=R.GetMediaItemInfo_Value
 return ('%d/%.5f/%.5f'):format(iv(it,'I_FIXEDLANE'),iv(it,'F_FREEMODE_Y'),iv(it,'F_FREEMODE_H'))
end
-- Snap word edges to real sound on a 5 ms grid. Insert protected spans
-- for vocal material the decoder did not label; never assign it a word.
function AI.events(t)
 local raw=segments(t)
 local list,cur={},1
 local n=#t.env
 local function voiced(i)
  return (t.env[i] or 0)>=t.threshold or ((t.bright[i] or 0)>.48 and (t.env[i] or 0)>t.threshold*.4)
 end
 local function protectGap(a,z)
  while raw[cur] and raw[cur].last<a do cur=cur+1 end
  local j=cur
  while raw[j] and raw[j].i<=z do
   local l,r=max(a,raw[j].i),min(z,raw[j].last)
   if r-l>=5 then list[#list+1]={i=l,last=r,unknown=true,word='…',confidence=0} end
   j=j+1
  end
 end
 local last=0
 for _,w in ipairs(t.words) do
  local i=max(last+1,1+floor(w.x/dt+.5))
  local z=min(n,floor(w.z/dt+.5))
  while i<z and not voiced(i) do i=i+1 end
  while z>i and not voiced(z) do z=z-1 end
  if z-i>=6 then
   protectGap(last+1,i-1)
   local b={i=i,last=z,word=w.word,confidence=w.p,unknown=w.p<.50}
   describe(t,b);list[#list+1]=b;last=z
  end
 end
 protectGap(last+1,n)
 return list
end

local function events(group)
 local list={}
 for _,t in ipairs(group.items) do
  t.colourPins={}
  t.events=AI.on() and AI.events(t) or segments(t)
  for _,b in ipairs(t.events) do
   b.src=t
   b.on=t.audioStart+(b.i-1)*dt
   b.fin=min(t.audioFinish or t.len,t.audioStart+b.last*dt)
   b.time=t.p+b.on
   list[#list+1]=b
  end
 end
 table.sort(list,function(a,b) return a.time<b.time end)
 return list
end
local function indexLane(g)
 local lanes,selected={},{}
 for _,t in ipairs(g.items) do selected[t.item]=t;t.before,t.after=math.huge,math.huge end
 for i=0,R.CountTrackMediaItems(g.track)-1 do
  local it=R.GetTrackMediaItem(g.track,i)
  local p=R.GetMediaItemInfo_Value(it,'D_POSITION')
  local k=laneKey(it);lanes[k]=lanes[k] or {}
  table.insert(lanes[k],{t=selected[it],it=it,p=p,e=p+R.GetMediaItemInfo_Value(it,'D_LENGTH')})
 end
 for _,lane in pairs(lanes) do
  table.sort(lane,function(a,b) return a.p<b.p or a.p==b.p and a.e<b.e end)
  local reach=-math.huge
  for i,node in ipairs(lane) do
   local t=node.t;local next=lane[i+1]
   if t then
    t.before=max(0,node.p-reach)
    t.after=next and max(0,next.p-node.e) or math.huge
    if reach>=node.p-tiny then t.before=0 elseif lane[i-1] and lane[i-1].t then t.before=t.before/2 end
    if next and next.t then t.after=t.after/2 end
   end
   node.leftReach=reach;reach=max(reach,node.e)
  end
  -- In mixed/FIPM arrangements leave an item alone when enabling real mix
  -- crossfades would affect an overlapping unselected neighbour.
  local active={}
  for _,node in ipairs(lane) do
   local rem={}
   for _,v in ipairs(active) do if v.e>node.p+tiny then
    rem[#rem+1]=v
    if (v.t==nil)~=(node.t==nil) then local t=v.t or node.t;t.foreign=true end
   end end
   rem[#rem+1]=node;active=rem
  end
 end
 g.lanes=lanes
end
-- A syllable already split through its active body is not two separate matches.
-- Merge lead fragments; on backing tracks keep such ambiguous fragments intact.
local function edgeEvents(g,lead)
 if AI.on() then return end
 for _,lane in pairs(g.lanes) do
  for i=2,#lane do
   local a,b=lane[i-1],lane[i]
   if a.t and b.t and b.p-a.e<=.5/min(a.t.sr,b.t.sr)+tiny and a.e-b.p<=.060 and a.p<b.p and a.e<b.e then
    local x=a.t.events[#a.t.events];local y=b.t.events[1]
    if x and y and x.fin>=a.t.len-dt*.51 and y.on<=dt*.51 then
     local root=x.root or x
     y.root=root
     root.sequence=root.sequence or {root}
     root.sequence[#root.sequence+1]=y
     if lead then root.masterEnd=max(root.masterEnd or (root.src.p+root.fin),b.p+y.fin)
     else
      root.boundary=true;y.boundary=true
      root.pieces=root.pieces or {root};root.pieces[#root.pieces+1]=y;root.crossEnd=b.p+y.fin
     end
    end
   end
  end
 end
end
-- Each region maps source-item seconds to project seconds relative to t.p.
-- Source offsets always remain in original seconds, even when pitch-preserved
-- expansion is used. Each join states BOTH source boundaries and real overlap.
local function mapping(x,y,rate) return {x=x,y=y,rate=rate or 1} end
local function projectAt(m,x) return m.y+(x-m.x)/m.rate end
local function sourceAt(m,y) return m.x+(y-m.y)*m.rate end
local identity=mapping(0,0)
local function sameMap(a,b)
 return abs(a.rate-b.rate)<1e-10 and abs(projectAt(a,0)-projectAt(b,0))<1e-8
end
-- Relative gate: compare to the peak of this item, not project gain.
-- No global REAPER actions: gate and preview share precisely the same plan.
local function splitActive() return splitOn or editMode=='Split only' end
local function gateSetup()
 local captions='Порог дБ от пика,Мин. пауза мс,До фразы мс,После фразы мс,Фейд мс,extrawidth=110'
 local ok,csv=R.GetUserInputs('Dynamic Split  |  Паузы между фразами',5,captions,table.concat(gateCfg,','))
 if not ok then return false end
 local v={}
 for word in (csv..','):gmatch('(.-),') do
  local n=tonumber(word)
  v[#v+1]=(n and n==floor(n)) and n or false
 end
 local function valid(i,l,h) return v[i] and v[i]>=l and v[i]<=h end
 if #v~=5 or not valid(1,-90,-12) or not valid(2,80,5000) or not valid(3,5,500)
   or not valid(4,5,1000) or not valid(5,1,50) or min(v[3],v[4])<v[5]+2 or v[3]+v[4]+10>v[2] then
  R.MB('Введи целые числа: порог −90…−12 дБ, пауза 80…5000 мс, до 5…500 мс, после 5…1000 мс, фейд 1…50 мс. Каждый отступ должен быть длиннее фейда минимум на 2 мс. Оставь минимум 10 мс на сам разрыв.','Dynamic Split',0)
  return false
 end
 gateCfg=v;return true
end
local function gateScan(t)
 local gates={}
 t.gates=gates
 if not splitActive() or t.foreign or not t.fade or #t.env<3 then return end
 local db,ms,pre,post,fade=table.unpack(gateCfg)
 local level=10^(db/20)
 local minimum=math.ceil(ms/5)
 local f=fade/1000
 local function snapSample(sec) return floor(sec*t.sr+.5)/t.sr end
 local function candidate(a,z)
  -- a..z are consecutive quiet frames, bracketed by actual signal.
  if not a or z-a+1<minimum then return end
  local l=snapSample(t.audioStart+(a-1)*dt+post/1000)
  local r=snapSample(t.audioStart+z*dt-pre/1000)
  if l<=t.fade.D_FADEINLEN+f+.001 or t.len-r<=t.fade.D_FADEOUTLEN+f+.001
     or r-l<.0099 or (#gates>0 and l-gates[#gates].r<2*f+.002) then return end
  gates[#gates+1]={l=l,r=r,fade=f,sr=t.sr,
    first=t.audioStart+(a-1)*dt,last=t.audioStart+z*dt}
 end
 local first,hold,activeCount=nil,0,0
 local quiet=nil
 for k=1,#t.env do
  if k%4000==0 then pause('Dynamic Split  /  T'..t.num) end
  local e=t.env[k]
  local hot=e>=level or t.pk[k]>=level*3.2 or (protect and t.bright[k]>.46 and e>=level*.42)
  if hot then
   if quiet then
    if activeCount>=3 then first=quiet else first=nil end
    quiet=nil;hold=0
   end
   hold=hold+1;activeCount=activeCount+1
   -- Require two consecutive frames of sound on the far side. Any
   -- transient ends the quiet span, even when it is too short to open.
   if hold==2 and first then candidate(first,k-2);first=nil end
  else
   if not quiet then quiet=k end
   first=nil;hold=0
  end
 end
 -- Do not trim initial/final silence or a completely empty take.
 -- In alignment modes only remove silence between detected events.
 if editMode~='Split only' then
  local idx=2;local filtered={}
  for _,q in ipairs(gates) do
   while idx<=#t.events and t.events[idx].fin<=q.l do idx=idx+1 end
   local left,right=t.events[idx-1],t.events[idx]
   if left and right and q.l-left.fin>=q.fade+.0005 and right.on-q.r>=q.fade+.0005 then
    local prev=right.gapBefore
    if not prev or q.r-q.l>prev.r-prev.l then right.gapBefore=q end
   end
  end
  for _,b in ipairs(t.events) do if b.gapBefore then filtered[#filtered+1]=b.gapBefore end end
  t.gates=filtered
 end
end
-- Remove a real pause instead of creating a crossfade across a deliberate
-- hole. Keep the two outside mappings, including their original take rates.
local function silenceJoin(q,a,b,m,n)
 if q then
  -- Keep pads in project milliseconds even on a stretched take.
  local first=floor((q.first+gateCfg[4]*m.rate/1000)*q.sr+.5)/q.sr
  local last=floor((q.last-gateCfg[3]*n.rate/1000)*q.sr+.5)/q.sr
  local l,r=projectAt(m,first),projectAt(n,last)
  if r-l>=.01 and l-projectAt(m,a)>q.fade+.0001 and projectAt(n,b)-r>q.fade+.0001 then
   return {{l=first,r=last,next=n,w=q.fade,gap=r-l}}
  end
 end
end
-- Split-only never matches, moves or time-stretches any surviving sample.
-- The right edge of each gap is the split point; the preceding item is
-- then shortened from its end. No global selection/delete or ripple action.
local function onlyGaps(t)
 local p={edits=0,total=0,short=0,matched=0,skipped=0,unmatched=0}
 local start,fi,gap=0,0,nil
 local function emit(finish,q)
  p[#p+1]={src=t,p=t.p+start,len=finish-start,off=t.off+start,rate=1,d=0,
   fi=fi,fo=q and q.fade or 0,gapIn=gap,gapOut=q and q.r-q.l}
 end
 for _,q in ipairs(t.gates) do
  emit(q.l,q)
  start,fi,gap=q.r,q.fade,q.r-q.l
 end
 emit(t.len)
 return p
end
local function gateInfo()
 return ('Dynamic Split  •  %d дБ от пика  •  от %d мс\nДо фразы: %d мс  •  после: %d мс  •  фейды: %d мс'):format(table.unpack(gateCfg))
end
local function gapStats(out)
 out.gaps,out.removed,out.solo=0,0,editMode=='Split only'
 for _,f in ipairs(out) do
  if f.gapIn then out.gaps=out.gaps+1;out.removed=out.removed+f.gapIn end
 end
end
local function gateReport(groups)
 local report={edits=0,cuts=0,stretches=0,onsets=0,fades=0,miss=0,method=matchMode,rate=rateEnabled,
  backs=#data-1,aligned=0,empty={},solo=true,split=true,gaps=0,removed=0}
 local rows={gateInfo(),('Трек %d %s — мастер, без изменений.'):format(data[1].num,data[1].name)}
 for i=2,#data do
  local q,g=groups[i],data[i]
  report.gaps=report.gaps+q.gaps
  report.removed=report.removed+q.removed
  report.cuts=report.cuts+q.cuts
  rows[#rows+1]=('T%d %s  •  пауз %d  •  %.3f с  •  айтемов %d → %d'):format(
    g.num,g.name,q.gaps,q.removed,#g.items,#g.items+q.cuts)
  for _,t in ipairs(g.items) do
   if t.foreign then rows[#rows+1]='  Пропуск: пересечение с невыделенным айтемом.' end
  end
 end
 report.line=('Пауз: %d  ·  Суммарно: %.3f с  ·  Фейдов: %d'):format(report.gaps,report.removed,report.gaps*2)
 report.hint='Нет внутренних пауз по заданному порогу и длительности. Проверь Settings.'
 report.text=table.concat(rows,'\n')..'\n\nТолько бэки. Положение фраз и Rate не меняются.'
 if report.gaps==0 then report.text=report.text..'\n'..report.hint end
 return report
end
function Pins.colour(t,i,gate)
   local e,v=t.env,t.spec
   local a,c,d,f=v[i],v[i+1],v[i+2],v[i+3]
   local level=(e[i]+e[i+1]+e[i+2]+e[i+3])*.25
   if level<gate then return nil end
   -- Very quiet frames inside a notch must not paint a false HF burst.
   local k0,k1,k2,k3=min(1,e[i]/level),min(1,e[i+1]/level),min(1,e[i+2]/level),min(1,e[i+3]/level)
   local y,sum={},1e-20
   for k=1,8 do
    -- Mild compression makes a weaker consonant visible under a vowel.
    local u=(a[k]*k0+c[k]*k1+d[k]*k2+f[k]*k3)/(k0+k1+k2+k3)
    local x=max(0,u-.012)^.75
    y[k]=x;sum=sum+x*x
   end
   sum=1/math.sqrt(sum)
   local hi=0
   for k=1,8 do y[k]=y[k]*sum;if k>=4 then hi=hi+y[k]^2 end end
   y.hi=hi
   return y
  end
-- Corresponding cue at the far edge of a small actual gap on the lead.
-- Used only for a composite reference; the original items stay separate.
function Pins.pickup(prev,b)
 if prev.sequence then prev=prev.sequence[#prev.sequence] end
 local gap=b.time-(prev.src.p+prev.fin)
 if gap<-.00001 or gap>.095 or prev.last-prev.i<6 or b.last-b.i<6 then return end
 local function get(q,k)
  local t=q.src
  return Pins.colour(t,k,max(.0015,t.threshold*.38,t.noise*1.65))
 end
 local l,u=get(prev,prev.last-3),get(prev,prev.last-6)
 local r,w=get(b,b.i),get(b,b.i+3)
 if not (l and u and r and w) then return end
 local diff=r.hi-l.hi
 local p={x=b.on,time=b.time,src=b.src,L=l,R=r,pre=u,post=w,s=.42+1-dot(l,r)+.46*abs(diff),
           kind=diff>.26 and 1 or diff<-.26 and -1 or 0,notch=true}
 b.pickup=p
end
-- Local colour changes inside a continuous event, in addition to the broad
-- fingerprint. Use relative spectral shape, not the loudest sample, to pick
-- the two edges of a bright patch and changes between harmonic regions.
function Pins.find(b)
 if b.pins then return b.pins end
 local pins={}
 b.pins=pins
 if matchMode=='Waveform' or editMode=='Split only' then return pins end
 for j,part in ipairs(b.sequence or {b}) do
  local t=part.src
  local e,v=t.env,t.spec
  local sep=({14,9,7})[mode] -- non-maximum suppression in 5 ms frames
  local threshold=({.285,.195,.145})[mode]
  local gate=max(.0015,t.threshold*.38,t.noise*1.65)
  local function colour(i) return Pins.colour(t,i,gate) end
  local prev=j>1 and b.sequence[j-1]
  local nxt=b.sequence and b.sequence[j+1]
  local lo=prev and (prev.src.p+prev.fin+part.time)*.5 or part.time
  local hi=nxt and (t.p+part.fin+nxt.time)*.5 or t.p+part.fin
  local colours={}
  local scores={}
  for k=part.i,part.last-3 do
   if k%1024==0 then pause('Spectral transitions  /  Track '..t.num) end
   colours[k]=colour(k)
   local a,z=colours[k-4],colours[k]
   if a and z then
    local change=1-dot(a,z)
    local rise=z.hi-a.hi
    -- Distinguish an HF attack from its release, including a hiss
    -- without an accompanying peak in broadband RMS.
    scores[k]=change+.46*abs(rise)
   end
   if k>=part.i+18 then colours[k-18]=nil end
   local i=k-2
   local s=scores[i] or 0
   if s>=threshold and i-part.i>=7 and i<=part.last-6 and
      s>=(scores[i-1] or 0) and s>(scores[i+1] or 0) and
      s>=(scores[i-2] or 0) and s>=(scores[i+2] or 0) then
    local left,right=colours[i-4],colours[i]
    local u,w=colours[i-7],colours[i+2]
    local sec=t.audioStart+(i-1)*dt
    local at=t.p+sec
    if u and w and dot(u,left)>.77 and dot(w,right)>.77 and at>=lo+.030 and at<=hi-.030 then
     local diff=right.hi-left.hi
     local pin={x=sec,time=at,src=t,L=left,R=right,pre=u,post=w,s=s,
                kind=diff>.26 and 1 or diff<-.26 and -1 or 0}
     local last=pins[#pins]
     if last and at-last.time<sep*dt-1e-6 then
      if s>last.s then pins[#pins]=pin end
     else pins[#pins+1]=pin end
    end
   end
   scores[i-3]=nil
  end
  -- A short notch has a reliable far-side attack even if the colour
  -- changes little. Measure the colour before/after, not in the gap.
  if part.dips then
   for _,dip in ipairs(part.dips) do
    local i,k=dip.i,dip.k
    local x=t.audioStart+(k-1)*dt
    local at=t.p+x
    if i-7>=part.i and k+6<=part.last and at>=lo+.030 and at<=hi-.030 then
     local l,r,u,w=colour(i-4),colour(k),colour(i-7),colour(k+3)
     if l and r and u and w then
      local diff=r.hi-l.hi
      local cand={x=x,time=at,src=t,L=l,R=r,pre=u,post=w,s=.42+1-dot(l,r)+.46*abs(diff),
           kind=diff>.26 and 1 or diff<-.26 and -1 or 0,notch=true}
      local other
      for _,p in ipairs(pins) do
       if abs(p.time-at)<dt*sep-1e-6 then other=p;break end
      end
      if not other then pins[#pins+1]=cand
      elseif abs(other.time-at)<=.020001 then
       for key,val in pairs(cand) do other[key]=val end
      end
     end
    end
   end
   table.sort(pins,function(a,b) return a.time<b.time end)
  end
 end
 for _,p in ipairs(pins) do
  local list=p.src.colourPins
  list[#list+1]=p
 end
 return pins
end
-- Match changes with the same direction. Two similar sounding vowels
-- around an unrelated fricative are not evidence for the same transition.
function Pins.sim(a,b)
 if a.kind*b.kind<0 then return end
 local l,r=dot(a.L,b.L),dot(a.R,b.R)
 if min(l,r)<.59 then return end
 if a.notch and b.notch then
  local q=.35*(l+r)+.15*(dot(a.pre,b.pre)+dot(a.post,b.post))
  if q>=.78 then return q end
 end
 local signed,aa,bb=0,0,0
 for k=1,8 do
  local u,v=a.R[k]-a.L[k],b.R[k]-b.L[k]
  signed=signed+u*v;aa=aa+u*u;bb=bb+v*v
 end
 local direction=signed/math.sqrt(aa*bb+1e-20)
 if direction<.48 then return end
 local q=.235*(l+r)+.33*direction+.10*(dot(a.pre,b.pre)+dot(a.post,b.post))
 if q>=.73 then return q end
end
-- Ordered, one-to-one pairing inside one matched phrase. Sparse DP; no
-- global time warp or reused master marks within a backing phrase.
function Pins.pair(b)
 if b.landmarks then return b.landmarks end
 local a=b.ref
 local src,ref=Pins.find(b),Pins.find(a)
 local limit=cfg[2]/1000
 local dur=(a.masterEnd or a.src.p+a.fin)-a.time
 local tree,head={},1
 local function best(i)
  local top={v=0}
  while i>0 do
   if tree[i] and tree[i].v>top.v then top=tree[i] end
   i=i-(i & -i)
  end
  return top
 end
 for _,p in ipairs(src) do
  local expected=a.time+dur*(p.time-b.time)/(b.fin-b.on)
  local window=min(limit,({.080,.125,.170})[mode])
  local pending={}
  while ref[head] and ref[head].time<p.time-limit-tiny do head=head+1 end
  for i=head,#ref do
   local q=ref[i]
   if q.time>p.time+limit+tiny then break end
   local delta=abs(q.time-expected)
   if delta<=window+tiny then
    local sim=Pins.sim(p,q)
    if sim then
     local merit=sim-.59-.26*(delta/window)^1.4
     if merit>.035 then
      local prev=best(i-1)
      pending[#pending+1]={i=i,p=p,q=q,v=prev.v+merit,prev=prev,sim=sim}
     end
    end
   end
  end
  for _,node in ipairs(pending) do
   local i=node.i
   while i<=#ref do
    if not tree[i] or node.v>tree[i].v then tree[i]=node end
    i=i+(i & -i)
   end
  end
 end
 local rev,ordered={},{}
 local node=best(#ref)
 while node.p do
  node.p.target=node.q.time
  rev[#rev+1]=node.p;node=node.prev
 end
 for k=#rev,1,-1 do ordered[#ordered+1]=rev[k] end
 b.landmarks=ordered
 return ordered
end

local function buildExact(t)
 local s=t.events
 local p={matched=0,total=#s,short=0,skipped=0,unmatched=0,edits=0,low=math.huge,high=0}
 t.protected={}
 local sr=t.sr
 local fIn=(t.fade and t.fade.D_FADEINLEN) or 0
 local fOut=(t.fade and t.fade.D_FADEOUTLEN) or 0
 local h
 local function round(x) return floor(x*sr+.5)/sr end
 local function sampleJoin(lo,hi,m,n,inner,wide)
  local diff=projectAt(n,0)-projectAt(m,0)
  if hi-lo<abs(diff)+.003-1e-8 then return nil end
  h=h or openReader(t)
  local r,l,w,delta,opts=splice(t,h,lo,hi,diff,inner,wide)
  if not w or r<.00001 or r>=t.len-.00001 then return nil end
  return {r=r,l=l,w=w,next=n,opts=opts,inside=inner}
 end
 local function overlap(m,n,at,w,inside)
  return {r=sourceAt(n,at-w*.5),l=sourceAt(m,at+w*.5),w=w,next=n,inside=inside}
 end
 -- Keep attacks / releases as rigid blocks. Correct the timing *between*
 -- blocks. No new seam if two neighbouring landmarks need the same shift.
 local function colourEdit(b,es,ee)
  local pins=Pins.pair(b)
  if #pins==0 or ee>es+.5/sr then return end
  local tolerance=({.016,.009,.006})[mode]
  local units={{l=b.on,r=b.on,d=es,fixed=true}}
  for _,p in ipairs(pins) do
   local d=round((p.target-p.time)*cfg[1]/100)
   local prev=units[#units]
   if abs(d-prev.d)<=tolerance then
    prev.r=p.x
   else
    units[#units+1]={l=p.x,r=p.x,d=d,priority=p.s*(p.kind==1 and 2 or 1)}
   end
  end
  local tail=units[#units]
  if not tail.fixed and abs(tail.d-ee)<=tolerance then
   tail.d=ee;tail.fixed=true;tail.r=b.fin
  elseif tail.fixed and abs(ee-es)<.5/sr then
   tail.r=b.fin
  else
   units[#units+1]={l=b.fin,r=b.fin,d=ee,fixed=true}
  end
  local function translate(d) return mapping(0,d) end
  local function change(left,right)
   local m,n=translate(left.d),translate(right.d)
   if sameMap(m,n) then return {} end
   local delta=right.d-left.d
   local guard=protect and .018 or .009
   local lo=max(left.r+guard,fIn+.001,t.audioStart+.001)
   local hi=min(right.l-guard,t.len-fOut-.001,t.audioFinish-.001)
   if hi-lo<max(.012,.006-delta) then return end
   if delta<0 then
    -- The latter block must move earlier. Remove only material in this
    -- interval. Search more widely than the old forced midpoint splice.
    local cut=sampleJoin(lo,hi,m,n,true,true)
    if cut then return {cut} end
   elseif rateEnabled then
    -- The interval is short. One pitch-preserved piece, with two edge
    -- crossfades. Keep both neighbouring transients at rate one.
    local function safe(a,z)
     if not protect then return true end
     if protectedHF(t,a,z) then return false end
     return not Pins.within(b.pins,a-dt,z+dt)
    end
    local maxlen,first,last=0,nil,nil
    -- Find the longest stable stretchable interval; do not stretch hiss.
    local start=lo
    local function consider(z)
     if z-start>maxlen and safe(start,z) then
      maxlen=z-start;first=start;last=z
     end
    end
    if not safe(lo,hi) then
     for k=max(1,1+floor((lo-t.audioStart)/dt)),min(#t.env,math.ceil((hi-t.audioStart)/dt)) do
      local x=t.audioStart+(k-1)*dt
      if not safe(x,x+dt) then consider(x);start=x+dt end
     end
    end
    consider(hi)
    if maxlen<max(.047,delta*1.65+.014) then return end
    local w=min(cfg[3]/1000,.008,maxlen*.12)
    if w<.003 then return end
    local x,z=round(first+w),round(last-w)
    local y,finish=projectAt(m,x),projectAt(n,z)
    local q=mapping(x,y,(z-x)/(finish-y))
    if q.rate<.62 or q.rate>=1 then return end
    return {overlap(m,q,y,w,true),overlap(q,n,finish,w,true)}
   end
  end
  -- Drop a less reliable internal cue if no safe way to reach it exists.
  -- No partially assembled edit ever reaches the project.
  local cuts,stretched,attempts={},0,0
  local i=1
  while i<#units do
   local left,right=units[i],units[i+1]
   local pair=change(left,right)
   if pair then
    left.joins=pair;i=i+1
   else
    if left.fixed and right.fixed then return nil end
    local drop=left.fixed and i+1 or right.fixed and i or left.priority>=right.priority and i+1 or i
    table.remove(units,drop)
    i=max(1,drop-1);attempts=attempts+1
    if attempts>64 then return nil end
   end
   if i%16==0 then pause('Spectral splices  /  Track '..t.num) end
  end
  for j=1,#units-1 do
   for _,cut in ipairs(units[j].joins) do
    cuts[#cuts+1]=cut
    if cut.next.rate~=1 then stretched=stretched+1 end
   end
  end
  if #cuts==0 then return end
  return {a=translate(es),z=translate(ee),sections=cuts,localRate=stretched,edit=true}
 end

 local function eventEdit(b)
  if t.foreign then return nil,'layer' end
  if b.boundary then return nil,'split' end
  if cfg[1]<=0 then return nil,'off' end
  local ref=b.ref
  local es=round((ref.time-b.time)*cfg[1]/100)
  local ee=round(((ref.masterEnd or ref.src.p+ref.fin)-(t.p+b.fin))*cfg[1]/100)
  if (AI.on() or matchMode=='Spectrum') and abs((ref.masterEnd or ref.src.p+ref.fin)-(t.p+b.fin))>cfg[2]/1000+tiny
      and (rateEnabled or es>ee) then return nil,'endFar' end
  local a,z=b.on,b.fin
  local start,stop=a+es,z+ee
  local original,desired=z-a,stop-start
  if AI.on() and (desired<original*.60 or desired>original*1.65) then return nil,'size' end
  if min(original,desired)<.009 or t.p+start< -tiny then return nil,'size' end
  if matchMode~='Waveform' then
   local localPlan=colourEdit(b,es,ee)
   if localPlan then return localPlan end
   if (AI.on() or matchMode=='Spectrum') and abs(ee-es)<.5/sr then
    if abs(es)<.5/sr then return nil,'onTime' end
    local whole=mapping(a,start)
    return {a=whole,z=whole,edit=true}
   end
  end
  local m,n,inner
  if es-ee>.5/sr then
   -- Longer: keep rate one on both halves. Their independent shifts
   -- remove the excess in a narrow search zone around the target midpoint.
   m=mapping(a,start);n=mapping(z,stop)
   local guard=min(protect and .028 or .012,max(.002,(desired-.0035)*.24))
   local lo=max(a+guard,t.audioStart+.00005,fIn+.00005)
   local hi=min(z-guard,t.audioFinish or t.len,t.len-fOut-.00005)
   inner=sampleJoin(lo,hi,m,n,true)
   if not inner then return nil,'middle' end
  else
   -- Shorter: stretch the current syllable, never copy a consonant or
   -- repeat a chunk. Equal durations still receive a true central cut.
   if not rateEnabled and ee-es>.5/sr then
    -- A rigid shift cannot hit both edges of a short take. Keep its
    -- natural duration and place the attack; never cut the syllable.
    if abs(es)<.5/sr then return nil,'onsetOK' end
    m=mapping(a,start)
    return {a=m,z=m,onsetOnly=true,edit=true}
   end
   local rate=original/desired
   if rate<.1 then return nil,'size' end
   if abs(ee-es)<.5/sr then rate=1 end
   m=mapping(a,start,rate);n=m
   -- Do not split or duplicate a short syllable. Its single affine map
   -- spans onset to release. Only the pauses outside may need transitions.
   if rate<1 then return {a=m,z=n,expanded=true,edit=true} end
   local mid=(start+stop)*.5
   local w=min(cfg[3]/1000,.060,desired*.30,(original-.002)/rate)
   if w<.002 then return nil,'size' end
   inner=overlap(m,n,mid,w,true)
   inner.opts={{offset=0,len=w},{offset=w*.18,len=w*.64},{offset=w*.25,len=w*.50}}
  end
  if inner.r<=max(t.audioStart,.00001) or inner.l>=min(t.audioFinish,t.len-.00001) then return nil,'size' end
  return {a=m,z=n,inner=inner,edit=true}
 end
 local keep={a=identity,z=identity}
 -- Two neighbouring edits share one transition. Never demand two separate
 -- returns to the original time in a short gap. Bridge only real ambience.
 local function bridge(a,b,m,n,q)
  local opening=silenceJoin(q,a,b,m,n)
  if opening then return opening end
  if sameMap(m,n) and (m.rate==1 or b-a<.006) then return {} end
  if AI.on() and abs(b-a)<tiny and abs(projectAt(m,a)-projectAt(n,b))<.00005 and
      a>max(t.audioStart,fIn)+.012 and a<min(t.audioFinish,t.len-fOut)-.012 and
      not protectedHF(t,a-.004,a+.004) then
   return {overlap(m,n,projectAt(m,a),min(.005,cfg[3]/1000),false)}
  end
  if b<=a then return nil end
  local gap=b-a
  local pad=min(.001,gap*.06)
  a=a+pad;b=b-pad;gap=b-a
  local first,last=projectAt(m,a),projectAt(n,b)
  if last-first<.001 then return nil end
  -- Isolate a stretched syllable close to its boundaries. With enough
  -- room, leave the original ambience at rate 1 between the two edits.
  -- All four handles must lie outside the detected voiced intervals.
  if m.rate~=1 or n.rate~=1 then
   local function side(u,v,left)
    local lo=max(projectAt(u,a),projectAt(v,a))
    local hi=min(projectAt(u,b),projectAt(v,b))
    local w=min(cfg[3]/1000,.015,(hi-lo)*.75)
    if w<.003 then return end
    local at=left and projectAt(u,a)+.006+w*.5 or projectAt(v,b)-.006-w*.5
    return overlap(u,v,clamp(at,lo+w*.5,hi-w*.5),w,false)
   end
   if m.rate~=1 and n.rate~=1 and gap>=.070 then
    local l=side(m,identity,true)
    local r=side(identity,n,false)
    if l and r and l.l<r.r-.002 and l.r+l.w<r.r-.002 then return {l,r} end
   end
   if m.rate==1 or n.rate==1 then
    local c=side(m,n,m.rate~=1)
    if c then return {c} end
   end
  end
  if m.rate==1 and n.rate==1 then
   local c=sampleJoin(a,b,m,n,false)
   if c then return {c} end
  end
  local lo=max(first,projectAt(n,a))
  local hi=min(last,projectAt(m,b))
  if hi-lo>=.0012 then
   local width=min(cfg[3]/1000,hi-lo,.008)
   return {overlap(m,n,(lo+hi)*.5,width,false)}
  end
  -- A target gap much longer than the recorded pause has no common
  -- handles. Map the pause itself with a short crossfade at each end.
  if not rateEnabled or gap<.006 or last-first<.008 then return nil end
  local q=mapping(a,first,gap/(last-first))
  if q.rate<.1 or q.rate>5 then return nil end
  local left=min(.005,cfg[3]/1000,gap/m.rate*.2,(last-first)*.18)
  local right=min(.005,cfg[3]/1000,gap/n.rate*.2,(last-first)*.18)
  if min(left,right)<.001 then return nil end
  return {overlap(m,q,first+left*.6,left,false),overlap(q,n,last-right*.6,right,false)}
 end
 local function beginWith(b,m)
  if sameMap(m,identity) then return {init=identity} end
  local d=projectAt(m,0)
  local floating=t.before>tiny and t.p+d>=-tiny and d>=-t.before+tiny
  if (floating and (m.rate==1 or b.on<.016)) or abs(d)<tiny then return {init=m} end
  local side=bridge(max(t.audioStart,fIn+.0001),b.on,identity,m)
  if side then side.init=identity;return side end
  if floating then return {init=m} end
 end
 local function endWith(b,m)
  if sameMap(m,identity) then return {} end
  local d=projectAt(m,t.len)-t.len
  local floating=t.after>tiny and d<=t.after-tiny
  if (floating and (m.rate==1 or t.len-b.fin<.016)) or abs(d)<tiny then return {} end
  local side=bridge(b.fin,min(t.audioFinish or t.len,t.len-fOut-.0001),m,identity)
  if side then return side end
  if floating then return {} end
 end
 -- Solve a two-state chain: for each syllable compare keeping it vs.
 -- editing it together with its neighbours. A single impossible junction
 -- cannot invalidate an otherwise independent edit elsewhere in the take.
 -- If an isolated item contains just one short syllable, move/resize
 -- that item directly. Keep its full source when possible; only trim silent
 -- margins when necessary to stay inside the project and free lane space.
 if rateEnabled and #s==1 and s[1].ref and not s[1].root and t.before>tiny and t.after>tiny
    and s[1].on<.016 and t.len-s[1].fin<.016 then
  local b=s[1]
  local dest=((b.ref.masterEnd or b.ref.src.p+b.ref.fin)-b.ref.time)
  if dest>b.fin-b.on+.5/sr then
   local choice=eventEdit(b)
   if choice and choice.expanded then
    local m=choice.a
    local left=max(projectAt(m,0),-t.p,-t.before+tiny)
    local right=min(projectAt(m,t.len),t.len+t.after-tiny)
    if left+fIn<=projectAt(m,b.on)+tiny and right-fOut>=projectAt(m,b.fin)-tiny then
     p[1]={src=t,p=t.p+left,off=t.off+max(0,sourceAt(m,left)),len=right-left,
       fi=0,fo=0,d=left,rate=m.rate}
     b.done=true;b.expanded=true;p.edits=1;p.short=1;p.matched=1
     return p
    end
   end
  end
 end
 local states={{count=0,choice=keep}}
 for i,b in ipairs(s) do
  pause(('Planning / Track %d / %d of %d'):format(t.num,i,#s))
  local options={keep}
  if b.root then p.total=p.total-1
  elseif b.ref then
   p.matched=p.matched+1
   local change,reason=eventEdit(b)
   if change then options[2]=change else b.reason=reason end
  else p.unmatched=p.unmatched+1;b.reason=b.reason or 'unmatched' end
  local nextStates={}
  for _,choice in ipairs(options) do
   local best
   for _,prev in ipairs(states) do
    local points=prev.count+(choice.edit and 1 or 0)
    if not best or points>best.count then
     local join
     if i==1 then join=beginWith(b,choice.a)
     else join=bridge(s[i-1].fin,b.on,prev.choice.z,choice.a,b.gapBefore) end
     if join then
      best={count=points,prev=prev,choice=choice,join=join,b=b}
     end
    end
   end
   if best then nextStates[#nextStates+1]=best end
  end
  if #nextStates==2 and nextStates[2].count>nextStates[1].count then nextStates[1],nextStates[2]=nextStates[2],nextStates[1] end
  states=nextStates
 end
 local solution,ending
 for _,state in ipairs(states) do
  if not solution or state.count>solution.count then
   local final=#s==0 and {} or endWith(s[#s],state.choice.z)
   if final then solution,ending=state,final end
  end
 end
 release()
 check(solution,'Не удалось рассчитать стыки. Проект не изменён.')
 local route={}
 while solution.b do route[#route+1]=solution;solution=solution.prev end
 local map,start,fi,gapIn=identity,0,0,nil
 local function emit(finish,c)
  local pos=projectAt(map,start)
  local len=(finish-start)/map.rate
  local fo=c and c.w or 0
  local left=#p==0 and fIn or fi
  local right=c and fo or fOut
  if c or #p>0 then
   check(len>left+right+.000001 and start>=-tiny and finish<=t.len+tiny and t.p+pos>=-tiny,
    ('Трек %d: не хватает места для фейдов. Уменьши Max fade.'):format(t.num))
  end
  p[#p+1]={p=t.p+pos,off=t.off+start,len=len,fi=fi,fo=fo,d=pos-start,rate=map.rate,src=t,
     variants=c and c.opts,middle=c and c.inside,gapIn=gapIn,gapOut=c and c.gap}
  if c then
   check(c.r>start+tiny and c.r<t.len-tiny and
     abs(projectAt(c.next,c.r)+(c.gap and -c.gap or c.w)-projectAt(map,c.l))<.000002,
     'Не удалось совместить границы кроссфейда. Проект не изменён.')
   p.low=min(p.low,c.w);p.high=max(p.high,c.w)
   start,fi,map,gapIn=c.r,c.w,c.next,c.gap
  end
 end
 for i=#route,1,-1 do
  local node=route[i];local b=node.b
  if node.join.init then map=node.join.init end
  for _,c in ipairs(node.join) do emit(c.l,c) end
  local mid=node.choice.inner
  if node.choice.edit then
   if node.choice.sections then
    for _,q in ipairs(node.choice.sections) do emit(q.l,q) end
    b.localCuts=#node.choice.sections
    p.short=p.short+node.choice.localRate
   end
   if mid then
    emit(mid.l,mid)
    b.center=t.p+projectAt(map,mid.r)+mid.w*.5
   end
   b.done=true;b.expanded=node.choice.expanded;b.onsetOnly=node.choice.onsetOnly
   if b.expanded then p.short=p.short+1 end
   p.edits=p.edits+1
  else
   if not b.root and b.ref and b.reason~='onTime' then p.skipped=p.skipped+1;b.reason=b.reason or 'gap' end
   t.protected[#t.protected+1]={b.time,t.p+b.fin}
  end
 end
 for _,c in ipairs(ending) do emit(c.l,c) end
 emit(t.len,nil)
 return p
end
-- Only reuse an existing cut at the original boundary when both clips
-- are a contiguous read of the very same take. No new split is made here.
local function stretchExisting(root,tail,start,finish)
 local x,y=root.src,tail.src
 if x.sr~=y.sr or x.path~=y.path or abs((x.off-x.p)-(y.off-y.p))>.51/x.sr then return end
 if x.before<tiny or y.after<tiny then return end
 local rate=rateEnabled and (root.crossEnd-root.time)/(finish-start) or 1
 if rate<.1 or rate>1.00001 then return end
 local p1=start-(root.time-x.p)/rate
 local p2=start+(y.p-root.time)/rate
 local left=max(0,p1,x.p-x.before+tiny)
 local right=min(p2+y.len/rate,y.p+y.len+y.after-tiny)
 if left+x.fade.D_FADEINLEN>start+tiny or right-y.fade.D_FADEOUTLEN<finish-tiny then return end
 local old=p1+x.len/rate-p2
 local center=p2+old*.5
 local w=min(cfg[3]/1000,.060,(center-start)*.7,(finish-center)*.7)
 if w<.003 then return end
 local a,b=x.result[1],y.result[1]
 local r=center-w*.5
 local off=y.off+(r-p2)*rate
 if off<0 or x.off+(r+w-p1)*rate>x.sourceLen+tiny then return end
 a.off=x.off+(left-p1)*rate;a.p=left;a.len=r+w-left;a.d=left-x.p
 b.off=off;b.p=r;b.len=right-r;b.d=r-y.p
 a.rate=rate;b.rate=rate;a.edgeFo=w;b.edgeFi=w;a.pair=b
 x.result.skipped=max(0,x.result.skipped-1);x.result.edits=x.result.edits+1
 root.done=true;root.expanded=rate<1-1e-8
 if root.expanded then x.result.short=x.result.short+1 end
 x.protected={{start,finish}};y.protected={{start,finish}}
end
-- Isolated syllable spanning two already cut backing items: the old cut itself
-- is a candidate for the middle splice. Slide onset and release independently,
-- trim their new overlap and never stretch or move unrelated events.
local function pairEdit(root)
 local ref=root.ref;local nodes=root.pieces
 if not ref or not nodes or #nodes~=2 or cfg[1]<=0 then return end
 local tail=nodes[2];local x,y=root.src,tail.src
 if #x.events~=1 or #y.events~=1 or x.foreign or y.foreign or not x.fade or not y.fade or
  R.GetMediaItemInfo_Value(x.item,'C_LOCK')&1~=0 or R.GetMediaItemInfo_Value(y.item,'C_LOCK')&1~=0 then return end
 local end0=root.crossEnd;local targetEnd=ref.masterEnd or ref.src.p+ref.fin
 local ds=floor((ref.time-root.time)*cfg[1]/100*x.sr+.5)/x.sr
 local de=floor((targetEnd-end0)*cfg[1]/100*y.sr+.5)/y.sr
 if ds-de<.5/max(x.sr,y.sr) then
  local attackOnly=not rateEnabled and de-ds>.5/max(x.sr,y.sr)
  if attackOnly and abs(ds)<.5/x.sr then root.reason='onsetOK';return end
  stretchExisting(root,tail,root.time+ds,end0+(attackOnly and ds or de))
  if root.done then root.onsetOnly=attackOnly end
  return
 end
 if x.p+ds<0 or abs(ds)>tiny and (x.before<=tiny or ds< -x.before) or
    abs(de)>tiny and (y.after<=tiny or de>y.after) then return end
 local p1,p2=x.p+ds,y.p+de
 local startTarget,stopTarget=root.time+ds,end0+de
 local guard=min(protect and .028 or .012,max(.002,(stopTarget-startTarget-.0035)*.24))
 local l=max(p1+x.audioStart,p2+y.audioStart,p1+x.fade.D_FADEINLEN+.0001,startTarget+guard)
 local r=min(p1+x.audioFinish,p2+y.audioFinish,p2+y.len-y.fade.D_FADEOUTLEN-.0001,stopTarget-guard)
 if r-l<.003 then return end
 local mid=clamp((startTarget+stopTarget)/2,l,r);local range=min(.035,max(.008,(r-l)*.18));l=max(l,mid-range);r=min(r,mid+range)
 local sr=min(48000,x.sr,y.sr);local n=floor((r-l)*sr)
 if n<math.ceil(.003*sr) then return end
 local h=openReader(x);local ax=samplesFor(x,h,sr,l-p1,n);release()
 h=openReader(y);local by=samplesFor(y,h,sr,l-p2,n);release()
 local ch=max(x.ch,y.ch);local buf={}
 for j=0,n-1 do for c=1,ch do
  buf[j*ch+c]=ax[j*x.ch+min(c,x.ch)];buf[(n+j)*ch+c]=by[j*y.ch+min(c,y.ch)]
 end end
 local metric
 if protect or matchMode~='Waveform' then
  metric=function(ix,len)
   local t=l+(ix-n)/sr
   return seamCost(x,t-p1,y,t-p2,len/sr)
  end
 end
 local ix,len,opts=choose(buf,ch,sr,-n,2*n,max(x.peak,y.peak),cfg[3]/1000,true,metric)
 if not ix then return end
 local pos,w=l+(ix-n)/sr,len/sr
 local a,b=x.result[1],y.result[1]
 a.p=p1;a.len=pos+w-p1;a.d=ds;a.edgeFo=w;a.pair=b;a.variants=opts
 b.off=y.off+pos-p2;b.p=pos;b.len=p2+y.len-pos;b.d=de;b.edgeFi=w
 x.result.skipped=max(0,x.result.skipped-1);x.result.edits=x.result.edits+1
 root.done=true
 x.protected={{startTarget,stopTarget}};y.protected={{startTarget,stopTarget}}
end

local function clearOfVoice(t,l,r)
 for _,v in ipairs(t.protected or {}) do if l<v[2]-tiny and r>v[1]+tiny then return false end end
 for _,e in ipairs(t.events or {}) do
  if e.done then
   local ref=e.ref
   local a=e.time+(ref.time-e.time)*cfg[1]/100
   local b=t.p+e.fin+((ref.masterEnd or ref.src.p+ref.fin)-(t.p+e.fin))*cfg[1]/100
   if e.onsetOnly then b=a+(e.crossEnd or t.p+e.fin)-e.time end
   if l<b-tiny and r>a+tiny then return false end
  end
 end
 return true
end
-- A short note may already be a separate, tightly trimmed item. When there
-- is no room to split it further, borrow quiet handles from its *selected*
-- neighbours, but only from a contiguous read of the same original WAV.
-- The two neighbours keep their source/project timing. Never cross lanes.
local function connectShort(g)
 if not rateEnabled or cfg[1]<=0 then return end
 local function link(l,m,r)
  local left,t,right=l.t,m.t,r.t
  if not (left and t and right) or #t.events~=1 or #t.result~=1 then return end
  local b=t.events[1]
  if b.done or b.root or b.boundary or b.reason~='gap' or not b.ref then return end
  if abs(l.e-m.p)>tiny or abs(m.e-r.p)>tiny or l.p>=m.p or m.p>=r.p or l.leftReach>l.p+tiny then return end
  for _,q in ipairs({left,t,right}) do
   if q.foreign or not q.fade or q.path~=t.path or q.sr~=t.sr or
      abs((q.off-q.p)-(t.off-t.p))>.51/t.sr or R.GetMediaItemInfo_Value(q.item,'C_LOCK')&1~=0 then return end
  end
  local a,x,c=left.result[#left.result],t.result[1],right.result[1]
  if a.pair or a.linked or a.edgeFo or x.edgeFi or x.edgeFo or c.edgeFi or
     abs(a.rate-1)>tiny or abs(c.rate-1)>tiny or abs(a.p+a.len-l.e)>tiny or abs(c.p-r.p)>tiny or
     abs(a.off+a.len-left.off-left.len)>tiny or abs(c.off-right.off)>tiny then return end
  local function shift(z) return floor(z*cfg[1]/100*t.sr+.5)/t.sr end
  local start=b.time+shift(b.ref.time-b.time)
  local stop=t.p+b.fin+shift((b.ref.masterEnd or b.ref.src.p+b.ref.fin)-(t.p+b.fin))
  if stop-start<b.fin-b.on+.5/t.sr then return end
  local rate=(b.fin-b.on)/(stop-start)
  if rate<.1 then return end
  local fi=max(a.fi or 0,a.edgeFi or 0,#left.result==1 and left.fade.D_FADEINLEN or 0)
  local fo=max(c.fo or 0,c.edgeFo or 0,#right.result==1 and right.fade.D_FADEOUTLEN or 0)
  for _,w in ipairs({min(.010,cfg[3]/1000),.003}) do
   local l1=start-.002;local l0=l1-w
   local r0=stop+.002;local r1=r0+w
   local so=t.off+b.on-(start-l0)*rate
   local tail=so+(r1-l0)*rate
   if l1<=l.e+tiny and r0>=r.p-tiny and l0>a.p+fi+.001 and r1<c.p+c.len-fo-.001
     and so>=0 and tail<=t.sourceLen+tiny and so>=a.off and tail<=c.off+c.len+tiny
     and clearOfVoice(left,min(l0,t.p+so-t.off),l.e)
     and clearOfVoice(right,r.p,max(r1,t.p+tail-t.off)) then
    a.len=l1-a.p;a.edgeFo=w;a.linked=x
    x.p=l0;x.len=r1-l0;x.off=so;x.d=l0-t.p;x.rate=rate
    x.edgeFi=w;x.edgeFo=w;x.linked=c
    c.len=c.p+c.len-r0;c.off=c.off+(r0-c.p);c.p=r0;c.edgeFi=w
    t.result.edits=1;t.result.short=1;t.result.skipped=max(0,t.result.skipped-1)
    b.done=true;b.expanded=true;b.reason=nil;t.protected={{start,stop}}
    return
   end
  end
 end
 for _,lane in pairs(g.lanes) do
  for i=2,#lane-1 do
   if not lane[i+2] or lane[i+2].p>=lane[i+1].e-tiny then link(lane[i-1],lane[i],lane[i+1]) end
  end
 end
end
-- Repair existing selected, same-lane joints without sliding material. The
-- only extension allowed is into genuine WAV handles; never pull loops or
-- close intentional gaps. Finish both manual fades over the exact overlap.
local function oldSeams(g,out)
 out.joins={};out.repaired=0;out.blocked=0;out.blockPositions={}
 local iv=R.GetMediaItemInfo_Value
 for _,lane in pairs(g.lanes) do
  for i=2,#lane do
   local l,r=lane[i-1],lane[i]
   if l.t and r.t and l.e>=r.p-tiny then
    local function repair()
     local x,y=l.t,r.t
     if not x.fade or not y.fade or x.foreign or y.foreign or l.p>=r.p or l.e>=r.e or r.p<l.leftReach-tiny or
        (lane[i+1] and lane[i+1].p<l.e+tiny) then return false end
     local a=x.result[#x.result];local b=y.result[1]
     if a.linked==b then
      out.joins[#out.joins+1]={a=a,b=b,w=a.edgeFo};out.repaired=out.repaired+1;return true
     end
     if a.pair==b then out.joins[#out.joins+1]={a=a,b=b,w=a.edgeFo,pair=true};out.repaired=out.repaired+1;return true end
     local ra,rb=a.rate or 1,b.rate or 1
     if ra<=0 or rb<=0 then return false end
     local edge=a.p+a.len
     local ov=edge-b.p
     local curA=x.fade.D_FADEOUTLEN;local curB=y.fade.D_FADEINLEN
     if ov>tiny and abs(curA-ov)<.00001 and abs(curB-ov)<.00001 then return true end
     if iv(x.item,'C_LOCK')&1~=0 or iv(y.item,'C_LOCK')&1~=0 or ov< -tiny or ov>.0601 then return false end
     local fi=#x.result>1 and a.fi or (a.edgeFi or x.fade.D_FADEINLEN)
     local fo=#y.result>1 and b.fo or (b.edgeFo or y.fade.D_FADEOUTLEN)
     local leftRoom=max(0,min((x.sourceLen-a.off)/ra-a.len,b.len-fo-max(ov,0)-.0001))
     local rightRoom=max(0,min(b.off/rb,a.len-fi-max(ov,0)-.0001,b.p))
     local target=max(ov,min(.060,cfg[3]/1000,max(0,ov)+leftRoom+rightRoom))
     if target<.003-tiny then return false end
     -- A true cut in one source can be crossfaded on a voiced sample without
     -- moving or shortening the syllable. At a butt join equally gained,
     -- aligned samples with complementary linear fades reproduce the original.
     local coherent=x.path==y.path and x.sr==y.sr and abs(ra-rb)<1e-10 and abs((a.off-a.p*ra)-(b.off-b.p*rb))<.05/x.sr
      and abs(ov)<tiny and curA<tiny and curB<tiny
      and abs(iv(x.item,'D_VOL')-iv(y.item,'D_VOL'))<tiny and iv(x.item,'B_MUTE')==iv(y.item,'B_MUTE')
     if coherent then for _,key in ipairs({'D_VOL','D_PAN','D_PANLAW'}) do
      if abs(R.GetMediaItemTakeInfo_Value(x.take,key)-R.GetMediaItemTakeInfo_Value(y.take,key))>tiny then coherent=false end
     end end
     for _,w in ipairs({target,max(ov,min(target,.006)),max(ov,.003)}) do
      local extra=max(0,w-ov)
      local mn=max(0,extra-leftRoom);local mx=min(extra,rightRoom)
      if mn<=mx+tiny then
       for _,back in ipairs({clamp(extra/2,mn,mx),mn,mx}) do
        local fwd=extra-back
        local s=b.p-back;local e=edge+fwd
        if s>a.p+fi+.00001 and e<b.p+b.len-fo-.00001 and s>=0 and
           s>=l.leftReach-tiny and (not lane[i+1] or e<=lane[i+1].p+tiny) and
           (coherent or (clearOfVoice(x,s,e) and clearOfVoice(y,s,e))) then
         a.len=a.len+fwd;b.p=b.p-back;b.off=b.off-back*rb;b.len=b.len+back
         a.edgeFo=e-s;b.edgeFi=e-s
         out.joins[#out.joins+1]={a=a,b=b,w=e-s}
         out.repaired=out.repaired+1;return true
        end
       end
      end
     end
     return false
    end
    if not repair() then out.blocked=out.blocked+1;out.blockPositions[#out.blockPositions+1]=r.p end
   end
  end
 end
end
local function buildReport(groups,lead)
 if editMode=='Split only' then return gateReport(groups) end
 local report={kept=0,gaps=0,removed=0,split=splitOn,solo=false,edits=0,cuts=0,stretches=0,onsets=0,fades=0,miss=0,lead=#lead,method=matchMode,rate=rateEnabled,
               backs=#data-1,aligned=0,empty={}}
 local reasons={onTime='длительность и края уже совпали',unmatched='пара занята другим слогом',far='нет мастера в окне Max shift',weak='недостаточное сходство ('..matchMode..')',
  onsetOK='Rate OFF: начало короткого слога уже совпадает',
  middle='нет безопасного места в середине слога (Protect consonants)',
  gap=rateEnabled and 'нет общей паузы или места у границы' or 'Rate OFF: нет места для стыка без изменения скорости',
  layer='наложение с невыделенным айтемом',
  split='слог уже разделён между айтемами',size='мало материала или недопустимое растяжение',
  endFar='конец дальше Max shift, проверь границы фразы',off='Strength = 0'}
 local rows={('Match: %s    •    Rate: %s'):format(matchMode,rateEnabled and 'ON' or 'OFF'),
  ('Мастер • трек %d %s: слогов %d'):format(data[1].num,data[1].name,#lead)}
 for i=2,#data do
  local p,g=groups[i],data[i]
  report.edits=report.edits+p.edits;report.cuts=report.cuts+p.cuts
  report.stretches=report.stretches+p.short
  report.fades=report.fades+p.cuts-p.gaps+p.repaired
  report.gaps=report.gaps+p.gaps;report.removed=report.removed+p.removed
  report.miss=report.miss+p.skipped+p.unmatched
  local causes={}
  local nPins,inPlace,corrections,nCuts,kept=0,0,0,0,0
  -- Audit the actual planned source mapping (not just the requested
  -- shift). Do not count a pin which was removed or remains off target.
  for _,t in ipairs(g.items) do
   local i=1
   for _,pin in ipairs(t.colourPins) do
    if pin.target then
     nPins=nPins+1
     while t.result[i+1] and t.result[i+1].off-t.off<=pin.x do i=i+1 end
     local f=t.result[i]
     local dt0=(pin.x-(f.off-t.off))/(f.rate or 1)
     if dt0>=-tiny and dt0<=f.len+tiny then
      local err=abs(f.p+dt0-pin.target)
      if err<=.010001 then
       inPlace=inPlace+1
       if abs(pin.time-pin.target)>.010001 then corrections=corrections+1 end
      end
     end
    end
   end
  end
  for _,t in ipairs(g.items) do
   for _,b in ipairs(t.events) do
    if b.reason=='onTime' then kept=kept+1 end
    nCuts=nCuts+(b.localCuts or 0)
    if b.done and b.onsetOnly then report.onsets=report.onsets+1 end
    if not b.root and not b.done then
     local key=b.reason or 'gap'
     if not causes[key] then causes[key]={n=0,time=b.time,detail=b.detail or ''} end
     causes[key].n=causes[key].n+1
    end
   end
  end
  rows[#rows+1]=('\nT%d  %s  •  изменено %d/%d, пар %d'):format(g.num,g.name,p.edits,p.total,p.matched)
  rows[#rows+1]=('  Айтемов %d → %d, разрезов %d, растяжений %d, пропусков %d'):format(
   #g.items,#g.items+p.cuts,p.cuts,p.short,p.skipped+p.unmatched)
  if matchMode~='Waveform' then
   report.kept=report.kept+kept
   if nPins>0 then
    rows[#rows+1]=('  Спектр: в пределах 10 мс — %d/%d, из них поправлено %d. Локальных стыков: %d.'):format(inPlace,nPins,corrections,nCuts)
   elseif p.matched>0 then rows[#rows+1]='  Без пар внутри фраз. Сопоставление по краям.' end
   if kept>0 then rows[#rows+1]=('  Без лишнего разреза: %d (края уже совпали).'):format(kept) end
  end
  if splitOn then rows[#rows+1]=('  Убрано пауз: %d (%.3f с), фейдов: %d'):format(p.gaps,p.removed,p.gaps*2) end
  if p.repaired>0 then rows[#rows+1]='  Кроссфейдов на старых стыках: '..p.repaired end
  if p.blocked>0 then rows[#rows+1]=('  Стыков без запаса: %d'):format(p.blocked) end
  local biggest=0
  if p.total==0 then
   p.hint=g.usable==0 and 'менее 5 мс доступного аудио' or 'нет слогов — проверь сигнал и Sensitivity'
   rows[#rows+1]='  '..p.hint
  end
  for _,k in ipairs({'off','far','weak','unmatched','gap','middle','layer','split','size','onsetOK','endFar'}) do
   local c=causes[k]
   if c then
    rows[#rows+1]=('  %d × %s (от %.3f с%s)'):format(c.n,reasons[k],c.time,c.detail)
    if c.n>biggest then biggest=c.n;p.hint=reasons[k]..c.detail end
   end
  end
  if p.edits>0 then report.aligned=report.aligned+1
  elseif kept==p.total and kept>0 and inPlace==nPins then
   -- All matched edges already in place; do not warn about a partial edit.
   report.unchanged=(report.unchanged or 0)+1
  else
   if kept>0 and inPlace<nPins then p.hint='не все переходы можно совместить без риска' end
   report.empty[#report.empty+1]=('T%d %s — %s'):format(g.num,g.name,p.hint or 'без правок слогов')
   report.hint=report.hint or p.hint
  end
 end
 if not rateEnabled then
  rows[#rows+1]=('Короткие слоги: сдвинуто по началу %d. Длительность не менялась.'):format(report.onsets)
 end
 if #lead==0 then report.hint='На мастер-треке не найдены слоги. Проверь выделение и Sensitivity.'
 elseif report.miss+report.edits==0 and report.kept>0 then report.hint=report.hint or 'Края и найденные переходы уже совпадают.'
 elseif report.miss+report.edits==0 then report.hint='На бэках не найдены слоги. Проверь выделение и Sensitivity.' end
 if report.hint and report.edits==0 then rows[#rows+1]=report.hint end
 if splitOn then rows[#rows+1]='\n'..gateInfo() end
 if report.unchanged then
  rows[#rows+1]=('Уже совпало, без изменений: %d тр.'):format(report.unchanged)
 end
 report.text=table.concat(rows,'\n')
 local operation=rateEnabled and ('Растянуто: '..report.stretches) or ('По началу: '..report.onsets)
 report.line=('Бэки %d/%d   ·   Слогов: %d   ·   %s   ·   Разрезов: %d   ·   Кроссфейдов: %d'):format(
   (report.aligned+(report.unchanged or 0)),report.backs,report.edits,operation,report.cuts,report.fades)
 if splitOn then report.line=('Бэки %d/%d  ·  Пауз: %d  ·  Слогов: %d  ·  Кроссфейдов: %d'):format(
  report.aligned+(report.unchanged or 0),report.backs,report.gaps,report.edits,report.fades) end
 return report
end
local function planAll()
 if not data[2] then return end
 if project~=R.EnumProjects(-1,'') or revision~=R.GetProjectStateChangeCount(0) or R.GetPlayState()~=0 then
  cancel('Project changed. Stop and Analyze again.');return
 end
 AI.run()
 local updated={}
 local lead0=events(data[1]);edgeEvents(data[1],true)
 local lead={};for _,b in ipairs(lead0) do if not b.root then lead[#lead+1]=b end end
 if matchMode~='Waveform' and editMode~='Split only' then
  for i,b in ipairs(lead) do
   if i>1 and matchMode=='Spectrum' then
    Pins.pickup(lead[i-1],b)
    if b.pickup then
     local list=b.src.colourPins
     list[#list+1]=b.pickup
    end
   end
   Pins.find(b)
  end
 end
 for i=2,#data do
  -- Each backing track receives the ENTIRE reference sequence, including
  -- onsets already used by other tracks. Never build a global pool of matches.
  local group=data[i]
  local ev=events(group);edgeEvents(group,false)
  local heads={}
  for _,b in ipairs(ev) do if not b.root then heads[#heads+1]=b end end
  if editMode~='Split only' then
   -- Keep each item's pin index ordered, including weak-spectrum events
   -- accepted by the waveform score in Both. The seam guard binary-searches it.
   if matchMode~='Waveform' then
    for _,b in ipairs(heads) do if not b.boundary then Pins.find(b) end end
   end
   match(lead,heads)
  end
  local out={matched=0,total=0,short=0,skipped=0,unmatched=0,edits=0,cuts=0}
  for _,t in ipairs(group.items) do
   gateScan(t)
   t.result=editMode=='Split only' and onlyGaps(t) or buildExact(t)
  end
  if editMode~='Split only' then
   for _,b in ipairs(heads) do if b.pieces then pairEdit(b) end end
   connectShort(group)
  end
  for _,t in ipairs(group.items) do
   for _,k in ipairs({'matched','total','short','skipped','unmatched','edits'}) do out[k]=out[k]+t.result[k] end
   out.cuts=out.cuts+#t.result-1
   for _,f in ipairs(t.result) do out[#out+1]=f end
  end
  gapStats(out)
  if out.solo then out.repaired=0;out.blocked=0;out.joins={} else oldSeams(group,out) end
  updated[i]=out
 end
 plans=updated
 report=buildReport(updated,lead)
 Active.summary(data,report)
 if AI.on() then
  local lines={'Words RU   /   '..data[1].backend:upper()..'   /   Слова с уверенностью ниже 50% не сопоставляются.'}
  local matched=0
  for idx,g in ipairs(data) do
   local words={}
   for _,t in ipairs(g.items) do
    for _,b in ipairs(t.events) do
     if b.ref then matched=matched+1 end
     if #words<36 then words[#words+1]=(b.unknown and '?' or idx>1 and not b.ref and '–' or '')..b.word end
    end
   end
   lines[#lines+1]='T'..g.num..': '..table.concat(words,' ')
  end
  report.text=table.concat(lines,'\n')..'\n\n'..report.text:gsub('слогов','участков'):gsub('слоги','слова')
  report.line=report.line:gsub('Слогов','Слов')
  report.aiMatches=matched
  if matched==0 then report.hint='Нет совпавших слов. Проверь Report и Max shift.' end
 end
end

-- Local source inspection inspired by TwelveTake REAPER MCP 1.14.
-- For wrapped sources the displayed offset is relative to the take source.
local function inspectSources(manual)
 local rows,files,available={}, {},{}
 local bad,shared=0,0
 for i=0,R.CountSelectedMediaItems(0)-1 do
  local it=R.GetSelectedMediaItem(0,i)
  local function iv(k) return R.GetMediaItemInfo_Value(it,k) end
  local tr=R.GetMediaItemTrack(it)
  local row={id=string.format('#%d  T%d %s  @ %.3f s',i+1,R.GetMediaTrackInfo_Value(tr,'IP_TRACKNUMBER'),select(2,R.GetTrackName(tr,'')),iv('D_POSITION')),issues={}}
  rows[#rows+1]=row
  local function warn(s) row.issues[#row.issues+1]=s end
  local tk=R.GetActiveTake(it)
  if tk and R.CountTakes(it)>1 then
   row.id=row.id..'   ·   '..Active.label(it,tk)..'   '..(R.GetTakeName(tk) or '')
  end
  local src=tk and not R.TakeIsMIDI(tk) and R.GetMediaItemTake_Source(tk)
  if not src then warn('Нет аудиоисточника WAV')
  else
   local function tv(k) return R.GetMediaItemTakeInfo_Value(tk,k) end
   local root,rev,wrapped=src,false,false
   while true do
    local parent=R.GetMediaSourceParent(root)
    if not parent then break end
    local ok,_,_,flip=R.PCM_Source_GetSectionInfo(root)
    if ok and flip then rev=not rev end
    wrapped=true
    root=parent
   end
   local path=R.GetMediaSourceFileName(root,'') or ''
   local len,qn=R.GetMediaSourceLength(src)
   local off,rate,pitch,markers=tv('D_STARTOFFS'),tv('D_PLAYRATE'),tv('D_PITCH'),R.GetTakeNumStretchMarkers(tk)
   local ch,sr=R.GetMediaSourceNumChannels(src),R.GetMediaSourceSampleRate(src)
   if available[path]==nil then available[path]=path~='' and R.file_exists(path) end
   if not available[path] or not len or len<=0 or sr<=0 or ch<=0 then warn('Источник недоступен или нет данных WAV')
   elseif qn or not path:lower():match('%.wav$') or ch>2 or sr<8000 or sr>384000 then warn('Нужен WAV mono/stereo 8–384 kHz') end
   if wrapped then warn(rev and 'Reverse' or 'Section / вложенный источник') end
   if rate~=1 then warn('Rate '..rate) end
   if pitch~=0 then warn('Pitch '..pitch) end
   if markers>0 then warn('Stretch markers '..markers) end
   if tv('I_CHANMODE')~=0 then warn('Channel mode') end
   if R.TakeFX_GetCount(tk)>0 then warn('Take FX') end
   if R.CountTakeEnvelopes(tk)>0 then warn('Take envelopes') end
   local loop=''
   if iv('B_LOOPSRC')~=0 and len and len>0 and not qn then
    loop=string.format(' | Loop 0–%.4f s',len)
    local eps=max(.0001,1/max(1,sr))
    if markers==0 and (off < -eps or off+iv('D_LENGTH')*rate>len+eps) then warn('Loop пересекает край источника') end
   end
   row.info=string.format('%s %.6f s | Rate %.6g | Pitch %+.3f | Markers %d | Reverse %s%s',wrapped and 'Section offset' or 'Offset',off,rate,pitch,markers,rev and 'ON' or 'OFF',loop)
   row.path=path
   if path~='' then
    local group=files[path] or {first=i+1,count=0}
    files[path]=group;group.count=group.count+1;row.group=group
    if group.count==2 then shared=shared+1 end
   end
  end
  if #row.issues>0 then bad=bad+1 end
  if not manual then pause('Checking sources: '..(i+1)) end
 end
 local summary=string.format('Айтемов %d   |   Несовместимых %d   |   Общих файлов %d',#rows,bad,shared)
 if manual then
  local lines={summary}
  for _,r in ipairs(rows) do
   local g=r.group
   lines[#lines+1]=r.id..(g and g.count>1 and ('   [общий файл #'..g.first..', '..g.count..' айт.]') or '')
   if r.info then lines[#lines+1]=r.path;lines[#lines+1]=r.info end
   lines[#lines+1]=#r.issues==0 and 'OK\n' or ('! '..table.concat(r.issues,', ')..'\n')
  end
  R.ShowConsoleMsg('\nacalign | Sources\n'..table.concat(lines,'\n')..'\n')
 elseif bad>0 then
  local lines={summary}
  for _,r in ipairs(rows) do
   if #r.issues>0 and #lines<=5 then lines[#lines+1]=r.id..' — '..table.concat(r.issues,', ') end
  end
  lines[#lines+1]='Подробности — Sources. Восстанови недоступные файлы. Для обработанных тейков используй Glue на копии.'
  error(table.concat(lines,'\n'),0)
 end
 return bad,shared
end

local function analyze()
 data,plans,preview={}, {},false
 check(R.GetPlayState()==0,'Останови воспроизведение и запись.')
 local n=R.CountSelectedMediaItems(0)
 check(n>=2,'Выдели айтемы лида и бэков на разных дорожках.')
 inspectSources(false)
 local byTrack,groups={},{}
 local skipped=0
 for i=0,n-1 do
  local it=R.GetSelectedMediaItem(0,i)
  local t=read(it)
  local g=byTrack[t.num]
  if not g then
   g={num=t.num,name=t.name,track=R.GetMediaItemTrack(it),items={},usable=0,p=t.p,finish=t.p+t.len}
   groups[#groups+1]=g byTrack[t.num]=g
  end
  g.p=min(g.p,t.p) g.finish=max(g.finish,t.p+t.len) g.len=g.finish-g.p
  g.items[#g.items+1]=t
  if #t.pk>0 then g.usable=g.usable+1 else skipped=skipped+1 end
 end
 check(#groups>=2,'Нужны минимум две дорожки.')
 table.sort(groups,function(a,b) return a.num<b.num end)
 checkItem(groups[1].items[1],groups[1].usable>0,
  'На дорожке лида ни в одном выбранном айтеме нет 5 мс доступного аудио. Выдели айтем с фразой.')
 checkItem(groups[2].items[1],n-skipped>groups[1].usable,
  'На дорожках бэков ни в одном выбранном айтеме нет 5 мс доступного аудио. Выдели айтем с фразой.')
 for _,g in ipairs(groups) do indexLane(g) end
 data,preview=groups,false
 lastMaster,lastProj=groups[1].track,R.EnumProjects(-1,'')
 project=R.EnumProjects(-1,'')
 revision=R.GetProjectStateChangeCount(0)
 planAll()
 if skipped>0 then
  status=string.format('Analyzed %d/%d items on %d tracks. Skipped %d with less than 5 ms of source audio.',n-skipped,n,#groups,skipped)
 else
  status=string.format('Analyzed %d items on %d tracks.',n,#groups)
 end
 local uses=0
 for _,g in ipairs(groups) do for _,t in ipairs(g.items) do if t.direct then uses=uses+1 end end end
 if uses>0 then status=string.format('Analyzed %d items / %d tracks. Direct WAV: %d. Skipped %d.',n-skipped,#groups,uses,skipped) end
 if AI.on() then status='Words RU  /  '..data[1].backend:upper()..'   ·   Пар слов: '..report.aiMatches..'   ·   Проверь Preview и Report.' end
 if uses==0 and skipped==0 and matchMode=='Spectrum' and editMode~='Split only' then
  status='Preview → Wave + Spectrum: бирюзовые метки в пределах 10 мс, жёлтые — дальше.'
 end
end
-- Alternatives are stored on the right item in the project, in source seconds.
-- The two item GUIDs and source offsets identify the original cut after Undo/Redo.
local tag='P_EXT:acalignSplice11'
-- On a multi-take item, bind splice variants to BOTH the item and
-- the active take GUID. A different take may even use the very same WAV.
local function guid(it)
 local ok,id=R.GetSetMediaItemInfo_String(it,'GUID','',false)
 if not ok or not id or id=='' then return nil end
 if R.CountTakes(it)>1 then
  local tk=R.GetActiveTake(it)
  if not tk or not R.GetSetMediaItemTakeInfo_String then return nil end
  local valid,tid=R.GetSetMediaItemTakeInfo_String(tk,'GUID','',false)
  if not valid or not tid or tid=='' then return nil end
  return id..'@'..tid
 end
 return id
end
local function remember(a,b,left,right)
 if (left.rate or 1)~=1 or (right.rate or 1)~=1 then return end
 local variants=left.variants
 if not variants or #variants<2 then return end
 local ga,gb=guid(a),guid(b)
 if not ga or not gb then return end
 local line={ga,gb,string.format('%.15g',(left.off-left.p)-(right.off-right.p))}
 for _,v in ipairs(variants) do
  line[#line+1]=string.format('%.15g,%.15g',right.off+v.offset,v.len)
 end
 check(R.GetSetMediaItemInfo_String(b,tag,table.concat(line,'|'),true),'Cannot save splice options')
end
local function historyStep(redo)
 resetUI()
 check(R.GetPlayState()&4==0,'Сначала останови запись.')
 local name=(redo and R.Undo_CanRedo2 or R.Undo_CanUndo2)(0)
 local action=redo and 'Redo' or 'Undo'
 if not name or name=='' then status=action..': empty history.' return end
 if not name:match('^acalign %-') and R.MB('Следующее действие относится к проекту REAPER.\n'..action..' — '..name..'?', 'acalign',4)~=6 then return end
 local fn=redo and R.Undo_DoRedo2 or R.Undo_DoUndo2
 fn(0)
 data,plans,preview,revision={}, {},false,nil
 status=action..'  /  '..name
 R.UpdateArrange()
end
local function candidate(a,b,lo,hi)
 local _,line=R.GetSetMediaItemInfo_String(b,tag,'',false)
 if not line or line=='' then return end
 local ga,gb,bias,list=line:match('^([^|]+)|([^|]+)|([^|]+)|(.+)$')
 if not list or ga~=guid(a) or gb~=guid(b) or not tonumber(bias) then return end
 local iv,tv=R.GetMediaItemInfo_Value,R.GetMediaItemTakeInfo_Value
 local x,y=R.GetActiveTake(a),R.GetActiveTake(b)
 if not x or not y then return end
 for _,side in ipairs({'IN','OUT'}) do
  for _,key in ipairs(shapeKeys(side)) do
   if abs(iv(side=='IN' and b or a,key))>1e-7 then return end
  end
 end
 for _,it in ipairs({a,b}) do
  local tk=R.GetActiveTake(it)
  if iv(it,'C_LOCK')&1~=0 or R.TakeIsMIDI(tk) or tv(tk,'D_PLAYRATE')~=1
   or R.GetTakeNumStretchMarkers(tk)>0 or R.CountTakeEnvelopes(tk)>0 or R.TakeFX_GetCount(tk)>0
   or tv(tk,'D_PITCH')~=0 or tv(tk,'I_CHANMODE')~=0 then return end
 end
 local sx,sy=R.GetMediaItemTake_Source(x),R.GetMediaItemTake_Source(y)
 if not sx or not sy or R.GetMediaSourceParent(sx) or R.GetMediaSourceParent(sy)
  or R.GetMediaSourceFileName(sx,'')~=R.GetMediaSourceFileName(sy,'') then return end
 local l,r=iv(a,'D_POSITION'),iv(b,'D_POSITION')
 local e,f=l+iv(a,'D_LENGTH'),r+iv(b,'D_LENGTH')
 local off=tv(y,'D_STARTOFFS')
 local eps=1e-7
 if r<lo-eps or e>hi+eps or r>=e or abs(tv(x,'D_STARTOFFS')-l-off+r-tonumber(bias))>eps
  or abs(iv(a,'D_FADEOUTLEN')-(e-r))>eps or abs(iv(b,'D_FADEINLEN')-(e-r))>eps
  or iv(a,'D_FADEOUTLEN_AUTO')>0 or iv(b,'D_FADEINLEN_AUTO')>0 then return end
 local options,cur={},nil
 for u,v in list:gmatch('([^|,]+),([^|,]+)') do
  local o,w=tonumber(u),tonumber(v)
  if not o or not w or w<=0 or w>fadeMax/1000+.0001 then return end
  local p=r+(o-off)
  local q=p+w
  if p>=lo-eps and q<=hi+eps and p>l+max(iv(a,'D_FADEINLEN'),iv(a,'D_FADEINLEN_AUTO'))+.019
   and q<f-max(iv(b,'D_FADEOUTLEN'),iv(b,'D_FADEOUTLEN_AUTO'))-.019
   and o>=0 and tv(x,'D_STARTOFFS')+q-l<=R.GetMediaSourceLength(sx)+eps then
   options[#options+1]={p=p,q=q,off=o,w=w}
   if abs(p-r)<eps and abs(q-e)<eps then cur=#options end
  end
 end
 if not cur or #options<2 then return end
 local nextIndex=cur%#options+1
 local v=options[nextIndex]
 return {a=a,b=b,take=y,p=v.p,q=v.q,off=v.off,w=v.w,idx=nextIndex,n=#options}
end
local function nextSplice()
 resetUI()
 check(R.GetPlayState()&4==0,'Останови запись.')
 local lo,hi=R.GetSet_LoopTimeRange2(0,false,false,0,0,false)
 check(hi>lo,'Задай Time Selection вокруг кроссфейда с запасом около 100 мс с каждой стороны.')
 local changes={}
 local selected=R.CountSelectedTracks(0)>0
 local allowed={}
 if not selected then for j=0,R.CountSelectedMediaItems(0)-1 do allowed[R.GetMediaItemTrack(R.GetSelectedMediaItem(0,j))]=true end end
 for i=0,R.CountTracks(0)-1 do
  local tr=R.GetTrack(0,i)
  if ((not selected and allowed[tr]) or (selected and R.IsTrackSelected(tr))) and (R.EnumProjects(-1,'')~=lastProj or tr~=lastMaster) then
   local prev
   for j=0,R.CountTrackMediaItems(tr)-1 do
    local it=R.GetTrackMediaItem(tr,j)
    if prev then
     local c=candidate(prev,it,lo,hi)
     if c then changes[#changes+1]=c end
    end
    prev=it
   end
  end
 end
 check(#changes>0,'Нет вариантов для текущих тейков. Выдели дорожку бэка после Align и расширь Time Selection. Склейка могла быть изменена вручную или иметь только один вариант.')
 local title=string.format('acalign - Next splice x%d [%.3f - %.3f s]',#changes,lo,hi)
 local first=changes[1]
 if #changes==1 then title=title..string.format('  %d/%d  %.2f ms',first.idx,first.n,first.w*1000) end
 local saved={}
 local function write(it,key,value,take)
  local get=take and R.GetMediaItemTakeInfo_Value or R.GetMediaItemInfo_Value
  local set=take and R.SetMediaItemTakeInfo_Value or R.SetMediaItemInfo_Value
  saved[#saved+1]={set,it,key,get(it,key)}
  check(set(it,key,value),key)
 end
 R.Undo_BeginBlock2(0)
 R.PreventUIRefresh(1)
 local ok,err=pcall(function()
  for _,c in ipairs(changes) do
   local iv=R.GetMediaItemInfo_Value
   local finish=iv(c.b,'D_POSITION')+iv(c.b,'D_LENGTH')
   write(c.a,'D_LENGTH',c.q-iv(c.a,'D_POSITION'))
   write(c.a,'D_FADEOUTLEN',c.w)
   write(c.b,'D_POSITION',c.p)
   write(c.b,'D_LENGTH',finish-c.p)
   write(c.take,'D_STARTOFFS',c.off,true)
   write(c.b,'D_FADEINLEN',c.w)
  end
 end)
 if not ok then
  for i=#saved,1,-1 do local v=saved[i] v[1](v[2],v[3],v[4]) end
 end
 R.PreventUIRefresh(-1)
 R.UpdateArrange()
 R.Undo_EndBlock2(0,title,-1)
 check(ok,err)
 data,plans,preview,revision={}, {},false,nil
 status=title
end
local function changed(p) return #p>1 or abs(p[1].d)>.0000001 or abs((p[1].rate or 1)-1)>1e-9 or p[1].edgeFi or p[#p].edgeFo end
local function apply(t)
 local p=t.result
 if t.takeCount>1 then Active.check(t) end
 local parts={t.item}
 -- Split from right to left on the source timeline; then place the exact edges.
 for j=#p,2,-1 do
  local split=t.p+p[j].off-t.off
  parts[j]=check(R.SplitMediaItem(t.item,split),'Не удалось разрезать айтем.')
  if t.takeCount>1 then
   Active.fragment(t,t.item,true)
   Active.fragment(t,parts[j],true)
  end
 end
 for j,f in ipairs(p) do
  local it=parts[j];f.actual=it
  local tk=Active.fragment(t,it,true)
  local function set(k,v) check(R.SetMediaItemInfo_Value(it,k,v),k) end
  local rate=f.rate or 1
  check(rateEnabled or rate==1,'Rate OFF: план содержал изменение скорости.')
  if rateEnabled and abs(rate-1)>1e-9 then
   check(R.SetMediaItemTakeInfo_Value(tk,'B_PPITCH',1),'Не удалось включить Preserve pitch.')
   check(R.SetMediaItemTakeInfo_Value(tk,'D_PLAYRATE',rate),'Не удалось изменить скорость тейка.')
  end
  set('D_POSITION',f.p) set('D_LENGTH',f.len)
  if R.GetMediaItemTakeInfo_Value(tk,'D_STARTOFFS')~=f.off then
   check(R.SetMediaItemTakeInfo_Value(tk,'D_STARTOFFS',f.off),'Offset')
  end
  if (j>1 and not f.gapIn) or (j<#p and not f.gapOut) or f.edgeFi or f.edgeFo then set('I_MIXFLAG',1) end
  for _,side in ipairs({'IN','OUT'}) do
   local inner=(side=='IN' and j>1) or (side=='OUT' and j<#p)
   local k='D_FADE'..side..'LEN'
   local explicit=(inner and (side=='IN' and f.fi or f.fo)) or (side=='IN' and f.edgeFi or nil) or (side=='OUT' and f.edgeFo or nil)
   set(k..'_AUTO',explicit and 0 or t.fade[k..'_AUTO'])
   set(k,explicit or t.fade[k..'_MANUAL'])
   for _,key in ipairs(shapeKeys(side)) do set(key,explicit and 0 or t.fade[key]) end
  end
  if j>1 then
   R.GetSetMediaItemInfo_String(it,tag,'',true)
   if not f.gapIn then remember(parts[j-1],it,p[j-1],f) end
  end
  R.SetMediaItemSelected(it,true)
  R.UpdateItemInProject(it)
  local eps=max(.000002,.51/t.sr)
  local get,tv=R.GetMediaItemInfo_Value,R.GetMediaItemTakeInfo_Value
  check(abs(get(it,'D_POSITION')-f.p)<=eps and abs(get(it,'D_LENGTH')-f.len)<=eps
    and abs(tv(tk,'D_STARTOFFS')-f.off)<=eps and abs(tv(tk,'D_PLAYRATE')-rate)<.000001
    and (abs(rate-1)<1e-9 or tv(tk,'B_PPITCH')~=0),
    ('Трек %d: REAPER не сохранил границы или скорость тейка.'):format(t.num))
 end
end
local function verifyGap(a,b)
 local get=R.GetMediaItemInfo_Value
 local x,y=a.actual,b.actual
 local eps=max(.000002,.51/min(a.src.sr,b.src.sr))
 local gap=get(y,'D_POSITION')-get(x,'D_POSITION')-get(x,'D_LENGTH')
 local tk=R.GetActiveTake(x)
 local last=R.GetMediaItemTakeInfo_Value(tk,'D_STARTOFFS')+
   get(x,'D_LENGTH')*R.GetMediaItemTakeInfo_Value(tk,'D_PLAYRATE')
 check(a.gapOut and b.gapIn and b.gapIn>.009 and gap>0 and
   abs(gap-b.gapIn)<eps and abs(a.gapOut-gap)<eps and
   R.GetMediaItemTakeInfo_Value(R.GetActiveTake(y),'D_STARTOFFS')>last+eps and
   a.fo>0 and b.fi>0 and abs(get(x,'D_FADEOUTLEN')-a.fo)<eps and
   abs(get(y,'D_FADEINLEN')-b.fi)<eps and get(x,'D_FADEOUTLEN_AUTO')<=0
   and get(y,'D_FADEINLEN_AUTO')<=0,'Dynamic Split: не удалось подтвердить паузу с фейдами.')
end
local function verifyJoin(a,b,w)
 local l,r=a.actual or a.src.item,b.actual or b.src.item
 local get=R.GetMediaItemInfo_Value
 local ov=get(l,'D_POSITION')+get(l,'D_LENGTH')-get(r,'D_POSITION')
 local eps=max(2e-6,.51/min(a.src.sr,b.src.sr))
 check(w>0 and ov>0 and abs(ov-w)<eps and get(l,'I_MIXFLAG')==1 and get(r,'I_MIXFLAG')==1 and
   abs(get(l,'D_FADEOUTLEN')-ov)<eps and abs(get(r,'D_FADEINLEN')-ov)<eps and
   get(l,'D_FADEOUTLEN_AUTO')<=0 and get(r,'D_FADEINLEN_AUTO')<=0,
   'REAPER не сохранил нужный кроссфейд. Правка отменена.')
end
local function render()
 check(data[2] and project==R.EnumProjects(-1,'') and revision==R.GetProjectStateChangeCount(0),
  'Сначала нажми Analyze. После изменений в проекте повтори анализ.')
 check(R.GetPlayState()==0,'Останови транспорт.')
 check(report and report.method==matchMode and report.rate==rateEnabled
    and report.solo==(editMode=='Split only') and report.split==splitActive(),
  'Режим изменён. Повтори Analyze.')
 if AI.on() and report.aiMatches==0 then
  status=report.hint;report.result='Нет изменений';return
 end
 local todo={}
 local n,cuts=0,0
 local expected={}
 for i,g in ipairs(data) do
  if i>1 then expected[g.track]=R.CountTrackMediaItems(g.track)+plans[i].cuts end
  for _,t in ipairs(g.items) do
   n=n+1
   if t.takeCount>1 then Active.check(t) end
   check(R.IsMediaItemSelected(t.item),'Выделение изменилось. Повтори Analyze.')
   if i>1 and (not rateEnabled or report.solo) then
    for _,piece in ipairs(t.result) do
     check((piece.rate or 1)==1,'Rate OFF: изменение скорости заблокировано до разрезов.')
    end
   end
   if i>1 and changed(t.result) then
    check(R.GetMediaItemInfo_Value(t.item,'C_LOCK')&1==0,'Заблокирован айтем на '..t.name)
    todo[#todo+1]=t cuts=cuts+#t.result-1
   end
  end
 end
 check(n==R.CountSelectedMediaItems(0),'Выделение изменилось. Повтори Analyze.')
 if #todo==0 then
  status='Нет правок: '..(report.hint or 'см. Report')
  report.result='Нет изменений';return
 end
 if report.backs>1 and #report.empty>0 and report.aligned>0 then
  local q=('Выровняются бэки: %d из %d. Без правок слогов:\n%s\n\nНа них могут измениться стыки и, если включён Dynamic Split, паузы. Продолжить?'):format(
    report.aligned+(report.unchanged or 0),report.backs,table.concat(report.empty,'\n'))
  if R.MB(q,'acalign  |  Не все бэки совпали',4)~=6 then
   status='Монтаж отменён. Причины по трекам — Report.';latched=false;return
  end
  check(project==R.EnumProjects(-1,'') and revision==R.GetProjectStateChangeCount(0) and R.GetPlayState()==0,
   'Проект изменился. Повтори Analyze.')
 end
 -- A modal dialog can outlive a take switch. Revalidate the reference
 -- and every backing item before the first write.
 for _,group in ipairs(data) do
  for _,t in ipairs(group.items) do
   if t.takeCount>1 then Active.check(t) end
  end
 end
 local title=report.solo and ('acalign - Dynamic Split: %d gaps'):format(report.gaps)
   or string.format('acalign - Align %d items, %d cuts (%d%%)',#todo,cuts,cfg[1])
 R.Undo_BeginBlock2(0)
 R.PreventUIRefresh(1)
 local ok,err=pcall(function()
  for _,t in ipairs(todo) do apply(t) end
  -- Verify ownership, position, rate and source offset again AFTER all
  -- tracks were edited. A late write failure rolls back the entire batch.
  for i,g in ipairs(data) do
   for _,t in ipairs(g.items) do
    local parts=i==1 and {{p=t.p,off=t.off,len=t.len,rate=1}} or t.result
    for _,piece in ipairs(parts) do
     local it=piece.actual or t.item
     local tk=Active.fragment(t,it,false)
     local get,tv=R.GetMediaItemInfo_Value,R.GetMediaItemTakeInfo_Value
     local eps=max(.000002,.51/t.sr)
     check(tk and R.GetTakeNumStretchMarkers(tk)==0 and R.GetMediaItemTrack(it)==g.track and
       abs(get(it,'D_POSITION')-piece.p)<=eps and abs(get(it,'D_LENGTH')-piece.len)<=eps and
       abs(tv(tk,'D_STARTOFFS')-piece.off)<=eps and abs(tv(tk,'D_PLAYRATE')-(piece.rate or 1))<.000001,
       ('T%d: после общего монтажа не совпали дорожка или параметры айтема.'):format(g.num))
    end
   end
  end
  for tr,want in pairs(expected) do
   check(R.CountTrackMediaItems(tr)==want,'Количество разрезов в REAPER не совпало с планом.')
  end
  for i=2,#data do
   for _,t in ipairs(data[i].items) do
    for j=2,#t.result do
     local a,b=t.result[j-1],t.result[j]
     if b.gapIn then verifyGap(a,b) else verifyJoin(a,b,b.fi) end
    end
   end
   for _,c in ipairs(plans[i].joins) do
    verifyJoin(c.a,c.b,c.w)
    if c.pair and c.a.src.path==c.b.src.path then remember(c.a.actual,c.b.actual,c.a,c.b) end
   end
  end
 end)
 R.PreventUIRefresh(-1)
 R.UpdateArrange()
 local failed='acalign - interrupted '..tostring(R.time_precise())
 R.Undo_EndBlock2(0,ok and title or failed,-1)
 if not ok and R.Undo_CanUndo2(0)==failed then R.Undo_DoUndo2(0) end
 if not ok then
  report=nil
  check(false,err)
 end
 report.result='Применено'
 -- Keep the verified result visible, separate from every writable plan.
 applied={proj=project,items={},rows={},rev=R.GetProjectStateChangeCount(0)}
 for i,g in ipairs(data) do applied.rows[g.track]={g=g,p=plans[i]} end
 for j=0,R.CountSelectedMediaItems(0)-1 do applied.items[j+1]=R.GetSelectedMediaItem(0,j) end
 cancel(report.solo and 'Паузы убраны без сдвига фраз. Отменить — Undo.' or
   ('Готово. Пропущено: %d. Подробности — Report. Отменить — Undo.'):format(report.miss))
end
-- Compact multitrack editor, native gfx. View-only track headers never silently
-- enroll unselected media in an edit. All lanes share one project-time viewport.
local W,H,S,mx,my,down,press,held,drag=1080,560,1,0,0,false,false,false,nil
local X={bg=0x171d23,pane=0x1e252c,rail=0x232b32,row=0x202830,grid=0x303b43,
 text=0xeaf0f3,muted=0xa9b8c0,dim=0x72838d,teal=0x83dbc1,blue=0x82b9d9,
 refItem=0x244a43,backItem=0x273c4d,button=0x323d46,hot=0x40505b,seam=0xf1ba77}
local function color(c,alpha) G.set((c>>16)/255,((c>>8)&255)/255,(c&255)/255,alpha or 1) end
local function rect(x,y,w,h,c,alpha)
 if w<=0 or h<=0 then return end
 color(c,alpha);G.rect(x*S,y*S,w*S,h*S,1)
end
local function line(x,y,u,v,c)
 color(c);G.line(x*S,y*S,u*S,v*S,1)
end
local function label(x,y,w,h,s,c,font,align)
 if w<=0 then return end
 G.setfont(font or 1);color(c or X.text)
 local tw,th=G.measurestr(s);G.x=x*S+(align=='c' and max(0,(w*S-tw)/2) or align=='r' and max(0,w*S-tw) or 0)
 G.y=y*S+max(0,(h*S-th)/2);G.drawstr(s,0,(x+w)*S,(y+h)*S)
end
local function hit(x,y,w,h) return mx>=x and mx<x+w and my>=y and my<y+h end
local function button(x,y,w,h,s,active,enabled)
 local hover=hit(x,y,w,h);local ok=enabled~=false
 local red=(s=='Align' or s=='Split') and (latched or ok and press and hover)
 rect(x,y,w,h,red and 0xd13843 or not ok and X.pane or active and X.teal or hover and X.hot or X.button)
 label(x+2,y,w-4,h,s,red and 0xffffff or not ok and X.dim or active and X.bg or X.text,2,'c')
 return ok and press and hover
end
local sizes={13,14,11,26}
local presets={{100,120,20,45},{100,200,15,70},{100,300,8,90}}
local snap={when=-1,rows={},items={},tracks={}}
local zoom,pan,top,scrollGrip=1,0,0,nil
local function same(a,b) if #a~=#b then return false end;for i,v in ipairs(a) do if b[i]~=v then return false end end;return true end
local function syncView()
 local now=R.time_precise()
 local proj,rev=R.EnumProjects(-1,''),R.GetProjectStateChangeCount(0)
 if proj==snap.proj and rev==snap.rev and now<snap.when then return end
 snap.when=now+.14
 local items,trks={},{}
 for i=0,R.CountSelectedMediaItems(0)-1 do items[#items+1]=R.GetSelectedMediaItem(0,i) end
 for i=0,R.CountSelectedTracks(0)-1 do trks[#trks+1]=R.GetSelectedTrack(0,i) end
 if applied and (proj~=applied.proj or rev~=applied.rev or not same(items,applied.items)) then resetUI();status='Выделение изменено. Нажми Analyze или Align.' end
 local stable=same(items,snap.items)
 if stable and proj==snap.proj and rev==snap.rev and not Active.current(snap.watch) then
  stable=false
  if applied then resetUI();status='Активный тейк изменился. Разрезы сохранены.' end
 end
 if stable and same(trks,snap.tracks) and proj==snap.proj and rev==snap.rev then return end
 if not job and data[1] and (proj~=project or rev~=revision or not stable or not same(trks,snap.tracks)) then
  resetUI();cancel('Selection or project changed. Analyze again.')
 end
 if not stable or proj~=snap.proj then zoom,pan,top=1,0,0 end
 local map,rows,pending={},{},{}
 local function row(tr)
  local g=map[tr]
  if not g then
   local _,name=R.GetTrackName(tr,'');local num=R.GetMediaTrackInfo_Value(tr,'IP_TRACKNUMBER')
   g={track=tr,num=num,name=name~='' and name or ('Track '..num),items={},active=false}
   map[tr]=g;rows[#rows+1]=g
  end
  return g
 end
 local function add(g,it)
  local p=R.GetMediaItemInfo_Value(it,'D_POSITION');local len=R.GetMediaItemInfo_Value(it,'D_LENGTH')
  local f={item=it,p=p,len=len,off=0,audioStart=0,pk={},take=R.GetActiveTake(it)}
  f.takeLabel=Active.label(it,f.take)
  g.items[#g.items+1]=f;pending[#pending+1]=f
 end
 for _,it in ipairs(items) do local g=row(R.GetMediaItemTrack(it));add(g,it);g.active=true end
 for _,tr in ipairs(trks) do
  local g=row(tr)
  if not g.active then for j=0,R.CountTrackMediaItems(tr)-1 do add(g,R.GetTrackMediaItem(tr,j)) end end
 end
 table.sort(rows,function(a,b)return a.num<b.num end)
 local master
 for _,g in ipairs(rows) do if g.active then master=g.track;break end end
 snap={watch=Active.watch(),when=now+.14,proj=proj,rev=rev,items=items,tracks=trks,rows=rows,map=map,
       pending=pending,ptr=1,master=master}
end
-- Only offer missing, header-selected tracks. Never fill gaps on a track where
-- the user already chose specific items. Confirm full-item selection explicitly.
local function prepareSelection()
 snap.when=-1;syncView()
 if R.GetPlayState()~=0 then status='Останови воспроизведение или запись перед монтажом.';return false end
 local active,extra,lines,ranges=0,{},{},{}
 local master,anchor
 for _,g in ipairs(snap.rows) do
  if g.active then active=active+1;anchor=anchor or g;master=master or g end
 end
 local function usable(it)
  local take=R.GetActiveTake(it)
  if not take or R.TakeIsMIDI(take) then return false end
  local iv=R.GetMediaItemInfo_Value
  if iv(it,'B_MUTE')~=0 or iv(it,'C_LOCK')&1~=0 then return false end
  local tr=R.GetMediaItemTrack(it)
  if iv(it,'C_LANEPLAYS')<0 or (R.GetMediaTrackInfo_Value(tr,'I_FREEMODE')==2 and iv(it,'C_LANEPLAYS')==0) then return false end
  local src=R.GetMediaItemTake_Source(take)
  return src and (R.GetMediaSourceFileName(src,'') or ''):lower():match('%.wav$')
 end
 local ta,tb=R.GetSet_LoopTimeRange2(0,false,false,0,0,false)
 local headersOnly=not anchor
 local useTime=headersOnly and tb>ta+tiny
 if headersOnly then
  for _,g in ipairs(snap.rows) do
   for _,it in ipairs(g.items) do
    if (not useTime or (it.p<tb-tiny and it.p+it.len>ta+tiny)) and usable(it.item) then anchor=g;break end
   end
   if anchor then break end
  end
 end
 if not anchor then status='Выдели WAV-айтемы на мастере и бэках.';return false end
 for _,it in ipairs(anchor.items) do
  if not headersOnly or usable(it.item) then
   local l,r=it.p,it.p+it.len
   if useTime then l=max(l,ta);r=min(r,tb) end
   if r>l+tiny then ranges[#ranges+1]={l,r} end
  end
 end
 table.sort(ranges,function(a,b)return a[1]<b[1]end)
 local spans={}
 for _,v in ipairs(ranges) do
  local e=spans[#spans]
  if e and v[1]<=e[2] then e[2]=max(e[2],v[2]) else spans[#spans+1]=v end
 end
 local function touches(it)
  local lo,hi=1,#spans
  while lo<=hi do
   local mid=(lo+hi)//2
   if spans[mid][2]<=it.p+tiny then lo=mid+1
   elseif spans[mid][1]>=it.p+it.len-tiny then hi=mid-1
   else return true end
  end
  return false
 end
 for _,g in ipairs(snap.rows) do
  if not g.active then
   local n=#extra
   for _,it in ipairs(g.items) do
    if touches(it) and usable(it.item) then extra[#extra+1]=it.item end
   end
   if #extra>n then
    if not master or g.num<master.num then master=g end
    lines[#lines+1]=('T%d  %s  —  %d'):format(g.num,g.name,#extra-n)
   end
  end
 end
 if active+#lines<2 then
  status='Нужно минимум две дорожки с WAV. Выдели сами айтемы, не заголовки.'
  return false
 end
 if #lines>0 then
  local context=useTime and 'по пересечению с Time selection' or
    headersOnly and 'по всей длине верхней дорожки' or 'по времени выделенных айтемов'
  local text=('На этих треках выбраны заголовки, но не айтемы:\n%s\n\nДобавить WAV %s?\nБудут выделены ЦЕЛЫЕ айтемы: %d. Мастер: T%d %s.\n\nДа — добавить. Нет — только исходное выделение. Отмена — стоп.'):format(
     table.concat(lines,'\n'),context,#extra,master.num,master.name)
  local result=R.MB(text,'acalign  |  Выбор дорожек',3)
  if result==6 then
   if R.EnumProjects(-1,'')~=snap.proj or R.GetProjectStateChangeCount(0)~=snap.rev or R.GetPlayState()~=0 then
    status='Проект изменился. Повтори выбор.';return false
   end
   for _,it in ipairs(extra) do R.SetMediaItemSelected(it,true) end
   R.UpdateArrange()
   snap.when=-1;syncView()
  elseif result~=7 or active<2 then
   status='Монтаж отменён. Выдели нужные айтемы.';return false
  end
 end
 return true
end
-- Optional second opinion from TwelveTake's actual MCP server. The helper is
-- started only on explicit request. No privileged action calls or mailbox I/O.
local audit
local function clearAudit()
 if not audit then return end
 local f=audit.file
 os.remove(f);os.remove(f..'.result');os.remove(f..'.part')
 audit=nil
end
local function startAudit()
 if audit then return end
 if R.GetPlayState()~=0 then status='Для проверки MCP останови транспорт.';return end
 snap.when=-1;syncView()
 local rows,code={},{}
 for _,g in ipairs(snap.rows) do
  local rec={}
  if g.active then
   for _,f in ipairs(g.items) do
    local it=f.item
    local tk=R.GetActiveTake(it)
    if not tk or R.TakeIsMIDI(tk) then status='MCP: выбери только аудиоайтемы.';return end
    local function take(k) return R.GetMediaItemTakeInfo_Value(tk,k) end
    rec[#rec+1]=('(%0.12f,%0.12f,%0.12f,%0.12f)'):format(R.GetMediaItemInfo_Value(it,'D_POSITION'),
      R.GetMediaItemInfo_Value(it,'D_LENGTH'),take('D_STARTOFFS'),take('D_PLAYRATE'))
   end
  end
  code[#code+1]=('%d:[%s]'):format(g.num,table.concat(rec,','))
  local entry=applied and applied.rows[g.track]
  rows[g.num]={n=#rec,total=R.CountTrackMediaItems(g.track),name=g.name,master=g.track==snap.master,plan=entry and entry.p}
 end
 if #code==0 then status='MCP: сначала выбери дорожки.';return end
 local yes=R.MB('Сверить положение, длину, смещение и Rate выделенных айтемов через TwelveTake REAPER MCP 1.14.x?\n\nНужны uv в PATH и запущенный reaper_mcp_bridge.lua соответствующей версии. Будет запущен локальный Python-клиент через uv, который при необходимости загрузит зависимости. Запрос только для чтения: get_track_items. Проект не меняется.\n\nПродолжить?', 'acalign  |  MCP',4)
 if yes~=6 then return end
 local root=R.GetResourcePath()
 if root:find('["\r\n`$]') then status='MCP: неподдерживаемый путь к REAPER.';return end
 local id=R.genGuid(''):gsub('[^%x]','')
 if #id~=32 then status='MCP: не удалось создать временное имя.';return end
 local file=root..'/acalign_'..id..'.py'
 if R.file_exists(file) or R.file_exists(file..'.result') or R.file_exists(file..'.part') then return end
 local out=io.open(file,'wb')
 if not out then status='MCP: не удалось записать временный клиент.';return end
 audit={file=file,rows=rows,rev=snap.rev,proj=snap.proj,items=snap.items,tracks=snap.tracks,
        untilTime=R.time_precise()+120,nextCheck=0,after=applied~=nil,solo=applied and report and report.solo}
 local ok=out:write([==[
# /// script
# requires-python = ">=3.10"
# dependencies = ["twelvetake-reaper-mcp>=1.14.0,<1.15", "mcp>=1.21.2,<2"]
# ///
# This optional client issues only get_track_items to the local TwelveTake
# server. No audio, source paths, project names or raw replies are exported.
import asyncio, json, math, os, shutil, sysconfig
from pathlib import Path
from importlib.metadata import version

def decode(v):
    if isinstance(v,str):
        return decode(json.loads(v))
    if isinstance(v,list):
        return v
    if isinstance(v,dict):
        if v.get("error") or v.get("success") is False:
            raise ConnectionError
        if any(k in v for k in ("position","pos","start","start_time")):
            return [v]
        for k in ("items","track_items","result","data","value","content"):
            if k in v:
                return decode(v[k])
        if v.get("count")==0 or v.get("item_count")==0:
            return []
    raise ValueError

def rows(reply):
    if reply.isError:
        raise ConnectionError
    v=getattr(reply,"structuredContent",None)
    if v is not None:
        try:
            return decode(v)
        except (ValueError,TypeError):
            pass
    if not reply.content:
        raise ValueError
    return [r for part in reply.content for r in decode(part.text)]

def num(row,*keys):
    for k in keys:
        if k in row:
            x=float(row[k])
            if math.isfinite(x):
                return x
    raise ValueError

def check_track(index,expected,items):
    # Quantize only for searching; verify all four fields independently.
    from bisect import bisect_left
    parsed=[]
    unavailable=0
    for row in items:
        if not isinstance(row,dict):
            raise ValueError
        if str(row.get("source_offline","")).lower() in ("1","true"):
            unavailable+=1
            continue
        if row.get("is_midi") or row.get("midi") is True:
            continue
        if row.get("source_file",1) in ("",None) and not "source_offset" in row:
            continue
        try:
            parsed.append((num(row,"position","pos","start","start_time"),
                num(row,"length","len","duration"),num(row,"source_offset"),num(row,"playrate")))
        except (ValueError,TypeError):
            if row.get("source_file") or "source_offset" in row or not parsed and len(items)==1:
                raise ValueError
    parsed.sort()
    seen=set()
    for rec in expected:
        j=bisect_left(parsed,(rec[0]-0.00005,))
        while j<len(parsed) and parsed[j][0]<=rec[0]+0.00005:
            if j not in seen and all(abs(x-y)<=eps for x,y,eps in zip(parsed[j],rec,(5e-5,5e-5,5e-5,1e-6))):
                seen.add(j)
                break
            j+=1
    return f"{index} {len(items)} {len(seen)} {unavailable}"

async def run(plan):
    from mcp import ClientSession,StdioServerParameters
    from mcp.client.stdio import stdio_client
    executable=shutil.which("twelvetake-reaper-mcp",path=sysconfig.get_path("scripts"))
    if not executable or not version("twelvetake-reaper-mcp").startswith("1.14."):
        return "VERSION"
    env={k:v for k,v in os.environ.items() if k.startswith("REAPER_MCP_")}
    server=StdioServerParameters(command=executable,args=[],env=env)
    async with stdio_client(server) as (read,write):
        async with ClientSession(read,write) as session:
            await session.initialize()
            tools=(await session.list_tools()).tools
            schema=next((x.inputSchema for x in tools if x.name=="get_track_items"),None)
            if not schema:
                return "TOOLS"
            key=next((k for k in ("track_index","track","index","track_idx") if k in schema.get("properties",{})),None)
            if not key:
                return "SCHEMA"
            lines=[]
            for index,expected in plan.items():
                reply=await session.call_tool("get_track_items",arguments={key:index-1})
                try:
                    lines.append(check_track(index,expected,rows(reply)))
                except (ValueError,TypeError,KeyError,AttributeError):
                    lines.append(f"{index} -1 0 0")
            return "\n".join(lines)

def main(plan):
    try:
        answer=asyncio.run(asyncio.wait_for(run(plan),timeout=45))
    except Exception:
        answer="BRIDGE"
    f=Path(__file__)
    tmp=Path(str(f)+".part")
    if f.is_file():
        with tmp.open("x",encoding="ascii") as h:
            h.write(answer)
        if f.is_file():
            tmp.replace(str(f)+".result")
        else:
            tmp.unlink(missing_ok=True)

]==], '\nmain({',table.concat(code,', '),'})\n')
 if not out:close() or not ok then clearAudit();status='MCP: ошибка записи клиента.';return end
 local success,ret=pcall(R.ExecProcess,'uv run --no-project --script "'..file..'"',-2)
 if not success or ret==nil then clearAudit();status='MCP: uv не запустился. Проверь PATH и перезапусти REAPER.';return end
 status='MCP: проверяю все дорожки. При первом запуске uv загружает зависимости…'
end
local function pollAudit()
 if not audit then return end
 local a=audit
 local now=R.time_precise()
 if now<a.nextCheck then return end
 a.nextCheck=now+.2
 if snap.rev~=a.rev or a.proj~=snap.proj or not same(a.items,snap.items) or not same(a.tracks,snap.tracks) then
  clearAudit();status='MCP: проект или выделение изменились. Повтори проверку.';return
 end
 local f=io.open(a.file..'.result','rb')
 if not f then
  if now>a.untilTime then clearAudit();status='MCP: нет ответа. Проверь uv, доступ к пакетам и Bridge.' end
  return
 end
 local text=f:read(1024*256) or '';f:close();clearAudit()
 local why={VERSION='Нужен TwelveTake REAPER MCP версии 1.14.x.',TOOLS='Недоступен инструмент get_track_items.',
  BRIDGE='Нет ответа MCP. Проверь запущенный Bridge, его версию и доступ к проекту.',SCHEMA='Неизвестный формат get_track_items.'}
 local lines,problems={},0
 for line in text:gmatch('[^\r\n]+') do
  local n,total,found,offline=line:match('^(%d+) (%-?%d+) (%d+) (%d+)$')
  local row=a.rows[tonumber(n)]
  if not row or row.received then lines={};break end
  row.received=true
  total,found,offline=tonumber(total),tonumber(found),tonumber(offline)
  local issue=total~=row.total or found~=row.n or offline>0 or row.n==0 or (row.plan and not row.plan.solo and row.plan.edits==0)
  if issue then problems=problems+1 end
  local s=total<0 and 'не получены данные 1.14' or row.n==0 and 'не выбраны айтемы' or
   ('совпало %d/%d, всего на треке %d'):format(found,row.n,total)
  if offline>0 then s=s..(' • offline: %d'):format(offline) end
  if total>=0 and total~=row.total then s=s..(' • ожидалось %d'):format(row.total) end
  if row.plan then
   s=s..(row.plan.solo and (' • Пауз: %d'):format(row.plan.gaps) or (' • Align: %d/%d слогов'):format(row.plan.edits,row.plan.total))
  end
  lines[#lines+1]=('T%d %s%s  —  %s'):format(tonumber(n),row.name,row.master and ' (мастер)' or '',s)
 end
 for _,row in pairs(a.rows) do if not row.received then lines={};break end end
 status=#lines==0 and (why[text] or 'MCP: неполный ответ.') or
  ('MCP 1.14  •  Сверено треков: %d. Требуют внимания: %d.'):format(#lines,problems)
 local body=status
 if #lines>0 then
  body=body..'\n'..(a.after and (a.solo and 'После Split' or 'После Align') or 'Текущее состояние REAPER, не Preview')..
   ' • позиция, длина, смещение и Rate.\n\n'..table.concat(lines,'\n')..'\n\nЭто сверка данных айтемов, не оценка точности вокала.'
 end
 R.MB(body,'acalign  |  TwelveTake MCP',0)
end
local function quickPeaks()
 if job or applied or not R.GetMediaItemTake_Peaks then return end
 for _=1,3 do
  local f=snap.pending and snap.pending[snap.ptr]
  if not f then return end
  snap.ptr=snap.ptr+1
  if f.take and f.len>0 and (not R.ValidatePtr2 or R.ValidatePtr2(0,f.take,'MediaItem_Take*')) and not R.TakeIsMIDI(f.take) then
   local n=144;local source=R.GetMediaItemTake_Source(f.take)
   local ch=source and clamp(R.GetMediaSourceNumChannels(source),1,2) or 1
   local buf=R.new_array(n*ch*2)
   local ok,ret=pcall(R.GetMediaItemTake_Peaks,f.take,n/f.len,f.p,ch,n,0,buf)
   if ok and ret and ret>0 then
    local got=min(n,ret&0xfffff);f.pkstep=f.len/n
    for j=0,got-1 do
     local v=0
     for c=1,ch do local u=j*ch+c;v=max(v,abs(buf[u]),abs(buf[n*ch+u])) end
     f.pk[j+1]=min(1,v)
    end
   end
  end
 end
end
local function peak(src,a,b)
 local step=src.pkstep or dt;local pk=src.pk
 if not pk or #pk==0 then return 0 end
 local i=max(1,floor(a/step)+1);local j=min(#pk,math.ceil(b/step))
 if j<i then return 0 end
 if j-i<20 then local v=0;for k=i,j do v=max(v,pk[k]) end;return v end
 if not src.pyramid then
  local p={pk};local last=pk
  while #last>1 do local next={};for u=1,#last,2 do next[#next+1]=max(last[u],last[u+1] or 0) end
   p[#p+1]=next;last=next
  end
  src.pyramid=p
 end
 local lv,block=1,1
 while block*4<=j-i+1 and src.pyramid[lv+1] do block=block*2;lv=lv+1 end
 local bin=src.pyramid[lv];local v=0
 for k=(i-1)//block+1,(j-1)//block+1 do v=max(v,bin[k] or 0) end
 return v
end
local function clock(t,step)
 local neg=t<0 and '-' or '';local a=abs(t)
 local decimals=step>=1 and 0 or step>=.1 and 1 or step>=.01 and 2 or 3
 local s=floor(a*10^decimals+.5)/10^decimals
 return neg..('%d:%0'..(decimals==0 and 2 or 3+decimals)..'.'..decimals..'f'):format(s//60,s%60)
end
local function ticks(start,span,pixels)
 local target=span/max(2,pixels/90)
 local mag=10^floor(math.log(target,10))
 local d=target/mag;local step=mag*(d<=1 and 1 or d<=2 and 2 or d<=5 and 5 or 10)
 local t=math.ceil(start/step-1e-8)*step;local z={}
 while t<=start+span+step*.00001 and #z<64 do z[#z+1]={v=t,x=(t-start)*pixels/span};t=t+step end
 return z,step
end
-- 8 analysis bands, bass at the bottom. Max per pixel preserves short
-- transients when zoomed out. Cache horizontal colour runs for this view;
-- preview pieces use the original source times, not stretched bitmaps.
local heat={0x1c1732,0x281943,0x3c1c57,0x502264,0x6a286e,0x83296a,
 0x9e2f63,0xb63b5c,0xcf4a52,0xe56042,0xf57d38,0xf99e3d,0xffc64a,0xffea86,0xfff8cf}
local bands={'<500 Hz','0.5-1.5 kHz','1.5-3 kHz','3-4.5 kHz',
 '4.5-6 kHz','6-8 kHz','8-11 kHz','11-16 kHz'}
local hoverInfo
local function spectralTile(f,src,a,b,l,scale,off,y,height)
 local cache=f.heatmap
 local lo,hi=floor(a),math.ceil(b)
 if not cache or cache.a~=a or cache.b~=b or cache.l~=l or cache.scale~=scale or cache.off~=off then
  local runs,starts,inks,pk={},{},{},{}
  for j=1,8 do starts[j]=lo;inks[j]=0 end
  for col=lo,hi do
   for j=1,8 do pk[j]=0 end
   if col<hi then
    local first=max(1,1+floor(((max(a,col)-l)*scale+off)/dt))
    local last=min(#src.spec,math.ceil(((min(b,col+1)-l)*scale+off)/dt))
    for k=first,last do
     local v,e=src.spec[k],src.env[k]
     for j=1,8 do pk[j]=max(pk[j],e*v[j]) end
    end
   end
   for j=1,8 do
    local ink=pk[j]>.0008 and clamp(floor(15+2.10*math.log(pk[j])+.5),1,#heat) or 0
    if ink~=inks[j] then
     if inks[j]>0 then runs[#runs+1]={max(starts[j],a),min(col,b),j,heat[inks[j]]} end
     inks[j],starts[j]=ink,col
    end
   end
  end
  cache={a=a,b=b,l=l,scale=scale,off=off,runs=runs}
  f.heatmap=cache
 end
 local step=height/8
 for _,run in ipairs(cache.runs) do
  rect(run[1],y+(8-run[3])*step,run[2]-run[1],step,run[4],overlayAlpha)
 end
end
local function inspectBand(src,sec,now,band,ref)
 local info=('%.3f s    |    %s'):format(now,bands[band])
 for _,event in ipairs(src.events or {}) do
  if sec>=event.on and sec<=event.fin then
   local b=event.root or event
   if ref then
    info=info..('    |    Lead: %.3f - %.3f s'):format(b.time,b.masterEnd or b.src.p+b.fin)
   elseif b.ref then
    local finish=b.crossEnd or b.src.p+b.fin
    local target=b.ref.masterEnd or b.ref.src.p+b.ref.fin
    local ds=(b.ref.time-b.time)*cfg[1]*10
    local de=b.onsetOnly and ds or (target-finish)*cfg[1]*10
    info=info..('    |    Fit %.0f%%'):format(100*b.similarity)
    if b.done then
     info=info..('    |    Start %+.1f ms    End %+.1f ms'):format(ds,de)
     if b.expanded then info=info..'    |    Stretch' end
     if b.onsetOnly then info=info..'    |    Onset only' end
    elseif b.reason=='onTime' then info=info..'    |    Edges aligned'
    else info=info..'    |    Skipped' end
   else info=info..'    |    No match' end
   break
  end
 end
 hoverInfo=info
end
-- Ticks are calculated on the visible piece's own mapping, including
-- preview rate. They never add markers to the take or the project.
function Pins.draw(f,src,xl,xr,l,scale,off,y,height,reference)
 local list=src.colourPins
 if not list or #list==0 or job or height<10 then return end
 local first=off+src.audioStart+(xl-l)*scale
 local last=off+src.audioStart+(xr-l)*scale
 local a,z=1,#list+1
 while a<z do
  local m=(a+z)//2
  if list[m].x<first then a=m+1 else z=m end
 end
 local prev=xl-4
 for i=a,#list do
  local p=list[i];if p.x>=last then break end
  local k=xl+(p.x-first)/scale
  if (reference or p.target) and k-prev>=3 then
   local residual=p.target and (p.target-f.p-(p.x-off-src.audioStart)/(f.rate or 1))*1000
   local ink=(reference or abs(residual)<=10.001) and 0x7bffdd or 0xffc343
   line(k,y,k,y+min(9,height*.28),ink)
   if k>=xl+2 and k+2<xr then line(k-2,y,k+2,y,ink) end
   if abs(mx-k)<=3 and my>=y and my<=y+height then
    local what=p.notch and 'Spectral gap' or ({[1]='HF attack',[-1]='HF release',[0]='Spectral change'})[p.kind]
    hoverInfo=reference and ('%s   /   Lead %.3f s'):format(what,p.time) or
     ('%s   /   Lead %.3f s   ·   Original %+.1f ms   ·   Remaining %+.1f ms'):format(what,p.target,1000*(p.target-p.time),residual)
   end
   prev=k
  end
 end
end
local function laneWave(pieces,x,y,w,h,origin,span,reference,ghost)
 local fill=ghost and 0x2a3238 or reference and X.refItem or X.backItem
 local wave=ghost and X.dim or reference and X.teal or X.blue
 local baseY=y+h*.5
 for _,f in ipairs(pieces) do
  local src=f.src or f
  local l=x+(f.p-origin)*w/span;local r=l+f.len*w/span
  local xl,xr=max(x,l),min(x+w,r)
  if xr>xl then
   local off=(f.off or 0)-(src.off or 0)-(src.audioStart or 0)
   local rate=f.rate or 1
   -- Always draw the waveform first. Only the eight FFT bands are translucent.
   rect(xl,y+2,max(.65,xr-xl),h-4,fill)
   for col=max(math.ceil(x),floor(xl)),min(math.ceil(x+w)-1,math.ceil(xr)-1) do
    local t0=(max(xl,col)-l)*rate*span/w+off
    local t1=(min(xr,col+1)-l)*rate*span/w+off
    local a=clamp(peak(src,t0,t1),0,1)^.72*(h*.47-2)
    if a>.45 then rect(col,baseY-a,1,2*a,wave) end
   end
   line(xl,baseY,xr-.1,baseY,ghost and X.dim or wave)
   if showSpec and src.spec and #src.spec>0 then
    spectralTile(f,src,xl,xr,l,rate*span/w,off,y+2,h-4)
    if not job and hit(xl,y+2,xr-xl,h-4) then
     local band=clamp(8-floor((my-y-2)*8/(h-4)),1,8)
     local now=origin+(mx-x)*span/w
     inspectBand(src,(now-f.p)*rate+off+src.audioStart,now,band,reference)
    end
    Pins.draw(f,src,xl,xr,l,rate*span/w,off,y+2,h-4,reference)
   end
   if AI.on() and not job and src.events and h>=23 then
    for _,b in ipairs(src.events) do
     if b.word then
      local a=max(xl,l+(b.on-src.audioStart-off)*w/(rate*span))
      local z=min(xr,l+(b.fin-src.audioStart-off)*w/(rate*span))
      if z-a>=22 then
       rect(a,y+3,z-a-1,15,0x151e26)
       label(a+2,y+3,z-a-4,15,b.word,(b.unknown or not reference and not b.ref) and 0xffc343 or X.teal,3,'c')
      end
      if mx>=a and mx<z and my>=y and my<=y+h then
       hoverInfo=('%s   /   %.0f%%   /   %.3f s  –  %.3f s'):format(b.word,b.confidence*100,b.time,src.p+b.fin)
      end
     end
    end
   end
  end
 end
 for _,f in ipairs(pieces) do
  if f.gapIn then
   local r=x+(f.p-origin)*w/span
   local l=r-f.gapIn*w/span
   local a,b=max(x,l),min(x+w,r)
   if b>a then
    rect(a,y+2,b-a,h-4,0x14191f)
    if l>=x then line(l,y+4,l,y+h-4,X.teal) end
    if r<=x+w then line(r,y+4,r,y+h-4,X.teal) end
    if b-a>52 and h>=26 then label(a,y,b-a,h,('%d ms'):format(floor(f.gapIn*1000+.5)),X.muted,3,'c') end
    if hit(a,y,b-a,h) then hoverInfo=('Dynamic Split   /   %.3f – %.3f s    ·    %.0f ms    ·    Fade %.0f ms'):format(f.p-f.gapIn,f.p,1000*f.gapIn,f.fi*1000) end
   end
  end
  local ov=not f.gapIn and f.fi and f.fi>0 and f.fi or f.edgeFi
  if ov and ov>0 then
   local a=x+(f.p-origin)*w/span;local b=a+ov*w/span
   if a>=x and b<=x+w then
    if b-a>2 then line(a,y+4,b,y+h-4,X.seam);line(a,y+h-4,b,y+4,X.seam)
    else rect(a,y+3,1.2,h-6,X.seam) end
    if b-a<7 then
     local mid=(a+b)/2;local row=y+h*.5
     line(mid-3,row-4,mid+3,row+4,X.seam)
     line(mid-3,row+4,mid+3,row-4,X.seam)
    end
   end
  end
 end
end
local names={'Strength','Max shift','Max fade','Sensitivity'}
local low={0,10,3,0};local high={100,350,fadeMax,100}
local function slider(i,x,y,w)
 local ratio=(cfg[i]-low[i])/(high[i]-low[i])
 label(x,y,w*.70,16,names[i],X.muted,1)
 label(x+w*.66-8,y,w*.34,16,cfg[i]..((i==2 or i==3) and ' ms' or '%'),X.text,1,'r')
 if not job and press and hit(x,y+15,w,15) then drag=i end
 if down and drag==i then cfg[i]=floor(low[i]+clamp((mx-x)/w,0,1)*(high[i]-low[i])+.5);ratio=(cfg[i]-low[i])/(high[i]-low[i]) end
 rect(x,y+22,w,3,X.button);rect(x,y+22,w*ratio,3,X.teal);rect(x+clamp(w*ratio-2,0,w-4),y+18,4,11,X.teal)
end
local function showTracks(leftWidth,sy,rowsH)
 local rows=snap.rows
 local lookup=applied and applied.rows or {};if not job or plans[2] then for i,g in ipairs(data) do lookup[g.track]={g=g,p=plans[i]} end end
 local lo,hi=math.huge,-math.huge
 for _,g in ipairs(rows) do
  local entry=lookup[g.track];local pieces=entry and entry.g.items or g.items
  for _,f in ipairs(pieces) do lo=min(lo,f.p);hi=max(hi,f.p+f.len) end
  if entry and entry.p then for _,f in ipairs(entry.p) do lo=min(lo,f.p);hi=max(hi,f.p+f.len) end end
 end
 if lo==math.huge then lo,hi=0,2 end
 local pad=max(.008,(hi-lo)*.025)
 lo=lo-pad;hi=hi+pad
 local full=max(.04,hi-lo);local gutter=clamp(leftWidth*.19,92,156)
 local x=gutter+13;local w=max(100,leftWidth-x-15)
 local wheel=G.mouse_wheel or 0;G.mouse_wheel=0
 if wheel~=0 and hit(0,49,leftWidth,H-154) then
  local dir=wheel>0 and 1 or -1
  if G.mouse_cap&4~=0 then
   local anch=clamp((mx-x)/w,0,1);local prev=zoom
   zoom=clamp(zoom*1.6^dir,1,min(1000,max(1,full/.035)))
   pan=clamp(pan+anch/prev-anch/zoom,0,1-1/zoom)
  elseif G.mouse_cap&8~=0 then pan=clamp(pan-dir*.16/zoom,0,1-1/zoom)
  else top=top-dir*max(1,floor(abs(wheel)/120+.5))*2 end
 end
 local origin,span=lo+pan*full,full/zoom
 local z,step=ticks(origin,span,w)
 label(15,49,gutter-13,30,('Tracks  /  %d'):format(#rows),X.muted,2)
 for _,z0 in ipairs(z) do if z0.x>=-.01 and z0.x<w-36 then label(x+z0.x+3,49,min(68,w-z0.x-3),30,clock(z0.v,step),X.muted,3) end end
 local rh=clamp(rowsH/max(1,#rows),30,78);local visible=max(1,floor(rowsH/rh+.00001))
 top=clamp(top,0,max(0,#rows-visible))
 if #rows>visible then
  local sh=rowsH*visible/#rows;local range=rowsH-sh;local pos=top/(#rows-visible)*range
  local sx=leftWidth-9
  if press and hit(sx-3,sy,12,rowsH) then scrollGrip=hit(sx-3,sy+pos,12,sh) and my-sy-pos or sh/2 end
  if down and scrollGrip then
   top=floor(clamp((my-sy-scrollGrip)/range,0,1)*(#rows-visible)+.5)
   pos=top/(#rows-visible)*range
  end
  rect(sx,sy,4,rowsH,X.pane);rect(sx,sy+pos,4,sh,X.dim)
 else top=0 end
 for i=top+1,min(#rows,top+visible) do
  local g=rows[i];local y=sy+(i-top-1)*rh
  local entry=lookup[g.track];local ref=g.track==snap.master
  local pieces=(entry and (preview or applied) and entry.p) or (entry and entry.g.items) or g.items
  rect(9,y,leftWidth-23,rh-2,X.row)
  rect(9,y,3,rh-2,g.active and (ref and X.teal or X.blue) or X.dim)
  for _,u in ipairs(z) do if u.x>=0 and u.x<=w then line(x+u.x,y+1,x+u.x,y+rh-4,X.grid) end end
  local q=entry and entry.p
  local note=ref and 'REFERENCE' or (g.active and ('BACK  /  %d'):format(g.num) or 'VIEW ONLY')
  local tone=ref and X.teal or (not g.active and X.seam or X.muted)
  if q and not ref then
   note=(gutter>=120 and 'BACK %d  ·  %d/%d' or 'B%d  ·  %d/%d'):format(g.num,q.edits,q.total)
   tone=q.edits>0 and X.teal or X.seam
   if q.solo then note=('T%d  ·  Пауз: %d'):format(g.num,q.gaps);tone=q.gaps>0 and X.teal or X.muted end
  end
  local source=entry and entry.g.items or g.items
  if #source==1 then
   local f=source[1]
   local hint=f.takeLabel or (f.takeCount and f.takeCount>1 and ('Take %d/%d'):format(f.takeIndex+1,f.takeCount) or '')
   if hint~='' then note=(ref and 'REF  ' or 'B'..g.num..'  ')..hint end
  end
  if rh>=44 then
   label(19,y+6,gutter-16,15,note,tone,3)
   label(19,y+20,gutter-16,rh-27,g.name,X.text,2)
  else
   label(17,y,gutter-13,rh-2,(ref and 'R  ' or q and (q.solo and ('%d  '):format(q.gaps) or ('%d/%d  '):format(q.edits,q.total)) or not g.active and '—  ' or ('%d  '):format(g.num))..g.name,tone,2)
  end
  laneWave(pieces,x,y+1,w,rh-4,origin,span,ref,not g.active)
 end
 if #rows==0 then
  label(25,sy+18,leftWidth-40,25,'Select lead and backing items in REAPER.',X.muted,2)
 end
end
local function replanSettings()
 if applied then
  status='Новый режим действует со следующего монтажа. Для повтора нажми Undo.'
  return
 end
 resetUI()
 status=('Match: %s   /   Rate: %s'):format(matchMode,rateEnabled and 'ON' or 'OFF')
 if not rateEnabled then status=status..'   ·   Короткие слоги — только сдвиг по началу.' end
 if data[2] then launch(planAll) end
end
local function draw()
 local s=max(.12,min(1.15,G.w/780,G.h/510))
 if s~=S or not held and S==1 and not snap.font then
  S=s;snap.font=true
  for i,q in ipairs(sizes) do G.setfont(i,'Arial',max(7,floor(q*S+.5)),(i==2 or i==4) and 98 or 0) end
 end
 W,H=G.w/S,G.h/S
 mx,my=G.mouse_x/S,G.mouse_y/S
 down=G.mouse_cap&1==1;press=down and not held;held=down
 if not down then
  scrollGrip=nil
  if drag then drag=nil;if not applied then resetUI() end;if data[2] and not job then launch(planAll) end end
 end
 local rail=clamp(W*.25,246,270);local cut=W-rail;local x=cut+14;local w=rail-28
 rect(0,0,W,H,X.bg);rect(cut,0,rail,H,X.rail)
 label(15,1,110,44,'acalign',X.text,4);label(121,3,94,42,'0.21.0',X.muted,1)
 if button(x,10,w,28,rateEnabled and 'Rate change   ON' or 'Rate change   OFF',rateEnabled,not job) then
  rateEnabled=not rateEnabled;replanSettings()
 end
 line(0,48,W,48,X.grid)
 local ready=(plans[2]~=nil or applied~=nil) and not job
 if button(cut-337,10,80,28,'Report',false,not job and report~=nil) then
  R.MB((report.result or 'План')..'  /  '..report.line..'\n\n'..report.text,'acalign  |  Report',0)
 end
 if button(cut-250,10,91,28,'Wave only',not showSpec,not job) then showSpec=false end
 if button(cut-153,10,137,28,'Wave + Spectrum',showSpec,ready) then showSpec=true end
 hoverInfo=nil
 showTracks(cut,80,H-80-108)
 if hoverInfo then line(mx,78,mx,H-108,0xd3e0e6) end
 local busy=job~=nil
 local half=(w-6)/2
 local aw,sw=(w-10)*.39,(w-10)*.36
 if button(x+aw+5,61,sw,34,'Sources',false,not busy and #snap.items>0) then inspectSources(true) end
 if button(x+aw+sw+10,61,w-10-aw-sw,34,audit and '...' or 'MCP',false,not busy and not audit and #snap.rows>0) then startAudit() end
 if button(x,61,aw,34,busy and 'Cancel' or 'Analyze',false,busy or #snap.rows>=2) then
  if busy then resetUI();cancel('Cancelled.')
  elseif prepareSelection() then resetUI();launch(analyze) end
 end
 if button(x,102,half,34,'Preview',preview,not busy and plans[2]~=nil) then preview=not preview end
 if button(x+half+6,102,half,34,editMode=='Split only' and 'Split' or 'Align',true,not busy and not pending) then
  latched=true
  if applied then status='Уже применено. Для новой правки выбери исходные айтемы или нажми Undo.'
  elseif R.GetPlayState()~=0 then status='Останови воспроизведение или запись перед Align.'
  elseif plans[2] or prepareSelection() then
   pending=true;latched=true
   if not plans[2] then launch(analyze) end
  else latched=false end
 end
 line(x,149,x+w,149,X.grid)
 local third=(w-8)/3
 for i,name in ipairs({'Soft','Normal','Tight'}) do
  if button(x+(i-1)*(third+4),161,third,25,name,i==mode,not busy) then
   if not applied then resetUI() end;mode=i;cfg={table.unpack(presets[i])};if data[2] then launch(planAll) end
  end
 end
 for i=1,4 do slider(i,x,199+37*(i-1),w) end
 label(x,339,w*.33,21,'Match',X.muted,1)
 if button(x+w*.34,338,w*.66,21,'Words RU',matchMode=='Words RU',not busy and not applied and editMode~='Split only') and matchMode~='Words RU' then
  matchMode='Words RU';replanSettings()
 end
 local each=(w-8)*.375
 for j,name in ipairs(matchNames) do
  local bw=j==3 and w-8-2*each or each
  if button(x+(j-1)*(each+4),363,bw,25,name,matchMode==name,not busy) and matchMode~=name then
   matchMode=name;replanSettings()
  end
 end
 if button(x,394,w,25,protect and 'Protect consonants   ON' or 'Protect consonants   OFF',false,not busy) then
  if not applied then resetUI() end;protect=not protect;if data[2] then launch(planAll) end
 end
 line(x,425,x+w,425,X.grid)
 if button(x,431,w*.58-3,28,'Next splice',false,not busy) then nextSplice() end
 if button(x+w*.58+3,431,w*.42-3,28,'Fit timeline',false,true) then zoom,pan=1,0 end
 for i,name in ipairs({'Undo','Redo','History'}) do
  if button(x+(i-1)*(third+4),466,third,28,name,false,not busy) then
   if i==3 then R.Main_OnCommand(40072,0) else historyStep(i==2) end
  end
 end
 local rowY=H-96
 line(12,rowY-6,cut-15,rowY-6,X.grid)
 label(15,rowY,105,27,'Dynamic Split',X.text,2)
 local bx=120
 for i,s in ipairs({'Off','+ Align','Split only'}) do
  local bw=({51,75,86})[i]
  local current=editMode=='Split only' and 3 or splitOn and 2 or 1
  if button(bx,rowY,bw,27,s,i==current,not job and not pending and not applied) and i~=current then
   splitOn=i==2;editMode=i==3 and 'Split only' or 'Align'
   replanSettings()
   status=i==1 and 'Удаление пауз выключено.' or i==2 and 'Align: выравнивание и удаление пауз на бэках.' or 'Split: только паузы на бэках, без сдвига и Rate.'
  end
  bx=bx+bw+4
 end
 local right=cut-15
 if button(right-80,rowY,80,27,'Settings',false,not job and not applied and not pending) and gateSetup() then
  replanSettings()
  status=splitActive() and 'Параметры пауз обновлены. Проверь Preview.' or 'Настройки приняты. Для удаления пауз включи + Align или Split only.'
 end
 local summary=(right-bx>270 and ('%d dB   ·   %d ms   ·   %d / %d ms'):format(gateCfg[1],gateCfg[2],gateCfg[3],gateCfg[4]) or
    ('%d dB  %d ms'):format(gateCfg[1],gateCfg[2]))
 label(bx+1,rowY,right-bx-84,27,summary,X.muted,cut<600 and 3 or 1,'c')
 local sum={edits=0,short=0,skipped=0,unmatched=0,cuts=0,repaired=0,blocked=0}
 for i=2,#data do if plans[i] then for k,v in pairs(sum) do sum[k]=v+plans[i][k] end end end
 line(12,H-59,cut-15,H-59,X.grid)
 local stat=plans[2] and ('%s   /   Edited %d   ·   Stretched %d   ·   Skipped %d   ·   Xfades %d'):format(
  preview and 'PREVIEW' or 'ORIGINAL',sum.edits,sum.short,sum.skipped+sum.unmatched,sum.cuts+sum.repaired)
  or 'Project time'
 if not report and #snap.rows>0 then
  local active=0
  for _,g in ipairs(snap.rows) do if g.active then active=active+1 end end
  stat=('С айтемами: %d из %d   ·   Бэки: %d'):format(active,#snap.rows,max(0,active-1))
 end
 if report and report.result then stat=report.result..'  /  '..report.line
 elseif report and plans[2] and report.split then
  stat=(preview and 'PREVIEW' or 'PLAN')..'  /  '..report.line
 elseif report and plans[2] then
  stat=stat:gsub('   /   Edited',('   /   Бэки %d/%d   ·   Edited'):format(report.aligned+(report.unchanged or 0),report.backs))
 end
 label(16,H-55,cut-30,24,stat,X.text,2)
 local note=(busy and progress) or (sum.blocked>0 and ('Unchanged joints: %d (protected audio, layers or no handles).'):format(sum.blocked)) or status
 if not busy and report and report.result then note=status end
 if not busy and not audit and not applied and editMode=='Split only' and not (report and report.result) then
  note='Только паузы на бэках. Мастер и время фраз не меняются.'
 end
 if not busy and not audit and not report and #snap.items==0 and #snap.rows>=2 and status:find('^Выдели WAV') then
  note='Выбраны заголовки. Нажми Analyze, чтобы подтвердить выбор WAV.'
 end
 label(16,H-30,cut-30,24,hoverInfo or note,X.muted,1)
end
local function loop()
 if G.getchar()<0 then return end
 local ok,msg=pcall(function()
  syncView();pollAudit()
  if job then tick() end
  if pending and not job then
   pending=false
   if plans[2] then render() end
  end
  quickPeaks();draw()
 end)
 if not ok then report=nil;cancel(tostring(msg):match('[^\n]+') or 'Edit failed.');R.MB(tostring(msg),'acalign',0) end
 G.update();R.defer(loop)
end
G.init('acalign  |  Vocal editor  0.21.0',1080,560)
G.clear=0x231d17
R.atexit(function() AI.clear();clearAudit();release() end)
loop()
