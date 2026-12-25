"""Check the source identities and the saved reports. No Lean binaries required."""
from pathlib import Path
import hashlib, re, zipfile

here=Path(__file__).resolve().parent
root=here.parent
def read(p):
    return p.read_text(encoding='utf-8-sig')
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def digest(p):
    return hashlib.sha256(p).hexdigest()

standalone=root/'SpectralGames.lean'
archive=root/'SpectralGames.zip'
supplied=read(root/'SpectralGames-Audit.txt')
for file in (standalone,archive):
    h=digest(file.read_bytes())
    require(f'{h}  {file.name}' in supplied,file.name)
    print(h,file.name)

with zipfile.ZipFile(archive) as z:
    require(z.testzip() is None,'ZIP integrity')
    def data(file):
        return z.read('SpectralGames/'+file)
    manifest=data('SHA256SUMS').decode().splitlines()
    for l in manifest:
        h,file=l.split()
        require(digest(data(file))==h,file)
        if (root/'SpectralGames').is_dir():
            require((root/'SpectralGames'/file).read_bytes()==data(file),'Extracted file changed: '+file)
    require(len(manifest)==32,'Manifest count')
    print('PASS 32 manifest digests')
    modules={p.split('/',1)[1] for p in z.namelist() if p.startswith('SpectralGames/Spectral/') and p.endswith('.lean')}
    original=read(standalone)
    chunks=re.split(r'^/-! ## (.*) -/\s*$',original,flags=re.M)
    require(set(chunks[1:-2:2])==modules and len(modules)==22,'Standalone sections')
    for name,body in zip(chunks[1:-2:2],chunks[2:-2:2],strict=True):
        raw=re.sub(r'^import .*','',data(name).decode(),flags=re.M).strip()
        before,sep,after=body.partition(raw)
        require(sep and before.strip()=='section' and after.strip() in ('end','end\nend'),name)
    audit=data('Audit.lean').decode().split('\n',1)[1].strip()
    require(audit in chunks[-1],'Standalone audit')
    print('PASS 22 module bodies and audit match the standalone edition')
    files=[data(p).decode() for p in modules|{'Audit.lean','Examples.lean','Spectral.lean'}]+[original,read(here/'Bridge.lean')]
    require(not any(re.search(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe|run_cmd)\b|^\s*(?:(?:private|protected)\s+)?axiom\b',f,re.M) for f in files),'Source scan')
    print('PASS source scan for proof holes, custom axioms and native shortcuts')
    ref=data('reports/standalone.txt').decode().strip()
    require(ref==read(here/'standalone.log').strip(),'Standalone output')
    require(ref in read(here/'replay.log'),'Modular audit')
    require('PASS 23 modules and 18 axiom reports' in read(here/'replay.log'),'Module count')
    expected={'Spectral'}|{p[:-5].replace('/','.') for p in modules}
    got=re.findall(r'^replaying (\S+)',read(here/'replay.log'),re.M)
    require(set(got)==expected and len(got)==len(expected) and 'PASS kernel replay' in read(here/'replay.log'),'Replay')
    require(set(read(here/'standalone-replay.log').splitlines())=={'replaying SpectralGames','replaying Bridge'},'Standalone replay')
    print('PASS 23 modular replays plus standalone and supplement replay logs')
    require(read(here/'modular-examples.log').strip()==read(here/'examples.log').strip()==data('reports/examples.txt').decode().strip(),'Example audit')
    for name,count in [('standalone',18),('bridge',5),('examples',1)]:
        reports=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',read(here/(name+'.log')))
        require(len(reports)==count and all(set(map(str.strip,x.split(','))) <= {'propext','Classical.choice','Quot.sound'} for x in reports),name)
        print(f'PASS {name} axioms ({count} declarations)')
