"""Rebuild just this project in a fresh checkout. Optional offline dependency cache."""
from pathlib import Path
import hashlib, json, os, re, subprocess as sp, sys, tomllib
from datetime import datetime, timezone
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit import audit, check, require
root = Path(__file__).resolve().parent
os.chdir(root/'formal')
env = dict(os.environ, LEAN_NUM_THREADS='1', GIT_OPTIONAL_LOCKS='0', OMP_NUM_THREADS='1')
for k in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_OVERRIDE_URLS']:
    env.pop(k,None)
out = root/'results'
out.mkdir()
cfg = tomllib.loads(Path('lakefile.toml').read_text())
modules = cfg['lean_lib'][0]['roots']
names = check(root)
manifest = json.loads(Path('lake-manifest.json').read_text())
pins = {p['name']:p['rev'] for p in manifest['packages']}
require(len(pins)==len(manifest['packages'])==9 and pins['mathlib']==cfg['require'][0]['rev'],'pins')
require(not Path('.lake/build').exists(),'clean checkout required')
files = sorted(list(Path('.').glob('*.lean'))+[Path(n) for n in
    ('lakefile.toml','lean-toolchain','lake-manifest.json','../P71Audit.lean','../tests/Controls.lean','../audit.py','../verify.py')])
def hashes():
    return {str(f): hashlib.sha256(f.read_bytes()).hexdigest() for f in files}
orig = hashes()
lake = ['lake','--no-cache','--wfail']
def run(args,log,stdin=None):
    with (out/log).open('a') as f:
        print(datetime.now(timezone.utc).isoformat(),*args,file=f,flush=True)
        r=sp.run(args,input=stdin,capture_output=True,text=True,env=env)
        print(r.stdout,r.stderr,sep='',file=f)
        print('exit',r.returncode,file=f)
        r.check_returncode()
        return r.stdout
build='build.log'
require(Path('lean-toolchain').read_text().strip().split(':v')[1] in run(['lean','--version'],build),'version')
run(['lake','--version'],build)
def check_deps():
    for name,rev in pins.items():
        p=deps/name
        cmd=['git','-C',str(p),'-c','core.fsmonitor=false']
        require(sp.check_output(cmd+['rev-parse','HEAD'],text=True,env=env).strip()==rev,name)
        require(not sp.check_output(cmd+['status','--porcelain','--untracked-files=no'],env=env),name)
    locked = json.loads((deps/'mathlib/lake-manifest.json').read_text())
    require({p['name']:p['rev'] for p in locked['packages']}=={k:v for k,v in pins.items() if k!='mathlib'},'closure')
if len(sys.argv)==2:
    deps=Path(sys.argv[1]).resolve()
    check_deps()
    entries=[]
    for name in pins:
        q=Path('.lake/views')/name
        q.mkdir(parents=True)
        lib=deps/name/'.lake/build/lib/lean'
        if not lib.is_dir():
            require(name=='Cli','missing cache '+name)
            lib=q.resolve()/'empty'
            lib.mkdir()
        s=f'name = "{name}"\nleanLibDir = '+json.dumps(str(lib))+'\n'
        if name=='mathlib':
            for dep in sorted(set(pins)-{'mathlib'}):
                s+=f'\n[[require]]\nname = "{dep}"\npath = "../{dep}"\n'
        (q/'lakefile.toml').write_text(s)
        entries.append(dict(type='path',scope='',name=name,manifestFile='lake-manifest.json',
                            inherited=name!='mathlib',dir=str(q),configFile='lakefile.toml'))
    Path('.lake/views.json').write_text(json.dumps(dict(version=manifest['version'],packages=entries)))
    lake.append('--packages=.lake/views.json')
else:
    require(len(sys.argv)==1,'expected zero arguments or one absolute cache path')
    deps=Path('.lake/packages')
    check_deps()
run(lake+['build'],build)
raw=run(lake+['env','lean','-j1','-DwarningAsError=true','../P71Audit.lean'],build)
(out/'types.txt').write_text(raw)
ax=audit(raw,names)
run(lake+['env','lean','-j1','-DwarningAsError=true','../tests/Controls.lean'],build)
run(['python3','-IB','../audit.py','../results/types.txt'],build)
run(['python3','-IB','../replay.py'],build)
for m in modules:
    obj=Path('.lake/build/lib/lean')/(m+'.olean')
    require(obj.is_file() and not obj.is_symlink(),m)
    z=run(lake+['env','leanchecker','--verbose',m],'kernel.log')
    require(re.findall(r'^replaying (\S+)\s*$',z,re.M)==[m],m)
check_deps()
require(orig==hashes(),'source changed')
print('Verified',len(modules),'modules and',len(ax),'declarations')
