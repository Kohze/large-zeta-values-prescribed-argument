"""Verify the archive manifest and the coverage of recorded Lean runs.
Optional --checks repeats the separate finite tests. For kernel replay see lean/README.md.
"""
import argparse, contextlib, hashlib, io, re, runpy, subprocess, sys
from pathlib import Path, PurePosixPath

BASE=Path(__file__).resolve().parent
def need(test, message):
    if not test:
        raise ValueError(message)
def verify_manifest():
    records={}
    for line in (BASE/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        checksum,name=line.split('  ',1)
        p=PurePosixPath(name)
        need(not p.is_absolute() and '..' not in p.parts and '\\' not in name
             and ':' not in name and name not in records, 'Invalid manifest entry')
        need((BASE/p).resolve().is_relative_to(BASE), 'Invalid manifest path')
        need(hashlib.sha256((BASE/p).read_bytes()).hexdigest()==checksum,'Hash mismatch for '+name)
        records[name]=checksum
    print(len(records),'listed files matched SHA-256.',flush=True)
    return records

def verify_lean(d):
    lib=BASE/d/'lean'
    if d=='logic':
        subprocess.run([sys.executable,'-B',str(lib/'verify_records.py')],check=True)
        return
    record=(lib/'replay.txt').read_text(encoding='utf-8')
    with contextlib.redirect_stdout(io.StringIO()):
        replay=runpy.run_path(str(lib/'replay.py'))
        sources,_,names=replay['inventory']()
        replay['check_dependencies'](record,names)
    lines=record.splitlines()
    need('Mathlib '+replay['REV'] in lines,d+' Mathlib mismatch')
    need(lines[0].startswith('Lean (version 4.34.1,'),d+' Lean version mismatch')
    hashes=sorted(re.findall(r'^([0-9a-f]{64}) (\w+)\.lean$',record,re.M))
    need(hashes==sorted((hashlib.sha256(v).hexdigest(),k) for k,v in sources.items()),
         d+' Lean source digest mismatch')
    for prefix in ('PASS','replaying'):
        found=re.findall('^'+prefix+r' (\w+)$',record,re.M)
        need(sorted(found)==sorted(sources),d+' incomplete '+prefix)
    need('PASS axiom reports for '+str(len(names))+' theorems and lemmas' in lines,
         d+' axiom count mismatch')
    need(record.rstrip().endswith('PASS leanchecker for '+str(len(sources))+' project modules'),
         d+' kernel replay record incomplete')
    print(d,len(sources),'modules,',len(names),'named theorem records verified.',flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checks',action='store_true',help='Also rerun finite tests using mpmath.')
    args=parser.parse_args()
    records=verify_manifest()
    dirs=[d for d in ('angle','gcd','logic') if d+'/check.py' in records]
    need(dirs,'No paper found')
    for d in dirs:
        verify_lean(d)
    if args.checks:
        if 'supplement/check.py' in records:
            dirs.append('supplement')
        for d in dirs:
            print('Running',d,'controls',flush=True)
            out=subprocess.check_output([sys.executable,'-B','-X','utf8','check.py'],
                                        cwd=BASE/d,encoding='utf-8')
            print(out.rstrip(),flush=True)
            if out.strip()!=(BASE/d/'checks.txt').read_text(encoding='utf-8').strip():
                print('Output differs from stored text. Check numerical library versions and rounding.')
    print('Record checks complete. For live Lean verification follow the replay instructions.')
