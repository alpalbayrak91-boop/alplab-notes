"""Check every included Lean source against the recorded replay digests."""
import re, hashlib, collections, pathlib, json
p = pathlib.Path('lean')
modules = (p/'modules').read_text().split()
assert len(set(modules))==len(modules) and {x.stem for x in p.glob('*.lean')}==set(modules)
passed = collections.defaultdict(list)
for log in p.glob('audit*.log'):
    for name,body in re.findall(r'BEGIN (\S+)\n(.*?)\nPASS \1\b',log.read_text(),flags=re.S):
        digest,source = body.splitlines()[0].split()
        assert source==name+'.lean' and 'replaying '+name in body
        passed[name].append((log.name,digest))
rows=[]
for name in modules:
    source = p/(name+'.lean')
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    checks=[log for log,dig in passed[name] if dig==digest]
    assert not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b',source.read_text())
    rows.append(dict(name=name,sha256=digest,logs=checks))
print('Modules',len(modules),'matched',sum(bool(x['logs']) for x in rows), 'missing', [x['name'] for x in rows if not x['logs']])
pathlib.Path('lean_integrity.json').write_text(json.dumps(rows,indent=2)+'\n')
assert all(r['logs'] for r in rows)
assert set(p.stem for p in p.glob('*.lean')) == set(modules)
