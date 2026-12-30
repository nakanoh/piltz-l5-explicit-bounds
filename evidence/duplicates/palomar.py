"""Build and check a compact Palomar projection using the original hash-pinned input archive."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import json, re, sys, unicodedata

if not __debug__:
    raise RuntimeError('Enable assertions')
src=Path(sys.argv[1])
assert sha256(src.read_bytes()).hexdigest()=='70eea916da50a730a9289b0cf84eaf34934369367cda6fd1f7e361c1d8d3e31e'
z=ZipFile(src)
def read(name):
    return z.read('audit_palomar/'+name)
def verified(p):
    b=read(p['file'])
    assert sha256(b).hexdigest()==p['saved_sha256']
    return json.loads(b)
m=json.loads(read('manifest.json'))
h=m['full']['pages'][0]['original_sha256']
receipts=[json.loads(line) for line in Path('live/receipts.jsonl').read_text().splitlines()]
for r in receipts:
    if r['name'].startswith('pal'):
        assert all(r[k]==m[k] for k in ['revision','release','totals'])
        if r['name'] in ('pal00','pal99'):
            assert r['sha256']==h
supp={x['id']:x for x in map(verified,m['supplements'])}
rows=[]
ids=set()
projects=set()
cursor=None
tokens=set()
pages=m['full']['pages']
assert not m['full']['params']
pattern=r'piltz|divisor.{0,10}(?:summa|problem|error|asymptoti)|(?:summatory|k.fold|four.fold|fourth|quadruple|generalised|generalized|fourfold).{0,8}divisor|(?:δ|delta)[ _{(\[\-]*4\b|\bd_?\{?4\}?\(n\)|ζ\(s\)\^?4|zeta\(s\)\^?4|(?:fourth|4th) moment.{0,100}(?:riemann|zeta)|(?:weighted|explicit|gaussian) fourth moment|(?:riemann|zeta).{0,90}fourth moment|dirichlet hyperbola|d_k\(n\)|0\.00057|0\.00032|67/125|67 / 125|weighted fourth'
for i,p in enumerate(pages,1):
    r=verified(p)
    assert cursor==p['request_cursor'] and cursor not in tokens
    tokens.add(cursor)
    assert all(r[k]==m[k] for k in ['revision','release','totals'])
    assert r['schema_version']==1 and not r['dropped'] and not r['message']
    assert (r['previous'] is None)==(i==1)
    assert len(r['entries'])==p['count']<=25
    cursor=r['next']
    for raw in r['entries']:
        k=raw['id']
        assert k not in ids and raw['version']==raw['versions'] and raw['status']=='registered'
        assert not raw['source_omitted'] and (not raw['abbreviated'] or k in supp)
        ids.add(k)
        e=supp.get(k,raw)
        assert e['version']==raw['version']
        assert all(e['source'][j]==raw['source'][j] for j in ['repository','commit'])
        projects.add(e['source']['repository'].casefold())
        s=unicodedata.normalize('NFKC',json.dumps([e['title'],e['abstract'],e['formalization']['theorem_names'],e['source']['repository']],ensure_ascii=False)).casefold()
        marks=list(dict.fromkeys(re.findall(pattern,s)))
        rows.append([i,k,e['version'],marks])
        if marks:
            print(k,'v'+str(e['version']),e['title'],marks)
assert cursor is None
assert len(ids)==m['totals']['results']==m['full']['count'] and len(projects)==m['totals']['projects']
assert len(tokens)==len(pages)
out=''.join(json.dumps(row,ensure_ascii=False)+'\n' for row in rows)
if '--build' in sys.argv:
    Path('palomar.jsonl').write_text(out)
else:
    assert Path('palomar.jsonl').read_text()==out
print('PASS release='+m['release'],'revision='+str(m['revision']),'pages='+str(len(tokens)),'latest='+str(len(ids)),'projects='+str(len(projects)),'candidates='+str(sum(bool(t[3]) for t in rows)),'same_head_as_live=true')

previous={r['issue_number']:r['state'] for line in z.read('audit_pr/pr_pages.jsonl').splitlines() for r in json.loads(line)['rows']}
current={r[0]:r[2] for line in Path('github.jsonl').read_bytes().splitlines() for r in json.loads(line)['rows']}
assert current.keys()==previous.keys()
print('GitHub same IDs as original scan',len(current),'state changes',[(k,previous[k],v) for k,v in current.items() if previous[k]!=v])
