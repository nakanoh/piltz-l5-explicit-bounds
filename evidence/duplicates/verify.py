"""Recheck saved public metadata projections and raw empty searches offline."""
from collections import Counter
from pathlib import Path
from hashlib import sha256
from urllib.parse import urlsplit, parse_qs
import json

if not __debug__:
    raise RuntimeError('Enable assertions')

def records(file):
    return [json.loads(t) for t in Path(file).read_text().splitlines()]

live=records('live/receipts.jsonl')
by={r['name']:r for r in live}
assert len(live)==len(by)
assert set(by)=={'gh%02d'%k for k in range(28)}|{'pal%02d'%k for k in range(8)}|{'pal99'}
pal=by['pal00']
hits=set()
for r in live:
    name=r['name']
    url=urlsplit(r['url'])
    assert r['status']==200 and url.scheme=='https'
    isgh=name.startswith('gh')
    if isgh:
        assert url.netloc=='api.github.com' and url.path=='/search/issues'
        q=parse_qs(url.query)['q'][0]
        assert q.startswith('repo:google-deepmind/formal-conjectures is:pr')
        if 4<=int(name[2:])<=26:
            assert len(set(r['ids']))==r['count']
            hits.update(r['ids'])
        if r['count']>0:
            continue
    else:
        assert url.netloc=='data.palomar-registry.org' and url.path=='/api/v1/results'
        assert all(r[j]==pal[j] for j in ('revision','release','totals'))
        if not url.query:
            assert pal['sha256']==r['sha256']
            continue
    raw=Path('live',name+'.json').read_bytes()
    assert len(raw)==r['size'] and sha256(raw).hexdigest()==r['sha256']
    data=json.loads(raw)
    if isgh:
        assert data['total_count']==0 and data['items']==[] and data['incomplete_results'] is False
    else:
        assert data['entries']==[] and data['next'] is None and not data['dropped'] and data['message'] is None
        assert all(data[j]==pal[j] for j in ('revision','release','totals'))
    print(name,url.query,'raw_hits=0')
for k in [4,10,11,18]:
    assert by['gh%02d'%k]['ids']==[11114]
for k in [5,6,7,8,9,26]:
    assert by['gh%02d'%k]['count']==0
allpr,opened,unmerged,merged=[by['gh%02d'%k]['count'] for k in range(4)]
assert allpr==opened+unmerged+merged==by['gh27']['count']
print('GitHub REST', 'all',allpr,'open',opened,'closed_unmerged',unmerged,'merged',merged,'Piltz_control',by['gh04']['ids'])
pgt=records('palomar.jsonl')
assert len({t[1] for t in pgt})==len(pgt)==pal['totals']['results']
assert [t[0] for t in pgt]==[1+i//25 for i in range(len(pgt))]
assert all(t[2]>=1 for t in pgt)
phits={k for page,k,v,f in pgt if f}
print('Palomar revision',pal['revision'],'pages',pgt[-1][0],'latest',len(pgt),'candidates',len(phits))
rows={}
pages=records('github.jsonl')
after=None
stop='2026-12-30T10:18:51Z'
for i,b in enumerate(pages):
    q='repo:google-deepmind/formal-conjectures is:pr created:'+((after+'..') if after else '<=')+stop
    assert b['args']==dict(query=q,state='all',sort='created',order='asc',topn=100)
    assert (len(b['rows'])==100 if i<len(pages)-1 else 0<len(b['rows'])<100)
    assert len(set(r[0] for r in b['rows']))==len(b['rows'])
    for row in b['rows']:
        n,ts,state,updated,terms=row
        assert (after is None or ts>=after) and ts<=stop and ts<=updated
        assert n not in rows or row==rows[n]
        assert state in ['open','closed']
        after=ts
        rows[n]=row
assert after==stop and len(rows)==allpr and min(rows)==1 and max(rows)==13054
assert Counter(t[2] for t in rows.values())=={'open':opened,'closed':unmerged+merged}
bodyhits={k for k,t in rows.items() if t[4]}
assert hits<=rows.keys()
print('GitHub pages',len(pages),'rows',sum(len(b['rows']) for b in pages),'unique',len(rows),'title_body',len(bodyhits),'REST_candidates',len(hits))
reviews=json.loads(Path('review.json').read_bytes())
for src,found in [('github',hits|bodyhits),('palomar',phits)]:
    decisions=reviews[src]
    assert all(d['other'] and d['ids'] for d in decisions)
    seen=[k for d in decisions for k in d['ids']]
    assert len(seen)==len(set(seen)) and set(seen)==found, (src,set(seen)^found)
    print(src,'reviewed',len(found),'different_targets',len(seen),'same_target_by_recorded_review',len(found)-len(seen))
print('PASS metadata review coverage. Exhaustive theorem equivalence and priority remain UNVERIFIED.')
