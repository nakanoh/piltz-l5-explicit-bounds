"""Repeat public read-only searches. Writes to a fresh directory specified on the command line."""
from pathlib import Path
from urllib.parse import urlencode
from hashlib import sha256
from tempfile import TemporaryDirectory
import json,subprocess,sys,time,re

base="repo:google-deepmind/formal-conjectures is:pr"
root=Path(sys.argv[1])
root.mkdir()
def query(name,url):
    with TemporaryDirectory() as tmp:
        headers=Path(tmp)/'headers'
        result=subprocess.run(['curl','--max-time','45','--retry','3','-fsS','-D',str(headers),url],check=True,stdout=subprocess.PIPE)
        data=result.stdout
        text=headers.read_text()
        date=re.findall(r"(?mi)^date: (.*)$",text)[-1]
        status=re.findall(r"(?mi)^HTTP/\S+ (\d+)",text)[-1]
    x=json.loads(data)
    line={'name':name,'url':url,'date':date,'status':int(status),'sha256':sha256(data).hexdigest(),'size':len(data)}
    if name.startswith("gh"):
        assert not x['incomplete_results']
        line.update(count=x['total_count'],ids=[i['number'] for i in x['items']])
        empty=x['total_count']==0
    else:
        line.update(revision=x['revision'],release=x['release'],totals=x['totals'])
        empty=not x['entries'] and x['next'] is None
    if empty:
        (root/(name+'.json')).write_bytes(data)
    with (root/'receipts.jsonl').open('a') as out: print(json.dumps(line),file=out)
    print(name,date,status,line.get('count',line.get('revision')),line.get('ids',[]),flush=True)

for i,arg in enumerate([{},dict(q='Piltz'),dict(q='PiltzDivisorProblem'),dict(repo='nakanoh/piltz-l4-explicit-bounds'),dict(repo='nakanoh/piltz-l5-explicit-bounds'),dict(q='fourfold divisor'),dict(q='quadruple divisor'),dict(q='PiltzError')]):
    query('pal%02d'%i,'https://data.palomar-registry.org/api/v1/results'+('?' if arg else '')+urlencode(arg))
for i,q in enumerate(['','is:open','is:closed is:unmerged','is:merged','"Piltz" in:title,body,comments','"Piltz" "explicit" in:title,body,comments','"Piltz" is:open "explicit" in:title,body,comments','"Piltz" is:closed is:unmerged "explicit" in:title,body,comments','"Piltz" is:merged "explicit" in:title,body,comments','"Piltz" is:closed "explicit" in:title,body,comments','"PiltzDivisorProblem" in:title,body,comments','"PiltzError" in:title,body,comments','"divisor problem" in:title,body,comments','"DirichletDivisorProblem" in:title,body,comments','"divisor summatory" in:title,body,comments','"Titchmarsh" in:title,body,comments','"Piltz" is:open in:title,body,comments','"Piltz" is:closed is:unmerged in:title,body,comments','"Piltz" is:merged in:title,body,comments','"Piltz" "1200" in:title,body,comments','"Piltz" "100000" in:title,body,comments','"Piltz" "22000" in:title,body,comments','"fourfold divisor" in:title,body,comments','"quadruple divisor" in:title,body,comments','"zeta" "fourth moment" in:title,body,comments','"Piltz" "weighted" in:title,body,comments','"Piltz" "explicit" in:title,body,comments','']):
    if i: time.sleep(6.1)
    query('gh%02d'%i,'https://api.github.com/search/issues?'+urlencode(dict(q=(base+' '+q).strip(),per_page=1 if i<4 or not q else 100)))
query('pal99','https://data.palomar-registry.org/api/v1/results')
