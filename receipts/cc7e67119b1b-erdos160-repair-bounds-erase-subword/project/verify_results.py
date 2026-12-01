"""Verify the frozen datasets, and optionally regenerate the complete C++ searches."""
from argparse import ArgumentParser
from collections import Counter
import hashlib,json,subprocess,tempfile
from pathlib import Path
from itertools import combinations
BASE=Path(__file__).resolve().parent
def canon(w):
    names={};return ''.join('.' if c=='.' else str(names.setdefault(c,len(names))) for c in w)
def std(w):return min(canon(w),canon(w[::-1]))
def load_records(p):return list(map(json.loads,p.read_text().splitlines()))
def compile_cpp(source,target):
    subprocess.run(['c++','-std=c++17','-O3',str(source),'-o',str(target)],check=True)
def main():
    parser=ArgumentParser();parser.add_argument('--exhaustive',action='store_true');args=parser.parse_args()
    seed=''.join((BASE/'k7_N77.txt').read_text().split());assert len(seed)==77
    assert (BASE/'trades/published-seed.txt').read_text().strip()==seed+'.'
    progressions=[q for q in combinations(range(78),4) if q[1]-q[0]==q[2]-q[1]==q[3]-q[2]];assert len(progressions)==975
    def valid(w):
        return all('.' in (v:={w[p] for p in q}) or len(v)>=3 for q in progressions)
    assert valid(seed+'.')
    census=[(1,6,12),(2,185,12),(3,209,16),(4,840,22)]
    oldset=set()
    for k,n,m in census:
        words=(BASE/'trades'/f'states-{k}.txt').read_text().split()
        assert len(words)==len(set(words))==n and oldset<=set(words);oldset=set(words)
        for w in words:assert len(w)==78 and w.count('.')==1 and w==std(w) and set(w)==set('0123456.') and valid(w)
        oriented={canon(t) for w in words for t in (w,w[::-1])}
        assert len(oriented)==2*n and len({w.index('.') for w in oriented})==m
        print('Palette',k,'has',n,'partitions and',m,'hole locations',flush=True)
    witnesses=json.loads((BASE/'puncture-witnesses.json').read_text())
    assert len(witnesses)==22
    for p,w in witnesses.items():assert w.index('.')==int(p)-1<39 and w.count('.')==1 and valid(w)
    classes=BASE/'classes';eight=json.loads((classes/'maximal-witnesses.json').read_text())
    reps={min(b,b[::-1]) for b in (classes/'size17.txt').read_text().split()}
    assert len(eight)==22 and reps==set(eight) and len(reps|{b[::-1] for b in reps})==44
    for b,w in eight.items():
        assert b.count('1')==17 and len(w)==78 and set(w)==set('01234567') and valid(w)
        assert all((c=='0')==(i=='1') for i,c in zip(b,w))
    certificate=json.loads((classes/'size17-lrat.json').read_text())
    assert certificate['result']=='VERIFIED' and certificate['count']==44
    print('All 44 maximal classes and full eight-colour witnesses verified',flush=True)
    pair=json.loads((classes/'largest-pair.json').read_text())
    a,b=map(set,(pair['first'],pair['second']));assert len(a)==17 and len(b)==14 and not a&b
    pw=pair['eight_colouring'];assert set(pw)==set(range(8)) and valid(''.join(map(str,pw)))
    assert {i+1 for i,c in enumerate(pw) if c==0}==a and {i+1 for i,c in enumerate(pw) if c==1}==b
    for q in progressions:
        row={i+1 for i in q};assert len(row&a)<=2 and len(row&b)<=2 and not row<=a|b
    partners=load_records(classes/'partners-lrat.jsonl')
    assert len(partners)==22 and {r['class'] for r in partners}==reps and all(r['result']=='VERIFIED' for r in partners)
    candidates=[tuple(line.split()) for line in (classes/'all-pairs31.txt').read_text().splitlines()]
    assert len(candidates)==len(set(candidates))==475
    assert Counter((a.count('1'),b.count('1')) for a,b in candidates)=={(17,14):8,(16,15):467}
    for a,b in candidates:
        assert all(c!='1' or d!='1' for c,d in zip(a,b))
        for q in progressions:
            assert sum(a[i]=='1' for i in q)<=2 and sum(b[i]=='1' for i in q)<=2
            assert not all(a[i]=='1' or b[i]=='1' for i in q)
    traces=load_records(classes/'all-pairs31-lrat.jsonl')
    expected={'seven-'+a+b for a,b in candidates}|{'list-'+a for a in reps}
    assert len(traces)==497 and {r['key'] for r in traces}==expected and all(r['status']=='VERIFIED' for r in traces)
    print('All 475 candidates for two classes totalling 31 and 497 proof records verified',flush=True)
    edit=BASE/'distances'
    for threshold in (10,13):
        rows=load_records(edit/f'{threshold}-lrat.jsonl')
        assert len(rows)==78 and {r['insertion'] for r in rows}==set(range(78))
        assert all(r['distance']==threshold and r['result']=='VERIFIED' and r['bytes']>0 for r in rows)
    native=[line.split() for line in (edit/'native-fifteen.txt').read_text().splitlines()]
    assert len(native)==78 and {int(h) for h,_,_ in native}==set(range(78)) and all(r=='UNSAT' for _,r,_ in native)
    assert sum(int(n) for _,_,n in native)==2682708564
    manifest=json.loads((BASE/'manifest.json').read_text())
    paths=load_records(edit/'edit-paths.jsonl');assert max(r['distance'] for r in paths)==manifest['levenshtein_radius']
    assert all(r['result']=='VERIFIED' for r in paths)
    failed=[q for q in progressions if len({(seed+'4')[i] for i in q})<3]
    assert failed==[(2,27,52,77)]
    for name,digest in manifest['sha256'].items():assert hashlib.sha256((BASE/name).read_bytes()).hexdigest()==digest,name
    print('44 punctured witnesses, edit records and file hashes verified',flush=True)
    if not args.exhaustive:return
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td);walk=tmp/'walk';checker=tmp/'checker';dist=tmp/'distance'
        compile_cpp(BASE/'trades/palette_walk.cpp',walk);compile_cpp(BASE/'trades/hall_checker.cpp',checker);compile_cpp(edit/'distance.cpp',dist)
        extremal=tmp/'extremal';compile_cpp(classes/'extremal_classes.cpp',extremal)
        for t in (17,18):
            output=tmp/f'size-{t}.txt'
            subprocess.run([str(extremal),'78',str(t),str(output)],check=True)
            expected=set((classes/'size17.txt').read_text().split()) if t==17 else set()
            assert set(output.read_text().split())==expected
        second=tmp/'half_counter';pairer=tmp/'pair16'
        compile_cpp(classes/'half_counter.cpp',second);compile_cpp(classes/'pair16.cpp',pairer)
        par=tmp/'parity16.txt';half=tmp/'half16.txt';compat=tmp/'compat.txt'
        subprocess.run([str(extremal),'78','16',str(par)],check=True)
        subprocess.run([str(second),'78','16',str(half)],check=True)
        computed=set(par.read_text().split());computed|={w[::-1] for w in computed}
        assert len(computed)==25631 and computed==set(half.read_text().split())
        output=subprocess.check_output([str(pairer),str(par),str(compat)],text=True)
        assert not compat.read_text() and '1257632 disjoint pairs 0 compatible pairs' in output
        par15=tmp/'parity15.txt';half15=tmp/'half15.txt'
        subprocess.run([str(extremal),'78','15',str(par15)],check=True)
        subprocess.run([str(second),'78','15',str(half15)],check=True)
        all15=set(par15.read_text().split());all15.update([w[::-1] for w in all15]);assert len(all15)==2107254
        with half15.open() as stream:
            for word in stream:all15.remove(word.strip())
        assert not all15
        cross=tmp/'cross';fix=tmp/'fix';pairsfile=tmp/'pairs.txt'
        compile_cpp(classes/'cross_pairs.cpp',cross);compile_cpp(classes/'complete_two.cpp',fix)
        subprocess.run([str(cross),str(par),str(par15),str(pairsfile)],check=True)
        assert set(tuple(s.split()) for s in pairsfile.read_text().splitlines())=={(a,b) for a,b in candidates if a.count('1')==16}
        output=subprocess.check_output([str(fix),str(classes/'all-pairs31.txt')],text=True)
        assert 'Rejected 475 full seven-colour completions, 96878 recursive calls' in output
        for k,n,h in census:
            out=tmp/f'actual{k}.txt';subprocess.run([str(walk),str(k),str(BASE/'trades/published-seed.txt'),str(out),'1','0','100000'],cwd=tmp,check=True)
            assert set(out.read_text().split())==set((BASE/'trades'/f'states-{k}.txt').read_text().split())
            subprocess.run([str(checker),str(k),str(out)],cwd=tmp,check=True)
        s=subprocess.check_output([str(dist),str(BASE/'k7_N77.txt'),'13','12'],cwd=tmp,text=True)
        assert s==(edit/'native-thirteen.txt').read_text()
        s=subprocess.check_output([str(dist),str(BASE/'k7_N77.txt'),'15','13'],cwd=tmp,text=True)
        assert s==(edit/'native-fifteen.txt').read_text()
        print('Complete search and closure replays passed',flush=True)
if __name__=='__main__':main()
