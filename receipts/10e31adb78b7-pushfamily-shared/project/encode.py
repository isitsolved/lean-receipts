from pathlib import Path
ls=[list(map(int,l.split())) for l in Path('cycles.txt').read_text('ascii').splitlines()]
assert len(ls)==66 and all(len(r)==3 for r in ls) and all(0<=r[0]<12*72**4 and 0<r[1]<=34512896 for r in ls)
assert all(sum(r[1] for r in ls[:i+1])==ls[i][2] for i in range(66)) and ls[-1][2]==34512896
assert (460922,363) in [(r[0],r[1]) for r in ls] and (16757,425) in [(r[0],r[1]) for r in ls]
Path('cycles.h').write_text(''.join('static const ui '+n+'[66]={'+','.join(str(r[i]) for r in ls)+'};\n' for i,n in enumerate(['keys','lengths'])),encoding='ascii')
