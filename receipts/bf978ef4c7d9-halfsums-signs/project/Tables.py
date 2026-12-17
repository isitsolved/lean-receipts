from Height import *
def vector(xs):return '['+','.join(map(str,xs))+']'
def compress(E):
    from collections import Counter
    return vector(['('+str(e)+','+str(n)+')'for e,n in sorted(Counter(E).items(),reverse=True)])
def tableRow(p,q):
    A=read()[p['i']]
    return '⟨'+','.join(map(str,[p['m'],p['h'],p['r'],p['a'],compress(capacities(A['point'])),compress(capacities(A['line'])),p['B'],*p['K'],q['rank'],q['B'],*q['K']]))+'⟩'
rows=[tableRow(p,q)for p,q in zip(table(False),table(True)) if not p['t'] or p['a']==126]
head="""import Std
set_option autoImplicit false
namespace Height73

abbrev Caps := List (Nat × Nat)
structure Row where
  m : Nat
  h : Nat
  r : Nat
  a : Nat
  points : Caps
  lines : Caps
  H : Nat
  k : Nat
  l : Nat
  reduced : Nat
  H' : Nat
  k' : Nat
  l' : Nat

def rows : List Row := [
  """
assert len(rows)==11
assert len(read())==23 and len(table(True))==21
assert {tableRow(p,q) for p,q in zip(table(False),table(True))}==set(rows)
Path('Rows.lean').write_bytes((head+',\n  '.join(rows)+']\nend Height73\n').encode())
