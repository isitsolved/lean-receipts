from pathlib import Path
from fractions import Fraction as F
import json
from dusart_cert import log_bounds
base=Path(__file__).parent
rows=[json.loads(line) for line in (base/'frontier-0-16.jsonl').read_text().splitlines()]
C=F(4029639598,25970038185)
assert C>F(1,20) and 2046*C>16*log_bounds(F(2046))[1]
for n in range(567,2046):
    a,b=log_bounds(F(n)); hlo=int(n/(20*b));hhi=int(n/(20*a));assert hlo==hhi and n>rows[hhi]['last']
assert 4*20*log_bounds(F(566))[1]<566 and rows[4]['last']==566
print('All 1,479 intermediate logarithmic offsets checked with exact rationals. Last crossing for 1/20 is 566.')
print('The sharp lower bound excludes every fixed offset 0..16 for every n >= 2046.')
