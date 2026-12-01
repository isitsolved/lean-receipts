from dusart_cert import small_log
from fractions import Fraction as F
from math import floor
from pathlib import Path
unit=10**8
values=[floor(unit*small_log(1+F(k,256))[0]) for k in range(256)]
ln2=floor(unit*small_log(F(2))[0]);assert ln2==69314718
Path('log-bins.h').write_text('#pragma once\nconstexpr int log_unit=100000000, log_two='+str(ln2)+';\nconstexpr int bins[256]={'+','.join(map(str,values))+'};\n')
