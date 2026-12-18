import Bound
from Angle import integral
from Distinct import *
Bound.attenuation=integral
if __name__=='__main__':
    c=9493
    total=37*tame*prod(slots(height(156,c),p)[2:])
    print('low',trits(total))
    schedules={}
    for a,h,m in ((226,4,96),(222,4,32),(190,3,16)):
        n,s=plan(a,c,h)
        total+=m*n
        schedules[str(a)]=s
    print('Total',trits(total),float(Q(total,3**trits(total))))
    Path('schedule.json').write_bytes((json.dumps(schedules,separators=(',',':'))+'\n').encode())
