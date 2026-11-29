#!/bin/bash
# E175 krok 1: skan float dla (r, theta) rownolegle (4 procesy).
cd "$(dirname "$0")"
D=../../../results/tnm/e175/cloud/scan; mkdir -p $D
export E121_BMAX=720 E121_LG=3000 E121_TELE=1 E121_RC=1.01
{
for th in 0.55 0.575 0.6 0.625 0.65; do echo "6 $th"; done
for th in 0.7 0.75 0.8 0.85; do echo "5 $th"; done
} | xargs -P 4 -L 1 sh -c 'E175_THETA=$1 python3 scan_theta.py $0 '"$D"'/r$0_th$1.json 30 300 3000 > '"$D"'/r$0_th$1.log 2>&1; tail -n 3 '"$D"'/r$0_th$1.log | grep best'
echo koniec
