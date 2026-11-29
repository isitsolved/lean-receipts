"""E175: zbiorcze sprawdzenie przebiegow theta_adapt_iv.py dla jednej reguly (r, theta).
Sprawdza: ta sama (r, theta), przedzialy kolejnych plikow (plik przerwany liczy sie do ostatniego przyjetego przedzialu,
nastepny zaczyna sie dokladnie tam) skladaja sie bez luk w [lo0, hi_end]
(koniec jednego = poczatek nastepnego, dokladnie te same liczby float), w kazdym przedziale ok i W_lo > 0; zapisuje minimum.
Uzycie: grid_summary.py lo0 hi_end wynik.json plik1.json plik2.json ...   (pliki w kolejnosci rosnacych zakresow)"""
import json, sys
lo0, hi_end, out = float(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
rows, meta = [], []
for f in sys.argv[4:]:
    d = json.load(open(f))
    meta.append((d["r"], tuple(d["theta"])))
    assert d["rows"][0]["log10m_lo"] == d["lo0"], f        # plik przerwany: liczy sie do ostatniego przyjetego przedzialu
    rows += [dict(x, plik=f) for x in d["rows"]]
assert len(set(meta)) == 1, meta
r, th = meta[0]
assert rows[0]["log10m_lo"] == lo0 and rows[-1]["log10m_hi"] == hi_end, (rows[0]["log10m_lo"], rows[-1]["log10m_hi"])
gaps = [i for i in range(len(rows) - 1) if rows[i]["log10m_hi"] != rows[i + 1]["log10m_lo"]]
assert not gaps, ("luka", gaps[:5])
assert all(x["log10m_hi"] > x["log10m_lo"] for x in rows)
bad = [(x["log10m_lo"], x["log10m_hi"]) for x in rows if not (x.get("ok") and x.get("W_lo", -1) > 0)]
mn = min(rows, key=lambda x: x["W_lo"])
pairs = sorted({(x["a"], x["b"]) for x in rows})
res = {"r": r, "theta": list(th), "zakres_log10m": [lo0, hi_end], "n_przedzialow": len(rows), "zle": bad,
       "wynik": "OK" if not bad else "ZLE", "W_lo_min": mn["W_lo"], "min_w": [mn["log10m_lo"], mn["log10m_hi"]],
       "min_ab": [mn["a"], mn["b"]], "pary_ab": pairs, "max_s": max(x["s"] for x in rows), "min_s": min(x["s"] for x in rows),
       "sekundy": round(sum(x.get("sec", 0) for x in rows), 1), "pliki": sys.argv[4:]}
json.dump(res, open(out, "w"), indent=1)
print(json.dumps({k: v for k, v in res.items() if k != "pary_ab"}, indent=1))
