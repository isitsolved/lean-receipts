# E175 (chmura): D37, r = 6 i r = 5 w oknach (m, m + m^θ] (29.11.2026)

Plan 3 + 3 po E173 (D37–D39, O39–O41). Prognozy D37a–D37d są w `results/tnm/e175/prediction.json` (commit 51d024a,
zapisane przed liczeniem). Kod: `tnm/experiments/e175_cloud/`. Plik `results/tnm/e175/results.json` dotyczy czego
innego (zakres jądra Lean dla reguły r = 7, praca iis:2611.00434): numer E175 został użyty dwa razy.

## Wynik: dwa twierdzenia z najmniejszymi możliwymi progami

* **Twierdzenie 1.** Dla każdego m ≥ 4 i dla m = 2 okno (m, m + m^{3/5}] zawiera nieparzyste n z Ω(n) + Ω(n+2) ≤ 6.
* **Twierdzenie 2.** Dla każdego m ≥ 2 okno (m, m + m^{4/5}] zawiera nieparzyste n z Ω(n) + Ω(n+2) ≤ 5.

Okna (1, 2] i (3, 4] dla θ = 3/5 oraz (1, 2] dla θ = 4/5 nie zawierają żadnej liczby nieparzystej, więc progów nie da
się obniżyć. Wnioski: między kolejnymi sześcianami jest para z Ω(n) + Ω(n+2) ≤ 6, między kolejnymi piątymi potęgami
para z ≤ 5. Razem z regułą r = 7 między kwadratami (iis:2611.00430) daje to drabinę 7, 6, 5.

## Pokrycie zakresu m

| zakres m | r = 6, θ = 3/5 | r = 5, θ = 4/5 | pliki |
|---|---|---|---|
| m ≤ 1e7 | brute_window.py: złe tylko m = 1, 3 | złe tylko m = 1 | `chain/brute_1e7.txt` |
| m ≤ 1e11 | theta_chain.c: 62 809 kroków, złe 1, 3 | 800 kroków, złe 1 | `chain/theta_chain_1e11.txt` |
| jądro Lean | 4 ≤ m ≤ 1e6 | 2 ≤ m ≤ 1e7 | `results/isitsolved/2kwas/theta_window/lean/` |
| 1e7 do ogona | 363 przedziały do 1e3000, min W = 0,003016 na [1e464,78; 1e470,20] | 237 przedziałów do 1e1500, min W = 0,004286 na [1e35,02; 1e35,35] | `grid/`, `grid/r6_summary.json`, `grid/r5_summary.json` |
| ogon | od 1e3000: W ≥ 0,005441, (a, b) = (16, 4) | od 1e1500: W ≥ 0,013161, (a, b) = (12; 3,25) | `tail/*_lsnr.json` |

## Siatka przedziałowa (`theta_adapt_iv.py`)

Każdy przyjęty przedział [10^λ0, 10^λ1] jest pełnym dowodem dla wszystkich m w nim: długość okna liczona z dolnego
końca, granice sita z górnego. Przedział jest przyjmowany tylko przy W_lo ≥ 0,003. Inaczej program próbuje wspinaczki
po (a ± 1, b ± 1/8), a gdy i to nie pomaga, połowy szerokości. Co szósty przedział wspinaczka rusza i tak. Wszystkie
przebiegi z E172_RC=1.01, BMAX=720, LG=3000 (tablica DP z E173).

| plik | zakres log10 m | przedziały | min W | s0 / s_max | stan |
|---|---|---|---|---|---|
| `r6_7_300.json` | 7 – 48,699 | 45 | 0,004149 | 0,02 / 0,08 | przerwany przy 1e48,699, dalej następny plik |
| `r6_48_300.json` | 48,699 – 300 | 116 | 0,003736 | 0,01 / 0,03 | pełny |
| `r6_300_950.json` | 300 – 950 | 106 | 0,003016 | 0,005 / 0,03 | pełny |
| `r6_950_3000.json` | 950 – 3000 | 96 | 0,004198 | 0,005 / 0,03 | pełny |
| `r5_7_300.json` | 7 – 35,635 | 36 | 0,004286 | 0,02 / 0,08 | przerwany przy 1e35,635, dalej następny plik |
| `r5_35_300.json` | 35,635 – 300 | 113 | 0,005981 | 0,01 / 0,03 | pełny |
| `r5_300_1500.json` | 300 – 1500 | 88 | 0,005185 | 0,008 / 0,03 | pełny |

Pliki przerwane (`done: false`) liczą się do ostatniego przyjętego przedziału, a następny plik zaczyna się dokładnie
tam (`lo_reached`). `grid_summary.py` sprawdza, że przedziały kolejnych plików składają się bez luk (koniec jednego
równy początkowi następnego jako liczba float), że w każdym jest `ok` i W_lo > 0, i zapisuje minimum:

    python3 grid_summary.py 7 3000 r6_summary.json r6_7_300.json r6_48_300.json r6_300_950.json r6_950_3000.json
    python3 grid_summary.py 7 1500 r5_summary.json r5_7_300.json r5_35_300.json r5_300_1500.json

Pary (a, b): r = 6 (14; 4), (15; 4), (17; 3,875), (17; 4), (18; 3,875), (18; 4); r = 5 (9; 3,5), (10; 3,5), (11; 3,5), (12; 3,25), (13; 3,125), (13; 3,25). Żaden przedział nie wymagał zmniejszenia szerokości.
Łączny czas: 13 356 s (r = 6) i 8 372 s (r = 5), po jednym rdzeniu na plik.

## Ogon (`theta_tail.py`, tryb `ls`)

Trzy zmiany względem E173: U z wielkiego sita w każdej liczbie pierwszej p (bez reszty Selberga, bo wielkie sito jej
nie ma; S zachowuje własne reszty), komórki rosnące o czynnik 1,005 zamiast 1,02 (`E175_TRC=1.005`) i splot zamiast
iloczynu przy P(A + C < L) (sumowanie Abela, `E175_TCONV=1`). Wyniki: `tail/r6_a16_b4.0_3000_lsnr.json` (W = 0,005441)
i `tail/r5_a12_b3.25_1500_lsnr.json` (W = 0,013161). Od 1e2500 ogon r = 6 dałby tylko 0,00044, od 1e1000 ogon r = 5
nie wychodzi (−0,0037). Pozostałe pliki w `tail/` to wcześniejsze warianty, zostawione jako zapis.

## Prognozy D37: 3,5 z 4

* **D37a trafiona.** Float przy 1e3000: W(6) = −0,031 przy θ = 0,575 i 0,023 przy θ = 0,6, więc próg θ*(6) ≈ 0,589
  leży w [0,58; 0,64], a W przy 0,6 w [−0,03; 0,03].
* **D37b pół.** Próg θ*(5) ≈ 0,779 leży w [0,76; 0,84], ale W(5) przy θ = 0,8 wynosi 0,035, poza [−0,03; 0,03].
* **D37c trafiona.** Ostatnie złe m to 3 (r = 6) i 1 (r = 5), oba poniżej 100 (przy oknie √m/4 było 401 i 620).
* **D37d trafiona.** Przedziały trzymają od M0 = 1e7 ≤ 1e40 do ogona, a mały zakres domyka oba twierdzenia dla
  każdego m, którego okno zawiera liczbę nieparzystą.

## Praca

`results/isitsolved/2kwas/theta_window/`: `report.md` (po angielsku), `paper/make_tex.py` → `paper/theta_window.tex`,
`mkzip.py` → `twin-theta-lean.zip` (projekt Lake na górze, programy i wyniki w `computation/`), `post_theta.py`.
