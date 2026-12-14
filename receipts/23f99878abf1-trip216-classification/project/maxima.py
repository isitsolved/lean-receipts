"""Вычисление максимума TRIP-Stern на глубине n. Корень имеет глубину 0.
Примеры
    python maxima.py 100
    python maxima.py 1000000000 --mod 1000000007
    python maxima.py 100 --row A271486
Зависимостей нет. Python 3.8+. Индексы и формулы из trip96.zip.
"""
import argparse
import sys

# Веса от m[n-1] до m[n-h], начальные значения с m[0].
SHORT = {
    "A271485": ([0, 2, 0, 1, 0, -1], [1, 2, 3, 5, 7, 11]),
    "Narayana": ([1, 0, 1], [1, 2, 3]),
    "A271487": ([0, 0, 2, 0, 0, 2, 0, 0, 1], [1, 2, 3, 4, 6, 8, 11, 17, 23, 32]),
    "Padovan": ([0, 1, 1], [1, 2, 2]),
    "Fibonacci": ([1, 1], [1, 2]),
    "A271489": ([0, 0, 2, 0, 0, 1, 0, 0, 1], [1, 2, 3, 4, 5, 7, 10, 13, 18, 25, 34, 46, 64, 85]),
}
ROWS = ("A271485", "Narayana", "A271486", "A271487", "A271488", "Padovan", "Fibonacci", "A271489")


def reduce_int(x, mod):
    return x if mod is None else x % mod


def dot(x, y, mod):
    return reduce_int(sum(a*b for a, b in zip(x, y)), mod)


def power_apply(mat, k, v, mod):
    """Вычислить mat^k v последовательным возведением в квадрат."""
    if k < 0:
        raise ValueError("Отрицательная степень")
    while k:
        if k & 1:
            v = [dot(row, v, mod) for row in mat]
        k >>= 1
        if k:
            cols = list(zip(*mat))
            mat = [[dot(row, col, mod) for col in cols] for row in mat]
    return v


def short_value(name, n, mod):
    coeff, seeds = SHORT[name]
    if n < len(seeds):
        return reduce_int(seeds[n], mod)
    h = len(coeff)
    mat = [coeff] + [[int(j == i) for j in range(h)] for i in range(h-1)]
    return power_apply(mat, n-len(seeds)+1, seeds[-h:][::-1], mod)[0]


def value488(n, mod):
    # Trip.A488.shape. D и X описывают применение блоков VU и VVU.
    if n < 16:
        return reduce_int((1,2,3,4,5,8,11,15,21,30,41,56,79,112,153,209)[n], mod)
    D = [[2,1],[1,1]]
    X = [[3,1],[2,1]]
    for step, offset, extra in ((4,2,()), (4,5,(0,)), (8,8,(0,0)), (8,12,(0,1)),
                                (12,11,(0,0,0)), (12,15,(0,1,0)), (12,19,(0,1,1))):
        k, rem = divmod(n-offset, step)
        if rem or k < 0:
            continue
        v = [1,1]
        if not extra:
            v = power_apply(X, k, v, mod)
        for e in extra:
            v = power_apply(D, 1, v, mod)
            v = power_apply(X, k+e, v, mod)
        return dot((2,1), v, mod)
    raise ArithmeticError(n)


def first486(n):
    # Для n < 100 оставляем только недоминируемые тройки. Сравнения точные,
    # в том числе при вычислении результата по модулю.
    row = [(1,1,1)]
    for _ in range(n):
        children = {x for a,b,c in row for x in ((a+c,c,b), (a,a+c,b))}
        row = []
        for a,b,c in sorted(children, reverse=True):
            if not any(y >= b and z >= c for _,y,z in row):
                row.append((a,b,c))
    return max(map(max,row))


def value486(n, mod):
    if n < 100:
        return reduce_int(first486(n), mod)
    # Trip.A486.formula. Строчные буквы задают длины серий Y.
    i, w, order = (
        (0,"aAb","a"), (7,"aB",""), (0,"BaBbB","a"), (3,"Aa",""),
        (0,"a",""), (7,"aBbB","a"), (0,"aAbAcAd","adb"),
        (3,"a",""), (0,"aB",""), (3,"AaAbAc","cb"), (0,"aAbAc","ac"),
        (7,"a",""), (0,"BaB",""), (3,"AaAb","b")
    )[n % 14]
    fixed = {"A": [[7,4,11],[10,6,15],[9,5,15]],
             "B": [[97,56,153],[133,77,209],[132,76,209]]}
    Y = [[26,15,41],[36,21,56],[35,20,56]]
    v = {0:[1,1,1], 3:[2,3,3], 7:[8,11,11]}[i]
    g, rem = divmod(n-4-i-10*w.count("A")-18*w.count("B"), 14)
    if rem:
        raise ArithmeticError(n)
    k, r = divmod(g, len(order)+1)
    for symbol in w:
        if symbol in fixed:
            v = power_apply(fixed[symbol], 1, v, mod)
        else:
            v = power_apply(Y, k+int(symbol in order[:r]), v, mod)
    return dot((2,1,3), v, mod)


def maximum(name, n, mod=None):
    if n < 0 or (mod is not None and mod < 1):
        raise ValueError("Требуется n >= 0 и положительный модуль")
    if name == "A271486":
        return value486(n, mod)
    if name == "A271488":
        return value488(n, mod)
    return short_value(name, n, mod)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--row", choices=ROWS)
    parser.add_argument("--mod", type=int)
    ns = parser.parse_args()
    if ns.n < 0 or (ns.mod is not None and ns.mod < 1):
        parser.error("Требуется n >= 0 и положительный модуль")
    if ns.mod is None and hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    for row in [ns.row] if ns.row else ROWS:
        print(row, maximum(row, ns.n, ns.mod))

