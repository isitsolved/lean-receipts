"""Regenerate the 27 certificate words embedded in HouseSpectrum.lean."""

from itertools import combinations, permutations, product
from pathlib import Path
import re

EDGES = list(combinations(range(5), 2))
ORDERS = list(permutations(range(5)))


def complement_of_path(order):
    path = {tuple(sorted(edge)) for edge in zip(order, order[1:])}
    return [i for i, edge in enumerate(EDGES) if edge not in path]


HOUSES = [complement_of_path(order) for order in ORDERS]
CHOICES = [
    [j for j in range(i + 1) if j == i or set(edge).isdisjoint(EDGES[j])]
    for i, edge in enumerate(EDGES)
]


def witness(colors):
    for i, j in combinations(range(10), 2):
        if colors[i] == colors[j] and not set(EDGES[i]).isdisjoint(EDGES[j]):
            return 10 * i + j

    if len(set(colors)) in (5, 7):
        return 100

    for order, house in zip(ORDERS, HOUSES):
        if len({colors[i] for i in house}) == 6:
            return 101 + sum(vertex * 5**i for i, vertex in enumerate(order))
    raise ValueError(f"No witness for {colors}")


def generate_words():
    words = []
    for first_three in product(*CHOICES[4:7]):
        word = 0
        for i, last_three in enumerate(product(*CHOICES[7:])):
            colors = (0, 1, 2, 3) + first_three + last_three
            word |= witness(colors) << (12 * i)
        words.append(word)
    return words


if __name__ == "__main__":
    source = Path(__file__).with_name("HouseSpectrum.lean").read_text()
    block = source.split("def witnessWords : List Nat := [", 1)[1].split("]", 1)[0]
    embedded = [int(digits) for digits in re.findall(r"[0-9]+", block)]
    assert generate_words() == embedded
    print(f"Verified all {64 * len(embedded)} row certificates.")
