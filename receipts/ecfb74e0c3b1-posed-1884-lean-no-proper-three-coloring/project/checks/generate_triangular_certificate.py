"""Generate the Lean decision tree for Brouwer, Joe, Noble and Noble, Question 2.

Usage: python generate_triangular_certificate.py > TriangularCertificate.lean
Only the Python standard library is required. The Lean checker verifies each branch
and the coordinates and assigned colors of each leaf independently of the generator.
"""
from itertools import combinations
import sys

POINTS = [(x, y) for x in range(9) for y in range(9 - x)]
FULL = (1 << len(POINTS)) - 1


def squared_distance(p, q):
    dx = p[0] - q[0]
    dy = p[1] - q[1]
    return dx * dx + dx * dy + dy * dy


def vertex_code(index):
    x, y = POINTS[index]
    return 9 * x + y


def triangle_incidence():
    neighbors = [[] for _ in POINTS]
    for a, b, c in combinations(range(len(POINTS)), 3):
        p, q, r = (POINTS[index] for index in (a, b, c))
        if squared_distance(p, q) == squared_distance(p, r) == squared_distance(q, r):
            for i, j, k in [(a, b, c), (b, c, a), (c, a, b)]:
                neighbors[i].extend([(j, k), (k, j)])
    return neighbors


class CertificateWriter:
    def __init__(self):
        self.incidence = triangle_incidence()
        self.order = sorted(range(len(POINTS)), key=lambda i: -len(self.incidence[i]))
        self.witnesses = {}
        self.parts = 0
        self.branches = 0
        self.leaves = 0

    def witness(self, color, i, j, k):
        self.leaves += 1
        triple = sorted(vertex_code(index) for index in [i, j, k])
        key = color, *triple
        if key not in self.witnesses:
            name = f'w{len(self.witnesses)}'
            self.witnesses[key] = name
            print(f'private def {name} := L {color} {triple[0]} {triple[1]} {triple[2]}')
        return self.witnesses[key], 0

    def tree(self, assigned, colors, forbidden):
        available = FULL & ~assigned
        red, green, blue = forbidden
        blocked = red & green & blue & available
        forced = ((red & green) | (green & blue) | (blue & red)) & available
        narrowed = (red | green | blue) & available
        candidates = blocked or forced or narrowed or available
        if not candidates:
            raise ValueError('Found a proper coloring', colors)
        i = next(index for index in self.order if candidates >> index & 1)
        children = []
        self.branches += 1
        for color in range(3):
            mask = colors[color]
            if forbidden[color] >> i & 1:
                j, k = next((j, k) for j, k in self.incidence[i]
                            if mask >> j & 1 and mask >> k & 1)
                children.append(self.witness(color, i, j, k))
                continue
            new_colors, new_forbidden = colors.copy(), forbidden.copy()
            new_colors[color] |= 1 << i
            for j, k in self.incidence[i]:
                if mask >> j & 1:
                    new_forbidden[color] |= 1 << k
            children.append(self.tree(assigned | (1 << i), new_colors, new_forbidden))
        terms = ' '.join(term for term, _ in children)
        result = f'(B {vertex_code(i)} {terms})'
        size = 1 + sum(count for _, count in children)
        if size < 48:
            return result, size
        name = f't{self.parts}'
        self.parts += 1
        print(f'private def {name} := {result}')
        return name, 0

    def write(self):
        print(HEADER, end='')
        start = self.order[0]
        assert vertex_code(start) == 21  # the symmetry normalization in the Lean theorem
        term, _ = self.tree(1 << start, [1 << start, 0, 0], [0, 0, 0])
        print(f'private def rootTree := {term}')
        print(FOOTER, end='')
        print(f'{self.branches} branches, {self.leaves} leaves, '
              f'{len(self.witnesses)} distinct leaf witnesses.', file=sys.stderr)


HEADER = """import TriangularChecker

/-! Finite search certificate for the nine-row triangular lattice.
The proof tree branches on a lattice point. Its leaves give triples of vertex
indices decoded as `(i / 9, i % 9)`; `Certificate.check` verifies each leaf. -/
namespace TriangularRamsey

private abbrev L := Certificate.leaf
private abbrev B := Certificate.branch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""

FOOTER = """private theorem root_checked : rootTree.check (2^21) 0 0 = true := by rfl

/-- Every coloring of the patch with three colors has a monochromatic equilateral triangle. -/
theorem nine_row_triangle (f : Point → Fin 3) : monochrome f := by
  let σ := Equiv.swap (f (decode 21)) 0
  let g (p : Point) := σ (f p)
  have e₀ : extendsColor g (2^21) 0 := by
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact Equiv.swap_apply_left _ _
  have empty (c : Fin 3) : extendsColor g 0 c := by simp [extendsColor]
  obtain ⟨p,q,r,hs,hq,hr⟩ := rootTree.sound g e₀ (empty 1) (empty 2) root_checked
  exact ⟨p,q,r,hs,σ.injective hq,σ.injective hr⟩

#print axioms nine_row_triangle
end TriangularRamsey
"""

if __name__ == "__main__":
    CertificateWriter().write()
