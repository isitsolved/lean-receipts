"""Check the two radius-eight hull areas by Pick's theorem and supporting lines."""
from itertools import product

def twice_area(center_doubled):
    # Twice the physical coordinates makes membership an integer predicate.
    h, k = center_doubled
    points = [(x,y) for x,y in product(range(-9, 11), repeat=2)
              if (2*x-h)**2 + (2*y-k)**2 <= 16**2]
    boundary = set()
    for x,y in points:
        for a,b in points:
            if (x,y) != (a,b) and all(
                (a-x)*(v-y) >= (b-y)*(u-x) for u,v in points
            ):
                boundary.add((x,y))
                break
    # The disk is convex, so its hull contains exactly the enumerated lattice points.
    return len(points), len(boundary), 2*len(points) - len(boundary) - 2

if __name__ == "__main__":
    for c, expected in [((0,0),372), ((1,1),378)]:
        total, boundary, area2 = twice_area(c)
        assert area2 == expected
        print(f"Twice-center {c}, {total} points, {boundary} boundary points, area {area2 // 2}")
