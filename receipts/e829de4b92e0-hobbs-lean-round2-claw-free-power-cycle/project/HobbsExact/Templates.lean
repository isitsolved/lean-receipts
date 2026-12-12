import Std
namespace HobbsExact.Template
set_option Elab.async false

-- Segment endpoints: 0=0-1, 1=0-1, 2=0-1
-- Indices not ruled out by the endpoint test: [0]
theorem case00 (x0 x1 x2 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2)
    (_c0 : 9 ≤ x0 + x1)
    (_c1 : 9 ≤ x0 + x2)
    (_c2 : 17 ≤ x1 + x2)
    : 17*2 + 6*1 ≤ 3*(x0 + x1 + x2 + 1 - 2) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-1, 2=0-1
-- Indices not ruled out by the endpoint test: []
theorem case01 (x0 x1 x2 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2)
    (_c0 : 9 ≤ x0 + x1)
    (_c1 : 9 ≤ x0 + x2)
    (_c2 : 9 ≤ x1 + x2)
    : 17*2 + 6*0 ≤ 3*(x0 + x1 + x2 + 1 - 2) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-1, 2=0-2, 3=1-3, 4=2-3, 5=2-3
-- Indices not ruled out by the endpoint test: [0]
theorem case02 (x0 x1 x2 x3 x4 x5 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5)
    (_c0 : 9 ≤ x0 + x1)
    (_c1 : 9 ≤ x0 + x2 + x3 + x4)
    (_c2 : 9 ≤ x0 + x2 + x3 + x5)
    (_c3 : 17 ≤ x1 + x2 + x3 + x4)
    (_c4 : 17 ≤ x1 + x2 + x3 + x5)
    (_c5 : 9 ≤ x4 + x5)
    : 17*3 + 6*1 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + 1 - 3) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-3, 3=1-2, 4=1-3, 5=2-3
-- Indices not ruled out by the endpoint test: []
theorem case03 (x0 x1 x2 x3 x4 x5 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5)
    (_c0 : 9 ≤ x0 + x1 + x3)
    (_c1 : 9 ≤ x0 + x1 + x4 + x5)
    (_c2 : 9 ≤ x0 + x2 + x3 + x5)
    (_c3 : 9 ≤ x0 + x2 + x4)
    (_c4 : 17 ≤ x1 + x2 + x3 + x4)
    (_c5 : 9 ≤ x1 + x2 + x5)
    (_c6 : 9 ≤ x3 + x4 + x5)
    : 17*3 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + 1 - 3) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-3, 3=1-2, 4=1-3, 5=2-3
-- Indices not ruled out by the endpoint test: []
theorem case04 (x0 x1 x2 x3 x4 x5 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5)
    (_c0 : 9 ≤ x0 + x1 + x3)
    (_c1 : 9 ≤ x0 + x1 + x4 + x5)
    (_c2 : 17 ≤ x0 + x2 + x3 + x5)
    (_c3 : 9 ≤ x0 + x2 + x4)
    (_c4 : 17 ≤ x1 + x2 + x3 + x4)
    (_c5 : 9 ≤ x1 + x2 + x5)
    (_c6 : 17 ≤ x3 + x4 + x5)
    : 17*3 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + 1 - 3) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-3, 3=1-2, 4=1-3, 5=2-3
-- Indices not ruled out by the endpoint test: []
theorem case05 (x0 x1 x2 x3 x4 x5 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5)
    (_c0 : 9 ≤ x0 + x1 + x3)
    (_c1 : 17 ≤ x0 + x1 + x4 + x5)
    (_c2 : 17 ≤ x0 + x2 + x3 + x5)
    (_c3 : 9 ≤ x0 + x2 + x4)
    (_c4 : 17 ≤ x1 + x2 + x3 + x4)
    (_c5 : 9 ≤ x1 + x2 + x5)
    (_c6 : 17 ≤ x3 + x4 + x5)
    : 17*3 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + 1 - 3) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-1, 2=0-2, 3=1-3, 4=2-3, 5=2-4, 6=3-5, 7=4-5, 8=4-5
-- Indices not ruled out by the endpoint test: [4]
theorem case06 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8)
    (_c0 : 9 ≤ x0 + x1)
    (_c1 : 9 ≤ x0 + x2 + x3 + x4)
    (_c2 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x7)
    (_c3 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x8)
    (_c4 : 9 ≤ x1 + x2 + x3 + x4)
    (_c5 : 17 ≤ x1 + x2 + x3 + x5 + x6 + x7)
    (_c6 : 17 ≤ x1 + x2 + x3 + x5 + x6 + x8)
    (_c7 : 9 ≤ x4 + x5 + x6 + x7)
    (_c8 : 9 ≤ x4 + x5 + x6 + x8)
    (_c9 : 9 ≤ x7 + x8)
    : 17*4 + 6*1 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + 1 - 4) := by
  by_cases pair0 : x0 ≤ x1 <;> by_cases pair1 : x7 ≤ x8 <;> omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-2, 3=1-3, 4=1-5, 5=2-4, 6=3-4, 7=3-5, 8=4-5
-- Indices not ruled out by the endpoint test: []
theorem case07 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8)
    (_c0 : 9 ≤ x0 + x1 + x3 + x5 + x6)
    (_c1 : 17 ≤ x0 + x1 + x3 + x5 + x7 + x8)
    (_c2 : 17 ≤ x0 + x1 + x4 + x5 + x6 + x7)
    (_c3 : 17 ≤ x0 + x1 + x4 + x5 + x8)
    (_c4 : 9 ≤ x0 + x2 + x3 + x5 + x6)
    (_c5 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8)
    (_c6 : 17 ≤ x0 + x2 + x4 + x5 + x6 + x7)
    (_c7 : 17 ≤ x0 + x2 + x4 + x5 + x8)
    (_c8 : 9 ≤ x1 + x2)
    (_c9 : 9 ≤ x3 + x4 + x6 + x8)
    (_c10 : 9 ≤ x3 + x4 + x7)
    (_c11 : 9 ≤ x6 + x7 + x8)
    : 17*4 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + 1 - 4) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-2, 3=1-3, 4=1-5, 5=2-4, 6=3-4, 7=3-5, 8=4-5
-- Indices not ruled out by the endpoint test: []
theorem case08 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8)
    (_c0 : 9 ≤ x0 + x1 + x3 + x5 + x6)
    (_c1 : 17 ≤ x0 + x1 + x3 + x5 + x7 + x8)
    (_c2 : 17 ≤ x0 + x1 + x4 + x5 + x6 + x7)
    (_c3 : 17 ≤ x0 + x1 + x4 + x5 + x8)
    (_c4 : 9 ≤ x0 + x2 + x3 + x5 + x6)
    (_c5 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8)
    (_c6 : 17 ≤ x0 + x2 + x4 + x5 + x6 + x7)
    (_c7 : 17 ≤ x0 + x2 + x4 + x5 + x8)
    (_c8 : 9 ≤ x1 + x2)
    (_c9 : 17 ≤ x3 + x4 + x6 + x8)
    (_c10 : 9 ≤ x3 + x4 + x7)
    (_c11 : 9 ≤ x6 + x7 + x8)
    : 17*4 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + 1 - 4) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-4, 2=0-5, 3=1-2, 4=1-3, 5=2-4, 6=2-5, 7=3-4, 8=3-5
-- Indices not ruled out by the endpoint test: []
theorem case09 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8)
    (_c0 : 9 ≤ x0 + x1 + x3 + x5)
    (_c1 : 17 ≤ x0 + x1 + x3 + x6 + x7 + x8)
    (_c2 : 17 ≤ x0 + x1 + x4 + x5 + x6 + x8)
    (_c3 : 9 ≤ x0 + x1 + x4 + x7)
    (_c4 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8)
    (_c5 : 9 ≤ x0 + x2 + x3 + x6)
    (_c6 : 17 ≤ x0 + x2 + x4 + x5 + x6 + x7)
    (_c7 : 9 ≤ x0 + x2 + x4 + x8)
    (_c8 : 17 ≤ x1 + x2 + x3 + x4 + x5 + x8)
    (_c9 : 17 ≤ x1 + x2 + x3 + x4 + x6 + x7)
    (_c10 : 9 ≤ x1 + x2 + x5 + x6)
    (_c11 : 9 ≤ x1 + x2 + x7 + x8)
    (_c12 : 17 ≤ x3 + x4 + x5 + x7)
    (_c13 : 17 ≤ x3 + x4 + x6 + x8)
    (_c14 : 17 ≤ x5 + x6 + x7 + x8)
    : 17*4 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + 1 - 4) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-1, 2=0-2, 3=1-4, 4=2-3, 5=2-5, 6=3-4, 7=3-5, 8=4-6, 9=5-7, 10=6-7, 11=6-7
-- Indices not ruled out by the endpoint test: []
theorem case10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8) (_l9 : 1 ≤ x9) (_l10 : 1 ≤ x10) (_l11 : 1 ≤ x11)
    (_c0 : 9 ≤ x0 + x1)
    (_c1 : 9 ≤ x0 + x2 + x3 + x4 + x6)
    (_c2 : 17 ≤ x0 + x2 + x3 + x4 + x7 + x8 + x9 + x10)
    (_c3 : 17 ≤ x0 + x2 + x3 + x4 + x7 + x8 + x9 + x11)
    (_c4 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x7)
    (_c5 : 17 ≤ x0 + x2 + x3 + x5 + x8 + x9 + x10)
    (_c6 : 17 ≤ x0 + x2 + x3 + x5 + x8 + x9 + x11)
    (_c7 : 9 ≤ x1 + x2 + x3 + x4 + x6)
    (_c8 : 17 ≤ x1 + x2 + x3 + x4 + x7 + x8 + x9 + x10)
    (_c9 : 17 ≤ x1 + x2 + x3 + x4 + x7 + x8 + x9 + x11)
    (_c10 : 17 ≤ x1 + x2 + x3 + x5 + x6 + x7)
    (_c11 : 17 ≤ x1 + x2 + x3 + x5 + x8 + x9 + x10)
    (_c12 : 17 ≤ x1 + x2 + x3 + x5 + x8 + x9 + x11)
    (_c13 : 17 ≤ x4 + x5 + x6 + x8 + x9 + x10)
    (_c14 : 17 ≤ x4 + x5 + x6 + x8 + x9 + x11)
    (_c15 : 9 ≤ x4 + x5 + x7)
    (_c16 : 9 ≤ x6 + x7 + x8 + x9 + x10)
    (_c17 : 9 ≤ x6 + x7 + x8 + x9 + x11)
    (_c18 : 9 ≤ x10 + x11)
    : 17*5 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + 1 - 5) := by
  omega

-- Segment endpoints: 0=0-1, 1=0-2, 2=0-2, 3=1-3, 4=1-5, 5=2-6, 6=3-4, 7=3-4, 8=4-7, 9=5-6, 10=5-7, 11=6-8, 12=7-9, 13=8-9, 14=8-9
-- Indices not ruled out by the endpoint test: []
theorem case11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Nat)
    (_l0 : 1 ≤ x0) (_l1 : 1 ≤ x1) (_l2 : 1 ≤ x2) (_l3 : 1 ≤ x3) (_l4 : 1 ≤ x4) (_l5 : 1 ≤ x5) (_l6 : 1 ≤ x6) (_l7 : 1 ≤ x7) (_l8 : 1 ≤ x8) (_l9 : 1 ≤ x9) (_l10 : 1 ≤ x10) (_l11 : 1 ≤ x11) (_l12 : 1 ≤ x12) (_l13 : 1 ≤ x13) (_l14 : 1 ≤ x14)
    (_c0 : 17 ≤ x0 + x1 + x3 + x5 + x6 + x8 + x9 + x10)
    (_c1 : 17 ≤ x0 + x1 + x3 + x5 + x6 + x8 + x11 + x12 + x13)
    (_c2 : 17 ≤ x0 + x1 + x3 + x5 + x6 + x8 + x11 + x12 + x14)
    (_c3 : 17 ≤ x0 + x1 + x3 + x5 + x7 + x8 + x9 + x10)
    (_c4 : 17 ≤ x0 + x1 + x3 + x5 + x7 + x8 + x11 + x12 + x13)
    (_c5 : 17 ≤ x0 + x1 + x3 + x5 + x7 + x8 + x11 + x12 + x14)
    (_c6 : 9 ≤ x0 + x1 + x4 + x5 + x9)
    (_c7 : 17 ≤ x0 + x1 + x4 + x5 + x10 + x11 + x12 + x13)
    (_c8 : 17 ≤ x0 + x1 + x4 + x5 + x10 + x11 + x12 + x14)
    (_c9 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x8 + x9 + x10)
    (_c10 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x8 + x11 + x12 + x13)
    (_c11 : 17 ≤ x0 + x2 + x3 + x5 + x6 + x8 + x11 + x12 + x14)
    (_c12 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8 + x9 + x10)
    (_c13 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8 + x11 + x12 + x13)
    (_c14 : 17 ≤ x0 + x2 + x3 + x5 + x7 + x8 + x11 + x12 + x14)
    (_c15 : 9 ≤ x0 + x2 + x4 + x5 + x9)
    (_c16 : 17 ≤ x0 + x2 + x4 + x5 + x10 + x11 + x12 + x13)
    (_c17 : 17 ≤ x0 + x2 + x4 + x5 + x10 + x11 + x12 + x14)
    (_c18 : 9 ≤ x1 + x2)
    (_c19 : 17 ≤ x3 + x4 + x6 + x8 + x9 + x11 + x12 + x13)
    (_c20 : 17 ≤ x3 + x4 + x6 + x8 + x9 + x11 + x12 + x14)
    (_c21 : 9 ≤ x3 + x4 + x6 + x8 + x10)
    (_c22 : 17 ≤ x3 + x4 + x7 + x8 + x9 + x11 + x12 + x13)
    (_c23 : 17 ≤ x3 + x4 + x7 + x8 + x9 + x11 + x12 + x14)
    (_c24 : 9 ≤ x3 + x4 + x7 + x8 + x10)
    (_c25 : 9 ≤ x6 + x7)
    (_c26 : 9 ≤ x9 + x10 + x11 + x12 + x13)
    (_c27 : 9 ≤ x9 + x10 + x11 + x12 + x14)
    (_c28 : 9 ≤ x13 + x14)
    : 17*6 + 6*0 ≤ 3*(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + 1 - 6) := by
  omega

end HobbsExact.Template
#print axioms HobbsExact.Template.case06
