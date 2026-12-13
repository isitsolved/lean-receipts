import Geometry
import UnitCases

/- Avoiding h when 3 does not divide h. Signed nonmultiples of three
   are put in the residue class of h, multiples are made nonnegative. -/
namespace ForbiddenBase
namespace Trapped
variable {h x y z : ℤ}

private theorem twoUnordered (B : Trapped h x y z) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) (hz : Free h z)
    (rx : x%3=h%3) (ry : y%3=h%3) (rz : z%3=0) (z0 : 0 ≤ z) : False := by
  have C := B.move y x z (by ring)
  have a := (B.move x z y (by ring)).mix hy rx rz
  have b := (B.move y z x (by ring)).mix hx ry rz
  by_cases xy : x ≤ y
  · exact B.twoLinear B.pos hu hx hy z0 xy a.1 a.2 b.1 b.2 (B.lock hz (by omega))
  exact C.twoLinear B.pos hu hy hx z0 (by omega) b.1 b.2 a.1 a.2 (C.lock hz (by omega))

private theorem onlyOne (B : Trapped h x y z) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) (hz : Free h z)
    (rx : x%3=h%3) (ry : y%3=h%3 ∨ (y%3=0 ∧ 0≤y))
    (rz : z%3=h%3 ∨ (z%3=0 ∧ 0≤z)) : False := by
  have C := B.move x z y (by ring)
  rcases ry with ry|⟨ry,hy0⟩ <;> rcases rz with rz|⟨rz,hz0⟩
  · obtain ⟨a,b,c,hab,hbc,ha,hb,hc,eq⟩ :=
      sortTriple (fun w => Free h w ∧ w%3=h%3) x y z ⟨hx,rx⟩ ⟨hy,ry⟩ ⟨hz,rz⟩
    have D := B.move a b c eq
    have ra := ha.2
    have rb := hb.2
    have rc := hc.2
    exact D.threeLinear B.pos hu ha.1 hb.1 hc.1 hab hbc
      (D.lock hc.1 (by omega)) ((D.move a c b (by ring)).lock hb.1 (by omega))
      ((D.move b c a (by ring)).lock ha.1 (by omega))
  · exact B.twoUnordered hu hx hy hz rx ry rz hz0
  · exact C.twoUnordered hu hx hz hy rx rz ry hy0
  · have a := B.mix hz rx ry
    have b := C.mix hy rx rz
    by_cases e : y ≤ z
    · exact B.oneLinear B.pos hu hx hy0 e a.1 a.2 b.1 b.2
    · exact C.oneLinear B.pos hu hx hz0 (by omega) b.1 b.2 a.1 a.2

private theorem oneAny (B : Trapped h x y z) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) (hz : Free h z) (rx : x%3 ≠ 0) : False := by
  obtain ⟨a,ra,fa,ea,sa⟩ := signFree hu hx
  obtain ⟨b,rb,fb,eb,_⟩ := signFree hu hy
  obtain ⟨c,rc,fc,ec,_⟩ := signFree hu hz
  exact (B.move a b c (by omega)).onlyOne hu fa fb fc (by omega) rb rc

private theorem oneSome (B : Trapped h x y z) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) (hz : Free h z)
    (unit : x%3 ≠ 0 ∨ y%3 ≠ 0 ∨ z%3 ≠ 0) : False := by
  rcases unit with u|u|u
  · exact B.oneAny hu hx hy hz u
  · exact (B.move y x z (by ring)).oneAny hu hy hx hz u
  · exact (B.move z x y (by ring)).oneAny hu hz hx hy u

private theorem lockSecond (B : Trapped h h x y) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) (x0 : 0 ≤ x) :
    x=0 ∨ x=2*h ∨ x=3*h ∨ x=7*h := by
  have := B.pos
  unfold Free at hx
  by_cases r : x%3=0
  · have p := (B.move (-h) x y (by ring)).lock hy (by omega)
    unfold Jam at p
    omega
  by_cases s : x%3=h%3
  · have p := B.lock hy (by omega)
    unfold Jam at p
    omega
  have p := (B.move h (-x) y (by ring)).lock hy (by by_cases e : h%3=1 <;> omega)
  unfold Jam at p
  omega

private theorem exactlyTwo (B : Trapped h h x y) (hu : h%3 ≠ 0)
    (hx : Free h x) (hy : Free h y) : False := by
  let a : ℤ := x.natAbs
  let b : ℤ := y.natAbs
  have D := B.move h a b (by simp [a,b])
  have fa : Free h a := by unfold Free at *; omega
  have fb : Free h b := by unfold Free at *; omega
  have p := D.lockSecond hu fa fb (by omega)
  have q := (D.move h b a (by ring)).lockSecond hu fb fa (by omega)
  rcases p with p|p|p|p <;> rcases q with q|q|q|q
  · exact D.shape (Or.inl hu) 1 1 0 0 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 0 2 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 0 3 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 0 7 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 2 0 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 2 2 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 2 3 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 2 7 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 3 0 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 3 2 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 3 3 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 3 7 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 7 0 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 7 2 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 7 3 (by omega) (by decide +kernel)
  · exact D.shape (Or.inl hu) 1 1 7 7 (by omega) (by decide +kernel)

-- If r is a multiple of three, reflect (h,-h,r). The first two outputs
-- differ by twice h, hence cannot both be multiples of three.
private theorem tripleZero (B : Trapped h h h x) (hu : h%3 ≠ 0) (rx : x%3=0) : False := by
  let t := x/3
  have e : h+(-h)+x=3*t := by omega
  have D := B.move (2*t-h) (2*t-(-h)) (2*t-x) (by rw [tripleNorm e]; ring)
  by_cases cut : x=0 ∨ x=3*h ∨ x= -3*h
  · rcases cut with p|p|p
    · exact B.shape (Or.inl hu) 1 1 1 0 (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 3 (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (-3) (by omega) (by decide +kernel)
  exact D.oneSome hu (by unfold Free; omega) (by unfold Free; omega)
    (by unfold Free; omega) (by omega)

-- For r in the class of h, reflecting (h,h,r) gives (u,u,v) with
-- u+2v=3h. If both are multiples of three, change signs and reflect once more.
private theorem tripleUnit (B : Trapped h h h x) (hu : h%3 ≠ 0) (rx : x%3=h%3) : False := by
  by_cases cut : x=h ∨ x= -2*h ∨ x=7*h ∨ 2*x= -h ∨ 4*x=7*h ∨ x= -5*h ∨
      x=13*h ∨ x=4*h ∨ 7*x=h ∨ 7*x= -17*h
  · rcases cut with p|p|p|p|p|p|p|p|p|p
    · exact B.shape (Or.inl hu) 1 1 1 (1) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (-2) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (7) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 2 2 2 (-1) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 4 4 4 (7) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (-5) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (13) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 1 1 1 (4) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 7 7 7 (1) (by omega) (by decide +kernel)
    · exact B.shape (Or.inl hu) 7 7 7 (-17) (by omega) (by decide +kernel)
  let t := (h+h+x)/3
  let u := 2*t-h
  let v := 2*t-x
  have e : h+h+x=3*t := by omega
  have D := B.move u u v (tripleNorm e)
  have fu : Free h u := by unfold Free; omega
  have fv : Free h v := by unfold Free; omega
  by_cases unit : u%3 ≠ 0 ∨ v%3 ≠ 0
  · exact D.oneSome hu fu fu fv (by omega)
  by_cases e1 : (v/3)%3 ≠ 0
  · let r := v/3
    have er : u+(-u)+v=3*r := by omega
    have A := D.move (2*r-u) (2*r-(-u)) (2*r-v) (by rw [tripleNorm er]; ring)
    exact A.oneSome hu (by unfold Free; omega) (by unfold Free; omega)
      (by unfold Free; omega) (by omega)
  let r := (u+u-v)/3
  have er : u+u+(-v)=3*r := by omega
  have A := D.move (2*r-u) (2*r-u) (2*r-(-v)) (by rw [tripleNorm er]; ring)
  have fr : Free h (2*r-u) := by unfold Free; omega
  exact A.oneSome hu fr fr (by unfold Free; omega) (by omega)

private theorem tripleAny (B : Trapped h h h x) (hu : h%3 ≠ 0) : False := by
  by_cases r : x%3=0
  · exact B.tripleZero hu r
  by_cases s : x%3=h%3
  · exact B.tripleUnit hu s
  exact (B.move h h (-x) (by ring)).tripleUnit hu (by omega)

private theorem repeated (B : Trapped h h x y) (hu : h%3 ≠ 0) : False := by
  by_cases hx : Free h x
  · by_cases hy : Free h y
    · exact B.exactlyTwo hu hx hy
    · exact (B.move h h x (by have := notFreeSq hy; omega)).tripleAny hu
  exact (B.move h h y (by have := notFreeSq hx; omega)).tripleAny hu

private theorem primitiveUnit (B : Trapped h x y z) (hu : h%3 ≠ 0)
    (rx : x%3 ≠ 0) : False := by
  by_cases hx : Free h x
  · by_cases hy : Free h y
    · by_cases hz : Free h z
      · exact B.oneAny hu hx hy hz rx
      · exact (B.move h x y (by have := notFreeSq hz; omega)).repeated hu
    exact (B.move h x z (by have := notFreeSq hy; omega)).repeated hu
  exact (B.move h y z (by have := notFreeSq hx; omega)).repeated hu

theorem unitCase (B : Trapped h x y z) (hu : h%3 ≠ 0) : False := by
  by_cases e : 0 < x^2+y^2+z^2
  · obtain ⟨a,b,c,ra,eq⟩ := nonzeroTriple x y z e
    exact (B.move a b c eq).primitiveUnit hu ra
  have eq : (0:ℤ)^2+0^2+0^2=x^2+y^2+z^2 := by
    have := sq_nonneg x
    have := sq_nonneg y
    have := sq_nonneg z
    omega
  exact (B.move 0 0 0 eq).shape (Or.inl hu) 1 0 0 0 (by omega) (by decide +kernel)

end Trapped
end ForbiddenBase
