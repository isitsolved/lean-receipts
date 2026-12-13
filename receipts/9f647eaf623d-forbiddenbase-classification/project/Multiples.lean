import Geometry
import ThreeCases

/- The forbidden base h is divisible by 3. On two unit coordinates x,y, arrange
   x+y divisible by 3. Failure for both signs gives one of seven signed pairs.
   The last coordinate is then controlled by reflecting the triple (x,y,z). -/
namespace ForbiddenBase

private theorem sq3 (t : ℤ) : (t%3=0 ∧ t^2%3=0) ∨ (t%3≠0 ∧ t^2%3=1) := by
  rw [pow_two,Int.mul_emod]
  have : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  rcases this with e|e|e <;> rw [e] <;> decide

private theorem signedPair {x y : ℤ} (rx : x%3≠0) (ry : y%3≠0) :
    ∃ b : ℤ, (x+b)%3=0 ∧ (b=y ∨ b= -y) ∧ b^2=y^2 := by
  by_cases e : (x+y)%3=0
  · exact ⟨y,e,Or.inl rfl,rfl⟩
  exact ⟨-y,by by_cases e1 : x%3=1 <;> by_cases e2 : y%3=1 <;> omega,Or.inr rfl,by ring⟩

private theorem unsigned {x : ℤ} (r : x%3≠0) : (x.natAbs:ℤ)%3 ≠ 0 := by
  rcases Int.natAbs_eq x with e|e <;> rw [e] <;> omega

private theorem clipFail {h x : ℤ} (f : ¬ Free h x) : Clip h (3*x) := by
  unfold Free at f
  unfold Clip
  omega

namespace Trapped
variable {h x y z : ℤ}

private theorem locks (B : Trapped h x y z) (h3 : h%3=0) (r : (x+y)%3=0)
    (hz : Free h z) : Jam h x y ∧ Jam h (-x) (-y) := by
  exact ⟨B.lock hz (by omega),(B.move (-x) (-y) z (by ring)).lock hz (by omega)⟩

private theorem smallEntry (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (hz : Free h z) : Clip h (3*x) := by
  obtain ⟨b,r,_,e⟩ := signedPair rx ry
  have p := (B.move x b z (by omega)).locks h3 r hz
  exact tiny B.pos p.1 p.2

-- With two units, a triple either contains a forbidden entry or contains a
-- unit whose size is on the short list. Both alternatives give a Clip value.
private theorem hasSmall (B : Trapped h x y z) (h3 : h%3=0) (r : (x^2+y^2+z^2)%3=2) :
    Clip h (3*x) ∨ Clip h (3*y) ∨ Clip h (3*z) := by
  by_cases fx : Free h x
  · by_cases fy : Free h y
    · by_cases fz : Free h z
      · have a := sq3 x
        have b := sq3 y
        have c := sq3 z
        by_cases u : x%3=0
        · exact Or.inr (Or.inl ((B.move y z x (by ring)).smallEntry h3 (by omega) (by omega) fx))
        by_cases v : y%3=0
        · exact Or.inl ((B.move x z y (by ring)).smallEntry h3 u (by omega) fy)
        exact Or.inl (B.smallEntry h3 u v fz)
      · exact Or.inr (Or.inr (clipFail fz))
    · exact Or.inr (Or.inl (clipFail fy))
  · exact Or.inl (clipFail fx)

private theorem band (B : Trapped h x y z) (h3 : h%3=0)
    (r : (x^2+y^2+z^2)%3=2) (rs : (x+y+z)%3=0) : Band h x y z := by
  let t := (x+y+z)/3
  have e : x+y+z=3*t := by omega
  have eq := tripleNorm e
  have q := (B.move (2*t-x) (2*t-y) (2*t-z) eq).hasSmall h3 (by omega)
  unfold Band
  rwa [show 2*y+2*z-x=3*(2*t-x) by omega,
    show 2*x+2*z-y=3*(2*t-y) by omega,show 2*x+2*y-z=3*(2*t-z) by omega]

private theorem twoOrdered (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (rz : z%3=0) (hz : Free h z)
    (x0 : 0≤x) (xy : x≤y) (z0 : 0≤z) : False := by
  obtain ⟨b,r,bs,e⟩ := signedPair rx ry
  have C := B.move x b z (by omega)
  have p := C.locks h3 r hz
  have q := opposite B.pos x0 (by omega) p.1 p.2
  have m : (x^2+b^2+z^2)%3=2 := by
    have a := sq3 x
    have b' := sq3 y
    have c := sq3 z
    omega
  exact C.twoReduced B.pos rx z0 q (C.band h3 m (by omega))

private theorem twoSafe (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (rz : z%3=0) (hz : Free h z) : False := by
  let a : ℤ := x.natAbs
  let b : ℤ := y.natAbs
  let c : ℤ := z.natAbs
  have C := B.move a b c (by simp [a,b,c])
  have rc : c%3=0 := by unfold c; rcases Int.natAbs_eq z with e|e <;> rw [e] <;> omega
  have fc : Free h c := by unfold Free at *; omega
  by_cases ab : a≤b
  · exact C.twoOrdered h3 (unsigned rx) (unsigned ry) rc fc (by omega) ab (by omega)
  exact (C.move b a c (by ring)).twoOrdered h3 (unsigned ry) (unsigned rx) rc fc
    (by omega) (by omega) (by omega)

private theorem twoSafeByNorm (B : Trapped h x y z) (h3 : h%3=0)
    (rx : Free h x) (ry : Free h y) (rz : Free h z) (r : (x^2+y^2+z^2)%3=2) : False := by
  have a := sq3 x
  have b := sq3 y
  have c := sq3 z
  by_cases u : x%3=0
  · exact (B.move y z x (by ring)).twoSafe h3 (by omega) (by omega) u rx
  by_cases v : y%3=0
  · exact (B.move x z y (by ring)).twoSafe h3 u (by omega) v ry
  exact B.twoSafe h3 u v (by omega) rz

-- Reflect one of two equal forbidden bases with the two units. A successful
-- reflection produces the one-forbidden-entry case just settled.
private theorem twinLock (B : Trapped h x y h) (h3 : h%3=0)
    (_rx : x%3≠0) (ry : y%3≠0) (r : (x+y)%3=0) : Jam h x y := by
  by_contra bad
  let t := (h+x+y)/3
  have et : h+x+y=3*t := by omega
  have e := tripleNorm et
  have C := B.move (2*t-h) (2*t-x) (2*t-y) (by omega)
  have m : ((2*t-h)^2+(2*t-x)^2+(2*t-y)^2)%3=2 := by
    have a := sq3 x
    have b := sq3 y
    have c := sq3 h
    omega
  unfold Jam at bad
  exact C.twoSafeByNorm h3 (by unfold Free; omega) (by unfold Free; omega)
    (by unfold Free; omega) m

private theorem twinOrdered (B : Trapped h x y h) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (x0 : 0≤x) (xy : x≤y) : False := by
  obtain ⟨b,r,bs,e⟩ := signedPair rx ry
  have C := B.move x b h (by omega)
  have p := C.twinLock h3 rx (by omega) r
  have q := (C.move (-x) (-b) h (by ring)).twinLock h3 (by omega) (by omega) (by omega)
  exact C.repeatedReduced rx (opposite B.pos x0 (by omega) p q)

private theorem twin (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (fz : ¬ Free h z) : False := by
  let a : ℤ := x.natAbs
  let b : ℤ := y.natAbs
  have C := B.move a b h (by simp [a,b,notFreeSq fz])
  by_cases ab : a≤b
  · exact C.twinOrdered h3 (unsigned rx) (unsigned ry) (by omega) ab
  exact (C.move b a h (by ring)).twinOrdered h3 (unsigned ry) (unsigned rx) (by omega) (by omega)

private theorem positivePair (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (rz : z%3≠0) (x0 : 0≤x) (xy : x≤y) : PosPair h x y := by
  obtain ⟨b,r,bs,e⟩ := signedPair rx ry
  have hz : Free h z := by unfold Free; omega
  have p := (B.move x b z (by omega)).locks h3 r hz
  have q := (opposite B.pos x0 (by omega) p.1 p.2).positive B.pos
  rwa [show (b.natAbs:ℤ)=y by omega] at q

private theorem threeSafe (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) (rz : z%3≠0) : False := by
  obtain ⟨a,b,c,ab,bc,ha,hb,hc,e⟩ :=
    sortTriple (fun w => w%3≠0 ∧ 0≤w) x.natAbs y.natAbs z.natAbs
      ⟨unsigned rx,by omega⟩ ⟨unsigned ry,by omega⟩ ⟨unsigned rz,by omega⟩
  have C := B.move a b c (by simpa using e)
  have p := C.positivePair h3 ha.1 hb.1 hc.1 ha.2 ab
  have q := (C.move a c b (by ring)).positivePair h3 ha.1 hc.1 hb.1 ha.2 (le_trans ab bc)
  have r := (C.move b c a (by ring)).positivePair h3 hb.1 hc.1 ha.1 hb.2 bc
  exact C.threeReduced B.pos ha.1 p q r

private theorem atLeastTwo (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3≠0) : False := by
  by_cases rz : z%3=0
  · by_cases fz : Free h z
    · exact B.twoSafe h3 rx ry rz fz
    exact B.twin h3 rx ry fz
  exact B.threeSafe h3 rx ry rz

private theorem threeMultiples (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3=0) (ry : y%3=0) (hz : Free h z) : False := by
  have p : 0 < h^2+x^2+y^2 := by
    have := sq_pos_of_pos B.pos
    have := sq_nonneg x
    have := sq_nonneg y
    omega
  have m : (h^2+x^2+y^2)%3=0 := by
    have a := sq3 h
    have b := sq3 x
    have c := sq3 y
    omega
  obtain ⟨a,b,c,ra,rb,rc,e⟩ := goodTriple h x y p m
  exact Bad.block B a b c z (by unfold Free; omega) (by unfold Free; omega)
    (by unfold Free; omega) hz (by omega)

private theorem lone (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3≠0) (ry : y%3=0) (rz : z%3=0) : False := by
  exact (B.move y z x (by ring)).threeMultiples h3 ry rz (by unfold Free; omega)

private theorem noUnits (B : Trapped h x y z) (h3 : h%3=0)
    (rx : x%3=0) (ry : y%3=0) (rz : z%3=0) : False := by
  by_cases fx : Free h x
  · exact (B.move y z x (by ring)).threeMultiples h3 ry rz fx
  by_cases fy : Free h y
  · exact (B.move x z y (by ring)).threeMultiples h3 rx rz fy
  by_cases fz : Free h z
  · exact B.threeMultiples h3 rx ry fz
  have := B.pos
  refine Bad.block B (2*h) 0 0 0 (by unfold Free; omega) (by unfold Free; omega)
    (by unfold Free; omega) (by unfold Free; omega) ?_
  rw [notFreeSq fx,notFreeSq fy,notFreeSq fz]
  ring

theorem divThree (B : Trapped h x y z) (h3 : h%3=0) : False := by
  by_cases rx : x%3=0
  · by_cases ry : y%3=0
    · by_cases rz : z%3=0
      · exact B.noUnits h3 rx ry rz
      · exact (B.move z x y (by ring)).lone h3 rz rx ry
    by_cases rz : z%3=0
    · exact (B.move y z x (by ring)).lone h3 ry rz rx
    · exact (B.move y z x (by ring)).atLeastTwo h3 ry rz
  by_cases ry : y%3=0
  · by_cases rz : z%3=0
    · exact B.lone h3 rx ry rz
    · exact (B.move x z y (by ring)).atLeastTwo h3 rx rz
  exact B.atLeastTwo h3 rx ry

end Trapped
end ForbiddenBase
