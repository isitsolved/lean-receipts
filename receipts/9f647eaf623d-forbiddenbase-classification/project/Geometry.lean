import Scale

/- Orthogonal moves on signed triples. The descent lemma works for every
   nonzero ternary sum, even when all given entries are multiples of three. -/
namespace ForbiddenBase

theorem Trapped.move {h x y z : ℤ} (B : Trapped h x y z) (u v w : ℤ)
    (e : u^2+v^2+w^2=x^2+y^2+z^2) : Trapped h u v w := by
  unfold Trapped at *
  rwa [show h^2+u^2+v^2+w^2=h^2+x^2+y^2+z^2 by omega]

theorem Trapped.pos {h x y z : ℤ} (B : Trapped h x y z) : 0 < h := Bad.pos B

theorem Free.neg {h x : ℤ} (hx : Free h x) : Free h (-x) := by unfold Free at *; omega

theorem tripleNorm {a b c t : ℤ} (ht : a+b+c=3*t) :
    (2*t-a)^2+(2*t-b)^2+(2*t-c)^2 = a^2+b^2+c^2 := by
  grind

theorem Trapped.lock {h x y z : ℤ} (B : Trapped h x y z)
    (hz : Free h z) (hs : (h+x+y)%3=0) : Jam h x y := by
  by_contra bad
  let t := (h+x+y)/3
  have ht : h+x+y=3*t := by omega
  unfold Jam at bad
  refine Bad.block B (2*t-h) (2*t-x) (2*t-y) z ?_ ?_ ?_ hz ?_
  · unfold Free; omega
  · unfold Free; omega
  · unfold Free; omega
  · rw [tripleNorm ht]

theorem Trapped.mix {h x y z : ℤ} (B : Trapped h x y z)
    (hz : Free h z) (rx : x%3=h%3) (ry : y%3=0) :
    Jam h (-x) y ∧ Jam h (-x) (-y) := by
  exact ⟨(B.move (-x) y z (by ring)).lock hz (by omega),
    (B.move (-x) (-y) z (by ring)).lock hz (by omega)⟩

theorem sortTriple (P : Int → Prop) (x y z : Int) (hx : P x) (hy : P y) (hz : P z) :
    ∃ a b c : Int, a ≤ b ∧ b ≤ c ∧ P a ∧ P b ∧ P c ∧ a^2+b^2+c^2 = x^2+y^2+z^2 := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact ⟨x,y,z,hxy,hyz,hx,hy,hz,rfl⟩
    by_cases hxz : x ≤ z
    · exact ⟨x,z,y,hxz,by omega,hx,hz,hy,by grind⟩
    · exact ⟨z,x,y,by omega,hxy,hz,hx,hy,by grind⟩
  by_cases hxz : x ≤ z
  · exact ⟨y,x,z,by omega,hxz,hy,hx,hz,by grind⟩
  by_cases hyz : y ≤ z
  · exact ⟨y,z,x,hyz,by omega,hy,hz,hx,by grind⟩
  · exact ⟨z,y,x,by omega,by omega,hz,hy,hx,by grind⟩

private theorem sqNegEq (x : ℤ) : (-x)^2=x^2 := by ring

private theorem liftTriple (x y z : Int) (h : (x+y+z)%3 ≠ 0) :
    ∃ a b c : Int, a%3 ≠ 0 ∧ a^2+b^2+c^2 = 9*(x^2+y^2+z^2) := by
  refine ⟨2*(x+y+z)-3*x, 2*(x+y+z)-3*y, 2*(x+y+z)-3*z, ?_, ?_⟩
  · omega
  · grind

theorem primitiveTriple (n : Nat) (hn : 0 < n) (x y z : Int)
    (he : x^2+y^2+z^2 = n) :
    ∃ a b c : Int, a%3 ≠ 0 ∧ a^2+b^2+c^2 = n := by
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    by_cases hx : x%3 = 0
    · by_cases hy : y%3 = 0
      · by_cases hz : z%3 = 0
        · let u := x/3
          let v := y/3
          let w := z/3
          let m := (u^2+v^2+w^2).toNat
          have hu : x = 3*u := by omega
          have hv : y = 3*v := by omega
          have hw : z = 3*w := by omega
          have hm : u^2+v^2+w^2 = m := by
            have h1 := Int.sq_nonneg u
            have h2 := Int.sq_nonneg v
            have h3 := Int.sq_nonneg w
            omega
          have hnm : (n:Int) = 9*m := by rw [← he, hu, hv, hw, ← hm]; grind
          obtain ⟨a,b,c,ha,habc⟩ := ih m (by omega) (by omega) u v w hm
          rw [hnm, ← habc]
          by_cases ht : (a+b+c)%3 = 0
          · rw [← sqNegEq a]; exact liftTriple (-a) b c (by omega)
          · exact liftTriple a b c ht
        · exact ⟨z,x,y,hz,by rw [← he]; grind⟩
      · exact ⟨y,x,z,hy,by rw [← he]; grind⟩
    · exact ⟨x,y,z,hx,he⟩

theorem nonzeroTriple (x y z : ℤ) (hn : 0 < x^2+y^2+z^2) :
    ∃ a b c : ℤ, a%3 ≠ 0 ∧ a^2+b^2+c^2=x^2+y^2+z^2 := by
  let n := (x^2+y^2+z^2).toNat
  have eq : x^2+y^2+z^2 = (n:ℤ) := by omega
  obtain ⟨a,b,c,ha,e⟩ := primitiveTriple n (by omega) x y z eq
  exact ⟨a,b,c,ha,e.trans eq.symm⟩

theorem goodTriple (x y z : ℤ) (hn : 0 < x^2+y^2+z^2) (hm : (x^2+y^2+z^2)%3=0) :
    ∃ a b c : ℤ, a%3 ≠ 0 ∧ b%3 ≠ 0 ∧ c%3 ≠ 0 ∧ a^2+b^2+c^2=x^2+y^2+z^2 := by
  obtain ⟨a,b,c,ha,e⟩ := nonzeroTriple x y z hn
  have square : ∀ t : ℤ, (t%3=0 ∧ t^2%3=0) ∨ (t%3≠0 ∧ t^2%3=1) := by
    intro t
    rw [pow_two,Int.mul_emod]
    have : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
    rcases this with e|e|e <;> rw [e] <;> decide
  have a1 := square a
  have b1 := square b
  have c1 := square c
  exact ⟨a,b,c,by omega,by omega,by omega,e⟩

theorem signFree {h x : ℤ} (hu : h%3≠0) (hx : Free h x) :
    ∃ u : ℤ, (u%3=h%3 ∨ (u%3=0 ∧ 0≤u)) ∧ Free h u ∧ u^2=x^2 ∧ (u=x ∨ u= -x) := by
  by_cases e : x%3=h%3 ∨ (x%3=0 ∧ 0≤x)
  · exact ⟨x,e,hx,rfl,Or.inl rfl⟩
  exact ⟨-x,by omega,hx.neg,by ring,Or.inr rfl⟩

theorem notFreeSq {h x : ℤ} (hx : ¬ Free h x) : x^2 = h^2 := by
  unfold Free at hx
  have : x=h ∨ x= -h := by omega
  rcases this with rfl|e
  · rfl
  · rw [e]; ring

end ForbiddenBase
