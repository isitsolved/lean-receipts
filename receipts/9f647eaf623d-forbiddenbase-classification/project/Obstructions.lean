import Std
/- The obstruction side of the classification, without any external libraries. -/
namespace ForbiddenBase

def Avoids (h n : Nat) : Prop :=
  ∃ a b c d : Nat, a ≠ h ∧ b ≠ h ∧ c ≠ h ∧ d ≠ h ∧
    a^2 + b^2 + c^2 + d^2 = n

private theorem squareParity (x : Nat) :
    (x%2 = 0 ∧ x^2%4 = 0) ∨ (x%2 = 1 ∧ x^2%8 = 1) := by
  have h : x = 2*(x/2) ∨ x = 2*(x/2)+1 := by omega
  rcases h with h|h
  · have e : x^2 = 4*(x/2)^2 := by grind
    omega
  have he : (x/2)*(x/2+1)%2 = 0 := by
    rw [Nat.mul_mod]
    have hx : x/2%2 = 0 ∨ x/2%2 = 1 := by omega
    rcases hx with hx|hx
    · rw [hx]; omega
    · rw [hx]; omega
  have e : x^2 = 4*((x/2)*(x/2+1))+1 := by grind
  omega

private theorem firstEven (a b c d : Nat) (h : (a^2+b^2+c^2+d^2)%8 = 0) :
    a%2 = 0 := by
  have ha := squareParity a
  have hb := squareParity b
  have hc := squareParity c
  have hd := squareParity d
  omega

-- For even m, an arbitrary representation of 4*m is an even quadruple.
theorem double_iff (h m : Nat) (hm : m%2 = 0) :
    Avoids (2*h) (4*m) ↔ Avoids h m := by
  constructor
  · rintro ⟨a,b,c,d,fa,fb,fc,fd,he⟩
    have ha : a = 2*(a/2) := by have := firstEven a b c d (by omega); omega
    have hb : b = 2*(b/2) := by have := firstEven b c d a (by omega); omega
    have hc : c = 2*(c/2) := by have := firstEven c d a b (by omega); omega
    have hd : d = 2*(d/2) := by have := firstEven d a b c (by omega); omega
    refine ⟨a/2,b/2,c/2,d/2,by omega,by omega,by omega,by omega,?_⟩
    have hh : a^2+b^2+c^2+d^2 = 4*((a/2)^2+(b/2)^2+(c/2)^2+(d/2)^2) := by grind
    omega
  · rintro ⟨a,b,c,d,fa,fb,fc,fd,he⟩
    exact ⟨2*a,2*b,2*c,2*d,by omega,by omega,by omega,by omega,by grind⟩

theorem scale_iff (h m k : Nat) (hm : m%2 = 0) :
    Avoids (h*2^k) (m*4^k) ↔ Avoids h m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : (m*4^k)%2 = 0 := by rw [Nat.mul_mod, hm]; simp
    rw [show h*2^(k+1) = 2*(h*2^k) by rw [Nat.pow_succ]; grind]
    rw [show m*4^(k+1) = 4*(m*4^k) by rw [Nat.pow_succ]; grind]
    exact (double_iff _ _ he).trans ih

-- Split the four-square test into two small pair-sum lookups.
private theorem byPairs (h n bound : Nat) (bad pairs : List Nat)
    (hsmall : bound < 100)
    (hb : ∀ t ∈ bad, t ≤ bound)
    (hp : ∀ a b : Fin 10, a.val = h ∨ b.val = h ∨ bound < a.val^2+b.val^2 ∨
        a.val^2+b.val^2 ∈ pairs)
    (hc : ∀ x ∈ pairs, ∀ y ∈ pairs, x+y ∉ bad)
    (hn : n ∈ bad) : ¬ Avoids h n := by
  rintro ⟨a,b,c,d,fa,fb,fc,fd,he⟩
  have hnb := hb n hn
  have small : ∀ x : Nat, x^2 ≤ n → x < 10 := by
    intro x hx
    apply Classical.byContradiction
    intro he'
    have hxx := Nat.pow_le_pow_left (show 10 ≤ x by omega) 2
    omega
  have pair : ∀ x y : Nat, x ≠ h → y ≠ h → x^2+y^2 ≤ n → x^2+y^2 ∈ pairs := by
    intro x y fx fy hxy
    have step : x = h ∨ y = h ∨ bound < x^2+y^2 ∨ x^2+y^2 ∈ pairs :=
      hp ⟨x,small x (by omega)⟩ ⟨y,small y (by omega)⟩
    rcases step with ex|ey|e|e
    · exact False.elim (fx ex)
    · exact False.elim (fy ey)
    · omega
    · exact e
  have x := pair a b fa fb (by omega)
  have y := pair c d fc fd (by omega)
  apply hc _ x _ y
  rw [show a^2+b^2+(c^2+d^2)=n by omega]
  exact hn

def blocked1 : List Nat := [1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23, 30, 35, 39, 46, 51, 55]

theorem bad1 (n : Nat) (hn : n ∈ blocked1) : ¬ Avoids 1 n := by
  apply byPairs 1 n 55 blocked1
    [0, 4, 8, 9, 13, 16, 18, 20, 25, 29, 32, 34, 36, 40, 41, 45, 49, 50, 52, 53]
    (by decide) (by decide) _ _ hn
  · decide +kernel
  · decide +kernel

def blocked2 : List Nat := [5, 6, 7, 13, 14, 15, 21, 22, 23, 29, 30, 31]

theorem bad2 (n : Nat) (hn : n ∈ blocked2) : ¬ Avoids 2 n := by
  apply byPairs 2 n 31 blocked2
    [0, 1, 2, 9, 10, 16, 17, 18, 25, 26]
    (by decide) (by decide) _ _ hn
  · decide +kernel
  · decide +kernel

def blocked3 : List Nat := [11, 14, 15, 23, 35, 47, 59, 71, 95]

theorem bad3 (n : Nat) (hn : n ∈ blocked3) : ¬ Avoids 3 n := by
  apply byPairs 3 n 95 blocked3
    [0, 1, 2, 4, 5, 8, 16, 17, 20, 25, 26, 29, 32, 36, 37, 40, 41, 49, 50, 52, 53, 61, 64, 65, 68, 72, 74, 80, 81, 82, 85, 89]
    (by decide) (by decide) _ _ hn
  · decide +kernel
  · decide +kernel

def blocked5 : List Nat := [79]

theorem bad5 (n : Nat) (hn : n ∈ blocked5) : ¬ Avoids 5 n := by
  apply byPairs 5 n 79 blocked5
    [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 32, 36, 37, 40, 45, 49, 50, 52, 53, 58, 64, 65, 68, 72, 73]
    (by decide) (by decide) _ _ hn
  · decide +kernel
  · decide +kernel

def Four (n : Nat) : Prop := ∃ a b c d : Nat, a^2+b^2+c^2+d^2 = n

private theorem sqMod2 (a : Nat) : a^2%2 = a%2 := by
  have p := squareParity a
  omega

private theorem absSq (x : Int) : (x.natAbs:Int)^2 = x^2 := by
  rcases Int.natAbs_eq x with h|h <;> grind

-- A Hadamard matrix produces four odd integers when the input norm is odd.
theorem hadamard (h m : Nat) (ho : m%2 = 1) (rep : Four m) : Avoids (2*h) (4*m) := by
  obtain ⟨a,b,c,d,he⟩ := rep
  have hp : (a+b+c+d)%2 = 1 := by
    have ha := sqMod2 a
    have hb := sqMod2 b
    have hc := sqMod2 c
    have hd := sqMod2 d
    omega
  let x : Int := (a:Int)+b+c+d
  let y : Int := (a:Int)+b-c-d
  let z : Int := (a:Int)-b+c-d
  let w : Int := (a:Int)-b-c+d
  refine ⟨x.natAbs,y.natAbs,z.natAbs,w.natAbs,by omega,by omega,by omega,by omega,?_⟩
  have hcast : (a:Int)^2+(b:Int)^2+(c:Int)^2+(d:Int)^2 = m := by
    rw [← he]
    simp only [Int.natCast_add, Int.natCast_pow]
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add, Int.natCast_pow, Int.natCast_mul, absSq]
  rw [← hcast]
  change x^2+y^2+z^2+w^2 = 4*((a:Int)^2+(b:Int)^2+(c:Int)^2+(d:Int)^2)
  unfold x y z w
  grind

theorem quadruple_iff (h m : Nat) (rep : Four m) :
    Avoids h (4*m) ↔ h%2 = 1 ∨ m%2 = 1 ∨ Avoids (h/2) m := by
  by_cases hodd : h%2 = 1
  · have good : Avoids h (4*m) := by
      obtain ⟨a,b,c,d,he⟩ := rep
      exact ⟨2*a,2*b,2*c,2*d,by omega,by omega,by omega,by omega,by grind⟩
    exact ⟨fun _ => Or.inl hodd, fun _ => good⟩
  have h2 : h = 2*(h/2) := by omega
  by_cases modd : m%2 = 1
  · exact ⟨fun _ => Or.inr (Or.inl modd), fun _ => by rw [h2]; exact hadamard _ m modd rep⟩
  have equiv : Avoids h (4*m) ↔ Avoids (h/2) m := by
    have e := double_iff (h/2) m (by omega)
    rw [← h2] at e
    exact e
  constructor
  · exact fun w => Or.inr (Or.inr (equiv.mp w))
  · rintro (ht|mt|g)
    · exact False.elim (hodd ht)
    · exact False.elim (modd mt)
    · exact equiv.mpr g

def Base (h n : Nat) : Prop :=
  (h = 1 ∧ n ∈ blocked1) ∨ (h = 2 ∧ n ∈ blocked2) ∨
  (h = 3 ∧ n ∈ blocked3) ∨ (h = 5 ∧ n ∈ blocked5)

def Obstruction (h n : Nat) : Prop :=
  Base h n ∨ ∃ r m k : Nat, Base r m ∧ m%2 = 0 ∧ h = r*2^k ∧ n = m*4^k

theorem listed_bad (h n : Nat) (ob : Base h n) : ¬ Avoids h n := by
  rcases ob with ⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩
  · exact bad1 n b
  · exact bad2 n b
  · exact bad3 n b
  · exact bad5 n b

-- Every claimed obstruction is genuine. This theorem has no extra hypotheses.
theorem obstruction (h n : Nat) (ob : Obstruction h n) : ¬ Avoids h n := by
  rcases ob with ob|⟨r,m,k,hb,hm,rfl,rfl⟩
  · exact listed_bad h n ob
  · exact fun w => listed_bad r m hb ((scale_iff r m k hm).mp w)

private theorem scaleObstruction (h n : Nat) (hn : n%2 = 0) (o : Obstruction h n) :
    Obstruction (2*h) (4*n) := by
  apply Or.inr
  rcases o with b|⟨r,m,k,hb,hm,rfl,rfl⟩
  · exact ⟨h,n,1,b,hn,by grind,by grind⟩
  · exact ⟨r,m,k+1,hb,hm,by rw [Nat.pow_succ]; grind,by rw [Nat.pow_succ]; grind⟩

-- Classification.lean supplies the primitive case required by this reduction.
theorem reduction (lagrange : ∀ n : Nat, Four n)
    (primitive : ∀ h n : Nat, 0 < h → n%4 ≠ 0 → ¬ Base h n → Avoids h n)
    (h n : Nat) (hh : 0 < h) : ¬ Avoids h n ↔ Obstruction h n := by
  refine ⟨?_,obstruction h n⟩
  induction n using Nat.strongRecOn generalizing h with
  | ind n ih =>
    intro no
    by_cases hn : n = 0
    · subst n
      exact False.elim (no ⟨0,0,0,0,by omega,by omega,by omega,by omega,rfl⟩)
    by_cases h4 : n%4 = 0
    · let m := n/4
      have hm : n = 4*m := by omega
      have e := quadruple_iff h m (lagrange m)
      rw [← hm] at e
      have noth : h%2 ≠ 1 := fun x => no (e.mpr (Or.inl x))
      have notm : m%2 ≠ 1 := fun x => no (e.mpr (Or.inr (Or.inl x)))
      have bad : ¬ Avoids (h/2) m := fun x => no (e.mpr (Or.inr (Or.inr x)))
      have o := ih m (by omega) (h/2) (by omega) bad
      have scaled := scaleObstruction (h/2) m (by omega) o
      rw [← hm, ← show h = 2*(h/2) by omega] at scaled
      exact scaled
    · apply Or.inl
      apply Classical.byContradiction
      exact fun hb => no (primitive h n hh h4 hb)

theorem extreme1 : ¬ Avoids 1 55 := bad1 55 (by decide)

theorem powers_two (k : Nat) : ¬ Avoids (2^k) (46*4^k) := by
  apply obstruction
  exact Or.inr ⟨1,46,k,Or.inl ⟨rfl,by decide⟩,by decide,by simp,rfl⟩

theorem three_powers_two (k : Nat) : ¬ Avoids (3*2^k) (14*4^k) := by
  apply obstruction
  exact Or.inr ⟨3,14,k,Or.inr (Or.inr (Or.inl ⟨rfl,by decide⟩)),by decide,rfl,rfl⟩

theorem five : ¬ Avoids 5 79 := bad5 79 (by decide)

#print axioms obstruction
#print axioms reduction
#print axioms powers_two
#print axioms three_powers_two
#print axioms five
end ForbiddenBase
