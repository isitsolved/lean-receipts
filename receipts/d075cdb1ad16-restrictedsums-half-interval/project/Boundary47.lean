import Std.Tactic

/- The boundary case for the same subset-sum problem.
   The three goal definitions follow TargetSums/Basic.lean, commit
   c3d12a36a8c5b46f53b29ef90c73b37d41d4b0cc. -/
namespace TargetSums
def Represented (n : Nat) {r : Nat} (c : Nat → Fin r) : Prop :=
  ∃ (k : Fin r) (xs : List Nat), xs.Pairwise (· < ·) ∧
    (∀ x ∈ xs, 0 < x ∧ x < n ∧ c x = k) ∧ xs.sum = n

def Avoidable (n r : Nat) : Prop := ∃ c : Nat → Fin r, ¬ Represented n c
def Exact (n r : Nat) : Prop := Avoidable n r ∧ ∀ j < r, ¬ Avoidable n j
end TargetSums
abbrev TargetSums.exact47.Statement : Prop := TargetSums.Exact 47 3

namespace Boundary47
set_option Elab.async false

def colour (x : Nat) : Fin 3 :=
  if x % 2 = 0 then 0 else if x < 15 then 1 else 2

/- The last d elements of [1,46]. The least possible entry at step d+1
   is 46-d. Its shifted contribution uses only the previous bitset. -/
def bits (q : Fin 3) : Nat → Nat
  | 0 => 1
  | d+1 => bits q d ||| (if colour (46-d) = q then bits q d <<< (46-d) else 0)

theorem hit (q : Fin 3) (d : Nat) (hd : d ≤ 46) (xs : List Nat)
    (ordered : xs.Pairwise (· < ·))
    (good : ∀ v ∈ xs, 47 - d ≤ v ∧ v < 47 ∧ colour v = q) :
    (bits q d).testBit xs.sum = true := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => rw [bits, List.sum_nil]; decide
    | cons a xs =>
      have := good a (by simp)
      omega
  | succ d ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true]
    have prev := ih (by omega)
    cases xs with
    | nil => exact Or.inl (prev [] (by simp) (by simp))
    | cons a xs =>
      have ha := good a (by simp)
      obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ordered
      have rest : ∀ v ∈ xs, 47-d ≤ v ∧ v < 47 ∧ colour v = q := by
        intro v hv
        obtain ⟨_,hi,eq⟩ := good v (List.mem_cons_of_mem _ hv)
        have := lt v hv
        exact ⟨by omega, hi, eq⟩
      by_cases eq : a = 46-d
      · right
        subst a
        rw [ite_eq_left ha.2.2, Nat.testBit_shiftLeft, Bool.and_eq_true, List.sum_cons,
          Nat.add_sub_cancel_left]
        exact ⟨by simp, prev xs tail rest⟩
      · left
        apply prev _ (List.pairwise_cons.mpr ⟨lt,tail⟩)
        intro v hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact ⟨by omega, ha.2⟩
        · exact rest v h

theorem upper : TargetSums.Avoidable 47 3 := by
  refine ⟨colour, ?_⟩
  rintro ⟨q,xs,ord,inside,total⟩
  have h := hit q 46 (by decide) xs ord (by
    intro x hx
    have g := inside x hx
    exact ⟨by omega, g.2⟩)
  have absent : ∀ i : Fin 3, (bits i 46).testBit 47 = false := by decide +kernel
  rw [total, absent] at h
  contradiction

/- In an avoiding two-colouring, equal colours at a and b force that
   same colour at a+b when a<b and a+b≤23. The complement 47-a-b
   rules out both alternatives to this equality. -/
theorem lower {r : Nat} (hr : r ≤ 2) : ¬ TargetSums.Avoidable 47 r := by
  rintro ⟨f,no⟩
  have triple (x y z : Nat) (hx : 0 < x) (xy : x < y) (yz : y < z)
      (sum : x+y+z = 47) (e : f x = f y) (g : f x = f z) : False := by
    apply no
    refine ⟨f x,[x,y,z], by simp; omega, ?_, by simp; omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨hx,by omega,rfl⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨by omega,by omega,e.symm⟩
    have := List.mem_singleton.mp hw
    subst w
    exact ⟨by omega,by omega,g.symm⟩
  have grow (a b : Nat) (pos : 0 < a) (lt : a < b) (sm : a+b ≤ 23)
      (eq : f a = f b) : f a = f (a+b) := by
    let z := 47-(a+b)
    have eqz : a+b+z=47 := by unfold z; omega
    have far : a+b < z := by omega
    have d₁ : f a ≠ f z := triple a b z pos lt (by omega) eqz eq
    have d₂ : f (a+b) ≠ f z := by
      intro h
      apply no
      refine ⟨f z,[a+b,z], by simp [far], ?_, by simp [eqz]⟩
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by omega,by omega,h⟩
      · exact ⟨by omega,by omega,rfl⟩
    apply Fin.ext
    have u := mt (@Fin.ext r (f a) (f z)) d₁
    have v := mt (@Fin.ext r (f (a+b)) (f z)) d₂
    omega
  have prog (a b : Nat) (pos : 0 < a) (lt : a < b) (eq : f a = f b)
      (t : Nat) (sm : b+t*a ≤ 23) : f a = f (b+t*a) := by
    induction t with
    | zero => simpa
    | succ t ih =>
      rw [Nat.succ_mul] at sm ⊢
      have h := grow a (b+t*a) pos (by omega) (by omega) (ih (by omega))
      rw [show b+(t*a+a) = a+(b+t*a) by omega]
      exact h
  by_cases e : f 1 = f 2
  · have m := prog 1 2 (by decide) (by decide) e
    exact triple 2 22 23 (by decide) (by decide) (by decide) (by decide)
      (e.symm.trans (m 20 (by decide))) (e.symm.trans (m 21 (by decide)))
  by_cases g : f 1 = f 3
  · have m := prog 1 3 (by decide) (by decide) g
    exact triple 3 21 23 (by decide) (by decide) (by decide) (by decide)
      (g.symm.trans (m 18 (by decide))) (g.symm.trans (m 20 (by decide)))
  have h : f 2 = f 3 := by
    apply Fin.ext
    have u := mt (@Fin.ext r (f 1) (f 2)) e
    have v := mt (@Fin.ext r (f 1) (f 3)) g
    omega
  have m := prog 2 3 (by decide) (by decide) h
  exact triple 3 21 23 (by decide) (by decide) (by decide) (by decide)
    (h.symm.trans (m 9 (by decide))) (h.symm.trans (m 10 (by decide)))

end Boundary47

theorem TargetSums.exact47 : TargetSums.exact47.Statement :=
  ⟨Boundary47.upper, fun _ h => Boundary47.lower (by omega)⟩

#print axioms TargetSums.exact47

/- The following is a reduction, not a Lean proof of the 1,078 finite cases.
   Its two hypotheses make the boundary between the finite computation
   and the published large-number theorem precise. -/
abbrev TargetSums.after47.Statement : Prop :=
  ∀ n : Nat, 48 ≤ n → ¬ TargetSums.Avoidable n 3

namespace Boundary47
set_option Elab.async false

def Direct (m : Nat) : Prop := ¬ ∃ k : Nat, 48 ≤ k ∧ k < m ∧ k ∣ m

theorem scale {m n : Nat} (pos : 0 < n) (div : m ∣ n)
    (h : ¬ TargetSums.Avoidable m 3) : ¬ TargetSums.Avoidable n 3 := by
  obtain ⟨d,rfl⟩ := div
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with e | e
    · simp [e] at pos
    · exact e
  rintro ⟨f,no⟩
  apply h
  refine ⟨fun x => f (x*d), ?_⟩
  rintro ⟨q,xs,ordered,good,sum⟩
  apply no
  refine ⟨q,xs.map (· * d), List.pairwise_map.mpr ?_, ?_, ?_⟩
  · exact ordered.imp (fun e => Nat.mul_lt_mul_of_pos_right e hd)
  · intro y member
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    have info := good x hx
    exact ⟨Nat.mul_pos info.1 hd,Nat.mul_lt_mul_of_pos_right info.2.1 hd,info.2.2⟩
  · have mapped (l : List Nat) : (l.map (· * d)).sum = l.sum*d := by
      induction l with
      | nil => simp
      | cons x xs ih => simp [ih,Nat.add_mul]
    rw [mapped, sum]

theorem combine
    (finite : ∀ n, 48 ≤ n → n < 7580 → Direct n → ¬ TargetSums.Avoidable n 3)
    (tail : ∀ n, 7580 ≤ n → ¬ TargetSums.Avoidable n 3) :
    TargetSums.after47.Statement := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro lo
    by_cases large : 7580 ≤ n
    · exact tail n large
    by_cases need : Direct n
    · exact finite n lo (by omega) need
    unfold Direct at need
    obtain ⟨k,hk,lt,div⟩ := Classical.not_not.mp need
    exact scale (by omega) div (ih k lt hk)

end Boundary47

#print axioms Boundary47.combine
