import CapAtomAD101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1600000

abbrev XYZ := Fin 3

/-- y,z monomials; then x,y,z monomials.  Each exponent vector occurs once. -/
def yz : Nat → List (List XYZ)
  | 0 => [[]]
  | n+1 => (yz n).map (fun s => 1::s) ++ [List.replicate (n+1) 2]
def xyz : Nat → List (List XYZ)
  | 0 => [[]]
  | n+1 => (xyz n).map (fun s => 0::s) ++ yz (n+1)

theorem yz_length (d : Nat) : (yz d).length = d+1 := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [yz,List.length_append,List.length_map,ih]; rfl

theorem xyz_length (d : Nat) : 2*(xyz d).length = (d+1)*(d+2) := by
  induction d with
  | zero => rfl
  | succ n ih =>
    rw [xyz,List.length_append,List.length_map,yz_length,Nat.mul_add,ih]
    grind

theorem yz_data (d : Nat) {s : List XYZ} (hs : s ∈ yz d) : s.length = d ∧ 0 ∉ s := by
  induction d generalizing s with
  | zero => simp [yz] at hs; simp [hs]
  | succ n ih =>
    rw [yz,List.mem_append] at hs
    rcases hs with hm|hm
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      obtain ⟨hl,hz⟩ := ih ht
      simp [hl,hz]
    · obtain rfl := List.mem_singleton.mp hm
      simp [List.mem_replicate]

theorem xyz_data (d : Nat) {s : List XYZ} (hs : s ∈ xyz d) : s.length = d := by
  induction d generalizing s with
  | zero => simp [xyz] at hs; simp [hs]
  | succ n ih =>
    rw [xyz,List.mem_append] at hs
    rcases hs with hm|hm
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
      rw [List.length_cons,ih ht]
    · exact (yz_data _ hm).1

theorem yz_distinct (d : Nat) : (yz d).Pairwise (fun s t => ¬s.Perm t) := by
  induction d with
  | zero => simp [yz]
  | succ n ih =>
    rw [yz,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,by simp,?_⟩
    · simpa only [List.perm_cons] using ih
    · intro s hs t ht hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      obtain rfl := List.mem_singleton.mp ht
      have h := hp.mem_iff.mp (show (1:XYZ) ∈ 1::u by simp)
      simp [List.mem_replicate] at h

theorem xyz_distinct (d : Nat) : (xyz d).Pairwise (fun s t => ¬s.Perm t) := by
  induction d with
  | zero => simp [xyz]
  | succ n ih =>
    rw [xyz,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,yz_distinct _,?_⟩
    · simpa only [List.perm_cons] using ih
    · intro s hs t ht hp
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      exact (yz_data _ ht).2 (hp.mem_iff.mp (by simp))

theorem yz_all (d : Nat) (s : List XYZ) (hl : s.length = d) (hz : 0 ∉ s) :
    ∃ t ∈ yz d, t.Perm s := by
  induction d generalizing s with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero hl
    subst s
    exact ⟨[],by simp [yz],List.Perm.refl _⟩
  | succ d ih =>
    by_cases h : 1 ∈ s
    · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
      have h₀ : 0 ∉ u++v := by simp at hz ⊢; grind
      have h₁ : (u++v).length = d := by
        simp only [List.length_append,List.length_cons] at hl ⊢; omega
      obtain ⟨t,ht,hp⟩ := ih _ h₁ h₀
      exact ⟨1::t,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t,ht,rfl⟩)),
        (hp.cons _).trans List.perm_middle.symm⟩
    · have he : s = List.replicate (d+1) 2 := by
        refine List.eq_replicate_iff.mpr ⟨hl,?_⟩
        intro i hi
        have h₁ : i ≠ 1 := by intro e; subst i; exact h hi
        have h₂ : i ≠ 0 := by intro e; subst i; exact hz hi
        exact (show ∀ i : XYZ, i ≠ 1 → i ≠ 0 → i = 2 by decide) i h₁ h₂
      subst s
      exact ⟨_,List.mem_append.mpr (Or.inr (by simp)),List.Perm.refl _⟩

theorem xyz_all (d : Nat) (s : List XYZ) (hl : s.length = d) :
    ∃ t ∈ xyz d, t.Perm s := by
  induction d generalizing s with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero hl
    subst s
    exact ⟨[],by simp [xyz],List.Perm.refl _⟩
  | succ d ih =>
    by_cases h : 0 ∈ s
    · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
      have h₁ : (u++v).length = d := by
        simp only [List.length_append,List.length_cons] at hl ⊢; omega
      obtain ⟨t,ht,hp⟩ := ih _ h₁
      exact ⟨0::t,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨t,ht,rfl⟩)),
        (hp.cons _).trans List.perm_middle.symm⟩
    · obtain ⟨t,ht,hp⟩ := yz_all _ _ hl h
      exact ⟨t,List.mem_append.mpr (Or.inr ht),hp⟩

def plane : Tower XYZ := fun d => {
  cols := List.range (xyz d).length
  nd := List.nodup_range
  mon := fun i => ((xyz d)[i]?).getD []
  degree := by
    intro i hi
    have h := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem h]
    exact xyz_data d (List.getElem_mem h)
}

theorem plane_full (d : Nat) (s : List XYZ) (hl : s.length = d) :
    ∃ i ∈ (plane d).cols, ((plane d).mon i).Perm s := by
  obtain ⟨t,ht,hp⟩ := xyz_all _ s hl
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  simp only [plane,List.getElem?_eq_getElem hi,Option.getD_some,he]
  exact hp

theorem plane_unique (d : Nat) (i j : Nat) (hi : i ∈ (plane d).cols) (hj : j ∈ (plane d).cols)
    (hp : ((plane d).mon i).Perm ((plane d).mon j)) : i = j := by
  have h₁ : i < (xyz d).length := List.mem_range.mp hi
  have h₂ : j < (xyz d).length := List.mem_range.mp hj
  simp only [plane,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.getD_some] at hp
  have hr := List.pairwise_iff_getElem.mp (xyz_distinct d)
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (hr i j h₁ h₂ h hp)
  · exact h
  · exact False.elim (hr j i h₂ h₁ h hp.symm)

theorem plane_rich (d : Nat) (hd : 0 < d) : Rich (plane d) := by
  refine ⟨hd,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hp⟩ := plane_full d (List.replicate d x) (List.length_replicate)
    exact ⟨i,hi,List.eq_replicate_iff.mpr ⟨(plane d).degree _ hi,
      fun _ hm => (List.mem_replicate.mp (hp.mem_iff.mp hm)).2⟩⟩
  · intro x y
    exact plane_full d (y::List.replicate (d-1) x) (by simp; omega)

theorem plane_count (d : Nat) : 2*(plane d).cols.length = (d+1)*(d+2) := by
  simp only [plane,List.length_range,xyz_length]
theorem plane_mono {d D : Nat} (hd : d ≤ D) : (plane d).cols.length ≤ (plane D).cols.length := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [plane_count,plane_count]
  exact Nat.mul_le_mul (by omega) (by omega)


variable {F α ω : Type} [Field F] [IsCharP F 0]
  {V : List α} {X : α → XYZ → F} {P : List ω} {v : ω → Place F}
  {h : ω → α → Int} {G : ω → α → α → Nat} {H D : Nat}

/-- Explicit ternary homogeneous table; D is the only degree parameter.
The curve and place bounds are conditions on the *same* original records. -/
theorem plane_AD (p : Points V X P v h G H) {E : List (Quad α)} {mode : Mode}
    (M N : Nat) (hD : 2 ≤ D) (ht : 336*M*N ≤ D)
    (hn : D^10 ≤ V.length) (nv : V.Nodup) (ne : E.Nodup)
    (properE : ∀ e ∈ E, proper e)
    (vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V)
    (unique : ∀ e ∈ E, ∀ e' ∈ E, ∀ pair ∈ edges e, pair ∈ edges e' → e = e')
    (dense : V.length^2 ≤ M * E.length)
    (curve : ∀ j : Atom V X plane D, pop E (doubleZero (zeros X j.1)) ≤ V.length^2 / D^5)
    (support : ∀ w ∈ P, pop E (fun e => 0 < cost mode (G w) e) ≤ V.length^2 / D^21) :
    N * totalCost mode P G E ≤ E.length * H := by
  let k := (plane D).cols.length - 2
  have hlo : 2 ≤ (plane D).cols.length :=
    Nat.le_trans (show 2 ≤ (plane 2).cols.length by decide) (plane_mono hD)
  have htab : (plane D).cols.length = k+2 := by unfold k; omega
  have hm := plane_count D
  rw [htab] at hm
  exact atom_AD p plane htab (fun d hd _ => plane_rich d hd)
    (fun _ _ hc => by rw [←htab]; exact plane_mono hc) M N hD ht hm hn nv ne properE
    vertices unique dense curve support

end
end CapVal101
#print axioms CapVal101.plane_AD
#print axioms CapVal101.plane_unique
#print axioms CapVal101.plane_full
