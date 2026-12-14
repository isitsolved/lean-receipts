import Std

/-!
V48. Finite reduction of the j = 3 terminal; no external enumeration.
This module has no dependency on the old project. The adapter supplies
its hypotheses from actual roots. Each key (d,h,g,t) determines k uniquely.
-/
namespace Frankl78.ThreeV48

/-- Literal expansion of ThreeCommonScalar in MasterScalar.lean. -/
def Scalar (k d h g t : Nat) : Prop :=
  k ≤ 38 ∧ 9 ≤ d ∧ 2*d+3 ≤ h ∧ h < 2^d ∧
  (h%2=0 → 2*d+4 ≤ h) ∧ (10 ≤ d → 2*d+8 ≤ h) ∧ 5 ≤ g ∧ h+3+g+t=k+1

/-- Sharpen V14 by one dimension. A two-bit pattern carries at most
four zero rows. With three bits, fifteen rows force at least six zero rows. -/
theorem pattern_gap {d N e v z : Nat}
    (hd : 9 ≤ d) (hv : v ≤ 9) (hn : N = v+z)
    (hc : (N=d+5 ∧ e≤2) ∨ (N=d+6 ∧ e≤3)) (hp : z ≤ 2^e) :
    N = d+6 ∧ e = 3 ∧ 6 ≤ z := by
  have h : 3 ≤ e := by
    apply Classical.byContradiction
    intro hsmall
    have h4 : 2^e ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) (show e≤2 by omega)
    omega
  omega

/-- The two alternatives for the three exceptional rows exhaust the gap.
A low row fixes one bit; three near-full rows leave at most six covered rows. -/
theorem pattern_contradiction {d N e v z : Nat}
    (hd : 9 ≤ d) (hv : v ≤ 9) (hn : N = v+z)
    (hc : (N=d+5 ∧ e≤2) ∨ (N=d+6 ∧ e≤3)) (hp : z ≤ 2^e)
    (hshape : e=3 → z≤4 ∨ v≤6) : False := by
  obtain ⟨hN,he,hz⟩ := pattern_gap hd hv hn hc hp
  have h := hshape he
  rw [he] at hp
  have h8 : z≤8 := hp
  omega

/-- The old scalar entry, including the t≥2 test of the actual terminal,
is equivalent to two bounded simplexes. The relation also holds when a
stronger lower bound on h is imposed specifically at d=9. -/
def Domain (L k d h g t : Nat) : Prop :=
  Scalar k d h g t ∧ 2 ≤ t ∧ (d = 9 → L ≤ h)

theorem domain_iff {L k d h g t : Nat} (hL : 21 ≤ L) :
    Domain L k d h g t ↔
      ((d=9 ∧ L≤h) ∨ (d=10 ∧ 28≤h)) ∧ 5≤g ∧ 2≤t ∧ h+g+t≤36 ∧ k=h+g+t+2 := by
  unfold Domain Scalar
  constructor
  · intro H
    omega
  · intro H
    have hpow : h < 2^d := by
      have h512 : 512 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9≤d by omega)
      omega
    omega

private def extend {α : Type} (base n : Nat) (f : Nat → List α) : List (Nat × α) :=
  (List.range n).flatMap fun i => (f (base+i)).map (fun x => (base+i,x))

private theorem mem_extend {α : Type} {base n a : Nat} {x : α} {f : Nat → List α} :
    (a,x) ∈ extend base n f ↔ base≤a ∧ a<base+n ∧ x ∈ f a := by
  simp only [extend, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,y,hy,ha,hx⟩
    subst a
    subst x
    exact ⟨by omega,by omega,hy⟩
  · rintro ⟨ha,hN,hx⟩
    have he : base + (a-base) = a := by omega
    exact ⟨a-base,by omega,x,by rwa [he],he,rfl⟩

private theorem extend_nodup {α : Type} (base n : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).Nodup) : (extend base n f).Nodup := by
  unfold extend List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    exact List.Pairwise.map _ (fun a b h he => h (congrArg Prod.snd he)) (hf _)
  · apply List.Pairwise.imp _ (List.nodup_range (n:=n))
    intro a b hab x hx y hy he
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact hab (Nat.add_left_cancel (congrArg Prod.fst he))

abbrev Key := Nat × Nat × Nat × Nat

/-- Each coordinate is emitted exactly once in its fibre. -/
def keys (L : Nat) : List Key :=
  extend 9 2 fun d =>
    let low := if d=9 then L else 28
    extend low (30-low) fun h =>
      extend 5 (30-h) fun g =>
        (List.range (35-h-g)).map (fun i => 2+i)

theorem keys_nodup (L : Nat) : (keys L).Nodup := by
  apply extend_nodup
  intro d
  apply extend_nodup
  intro h
  apply extend_nodup
  intro g
  apply List.Pairwise.map _ _ List.nodup_range
  exact fun a b hne he => hne (Nat.add_left_cancel he)

theorem keys_exact {L k d h g t : Nat} (hL : 21 ≤ L) :
    (d,h,g,t) ∈ keys L ∧ k=h+g+t+2 ↔ Domain L k d h g t := by
  rw [domain_iff hL]
  simp only [keys, mem_extend, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨hd,hd',hh,hh',hg,hg',i,hi,rfl⟩,hk⟩
    split at hh <;> omega
  · intro H
    have ht : ∃ i, i<35-h-g ∧ 2+i=t := ⟨t-2,by omega,by omega⟩
    refine ⟨⟨by omega,by omega,?_,?_,by omega,by omega,ht⟩,by omega⟩
    all_goals split <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Counts of distinct scalar tuples, not counts of physical families. -/
theorem counts :
    (keys 21).length=169 ∧ (keys 24).length=60 ∧ (keys 25).length=39 := by
  decide

/-- A sufficient interface for the final reduction. The support and
pattern hypotheses must be supplied by real geometry in the adapter. -/
theorem refine_scalar {k d h g t : Nat}
    (H : Scalar k d h g t) (ht : 2≤t)
    (hnear : 2*d+6≤h) (hnoSix : h ≠ 2*d+6) :
    (d,h,g,t) ∈ keys 25 ∧ k=h+g+t+2 :=
  (keys_exact (by decide : 21 ≤ 25)).mpr ⟨H,ht,by omega⟩

#print axioms pattern_gap
#print axioms pattern_contradiction
#print axioms domain_iff
#print axioms keys_nodup
#print axioms keys_exact
#print axioms counts
#print axioms refine_scalar
end Frankl78.ThreeV48
