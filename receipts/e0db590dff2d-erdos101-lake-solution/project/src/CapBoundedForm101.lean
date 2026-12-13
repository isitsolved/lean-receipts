import CapBoundedSlope101
import CapAffineProject101
import CapLattice101
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Card

namespace CapBoundedForm101
open CapVal101 CapResidue101 CapWide101 CapForm101
open CapBoundedCone101 (Units first)
noncomputable section
open Classical
set_option autoImplicit false
variable {F V I J : Type} [Field F] {v : Place F} {k : ℤ} {u w : F} {N : ℕ}
theorem bounded_free (s : List V) (bad : V → ℕ → Prop)
    (single : ∀ z ∈ s, ∀ a b, a<b → b≤s.length → bad z a → bad z b → False) :
    ∃ n, n≤s.length ∧ ∀ z∈s, ¬bad z n := by
  by_contra! h
  have ex (n : Fin (s.length+1)) : ∃ z, z∈s ∧ bad z n := h n (by omega)
  choose y hy using ex
  have inj : Function.Injective y := by
    intro a b he
    have h₁ := (hy a).2
    have h₂ := (hy b).2
    rw [←he] at h₂
    rcases lt_trichotomy a.val b.val with h|h|h
    · exact False.elim (single _ (hy a).1 _ _ h (by omega) h₁ h₂)
    · exact Fin.ext h
    exact False.elim (single _ (hy a).1 _ _ h (by omega) h₂ h₁)
  have n := CapAD101.length_sub (List.nodup_finRange (s.length+1) |>.map inj)
    (t:=s) (by intro z hz; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz; exact (hy a).1)
  simp at n

theorem first_precise (hv : Units (first v) N) (n : ℕ) (hn : 0<n) (hl : n≤N) :
    Precise v (cnt F n) 0 :=
  precise_of_gap (cnt_at _ _) (hv _ hn hl)

theorem two_bad (hv : Units (first v) N) (h : Precise v u k ∨ Precise v w k)
    {a b : Nat} (hab : a<b) (hbn : b≤N)
    (ha : At v (u+cnt F a*w) (k+1)) (hb : At v (u+cnt F b*w) (k+1)) : False := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hab)
  have hp : 0 < d := by omega
  rw [hd,cnt_add] at hb
  have hh := hb.sub ha
  rw [show u+(cnt F a+cnt F d)*w-(u+cnt F a*w)=w*cnt F d by grind] at hh
  have hw := cancel_at hh (first_precise hv d hp (by omega))
  rw [Int.sub_zero] at hw
  rcases h with h|h
  · have hh' := (cnt_at v a).mul hw
    rw [Int.zero_add] at hh'
    have ht := ha.sub hh'
    rw [show u+cnt F a*w-cnt F a*w=u by grind] at ht
    exact h.notMore ht
  · exact h.notMore hw

theorem combine_many (s : List V) (hv : Units (first v) s.length)
    (a b : V → F) (h : V → Int) (ha : ∀ i∈s, At v (a i) (h i))
    (hb : ∀ i∈s, At v (b i) (h i))
    (ht : ∀ i∈s, Precise v (a i) (h i) ∨ Precise v (b i) (h i)) :
    ∃ n : Nat, ∀ i∈s, Precise v (a i+cnt F n*b i) (h i) := by
  obtain ⟨n,_,hn⟩ := bounded_free s
    (fun i r => At v (a i+cnt F r*b i) (h i+1))
    (fun i hi _ _ h => two_bad hv (ht i hi) h)
  refine ⟨n,?_⟩
  intro i hi
  have hh := (cnt_at v n).mul (hb i hi)
  rw [Int.zero_add] at hh
  exact precise_of_gap ((ha i hi).add hh) (hn i hi)

theorem generic (s : List V) (hv : Units (first v) s.length) (X : V → I → F) (h : V → Int)
    (ha : ∀ a ∈ s, ∀ i, At v (X a i) (h a))
    (hb : ∀ a ∈ s, ∃ i, Precise v (X a i) (h a)) :
    ∃ f : Form v I, ∀ a ∈ s, Precise v (f.eval (X a)) (h a) := by
  induction s with
  | nil => exact ⟨zero v I,by simp⟩
  | cons a s ih =>
    obtain ⟨j,hj⟩ := hb a List.mem_cons_self
    obtain ⟨f,hf⟩ := ih (hv.down (by simp)) (fun b h => ha b (List.mem_cons_of_mem _ h))
      (fun b h => hb b (List.mem_cons_of_mem _ h))
    obtain ⟨n,hn⟩ := combine_many (a::s) hv (fun b => f.eval (X b))
      (fun b => X b j) h (fun b h' => f.bound _ _ (ha b h'))
      (fun b h' => ha b h' j) (by
        intro b h'
        rcases List.mem_cons.mp h' with rfl|h'
        · exact .inr hj
        · exact .inl (hf b h'))
    exact ⟨enlarge f j n, hn⟩


variable [Fintype I] {s : List V} {X : V → I → F}

theorem generic_nz (s : List V) (hv : Units (first v) s.length) (X : V → I → F)
    (nz : ∀ a ∈ s, X a ≠ 0) :
    ∃ f : Form v I, ∀ a ∈ s, Precise v (f.eval (X a)) (CapLattice101.height v (X a)) := by
  refine generic s hv X (fun a => CapLattice101.height v (X a))
    (fun a _ => CapLattice101.height_at v (X a)) ?_
  intro a ha
  obtain ⟨i,hi,h⟩ := CapLattice101.height_hit v (nz a ha)
  exact ⟨i,hi,h⟩

def dot (v : Place F) (f : I → F) (hf : CapLattice101.primitive v f) : Form v I where
  eval := dotProduct f
  combo U W a b := by
    change f ⬝ᵥ (a • U + b • W) = _
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  bound _ k h := by simpa only [zero_add] using CapLattice101.at_dot hf.1 h

def adjust (u w : Form v I) (c : F) (hc : At v c 0) : Form v I where
  eval z := u.eval z+c*w.eval z
  combo U W a b := by rw [u.combo,w.combo]; ring
  bound _ _ h := by
    have hw := hc.mul (w.bound _ _ h)
    rw [zero_add] at hw
    exact (u.bound _ _ h).add hw

def times (c : F) (hc : At v c 0) (u : Form v I) : Form v I where
  eval z := c*u.eval z
  combo U W a b := by rw [u.combo]; ring
  bound _ _ h := by simpa only [zero_add] using hc.mul (u.bound _ _ h)

theorem perturb (u : Form v I) (s : List (I → F)) (hv : Units (first v) s.length)
    (π : F) (hn : π≠0) (hp : At v π 1) (nz : ∀ a∈s, a≠0) [CharZero F] :
    ∃ t : Form v I, (∀ a∈s, t.eval a≠0) ∧
      ∀ z, At v (t.eval z-u.eval z) (CapLattice101.height v z+1) := by
  obtain ⟨w,hw⟩ := generic_nz s hv id nz
  obtain ⟨n,hn'⟩ := eventually_free s
    (fun a n => u.eval a+((n:F)*π)*w.eval a=0) (by
      intro a ha n m hnm h₁ h₂
      have he : ((n:F)-(m:F))*(π*w.eval a)=0 := by
        rw [show ((n:F)-(m:F))*(π*w.eval a)=
          (u.eval a+((n:F)*π)*w.eval a)-(u.eval a+((m:F)*π)*w.eval a) by ring,h₁,h₂,sub_self]
      exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hnm.ne))
        (mul_ne_zero hn (hw _ ha).nz) he)
  have ct (m : ℕ) : cnt F m=(m:F) := by
    induction m with
    | zero => simp [cnt_zero]
    | succ m ih => rw [cnt_succ,ih,Nat.cast_succ]
  have h₀ : At v (n:F) 0 := by rw [←ct n];exact cnt_at v n
  have h₁ : At v ((n:F)*π) 1 := h₀.mul hp
  refine ⟨adjust u w _ (h₁.lower (by decide : (0:ℤ)≤1)),hn' n le_rfl,?_⟩
  intro z
  change At v (u.eval z+(n:F)*π*w.eval z-u.eval z) _
  rw [add_sub_cancel_left,add_comm]
  exact h₁.mul (w.bound _ _ (CapLattice101.height_at v z))
theorem ordered_size (s : List V) : (ordered s).length ≤ s.length*s.length := by
  have h (t : List V) :
      (t.flatMap (fun a => (s.filter (fun b => decide (a≠b))).map (fun b => (a,b)))).length
        ≤ s.length*t.length := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
        Nat.mul_succ,Nat.add_comm (s.length*_)]
      exact Nat.add_le_add (List.filter_sublist.length_le) ih
  exact h s

omit [Fintype I] in
theorem residual_nz {f : Form v I} {U W : I → F} (hn : f.eval W ≠ 0)
    (neq : ∀ c : F, U ≠ c • W) : residual f U W ≠ 0 := by
  intro hz
  apply neq (f.eval U / f.eval W)
  funext i
  have he : f.eval W*U i+(-f.eval U)*W i=0 := congrFun hz i
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hn]
  rw [mul_comm]
  rw [neg_mul,←sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem distinguish [CharZero F] (hv : Units (first v) (s.length+s.length*s.length))
    (hz : ∀ a∈s, X a≠0)
    (hne : ∀ a∈s, ∀ b∈s, a≠b → ∀ c : F, X a≠c • X b)
    (π : F) (hn : π≠0) (hp : At v π 1) (u : Form v I) :
    ∃ f w : Form v I,
      (∀ a∈s, Precise v (f.eval (X a)) (CapLattice101.height v (X a))) ∧
      (∀ a∈s, w.eval (X a)≠0) ∧ CapOrient101.Separates s (scalar X f w) ∧
      ∀ z, At v (w.eval z-u.eval z) (CapLattice101.height v z+1) := by
  obtain ⟨f,hf⟩ := generic_nz s (hv.down (Nat.le_add_right _ _)) X hz
  let R := fun e : V × V => residual f (X e.1) (X e.2)
  let S := s.map X ++ (ordered s).map R
  have small : S.length ≤ s.length+s.length*s.length := by
    rw [List.length_append,List.length_map,List.length_map]
    exact Nat.add_le_add_left (ordered_size s) _
  have nz : ∀ z∈S, z≠0 := by
    intro z he
    rcases List.mem_append.mp he with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact hz a ha
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hb,he⟩ := mem_ordered.mp hab
    exact residual_nz (hf b hb).nz (hne a ha b hb he)
  obtain ⟨w,hw,hw'⟩ := perturb u S (hv.down small) π hn hp nz
  refine ⟨f,w,hf,fun a ha => hw _ (List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)),?_,hw'⟩
  intro a ha b hb ne he
  apply hw (R (a,b))
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨(a,b),mem_ordered.mpr ⟨ha,hb,ne⟩,rfl⟩
  change w.eval (residual f (X a) (X b)) = 0
  unfold residual
  rw [w.combo]
  have hc := (div_eq_div_iff (hf a ha).nz (hf b hb).nz).mp he
  rw [neg_mul,←sub_eq_add_neg,sub_eq_zero,mul_comm,mul_comm (f.eval (X a))]
  exact hc
end
end CapBoundedForm101
#print axioms CapBoundedForm101.generic_nz
#print axioms CapBoundedForm101.distinguish
