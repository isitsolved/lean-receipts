import CapRootGap101
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CapGapRadii101
noncomputable section
open Classical Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Idx (d:ℕ) := Fin (d+1)
abbrev Coeff (d:ℕ) := Idx d→Idx d→ℂ
variable {d:ℕ} {a b r u v g:ℝ} {i j k:ℕ}

def ClosePair (a b g u:ℝ) (i j:ℕ) : Prop :=
  a*u^i < g*(b*u^j) ∧ b*u^j < g*(a*u^i)

theorem avoid (hg:1<g) (hu:0<u) (sep:g^2*u≤v)
    (hb:0≤b) (hi:i<j) (h:ClosePair a b g u i j) :
    ¬ClosePair a b g v i j := by
  have gp:0<g:=by linarith
  have hv:0<v:=lt_of_lt_of_le (by positivity) sep
  have hgu:1≤g^2:=one_le_pow₀ hg.le
  have hj:g^2*u^(j-i)≤v^(j-i) := by
    calc
      _ ≤ (g^2)^(j-i)*u^(j-i) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_self_pow₀ hgu (by omega)
      _ = (g^2*u)^(j-i) := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) sep _
  have h₁:a<g*(b*u^(j-i)):=by
    apply lt_of_mul_lt_mul_right _ (pow_nonneg hu.le i)
    calc
      _ < g*(b*u^j) := h.1
      _ = _ := by rw [mul_assoc g, mul_assoc b,←pow_add,Nat.sub_add_cancel hi.le]
  have h₂:=mul_lt_mul_of_pos_left h₁ gp
  have h₃:=mul_le_mul_of_nonneg_left hj hb
  have h₄:g*a<b*v^(j-i):=by linarith only [h₂,h₃]
  intro t
  apply not_lt.mpr _ t.2
  calc
    _ = (g*a)*v^i := by ring
    _ ≤ (b*v^(j-i))*v^i:=mul_le_mul_of_nonneg_right h₄.le (by positivity)
    _ = _ := by rw [mul_assoc,←pow_add,Nat.sub_add_cancel hi.le]

def probesN (d:ℕ) := (d+1)^3
def probe (g r:ℝ) (k:ℕ) := r*(g^2)^k
def levels (d:ℕ) (g r:ℝ) := (range (probesN d + 1)).image (probe g r)

theorem far (hr:0<r) (hg:1<g) (h:i<j) :
    g^2*probe g r i≤probe g r j := by
  unfold probe
  rw [mul_left_comm,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hg.le) h) hr.le
def Peak (c:Coeff d) (g u:ℝ) :=
  ∀j, ∃i, ∀l, l≠i → g*(‖c l j‖*u^l.val) ≤ ‖c i j‖*u^i.val

theorem peaked (c:Coeff d) (hg:1<g) (hu:0<u)
    (h:∀j i l:Idx d,i<l → ¬ClosePair ‖c i j‖ ‖c l j‖ g u i.val l.val) :
    Peak c g u := by
  intro j
  obtain ⟨i,_,hi⟩:=univ.exists_max_image (fun i:Idx d=>‖c i j‖*u^i.val) univ_nonempty
  refine ⟨i,?_⟩
  intro l ne
  by_contra! neg
  have max':‖c l j‖*u^l.val≤‖c i j‖*u^i.val:=hi l (mem_univ _)
  have pos:0<‖c i j‖*u^i.val:=by
    have h₀:0≤‖c i j‖*u^i.val:=by positivity
    by_contra! le
    have hneg:=mul_nonpos_of_nonneg_of_nonpos (show 0≤g by linarith) (max'.trans le)
    linarith only [neg,hneg,h₀]
  have opp:=lt_of_le_of_lt max' (lt_mul_of_one_lt_left pos hg)
  rcases lt_or_gt_of_ne ne with h₁|h₁
  · exact h _ _ _ h₁ ⟨opp,neg⟩
  · exact h _ _ _ h₁ ⟨neg,opp⟩

theorem find (c:Coeff d) (hg:1<g) (hr:0<r) :
    ∃x∈levels d g r, Peak c g x := by
  by_contra! bad
  have go (i:Fin (probesN d+1)) :
      ∃t:Idx d×Idx d×Idx d,t.2.1<t.2.2 ∧
        ClosePair ‖c t.2.1 t.1‖ ‖c t.2.2 t.1‖ g (probe g r i.val) t.2.1.val t.2.2.val:=by
    by_contra! nope
    have h:probe g r i.val∈levels d g r:=mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,rfl⟩
    apply bad _ h
    apply peaked c hg (by unfold probe;positivity)
    exact fun j a b=>nope (j,a,b)
  choose t ok using go
  have card:Fintype.card (Idx d×Idx d×Idx d)<Fintype.card (Fin (probesN d+1)) := by
    simp [probesN,Idx,show (d+1)^3=(d+1)*((d+1)*(d+1)) by ring]
  obtain ⟨i,j,ne,eq⟩:=Fintype.exists_ne_map_eq_of_card_lt t card
  have opp (a b:Fin (probesN d+1)) (lt:a<b) (eq:t a=t b) : False:=by
    have hb:=(ok b).2
    rw [←eq] at hb
    exact avoid hg (by unfold probe;positivity) (far hr hg (show a.val<b.val from lt))
      (norm_nonneg _) (show (t a).2.1.val<(t a).2.2.val from (ok a).1) (ok a).2 hb
  rcases lt_or_gt_of_ne ne with h|h
  · exact opp i j h eq
  exact opp j i h eq.symm

theorem scale (hg:1<g) (hr:0<r) (hx:u∈levels d g r) :
    r≤u ∧ u≤r*(g^2)^(probesN d) := by
  obtain ⟨k,hk,rfl⟩:=mem_image.mp hx
  have h₀:1≤g^2:=one_le_pow₀ hg.le
  exact ⟨le_mul_of_one_le_right hr.le (one_le_pow₀ h₀),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ (Nat.le_of_lt_succ (mem_range.mp hk))) hr.le⟩

theorem count (d:ℕ) (g r:ℝ) : (levels d g r).card≤probesN d+1:=
  card_image_le.trans (le_of_eq (card_range _))
end
end CapGapRadii101
#print axioms CapGapRadii101.avoid
#print axioms CapGapRadii101.peaked
#print axioms CapGapRadii101.find
#print axioms CapGapRadii101.scale
