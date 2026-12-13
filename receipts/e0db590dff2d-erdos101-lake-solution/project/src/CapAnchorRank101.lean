import CapTransfer101

/- Finite anchor rank, in place of abstract dimension. Shadow solutions on
surviving vertices inject under back-up, and failure of extension strictly
increases the anchor number. The uniform bound uses the survivor frame. -/

namespace CapVal101
open Lean.Grind Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {F α : Type} [Field F] {V S T : List α} {s : List Nat}
  {U : α → Nat → F} {w : Nat → F}

def Combination (s : List Nat) (U : α → Nat → F) (w : Nat → F) (i : α) :=
  fs s (fun j => w j * U i j)

def eliminate (U : α → Nat → F) (a : α) (k : Nat) (i : α) (j : Nat) :=
  U i j - (U i k/U a k)*U a j

theorem elimination_step {a i : α} {k : Nat} (h : U a k ≠ 0)
    (ha : Combination (k::s) U w a=0) :
    Combination (k::s) U w i = Combination s (eliminate U a k) w i := by
  have hh : Combination s (eliminate U a k) w i =
      Combination s U w i - (U i k/U a k)*Combination s U w a := by
    unfold Combination eliminate
    rw [←fs_mul,←fs_sub]
    exact fs_congr (fun j _ => by grind)
  rw [hh]
  unfold Combination at *
  rw [fs_cons] at ha ⊢
  grind

theorem few_anchors (V : List α) (s : List Nat) (U : α → Nat → F) :
    ∃ T : List α, T ⊆ V ∧ T.length ≤ s.length ∧
      ∀ w, (∀ i ∈ T, Combination s U w i=0) → ∀ i ∈ V, Combination s U w i=0 := by
  induction s generalizing U with
  | nil => exact ⟨[],by simp [Combination]⟩
  | cons k s ih =>
    by_cases hex : ∃ a ∈ V, U a k ≠ 0
    · obtain ⟨a,ha,hn⟩ := hex
      obtain ⟨T,hT,hl,ht⟩ := ih (eliminate U a k)
      refine ⟨a::T,List.cons_subset.mpr ⟨ha,hT⟩,by simpa using hl,?_⟩
      intro w hw i hi
      have ha' := hw a (by simp)
      rw [elimination_step hn ha']
      apply ht _ _ i hi
      intro j hj
      rw [←elimination_step hn ha']
      exact hw _ (List.mem_cons_of_mem _ hj)
    · obtain ⟨T,hT,hl,ht⟩ := ih U
      refine ⟨T,hT,by simp; omega,?_⟩
      have he (w : Nat → F) (i : α) (hi : i ∈ V) :
          Combination (k::s) U w i = Combination s U w i := by
        have h₀ : U i k=0 := Classical.byContradiction fun h => hex ⟨i,hi,h⟩
        unfold Combination
        rw [fs_cons,h₀]; grind
      intro w hw i hi
      rw [he w i hi]
      exact ht _ (fun j hj => (he _ _ (hT hj)).symm.trans (hw j hj)) _ hi

def Determines (P : (α → F) → Prop) (V T : List α) :=
  ∀ f, P f → (∀ i ∈ T, f i=0) → ∀ i ∈ V, f i=0

def isRank (P : (α → F) → Prop) (V : List α) (k : Nat) :=
  ∃ T : List α, T ⊆ V ∧ T.length=k ∧ Determines P V T

theorem rank_exists (P : (α → F) → Prop) (V : List α) : ∃ k, isRank P V k :=
  ⟨V.length,V,List.Subset.refl _,rfl,fun _ _ h => h⟩

def dim101 (P : (α → F) → Prop) (V : List α) :=
  Classical.choose (leastNat101 (rank_exists P V))

theorem rank_attained (P : (α → F) → Prop) (V : List α) :
    ∃ T : List α, T ⊆ V ∧ T.length=dim101 P V ∧ Determines P V T :=
  (Classical.choose_spec (leastNat101 (rank_exists P V))).1

theorem rank_le {P : (α → F) → Prop} (hs : T ⊆ V) (h : Determines P V T) :
    dim101 P V ≤ T.length :=
  (Classical.choose_spec (leastNat101 (rank_exists P V))).2 T.length ⟨T,hs,rfl,h⟩


structure Kernel101 (P : (α → F) → Prop) : Prop where
  zero : P (fun _ => 0)
  addmul : ∀ f, P f → ∀ g, P g → ∀ c : F, P (fun i => f i + c*g i)

variable {P Q : (α → F) → Prop}

theorem anchors_realize (hP : Kernel101 P)
    (hfree : ∀ i ∈ T, ∃ h, P h ∧ h i ≠ 0 ∧ ∀ j ∈ T, j ≠ i → h j=0)
    (f : α → F) : ∃ g, P g ∧ ∀ i ∈ T, g i=f i := by
  induction T with
  | nil => exact ⟨_,hP.zero,by simp⟩
  | cons a T ih =>
    obtain ⟨h,hh,h₁,h₂⟩ := hfree a (by simp)
    obtain ⟨g,hg,he⟩ := ih (by
      intro i hi
      obtain ⟨u,hu,hu',hu''⟩ := hfree i (List.mem_cons_of_mem _ hi)
      exact ⟨u,hu,hu',fun j hj => hu'' j (List.mem_cons_of_mem _ hj)⟩)
    refine ⟨_,hP.addmul _ hg _ hh ((f a-g a)/h a),?_⟩
    intro i hi
    by_cases e : i=a
    · subst i; grind
    · have hne := h₂ i hi e
      have eq := he i ((List.mem_cons.mp hi).resolve_left e)
      grind

theorem rank_growth (hP : Kernel101 P) (hQ : Kernel101 Q)
    (hs : S ⊆ V) (hsub : ∀ f, P f → Q f)
    (hinj : Determines P V S)
    (hfail : ¬ ∀ f, Q f → ∃ g, P g ∧ ∀ i ∈ S, g i=f i) :
    dim101 P V < dim101 Q S := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨T,hT,ht,hd⟩ := rank_attained Q S
  have hf : ∀ i ∈ T, ∃ h, P h ∧ h i ≠ 0 ∧ ∀ j ∈ T, j ≠ i → h j=0 := by
    intro i hi
    apply Classical.byContradiction; intro hc
    have hdet : Determines P V (T.erase i) := by
      intro f hpf hz
      apply hinj f hpf
      apply hd f (hsub _ hpf)
      intro j hj
      by_cases he : j=i
      · subst j
        exact Classical.byContradiction fun hn => hc ⟨f,hpf,hn,
          fun _ hm hne => hz _ ((List.mem_erase_of_ne hne).mpr hm)⟩
      · exact hz _ ((List.mem_erase_of_ne he).mpr hj)
    have ht' := rank_le (List.erase_subset.trans (hT.trans hs)) hdet
    rw [List.length_erase_of_mem hi] at ht'
    have hp := List.length_pos_of_mem hi
    omega
  apply hfail
  intro f hq
  obtain ⟨g,hg,he⟩ := anchors_realize hP hf f
  refine ⟨g,hg,?_⟩
  have hh := hd _ (hQ.addmul _ (hsub _ hg) _ hq (-1)) (by
    intro i hi
    have := he i hi
    grind)
  intro i hi
  have := hh i hi
  grind

open CapAD101
variable {ω : Type} {v : ω → Place F} {σ : α → F}
  {X : α → XYZ → F} {E G : List (Quad α)} {B C J L : Nat}

def solrank (X : α → XYZ → F) (E : List (Quad α)) (V : List α) :=
  dim101 (Solution X E (fun _ => 1)) V

theorem solution_kernel (X : α → XYZ → F) (E : List (Quad α)) :
    Kernel101 (Solution X E (fun _ => 1)) := by
  constructor
  · intro e _ a b c _ _ r t _
    grind
  · intro f hf g hg z e he a b c hac hbc r t hr
    have h₁ := hf e he a b c hac hbc r t hr
    have h₂ := hg e he a b c hac hbc r t hr
    grind

theorem backed_determines (back : Backed V S E X) :
    Determines (Solution X E (fun _ => 1)) V S := by
  intro f hf hz i hi
  by_cases hm : i ∈ S
  · exact hz i hm
  obtain ⟨a,ha,b,hb,c,_,j,_,⟨e,he,hab,hib,r,t,_,hr⟩,_⟩ := back i hi hm
  have hh := hf e he a i b hab hib r t hr
  have := hz a ha
  have := hz b hb
  grind

theorem rank_increase (hs : S ⊆ V) (hg : G ⊆ E)
    (back : Backed V S E X) (bad : ¬ Extends X E S G) :
    solrank X E V < solrank X G S := by
  exact rank_growth (solution_kernel X E) (solution_kernel X G) hs
    (fun _ hf e he => hf e (hg he)) (backed_determines back) bad

theorem frame_rank (d : Divisors v) (hn : ∀ i, σ i ≠ 0)
    (fr : LowFrame d X V E σ B L) : solrank X E V ≤ B := by
  obtain ⟨s,U,hs,_,span,_⟩ := fr
  obtain ⟨W,hW,hw,hd⟩ := few_anchors V s U
  apply Nat.le_trans _ (Nat.le_trans hw hs)
  apply rank_le hW
  intro f hf hz
  have hscale : Solution X E σ (fun i => f i/σ i) := by
    intro e he a b c hac hbc r t hr
    have hh := hf e he a b c hac hbc r t hr
    have := hn a; have := hn b; have := hn c
    grind
  obtain ⟨w,he⟩ := span _ hscale
  have heq (i : α) (hi : i ∈ V) : f i/σ i = Combination s U w i := he i hi
  have hzero : ∀ i ∈ W, Combination s U w i=0 := by
    intro i hi
    rw [←heq _ (hW hi),hz i hi]
    grind
  intro i hi
  have h₁ := heq i hi
  rw [hd _ hzero i hi] at h₁
  have := hn i
  grind

theorem rank_of_IX (d : Divisors v) (ix : BasisIX d α J B C)
    (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nv : V.Nodup) (nd : E.Nodup) (uq : UniquePairs E)
    (hdeg : Degree V E J) : solrank X E V ≤ B := by
  have ht : ∀ e ∈ E, rangeCost (chosen d V X) (distance X v) e ≤ aggregate d V X E := by
    intro e he
    unfold aggregate totalCost
    rw [mass_comm]
    exact mass_elem he _
  obtain ⟨σ,hn,hg⟩ := marked_gauge d g hc nd uq (List.Sublist.refl E)
    (fun _ hi => hi) g.vertices hdeg ht
  exact frame_rank d hn (ix X V E g hc nv nd uq hdeg σ hn _ hg)

end
end CapVal101
#print axioms CapVal101.rank_growth
#print axioms CapVal101.rank_increase
#print axioms CapVal101.rank_of_IX
