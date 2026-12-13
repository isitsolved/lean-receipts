import CapAnchorRank101

/- A constructive bounded-height row-pivot elimination for IX. -/

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {V : List α} {X : α → XYZ → F} {E : List (Quad α)}
  {v : ω → Place F} {σ f : α → F} {s : List Nat} {U : α → Nat → F}
  {B C J L T m k : Nat}

def LowRow (d : Divisors v) (X : α → XYZ → F) (V : List α)
    (E : List (Quad α)) (σ : α → F) (T : Nat)
    (a b c : α) (r t : F) :=
  a ∈ V ∧ b ∈ V ∧ c ∈ V ∧ sizeH d r ≤ T ∧ sizeH d t ≤ T ∧
    ∀ f, Solution X E σ f → f b=r*f a+t*f c

theorem normalized_row (d : Divisors v) (g : GeometryGraph V E X)
    (hn : ∀ i, σ i ≠ 0) (hcost : SmallGains d X E σ T) {e : Quad α}
    (he : e ∈ E) {a b c : α} (hac : inner e a c) (hbc : inner e b c)
    (hab : a ≠ b) {r t : F} (hr : ∀ j, X b j=r*X a j+t*X c j) :
    LowRow d X V E σ T a b c (r*σ a/σ b) (t*σ c/σ b) := by
  obtain ⟨ha,hc,_⟩ := inner_data (g.properE _ he) (g.vertices _ he) hac
  have hb := (inner_data (g.properE _ he) (g.vertices _ he) hbc).1
  have hca : inner e c a := Or.symm hac
  have hba := inner_of_attends (inner_attends hbc).1 (inner_attends hac).1 hab.symm
  have rel : ∀ j, X b j=t*X c j+r*X a j := by intro j; rw [hr]; grind
  have hr' := g.gain he hbc hr
  have ht' := g.gain he hba rel
  have := hn a; have := hn b; have := hn c
  refine ⟨ha,hb,hc,?_,?_,?_⟩
  · rw [sizeH_nz d (by grind)]
    exact hcost _ he a b c hac hbc r t hr
  · rw [sizeH_nz d (by grind)]
    exact hcost _ he c b a hca hba t r rel
  · intro f hf
    have := hf _ he a b c hac hbc r t hr
    grind

theorem detect_low_row (d : Divisors v) (g : GeometryGraph V E X)
    (hn : ∀ i, σ i ≠ 0) (hcost : SmallGains d X E σ T)
    (bad : ¬ Solution X E σ f) :
    ∃ a b c r t, LowRow d X V E σ T a b c r t ∧ f b ≠ r*f a+t*f c := by
  apply Classical.byContradiction; intro hex
  apply bad
  intro e he a b c hac hbc r t hr
  by_cases hab : a=b
  · subst b
    obtain ⟨ha,hc,hne⟩ := inner_data (g.properE _ he) (g.vertices _ he) hac
    obtain ⟨p,q,hpq⟩ := g.points.distinct _ ha _ hc hne
    have hz := gain_minor hr p q
    have h₁ : r=1 := by grind
    obtain ⟨j,hj⟩ := g.points.nz c hc
    have := hr j
    grind
  have hrow := normalized_row d g hn hcost he hac hbc hab hr
  have ht : f b=r*σ a/σ b * f a + t*σ c/σ b * f c :=
    Classical.byContradiction fun hh => hex ⟨a,b,c,_,_,hrow,hh⟩
  have := hn b
  grind

def rowResidual (a b c : α) (r t : F) (U : α → Nat → F) (j : Nat) :=
  U b j - (r*U a j + t*U c j)

def killColumn (U : α → Nat → F) (p : Nat → F) (k : Nat) (i : α) (j : Nat) :=
  U i j - (U i k / p k) * p j

theorem cut_combination (U : α → Nat → F) (w p : Nat → F) (hk : k∈s)
    (hn : p k ≠ 0) (hz : fs s (fun j => w j*p j)=0) (i : α) :
    Combination s U w i = Combination (s.erase k) (killColumn U p k) w i := by
  let M : Option α → Nat → F := fun x => match x with
    | .some a => U a
    | .none => p
  have hm : Combination (k::s.erase k) M w none=0 :=
    (fs_perm (List.perm_cons_erase hk).symm (fun j => w j*p j)).trans hz
  exact (fs_perm (List.perm_cons_erase hk) (fun j => w j * U i j)).trans
    (elimination_step (U:=M) (a:=none) (i:=some i) hn hm)

theorem residual_sum (U : α → Nat → F) (w : Nat → F)
    (s : List Nat) (a b c : α) (r t : F) :
    fs s (fun j => w j*rowResidual a b c r t U j) =
      Combination s U w b - (r*Combination s U w a + t*Combination s U w c) := by
  unfold Combination rowResidual
  rw [←fs_mul,←fs_mul,←fs_add,←fs_sub]
  apply fs_congr
  intro i _
  grind

theorem kill_spans (d : Divisors v) {a b c : α} {r t : F}
    (row : LowRow d X V E σ T a b c r t)
    (sp : Spans X V E σ s U) (hk : k ∈ s)
    (hn : rowResidual a b c r t U k ≠ 0) :
    Spans X V E σ (s.erase k) (killColumn U (rowResidual a b c r t U) k) := by
  obtain ⟨ha,hb,hc,_,_,hrow⟩ := row
  intro f hf
  obtain ⟨w,hw⟩ := sp _ hf
  have he (i : α) (hi : i∈V) : f i=Combination s U w i := hw _ hi
  have hz : fs s (fun j => w j*rowResidual a b c r t U j) = 0 := by
    rw [residual_sum,←he _ ha,←he _ hb,←he _ hc,hrow _ hf]
    grind
  exact ⟨w,fun i hi => (he _ hi).trans (cut_combination _ _ _ hk hn hz i)⟩

def EntryBound (d : Divisors v) (V : List α) (s : List Nat) (U : α → Nat → F) (L : Nat) :=
  ∀ i ∈ V, ∀ k ∈ s, sizeH d (U i k) ≤ L

theorem kill_height (d : Divisors v) {a b c : α} {r t : F}
    (row : LowRow d X V E σ T a b c r t)
    (h : EntryBound d V s U L) (ht : T≤L) (hk : k ∈ s)
    (hn : rowResidual a b c r t U k ≠ 0) :
    EntryBound d V (s.erase k) (killColumn U (rowResidual a b c r t U) k) (12*L) := by
  obtain ⟨ha,hb,hc,hr,ht',_⟩ := row
  have hres (j : Nat) (hj : j∈s) : sizeH d (rowResidual a b c r t U j) ≤ 5*L := by
    unfold rowResidual
    apply Nat.le_trans (sizeH_sub d _ _)
    apply Nat.le_trans (Nat.add_le_add (h _ hb j hj) (sizeH_add d _ _))
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
      (sizeH_mul d _ _) (sizeH_mul d _ _)))
    have := h _ ha j hj; have := h _ hc j hj
    omega
  intro i hi j hj'
  have hj := List.mem_of_mem_erase hj'
  let p := rowResidual a b c r t U
  have hd : sizeH d (U i k / p k) ≤ sizeH d (U i k) + sizeH d (p k) :=
    sizeH_solve d hn (by unfold p; grind)
  unfold killColumn
  apply Nat.le_trans (sizeH_sub d _ _)
  apply Nat.le_trans (Nat.add_le_add (h _ hi _ hj) (sizeH_mul d _ _))
  unfold p at hd
  have := hres k hk; have := hres j hj; have := h _ hi _ hk
  omega

/-- A low-height ambient spanning matrix need not itself consist of
solutions. Each violated row eliminates one column at bounded height
cost. No matrix inversion of unbounded dimension occurs. -/
theorem low_frame_from_spans (d : Divisors v) (g : GeometryGraph V E X)
    (hn : ∀ i, σ i ≠ 0) (hcost : SmallGains d X E σ T)
    (sp : Spans X V E σ s U) (hs : s.length≤B)
    (h : EntryBound d V s U L) (ht : T≤L) :
    LowFrame d X V E σ B (12^B*L) := by
  induction B generalizing L U s with
  | zero =>
    have he : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨s,U,hs,by simp [he],sp,by simp [he]⟩
  | succ B ih =>
    by_cases ok : ∀ k ∈ s, Solution X E σ (fun i => U i k)
    · have hpos : 0<12^(B+1) := Nat.pow_pos (by decide)
      have hmul : L≤12^(B+1)*L := by
        simpa using Nat.mul_le_mul_right L (show 1 ≤ 12^(B+1) from hpos)
      exact ⟨s,U,hs,ok,sp,fun i hi k hk => Nat.le_trans (h _ hi _ hk) hmul⟩
    have hx : ∃ k ∈ s, ¬ Solution X E σ (fun i => U i k) := by
      apply Classical.byContradiction; intro hh
      exact ok (fun k hk => Classical.byContradiction fun hb => hh ⟨k,hk,hb⟩)
    obtain ⟨k,hk,hbad⟩ := hx
    obtain ⟨a,b,c,r,t,row,hne⟩ := detect_low_row d g hn hcost hbad
    have hp : rowResidual a b c r t U k ≠ 0 := by unfold rowResidual; grind
    have hs' : (s.erase k).length ≤ B := by rw [List.length_erase_of_mem hk]; omega
    have fr := ih (kill_spans d row sp hk hp) hs' (kill_height d row h ht hk hp) (by omega)
    obtain ⟨t,W,h₁,h₂,h₃,h₄⟩ := fr
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact ⟨t,W,by omega,h₂,h₃,h₄⟩

/-- The only required output from the subspace part of IX: short
representations by low-height entries. Columns need not lie in the
kernel, be independent, or be normalized on any selected anchors. -/
def SpanIX (d : Divisors v) (α : Type) (J B C : Nat) :=
  ∀ (X : α → XYZ → F) (S : List α) (G : List (Quad α)),
    GeometryGraph S G X → CollinearRows X G → S.Nodup → G.Nodup → UniquePairs G →
    Degree S G J → ∀ σ, (∀ i, σ i ≠ 0) → ∀ T,
    SmallGains d X G σ T →
    ∃ s : List Nat, ∃ U : α → Nat → F, s.length ≤ B ∧
      Spans X S G σ s U ∧ EntryBound d S s U (C*(1+T))

theorem span_to_IX (d : Divisors v) (h : SpanIX d α J B C) :
    BasisIX d α J B (12^B*(C+1)) := by
  intro X S G g hc nv nd uq deg σ hn T hg
  obtain ⟨s,U,hs,sp,low⟩ := h _ _ _ g hc nv nd uq deg _ hn _ hg
  rw [Nat.mul_assoc]
  apply low_frame_from_spans d g hn hg sp hs
  · intro i hi k hk
    exact Nat.le_trans (low _ hi _ hk) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · rw [Nat.succ_mul]; omega

end
end CapVal101
#print axioms CapVal101.normalized_row
#print axioms CapVal101.low_frame_from_spans
#print axioms CapVal101.span_to_IX
