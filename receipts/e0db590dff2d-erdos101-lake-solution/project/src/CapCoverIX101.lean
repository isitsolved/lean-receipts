import CapPrune101
import CapKernelIX101

/- Resolve all exceptional labels of the subspace argument through an
actual low-coefficient survivor row. No geometric no-five input needed. -/

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {V W : List α} {X : α → XYZ → F} {E : List (Quad α)}
  {v : ω → Place F} {σ f : α → F} {s : List Nat} {U : α → Nat → F}
  {B C J L T m k : Nat} {ζ : Nat → (α → F) → F} {a b c : α} {r t : F}

/-- A common finite list of functionals. For the subspace application
these may simply be coordinate evaluations at the selected anchors. -/
def Covered (d : Divisors v) (X : α → XYZ → F) (E : List (Quad α)) (σ : α → F)
    (s : List Nat) (ζ : Nat → (α → F) → F) (L : Nat) (a : α) :=
  ∃ p : Nat → F, (∀ j ∈ s, sizeH d (p j) ≤ L) ∧
    ∀ f, Solution X E σ f → f a=fs s (fun j => ζ j f * p j)

theorem row_covered (d : Divisors v) (row : LowRow d X V E σ T a b c r t)
    (ha : Covered d X E σ s ζ L a) (hc : Covered d X E σ s ζ L c) :
    Covered d X E σ s ζ (2*(T+L)) b := by
  obtain ⟨p,hp,hp'⟩ := ha
  obtain ⟨q,hq,hq'⟩ := hc
  obtain ⟨_,_,_,hr,ht,hrow⟩ := row
  refine ⟨fun j => r*p j + t*q j,?_,?_⟩
  · intro j hj
    apply Nat.le_trans (sizeH_add d _ _)
    apply Nat.le_trans (Nat.add_le_add (sizeH_mul d _ _) (sizeH_mul d _ _))
    have := hp j hj; have := hq j hj
    omega
  · intro f hf
    rw [hrow _ hf,hp' _ hf,hq' _ hf,←fs_mul,←fs_mul,←fs_add]
    exact fs_congr (fun _ _ => by grind)

theorem clean_row (g : GeometryGraph V E X) (col : CollinearRows X E)
    (nd : E.Nodup) (uq : UniquePairs E)
    (deg : Degree V E J) (hw : 4*J*W.length ≤ V.length) (hb : b ∈ V) :
    ∃ e ∈ E, attends e b ∧ ¬ ∃ x ∈ W, inner e b x := by
  apply Classical.byContradiction; intro bad
  have lo : pop E (fun e => attends e b) ≤ mass E (fun e => pop W (inner e b)) := by
    apply mass_mono
    intro e he
    by_cases hp : attends e b
    · have hx : ∃ x ∈ W, inner e b x :=
        Classical.byContradiction fun hn => bad ⟨e,he,hp,hn⟩
      obtain ⟨a,ha,hin⟩ := hx
      rw [tick_true hp,←tick_true hin]
      exact mass_elem ha (fun a => tick (inner e b a))
    · rw [tick_false hp]; omega
  have up := mass_mono (s:=W) (fun a _ => Nat.le_trans (inner_pop nd uq g col b a)
    (Nat.mul_le_mul_left 2 (tick_le _)))
  unfold pop at lo up
  rw [mass_comm E W] at lo
  rw [mass_const] at up
  have hl := Nat.le_trans (deg _ hb) (Nat.mul_le_mul_left J (Nat.le_trans lo up))
  have hp := List.length_pos_of_mem hb
  rw [show J*(W.length*(2*1))=2*(J*W.length) by grind] at hl
  rw [Nat.mul_assoc] at hw
  omega

theorem all_covered (d : Divisors v) (g : GeometryGraph V E X) (col : CollinearRows X E)
    (nd : E.Nodup) (uq : UniquePairs E) (deg : Degree V E J)
    (hn : ∀ i, σ i ≠ 0) (sm : SmallGains d X E σ T)
    (hw : 4*J*W.length ≤ V.length)
    (good : ∀ i ∈ V, i ∉ W → Covered d X E σ s ζ L i) :
    ∀ i ∈ V, Covered d X E σ s ζ (2*(T+L)) i := by
  intro b hb
  obtain ⟨e,he,hat,hclean⟩ := clean_row g col nd uq deg hw hb
  obtain ⟨a,ha,hba,_⟩ := pick_third (g.properE e he) b b
  obtain ⟨c,hc,hbc,hac⟩ := pick_third (g.properE e he) b a
  have hac' := inner_of_attends ha hc hac
  have hbc' := inner_of_attends hat hc hbc
  obtain ⟨hav,hcv,_⟩ := inner_data (g.properE e he) (g.vertices _ he) hac'
  obtain ⟨r,t,hrel⟩ := collinear_span g col he hac' hat
  have row := normalized_row d g hn sm he hac' hbc' hba.symm hrel
  exact row_covered d row
    (good _ hav (fun hm => hclean ⟨a,hm,inner_of_attends hat ha hba⟩))
    (good _ hcv (fun hm => hclean ⟨c,hm,hbc'⟩))

theorem covered_spans (d : Divisors v)
    (h : ∀ i ∈ V, Covered d X E σ s ζ L i) :
    ∃ U : α → Nat → F, Spans X V E σ s U ∧ EntryBound d V s U L := by
  have hall : ∀ i, ∃ p : Nat → F, i ∈ V → (∀ j ∈ s, sizeH d (p j) ≤ L) ∧
      ∀ f, Solution X E σ f → f i=fs s (fun j => ζ j f * p j) := by
    intro i
    by_cases hi : i ∈ V
    · obtain ⟨p,hp⟩ := h i hi
      exact ⟨p,fun _ => hp⟩
    · exact ⟨fun _ => 0,fun hf => False.elim (hi hf)⟩
  let U := fun i => Classical.choose (hall i)
  exact ⟨U,fun f hf => ⟨fun j => ζ j f,fun i hi =>
    ((Classical.choose_spec (hall i)) hi).2 f hf⟩,
    fun i hi => ((Classical.choose_spec (hall i)) hi).1⟩

/-- The remaining subspace assertion in IX. A small exceptional list is
permitted and the columns need not satisfy any equations. -/
def AnchorIX (d : Divisors v) (α : Type) (J B C : Nat) :=
  ∀ (X : α → XYZ → F) (V : List α) (E : List (Quad α)),
    GeometryGraph V E X → CollinearRows X E → V.Nodup → E.Nodup → UniquePairs E →
    Degree V E J → ∀ σ, (∀ i, σ i ≠ 0) → ∀ T, SmallGains d X E σ T →
    ∃ W : List α, ∃ s : List Nat, ∃ ζ : Nat → (α → F) → F,
      4*J*W.length ≤ V.length ∧ s.length ≤ B ∧
      ∀ i ∈ V, i ∉ W → Covered d X E σ s ζ (C*(1+T)) i

theorem anchor_span (d : Divisors v) (h : AnchorIX d α J B C) :
    SpanIX d α J B (2*(C+1)) := by
  intro X V E g col nv nd uq deg σ hn T sm
  obtain ⟨W,s,ζ,hw,hs,good⟩ := h X V E g col nv nd uq deg σ hn T sm
  obtain ⟨U,sp,hU⟩ := covered_spans d (all_covered d g col nd uq deg hn sm hw good)
  refine ⟨s,U,hs,sp,?_⟩
  intro i hi k hk
  apply Nat.le_trans (hU _ hi _ hk)
  rw [Nat.mul_assoc 2 (C+1),Nat.succ_mul C]
  omega

def anchorCost (B C : Nat) := 12^B*(2*(C+1)+1)

theorem anchor_basis (d : Divisors v) (h : AnchorIX d α J B C) :
    BasisIX d α J B (anchorCost B C) := span_to_IX d (anchor_span d h)

end
end CapVal101
#print axioms CapVal101.clean_row
#print axioms CapVal101.all_covered
#print axioms CapVal101.anchor_basis
