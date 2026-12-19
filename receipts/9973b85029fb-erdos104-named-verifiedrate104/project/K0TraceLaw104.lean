import D2Trace104
import SignedDom104
import K0Pitch104

/-! Unelaborated draft. Map the actual record law and its three projections to
the spaces used by K0. Each endpoint type may include unused vertices. -/
namespace Erdos104C4.Bridge.Dial.Final
open Erdos104 Erdos104.A1 Erdos104.Anchor Erdos104.Sampling Erdos104.Sandwich
open Erdos104.OrderDet UnitCircleNetwork.Chords Filter Topology Finset
open Link UnitCircleNetwork UnitCircleNetwork.T4 UnitCircleNetwork.T4.QE
open scoped Classical
noncomputable section

variable {sl : RealSlice ℂ} {γ c : ℝ} {τ : ℕ → ℕ} {a : Schedule sl γ c τ}


section Pair
variable {α E : Type} [DecidableEq α] {V : Finset α} {A : Finset E}
  {s : E → Finset α} {f g : ↥A → ↥V}

/-- Selecting two possibly different atoms with *one* common classifier.
Each selector is turned off outside its own role. -/
theorem atoms (D : A0.Design A s V γ)
    (p : Roster.Role V s (fun e => (f e).val))
    (q : Roster.Role V s (fun e => (g e).val))
    (sep : ∀ i j, (f i).val ≠ (g j).val)
    (z : ↥V × ↥V) :
    (pushed (flat A D.links) (fun e => (f e,g e))).wt z ≤
      (1/γ^2) * (independent (pushed (flat A D.links) f)
        (pushed (flat A D.links) g)).wt z := by
  let C : α → Prop := fun x =>
    (x = z.1.val ∧ ∃ e, x = (f e).val) ∨ (x = z.2.val ∧ ∃ e, x = (g e).val)
  have ef (e : ↥A) : (C (f e).val = True) ↔ f e = z.1 := by
    rw [eq_iff_iff,iff_true]
    constructor
    · rintro (⟨h,_⟩ | ⟨_,j,h⟩)
      · exact Subtype.ext h
      exact (sep e j h).elim
    · exact fun h => Or.inl ⟨congrArg Subtype.val h,e,rfl⟩
  have eg (e : ↥A) : (C (g e).val = True) ↔ g e = z.2 := by
    rw [eq_iff_iff,iff_true]
    constructor
    · rintro (⟨_,i,h⟩ | ⟨h,_⟩)
      · exact (sep i e h.symm).elim
      exact Subtype.ext h
    · exact fun h => Or.inr ⟨congrArg Subtype.val h,e,rfl⟩
  have u := p.dom D q (fun e => sep e e) C True
  unfold D3.freq at u
  simp only [ef,eg] at u
  have efg (e : ↥A) : (f e,g e) = z ↔ f e = z.1 ∧ g e = z.2 :=
    ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
  change (flat A D.links).mass (fun e => (f e,g e)=z) ≤
    (1/γ^2) * ((flat A D.links).mass (fun e => f e=z.1) *
              (flat A D.links).mass (fun e => g e=z.2))
  simpa only [efg,mul_assoc] using u

end Pair

section One
variable (b : Trace a)

abbrev pickP (e : ↥b.A) : ↥b.V := ⟨b.r.p e,(b.r.live e).1⟩
abbrev pickQ (e : ↥b.A) : ↥b.V := ⟨b.r.q e,(b.r.live e).2.1⟩
abbrev pickR (e : ↥b.A) : ↥b.V := ⟨b.r.u e,(b.r.live e).2.2⟩
abbrev coord (right : Bool) (x : ↥b.V) := point b.b right x.val

/-- Exact normalization. The numerator is reindexed by the same Roster
as the denominator, not by all ordered pairs of support vertices. -/
theorem rate_eq (f : b.b.base.K → b.b.base.K) (t : ℝ) :
    rate (actual b.H) (Link.meters b.b.base.K) (fun r => f (discAt b.b r)) t b.x b.h =
    b.μ.mass (fun e => b.v.inside (2*(t*b.h))
      (f (Triad.disc (b.b.base.p (b.r.q e)) (b.b.base.p (b.r.u e))))) := by
  let w : b.X → b.Y → b.Z → ℝ := fun _ y z =>
    if b.v.inside (2*(t*b.h)) (f (Triad.disc (b.Q y) (b.R z))) then 1 else 0
  change _ = (flat b.A b.D.links).mass _
  rw [← Law.avg_yes,flat_avg,rate,actual_size,count_eq b.r.sep b.full,actual,sum_sigma]
  exact congrArg (fun z : ℝ => z / (b.A.card:ℝ)) (b.r.total_eq w).symm

end One

variable (n : ℕ → Trace a)

abbrev T (i : ℕ) := ↥(n i).A
abbrev W (i : ℕ) := ↥(n i).V
abbrev K (i : ℕ) := (n i).b.base.K
abbrev prob (i : ℕ) : Law (T n i) := (n i).μ
abbrev F (i : ℕ) : T n i → W n i := pickQ (n i)
abbrev G (i : ℕ) : T n i → W n i := pickR (n i)
abbrev J (i : ℕ) : T n i → W n i := pickP (n i)
abbrev v (i : ℕ) : LocalOrder (K n i) := (n i).v
abbrev h (i : ℕ) := (n i).h
abbrev m (i : ℕ) := (n i).offset
abbrev Z (i : ℕ) : W n i → K n i := coord (n i) false
abbrev Y (i : ℕ) : W n i → K n i := coord (n i) true

abbrev endpoint (f : ∀ i, T n i → W n i) (i : ℕ) : Law (W n i) :=
  pushed (prob n i) (f i)
abbrev joint (f g : ∀ i, T n i → W n i) (i : ℕ) : Law (ProdSeq (W n) (W n) i) :=
  pushed (prob n i) (paired f g i)

abbrev μ := endpoint n (F n)
abbrev ν := endpoint n (G n)
abbrev π := endpoint n (J n)
abbrev σ := joint n (F n) (G n)

theorem labels (i : ℕ) : Nonempty (W n i) := by
  obtain ⟨e,p⟩ := (n i).D.links
  exact ⟨F n i ⟨e,p⟩⟩

theorem rows (i : ℕ) : Nonempty (T n i) := by
  obtain ⟨e,p⟩ := (n i).D.links
  exact ⟨⟨e,p⟩⟩

variable {n} (U : Ultrafilter ℕ)
theorem projection (f : ∀ i, T n i → W n i) :
    Preserves U (prob n) (endpoint n f) f :=
  Eventually.of_forall fun _ p => (pushed_mass _ _ p).symm

theorem paired_projection (f g : ∀ i, T n i → W n i) :
    Preserves U (prob n) (joint n f g) (paired f g) :=
  Eventually.of_forall fun _ p => (pushed_mass _ _ p).symm

theorem cost (f g : ∀ i, T n i → W n i)
    (p : ∀ i, Roster.Role (n i).V (n i).s (fun e => (f i e).val))
    (q : ∀ i, Roster.Role (n i).V (n i).s (fun e => (g i e).val))
    (sep : ∀ i x y, (f i x).val ≠ (g i y).val) :
    Dominates U (joint n f g) (pairLaw (endpoint n f) (endpoint n g)) (1/γ^2) ∧
    Coupled U (prob n) (endpoint n f) (endpoint n g) f g := by
  let : ∀ i, Nonempty (W n i) := labels n
  let : ∀ i, Nonempty (T n i) := rows n
  have cap : 0 < 1/γ^2 := one_div_pos.mpr (pow_pos (n 0).D.pos 2)
  have d : Dominates U (joint n f g) (pairLaw (endpoint n f) (endpoint n g)) (1/γ^2) :=
    Eventually.of_forall fun i =>
      finite_dom (joint n f g i) _ _ (atoms (f:=f i) (g:=g i) (n i).D (p i) (q i) (sep i))
  exact ⟨d,coupled cap d (paired_projection U f g)⟩

variable (n)
abbrev small : Code (ProdSeq (W n) (W n)) :=
  fun i p => (v n i).inside (2*(a.t*h n i))
    (delta (Z n) (Z n) i p * delta (Y n) (Y n) i p)

abbrev diam := Sandwich.nearFour (v n) (h n) (Z n) (Y n) (Z n) (Y n)

theorem d_eq (i : ℕ) :
    (n i).d = (σ n i).mass (diam n i) := by
  change density (n i).b (n i).x (n i).h = (pushed (prob n i) (paired (F n) (G n) i)).mass (diam n i)
  rw [pushed_mass,density_eq]
  have r := rate_eq (n i) (fun u => u - 4) 1
  rw [one_mul] at r
  exact r

theorem e_eq (i : ℕ) :
    (n i).e = (σ n i).mass (small n i) := by
  change shifted (n i).b a.t (n i).x (n i).h = (pushed (prob n i) (paired (F n) (G n) i)).mass (small n i)
  rw [pushed_mass]
  exact rate_eq (n i) id a.t


end
end Erdos104C4.Bridge.Dial.Final

