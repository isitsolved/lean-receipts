import StairArcs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace Stair
open Finset
set_option maxHeartbeats 5000000
variable {q r h a b d : ℕ} {s t : Profile}

theorem cell_bound {P : Pair} (hp : Ferrers P) {c b : Bool} {i j : ℕ}
    (h : pt c b i j ∈ P) : i < P.card := by
  let f := fun k => pt c b k 0
  have hi : Function.Injective f := by
    intro u v e
    simpa [f] using congrArg (row b) e
  have hs : (range (i+1)).image f ⊆ P := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    exact hp.down h (by rw [mem_range] at hk;omega) (by omega)
  have h' := card_le_card hs
  rw [card_image_of_injective _ hi,card_range] at h'
  exact h'

def box (q : ℕ) : Pair := univ ×ˢ range q ×ˢ range q

theorem in_box {P : Pair} (hp : Ferrers P) : P ⊆ box P.card := by
  rintro ⟨c,i,j⟩ hh
  have h₁ := cell_bound (b:=false) (i:=i) (j:=j) (c:=c) hp hh
  have h₂ := cell_bound (b:=true) (i:=j) (j:=i) (c:=c) hp hh
  simp [box,h₁,h₂]

instance vertex_finite (q r : ℕ) : Finite (Vertex q r) := by
  have hf (x : Vertex q r) : cells x ∈ (box q).powerset := by
    have h := in_box (ferrers_shape x.property)
    rw [shape_size x.property] at h
    exact mem_powerset.mpr h
  let f : Vertex q r → ↥(box q).powerset := fun x => ⟨cells x,hf x⟩
  apply Finite.of_injective f
  intro x y h
  exact cells_unique (congrArg Subtype.val h)

instance max_finite (q : ℕ) : Finite (MaxPair q) := by
  have hf (x : MaxPair q) : x.val ∈ (box q).powerset := by
    have h := in_box x.property.1
    rw [x.property.2.1] at h
    exact mem_powerset.mpr h
  let f : MaxPair q → ↥(box q).powerset := fun x => ⟨x.val,hf x⟩
  apply Finite.of_injective f
  intro x y h
  exact Subtype.ext (congrArg (fun t : ↥(box q).powerset => t.val) h)

/-- Ordered edges, so each undirected edge is counted twice. -/
abbrev Directed {α : Type} (R : α → α → Prop) := {x : α × α // R x.1 x.2}

noncomputable def countD {α : Type} (R : α → α → Prop) := Nat.card (Directed R)
noncomputable def countH (q : ℕ) := countD (@HAdj q) / 2

theorem count_transport {α β : Type} (R : α → α → Prop) (S : β → β → Prop)
    (e : α ≃ β) (h : ∀ x y, R x y ↔ S (e x) (e y)) : countD R = countD S :=
  Nat.card_congr (Equiv.subtypeEquiv (e.prodCongr e) (fun z => h z.1 z.2))

theorem count_union {α : Type} [Finite α] {R S T : α → α → Prop}
    (h : ∀ x y, R x y ↔ S x y ∨ T x y) (hd : ∀ x y, S x y → T x y → False) :
    countD R = countD S + countD T := by
  classical
  letI := Fintype.ofFinite α
  let f : Directed S ⊕ Directed T → Directed R := Sum.elim
    (fun x => ⟨x.val,(h _ _).mpr (Or.inl x.property)⟩)
    (fun y => ⟨y.val,(h _ _).mpr (Or.inr y.property)⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (x|x) (y|y) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun t : Directed R => t.val) he))
      · have e : x.val=y.val := congrArg Subtype.val he
        exact False.elim (hd _ _ x.property (by rw [e];exact y.property))
      · have e : x.val=y.val := congrArg Subtype.val he
        exact False.elim (hd _ _ y.property (by rw [←e];exact x.property))
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : Directed R => t.val) he))
    · intro x
      rcases (h _ _).mp x.property with hs|ht
      · exact ⟨.inl ⟨x.val,hs⟩,rfl⟩
      · exact ⟨.inr ⟨x.val,ht⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf).symm).trans Nat.card_sum

def Additional (x y : Vertex q r) := graph x y ∧ ¬ordinary x y

def OfCore (q r : ℕ) (t : Profile) (x y : Vertex q r) :=
  join x y = core t ∧ ¬ordinary x y

theorem additional_iff (x y : Vertex q r) :
    Additional x y ↔ ∃ t, Critical q r t ∧ OfCore q r t x y := by
  unfold Additional graph
  rw [edge_classification x.property y.property]
  constructor
  · rintro ⟨ho|⟨t,hr,hq,he⟩,hn⟩
    · exact False.elim (hn ho)
    · exact ⟨t,⟨hr,hq⟩,he,hn⟩
  · rintro ⟨t,ht,he,hn⟩
    exact ⟨Or.inr ⟨t,ht.rank,ht.size,he⟩,hn⟩

theorem ofcore_card (hb : Budget q r) (ht : Critical q r t) :
    countD (OfCore q r t) = 2*(extraPairs (t false) (t true)).card := by
  change Nat.card (CliqueExtras q r t) = _
  rw [Nat.card_congr (extraEquiv hb ht).symm]
  simp [BlockCode,Nat.card_eq_fintype_card]

theorem partition_edges (T : Table q r a b h d) (hv : Nonempty (Vertex q r)) :
    countD (@HAdj q) = countD (YAdj (h:=h) (d:=d)) + countD (@Additional q r) := by
  rw [← count_transport graph HAdj (ferrersEquiv T.budget hv) (fun x y => (ferrers_graph T.budget hv x y).symm)]
  rw [←count_transport ordinary YAdj (blockEquiv T) (fun x y => (block_adj T x y).symm)]
  apply count_union
  · intro x y
    have h : ordinary x y → graph x y :=
      fun ho => (edge_classification x.property y.property).mpr (Or.inl ho)
    unfold Additional
    tauto
  · exact fun _ _ ho ha => ha.2 ho

theorem stable_card (T : Table q r a b h d) (hv : Nonempty (Vertex q r)) (hg : Gap q r) :
    countD (@HAdj q) = countD (YAdj (h:=h) (d:=d)) :=
  count_transport _ _ (decompose T hv) (decomposition T hv hg)

#print axioms partition_edges
#print axioms ofcore_card
end Stair

