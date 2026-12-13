import CapPairs101
import CapSquare101
/-!
# Finite identities distributed over integer sites

A site does not identify a mark or a line. We keep the local lists as actual
subsequences in one common order. The carrier of a tick is visited once per
integer column. Crossings are recorded on the entire plane.
-/
namespace CapSite101
open CapChart101 CapRoles101 CapRank101 CapBinary101 CapPairs101 CapSquare101
noncomputable section
variable {V I : Type}

structure Board (V I : Type) where
  lines : List V
  marks : List I
  role : V → Role
  quad : I → Quad V
  tick : V → Int → Site
  mark : I → Site
  cross : V×V → Site

namespace Board
variable {B : Board V I} {v : V} {e : I} {p : V×V} {z : Site} {i j : Role}

def pairs (B : Board V I) :=
  choose (cart B.lines B.lines) (fun p => Before (B.role p.1) (B.role p.2))

def ticksAt (B : Board V I) (z : Site) :=
  choose B.lines (fun v => B.tick v z.1=z)

def marksAt (B : Board V I) (z : Site) :=
  choose B.marks (fun e => B.mark e=z)

def pairsAt (B : Board V I) (z : Site) :=
  choose B.pairs (fun p => B.cross p=z)

theorem mem_pairs : p ∈ B.pairs ↔ p.1 ∈ B.lines ∧ p.2 ∈ B.lines ∧
    Before (B.role p.1) (B.role p.2) := by
  rw [pairs,mem_choose]
  constructor
  · rintro ⟨hp,ht⟩
    exact ⟨(CapShell101.cart_members hp).1,(CapShell101.cart_members hp).2,ht⟩
  rintro ⟨hu,hv,ht⟩
  exact ⟨cart_mem hu hv,ht⟩

theorem mem_ticksAt : v∈B.ticksAt z ↔ v∈B.lines ∧ B.tick v z.1=z := mem_choose _ _
theorem mem_marksAt : e∈B.marksAt z ↔ e∈B.marks ∧ B.mark e=z := mem_choose _ _
theorem mem_pairsAt : p∈B.pairsAt z ↔ p∈B.pairs ∧ B.cross p=z := mem_choose _ _

theorem pair_bound (B : Board V I) : B.pairs.length≤B.lines.length*B.lines.length := by
  rw [←cart_len]
  exact (sub_choose _ _).length_le

structure Valid (B : Board V I) : Prop where
  line_ids : B.lines.Nodup
  mark_ids : B.marks.Nodup
  uses : ∀ e∈B.marks,∀ i, slot i (B.quad e)∈B.lines
  roles : ∀ e∈B.marks,∀ i, B.role (slot i (B.quad e))=i
  unique : ∀ i j, Before i j → (B.marks.map (markPair B.quad i j)).Nodup
  column : ∀ v∈B.lines,∀ x, (B.tick v x).1=x
  next : ∀ v∈B.lines,∀ x, B.tick v (x+1)∈square (B.tick v x) 2
  owners : ∀ p∈B.pairs, B.tick p.1 (B.cross p).1∈square (B.cross p) 2 ∧
    B.tick p.2 (B.cross p).1∈square (B.cross p) 2
  marked : ∀ e∈B.marks,∀ i j, Before i j → B.cross (markPair B.quad i j e)=B.mark e

namespace Valid
theorem pair_ids (h : B.Valid) : B.pairs.Nodup :=
  (sub_choose _ _).nodup (cart_ids h.line_ids h.line_ids)
theorem ticksAt_ids (h : B.Valid) (z : Site) : (B.ticksAt z).Nodup :=
  (sub_choose _ _).nodup h.line_ids
theorem marksAt_ids (h : B.Valid) (z : Site) : (B.marksAt z).Nodup :=
  (sub_choose _ _).nodup h.mark_ids
theorem pairsAt_ids (h : B.Valid) (z : Site) : (B.pairsAt z).Nodup :=
  (sub_choose _ _).nodup h.pair_ids

theorem tick_at (h : B.Valid) (hv : v∈B.lines) (x : Int) : v∈B.ticksAt (B.tick v x) :=
  mem_ticksAt.mpr ⟨hv,by rw [h.column v hv]⟩

theorem pair_of_mark (h : B.Valid) (he : e∈B.marks) (hb : Before i j) :
    markPair B.quad i j e∈B.pairs := by
  apply mem_pairs.mpr
  refine ⟨h.uses e he i,h.uses e he j,?_⟩
  change Before (B.role (slot i (B.quad e))) (B.role (slot j (B.quad e)))
  rwa [h.roles e he i,h.roles e he j]

theorem owner (h : B.Valid) (he : e∈B.marks) (i : Role) :
    B.tick (slot i (B.quad e)) (B.mark e).1∈square (B.mark e) 2 := by
  have h₁ (j : Role) (hb : Before i j) := (h.owners _ (h.pair_of_mark he hb)).1
  have h₂ (j : Role) (hb : Before j i) := (h.owners _ (h.pair_of_mark he hb)).2
  have hx (j : Role) (hb : Before i j) :
      B.tick (slot i (B.quad e)) (B.mark e).1∈square (B.mark e) 2 := by
    have ht := h₁ j hb
    rw [h.marked e he i j hb] at ht
    exact ht
  cases i with
  | A => exact hx .B trivial
  | B => exact hx .C trivial
  | C => exact hx .D trivial
  | D =>
    have ht := h₂ .A trivial
    rw [h.marked e he .A .D trivial] at ht
    exact ht

end Valid
end Board
end
end CapSite101
