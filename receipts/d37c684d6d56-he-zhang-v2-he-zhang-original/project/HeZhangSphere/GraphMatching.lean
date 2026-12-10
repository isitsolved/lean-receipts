import HeZhangSphere.Lower
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace HeZhang.FacialMap.GraphModel

variable {n : ℕ} {G : Map n}

def graph (G : Map n) : SimpleGraph (Fin n) where
  Adj x y := y ∈ G.neighbors x
  symm := G.symmetric
  loopless x := (G.simple x).2

abbrev Matching (G : Map n) := {M : (graph G).Subgraph // M.IsPerfectMatching}

def submatching (M : Perfect G) : Matching G :=
  ⟨{ verts := Set.univ
     Adj x y := M.mate x = y
     adj_sub := by rintro x _ rfl; exact M.adjacent x
     edge_vert := fun _ => Set.mem_univ _
     symm := by rintro x _ rfl; exact M.invol x },
   SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
     (fun x => ⟨M.mate x, rfl, fun y h => Eq.symm (show M.mate x = y from h)⟩)⟩

private theorem unique_mate (M : Matching G) (x : Fin n) : ∃! y, M.val.Adj x y :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property x

noncomputable def mateOf (M : Matching G) : Perfect G where
  mate x := (unique_mate M x).choose
  adjacent x := M.val.adj_sub (unique_mate M x).choose_spec.1
  invol x := ((unique_mate M _).choose_spec.2 x
    (M.val.symm (unique_mate M x).choose_spec.1)).symm

theorem mateOf_eq (M : Matching G) (x y : Fin n) :
    (mateOf M).mate x = y ↔ M.val.Adj x y :=
  ⟨fun eq => eq ▸ (unique_mate M x).choose_spec.1,
   fun h => ((unique_mate M x).choose_spec.2 y h).symm⟩

private theorem perfect_ext {M N : Perfect G} (h : M.mate = N.mate) : M = N := by
  cases M; cases N; congr

noncomputable def matchingEquiv (G : Map n) : Perfect G ≃ Matching G where
  toFun := submatching
  invFun := mateOf
  left_inv M := by
    have h : (mateOf (submatching M)).mate = M.mate :=
      funext fun x => (mateOf_eq _ _ _).2 rfl
    exact perfect_ext h
  right_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact M.property.2.verts_eq_univ.symm
    · exact funext₂ fun x y => propext (mateOf_eq M x y)

/-- Unordered subgraph-edge formulation of the complete forcing condition. -/
def complete {V : Type*} {H : SimpleGraph V} (S : Set (Sym2 V)) : Prop :=
  ∀ (M N : H.Subgraph), M.IsPerfectMatching → N.IsPerfectMatching →
    M.edgeSet ∩ S ⊆ N.edgeSet → M = N

def sortedPair {n : ℕ} : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨edge, Bipartition.edge_comm⟩

theorem sym_sorted (e : Sym2 (Fin n)) : s((sortedPair e).1,(sortedPair e).2) = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s((edge x y).1, (edge x y).2) = s(x,y)
    unfold edge
    split
    · rfl
    · exact Sym2.eq_swap

theorem forcing_iff (s : List (Fin n × Fin n)) :
    forcing G s ↔ complete (H := graph G) {e | sortedPair e ∈ s} := by
  constructor
  · intro h M N hm hn sub
    let m : Matching G := ⟨M,hm⟩
    let t : Matching G := ⟨N,hn⟩
    have agree := h (mateOf m) (mateOf t) (by
      intro x sel
      exact (mateOf_eq t _ _).2 (sub (a := s(x,(mateOf m).mate x)) ⟨(mateOf_eq m _ _).1 rfl,sel⟩))
    have eq : mateOf m = mateOf t := by
      have he := funext fun x => (agree x).symm
      cases ha : mateOf m
      cases hb : mateOf t
      rw [ha,hb] at he
      congr
    exact congrArg Subtype.val ((matchingEquiv G).symm.injective eq)
  · intro h M N agree x
    have eq := h (submatching M).val (submatching N).val
      (submatching M).property (submatching N).property (by
        intro e
        induction e using Sym2.inductionOn with
        | _ a b =>
          rintro ⟨hm,sel⟩
          change M.mate a = b at hm
          subst b
          exact agree a sel)
    have hh : (submatching N).val.Adj x (M.mate x) := eq ▸ (show (submatching M).val.Adj x (M.mate x) from rfl)
    exact hh

end HeZhang.FacialMap.GraphModel
#print axioms HeZhang.FacialMap.GraphModel.matchingEquiv
#print axioms HeZhang.FacialMap.GraphModel.forcing_iff
