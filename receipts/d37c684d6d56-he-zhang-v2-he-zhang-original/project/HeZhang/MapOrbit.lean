import HeZhang.FacialMap
import HeZhang.Forcing

namespace HeZhang.FacialMap
variable {n : Nat} {G : Map n}

/-- Vertex labels of the two parts, with only the local edge condition. -/
structure Bipartition (G : Map n) where
  part : Fin n → Bool
  cross : ∀ x y, y ∈ G.neighbors x → part y = !(part x)

namespace Bipartition
variable (P : Bipartition G)
abbrev L := {x // P.part x = false}
abbrev R := {x // P.part x = true}
def Adj (x : P.L) (y : P.R) := y.val ∈ G.neighbors x.val

def splitMatching (M : Perfect G) : Forcing.Matching P.Adj where
  mate x := ⟨M.mate x, by simp [P.cross _ _ (M.adjacent x), x.property]⟩
  back y := ⟨M.mate y, by simp [P.cross _ _ (M.adjacent y), y.property]⟩
  leftInv x := Subtype.ext (M.invol x)
  rightInv y := Subtype.ext (M.invol y)
  edge x := M.adjacent x

def partner (M : Forcing.Matching P.Adj) (x : Fin n) :=
  if h : P.part x = false then (M.mate ⟨x,h⟩).val
  else (M.back ⟨x,by cases e : P.part x <;> simp_all⟩).val

@[simp] theorem partner_left (M : Forcing.Matching P.Adj) (x : P.L) :
    P.partner M x = (M.mate x).val := by simp [partner,x.property]

@[simp] theorem partner_right (M : Forcing.Matching P.Adj) (y : P.R) :
    P.partner M y = (M.back y).val := by simp [partner,y.property]

def joinMatching (M : Forcing.Matching P.Adj) : Perfect G where
  mate := P.partner M
  invol x := by
    cases h : P.part x with
    | false =>
      let z : P.L := ⟨x,h⟩
      rw [P.partner_left M z, P.partner_right M (M.mate z), M.leftInv]
    | true =>
      let z : P.R := ⟨x,h⟩
      rw [P.partner_right M z, P.partner_left M (M.back z), M.rightInv]
  adjacent x := by
    cases h : P.part x with
    | false => exact (P.partner_left M ⟨x,h⟩).symm ▸ M.edge ⟨x,h⟩
    | true =>
      let y : P.R := ⟨x,h⟩
      have he := M.edge (M.back y)
      change (M.mate (M.back y)).val ∈ _ at he
      rw [M.rightInv] at he
      exact (P.partner_right M y).symm ▸ G.symmetric _ _ he

theorem edge_comm (x y : Fin n) : edge x y = edge y x := by
  unfold edge
  split <;> split <;> simp_all <;> omega

def Selected (s : List (Fin n × Fin n)) (x : P.L) (y : P.R) := edge x.val y.val ∈ s

theorem forcing_split (s : List (Fin n × Fin n)) :
    forcing G s ↔ Forcing.CompletelyForcing P.Adj (P.Selected s) := by
  constructor
  · intro force M N agree x
    have h := force (P.joinMatching M) (P.joinMatching N)
    apply Subtype.ext
    have allAgree (v) (hv : edge v (P.partner M v) ∈ s) : P.partner N v = P.partner M v := by
      cases e : P.part v with
      | false =>
        let z : P.L := ⟨v,e⟩
        rw [P.partner_left M z] at hv
        rw [P.partner_left M z,P.partner_left N z]
        exact congrArg Subtype.val (agree z hv)
      | true =>
        let y : P.R := ⟨v,e⟩
        rw [P.partner_right M y, edge_comm] at hv
        have sel : P.Selected s (M.back y) (M.mate (M.back y)) := by
          unfold Selected
          rwa [M.rightInv]
        have eq := agree (M.back y) sel
        rw [M.rightInv] at eq
        have inv := congrArg N.back eq
        rw [N.leftInv] at inv
        rw [P.partner_right M y,P.partner_right N y]
        exact congrArg Subtype.val inv.symm
    simpa [joinMatching] using h allAgree x.val
  · intro force M N agree v
    have eq (x : P.L) : N.mate x = M.mate x := congrArg Subtype.val
      (force (P.splitMatching M) (P.splitMatching N) (fun z hz => Subtype.ext (agree z hz)) x)
    cases e : P.part v with
    | false => exact eq ⟨v,e⟩
    | true =>
      have he : P.part (M.mate v) = false := by simp [P.cross _ _ (M.adjacent v),e]
      have h := eq ⟨M.mate v,he⟩
      change N.mate (M.mate v) = M.mate (M.mate v) at h
      rw [M.invol] at h
      exact (congrArg N.mate h).symm.trans (N.invol _)

theorem forcing_iff_no_missedOrbit (s : List (Fin n × Fin n)) :
    forcing G s ↔ ∀ M : Forcing.Matching P.Adj, ¬ Nonempty (Forcing.MissedOrbit M (P.Selected s)) := by
  let vertices : List P.L := (List.finRange n).filterMap fun x =>
    if h : P.part x = false then some ⟨x,h⟩ else none
  apply (P.forcing_split s).trans
  apply Forcing.completelyForcing_iff_no_missedOrbit vertices
  intro x
  apply List.mem_filterMap.mpr
  exact ⟨x.val, by simp [List.finRange,List.mem_ofFn], by simp [x.property]⟩

end Bipartition
end HeZhang.FacialMap

#print axioms HeZhang.FacialMap.Bipartition.forcing_iff_no_missedOrbit
