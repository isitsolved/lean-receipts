import HeZhangSphere.Takeover222CompleteUpperEntry

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- At every layer above the first withdrawal, a bond reaches that
height exactly when it crosses an original selected edge there. -/
theorem RelayBond.crosses_old_layer_iff_has_high_end
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ} (bond : RelayBond P r A B C F ab bt ca floor)
    {j : ℕ} (above : bond.firstLayer < j) :
    (∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = j) ↔
    ∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧
      j ≤ max (level P r (src G e)) (level P r (dst G e)) := by
  constructor
  · rintro ⟨e,cross,_,layer⟩
    exact ⟨e,cross,by unfold oldEdgeLayer at layer; omega⟩
  · rintro ⟨e,cross,high⟩
    obtain ⟨a,at',ah,_,al,_⟩ := bond.firstCrossings true
    have aCross : bond.shore (left G a) ≠ bond.shore (right G a) := by
      have directed : bond.shore (tail P a) ≠ bond.shore (head P a) := by simp [at',ah]
      cases color : P.part (src G a) <;> simpa [tail,head,color,ne_comm] using directed
    have aLow : level P r (src G a) < j := by
      unfold oldEdgeLayer at al
      omega
    by_cases eHigh : j ≤ level P r (src G e)
    · exact bond_crosses_intermediate_old_layer P r bond.nonempty bond.proper
        bond.insideConnected bond.outsideConnected aCross cross aLow eHigh
    have step : level P r (dst G e) ≤ level P r (src G e)+1 := by
      have adj : dst G e ∈ G.neighbors (src G e) := adjacent G e.val
      cases color : P.part (src G e)
      · have := level_step r adj color
        omega
      · have black : P.part (dst G e) = false := by simp [P.cross _ _ adj,color]
        have := level_step r (G.symmetric _ _ adj) black
        omega
    exact ⟨e,cross,by unfold selected; omega,by unfold oldEdgeLayer; omega⟩

theorem RelayBond.bound_of_no_old_at
    {A B C : List (List (Fin n))} {F : Fin n → ℚ}
    {ab bt ca : List (Edge G)} {floor : ℕ} (bond : RelayBond P r A B C F ab bt ca floor)
    {j : ℕ} (above : bond.firstLayer < j)
    (absent : ∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) →
      selected P r e → oldEdgeLayer P r e ≠ j)
    {e : Edge G} (cross : bond.shore (left G e) ≠ bond.shore (right G e)) :
    level P r (src G e) < j ∧ level P r (dst G e) < j := by
  have below : max (level P r (src G e)) (level P r (dst G e)) < j := by
    by_contra! high
    obtain ⟨d,dCross,old,layer⟩ := (bond.crosses_old_layer_iff_has_high_end P r above).mpr ⟨e,cross,high⟩
    exact absent d dCross old layer
  omega

#print axioms RelayBond.crosses_old_layer_iff_has_high_end
#print axioms RelayBond.bound_of_no_old_at

end HeZhang.FacialMap.Sphere.Branch222
