import HeZhangSphere.Split222RelayBelow

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In an adjacent spanning cut, either a middle relay withdrawal crosses
in the first saddle layer, or both outer relays must withdraw there.
In the latter case neither outer relay can account for both directions. -/
theorem lower_relay_span_middle_or_both_outer
    {A B C : List (List (Fin n))} {F : Fin n → ℚ} {ab bt ca : List (Edge G)} {floor : ℕ}
    (bond : RelayBond P r A B C F ab bt ca floor)
    (loads : ∀ e, load P F e = load P (initial P r) e + toggle P r ab e +
      toggle P r bt e + toggle P r ca e)
    (onceA : OneRemovalPerLayer P r ab) (onceC : OneRemovalPerLayer P r ca)
    (hit : ∃ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) ∧
      selected P r e ∧ oldEdgeLayer P r e = floor) :
    let s := bond.shore
    let crossing (e : Edge G) := s (left G e) ≠ s (right G e) ∧ selected P r e ∧
      oldEdgeLayer P r e = floor
    (∃ e ∈ bt, crossing e) ∨
      ∃ a ∈ ab, ∃ d ∈ ca, a ≠ d ∧ crossing a ∧ crossing d ∧
        s (tail P a) = s (head P d) ∧ s (head P a) = s (tail P d) := by
  dsimp only
  let s := bond.shore
  obtain ⟨e,ec,es,el⟩ := hit
  have dirs := relay_bond_layer_opposite_removals P r loads bond.flat floor ec es el
  obtain ⟨a,at',ah,as',al,am⟩ := dirs true
  obtain ⟨d,dt,dh,ds,dl,dm⟩ := dirs false
  have cross (x : Edge G) (h : s (tail P x) ≠ s (head P x)) :
      s (left G x) ≠ s (right G x) := by
    cases col : P.part (src G x) <;> simpa [tail,head,col,ne_comm] using h
  have ac := cross a (by simp [s,at',ah])
  have dc := cross d (by simp [s,dt,dh])
  have distinct : a ≠ d := fun eq => (by decide : true ≠ false) (at'.symm.trans (eq.symm ▸ dt))
  rcases am with aa|ab'|az
  · rcases dm with da|db|dz
    · exact False.elim (distinct (onceA a aa as' d da ds (al.trans dl.symm)))
    · exact .inl ⟨d,db,dc,ds,dl⟩
    · exact .inr ⟨a,aa,d,dz,distinct,⟨ac,as',al⟩,⟨dc,ds,dl⟩,by simp [s,at',dh],by simp [s,ah,dt]⟩
  · exact .inl ⟨a,ab',ac,as',al⟩
  · rcases dm with da|db|dz
    · exact .inr ⟨d,da,a,az,distinct.symm,⟨dc,ds,dl⟩,⟨ac,as',al⟩,by simp [s,dt,ah],by simp [s,dh,at']⟩
    · exact .inl ⟨d,db,dc,ds,dl⟩
    · exact False.elim (distinct (onceC a az as' d dz ds (al.trans dl.symm)))

#print axioms lower_relay_span_middle_or_both_outer
end HeZhang.FacialMap.Sphere.Branch222
