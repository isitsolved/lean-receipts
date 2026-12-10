import HeZhangSphere.Branch411Separated

namespace HeZhang.FacialMap.Sphere.Branch411
open Site Fold
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def ShortMeshResult (s : Site G) (k : ℕ) : Prop :=
  match s with
  | corner q => q = r ∧ k = 0
  | center w => w ∈ r.val ∨ ∃ b ∈ r.val, P.part b = false ∧ w ∈ G.neighbors b ∧ k = 4

private theorem short_mesh_path {base s : Site G} {k : ℕ}
    (path : MeshPath P base s k) (root : base = corner r) (short : k ≤ 4) :
    ShortMeshResult P r s k := by
  induction path with
  | nil => subst base; exact ⟨rfl,rfl⟩
  | @step t m u k old step ih =>
    subst base
    have prev := mesh_residue old
    cases step with
    | ridge | ridgeRev => omega
    | @radius g v vg =>
      have ⟨gr,_⟩ : g = r ∧ m = 0 := ih (by omega)
      exact Or.inl (gr ▸ vg)
    | @radiusRev g v vg =>
      cases co : P.part v <;> simp [phase,co] at prev short <;> omega
    | @across b w bw =>
      have black : P.part b = false := by
        cases co : P.part b
        · rfl
        · simp [phase,co] at prev short
          omega
      simp [phase,black] at prev short
      have m2 : m = 2 := by omega
      have low : ShortMeshResult P r (center b) m := ih (by omega)
      change b ∈ r.val ∨ ∃ a ∈ r.val, P.part a = false ∧ b ∈ G.neighbors a ∧ m = 4 at low
      rcases low with br|⟨_,_,_,_,m4⟩
      · exact Or.inr ⟨b,br,black,bw,by simp [m2,black]⟩
      · omega

/-- A corner of different color at distance one from a square source
is separated from it by an actual dual edge. The three short mesh steps
can bypass adjacency only when their terminal corner has the source color. -/
theorem adjacent_at_distance_one (c : Face G → ZMod 3)
    (proper : ∀ e : Edge G, c (left G e) ≠ c (right G e)) {q : Face G}
    (heightOne : height P r (corner q) = 6) (different : c q ≠ c r) :
    ∃ v ∈ r.val, v ∈ q.val := by
  suffices aux : ∀ {base s k}, MeshPath P base s k → base = corner r →
      s = corner q → k = 6 → ∃ v ∈ r.val, v ∈ q.val by
    exact aux (height_path P r (corner q)) rfl rfl heightOne
  intro base s k path root sq len
  cases path with
  | nil => omega
  | @step t m u k old move =>
    subst base
    cases move with
    | ridge e =>
      obtain rfl := Site.corner.inj sq
      have lr := (show _ ∧ m = 0 from short_mesh_path P r old rfl (by omega)).1
      have hit := side_contains (show left G e ∈ sides e by simp [sides])
      have dstHit := side_contains (show right G e ∈ sides e by simp [sides])
      exact ⟨src G e,lr ▸ hit.1,dstHit.1⟩
    | ridgeRev e =>
      obtain rfl := Site.corner.inj sq
      have rr := (show _ ∧ m = 0 from short_mesh_path P r old rfl (by omega)).1
      have hit := side_contains (show right G e ∈ sides e by simp [sides])
      have dstHit := side_contains (show left G e ∈ sides e by simp [sides])
      exact ⟨src G e,rr ▸ hit.1,dstHit.1⟩
    | radius | across => cases sq
    | @radiusRev p w wp =>
      obtain rfl := Site.corner.inj sq
      have small : m ≤ 4 := by cases wh : P.part w <;> simp [phase,wh] at len <;> omega
      have low : w ∈ r.val ∨ ∃ b ∈ r.val, P.part b = false ∧ w ∈ G.neighbors b ∧ m = 4 :=
        short_mesh_path P r old rfl small
      rcases low with wr|⟨b,br,_,bw,_⟩
      · exact ⟨w,wr,wp⟩
      by_cases wr : w ∈ r.val
      · exact ⟨w,wr,wp⟩
      by_cases bp : b ∈ p.val
      · exact ⟨b,br,bp⟩
      obtain ⟨f,g,fg,bf,wf,bg,wg⟩ := edge_faces bw
      have fr : c f ≠ c r := fun eq => wr ((around_distinct G c proper bf br eq) ▸ wf)
      have gr : c g ≠ c r := fun eq => wr ((around_distinct G c proper bg br eq) ▸ wg)
      have fp : c f ≠ c p := fun eq => bp ((around_distinct G c proper wf wp eq) ▸ bf)
      have gp : c g ≠ c p := fun eq => bp ((around_distinct G c proper wg wp eq) ▸ bg)
      have seen : c f ≠ c g := fun eq => fg (around_distinct G c proper bf bg eq)
      have e := (by decide : ∀ a b x y : ZMod 3, a ≠ b → a ≠ x → b ≠ x → a ≠ y → b ≠ y → x = y)
        _ _ _ _ seen fp gp fr gr
      exact False.elim (different e)

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.adjacent_at_distance_one
