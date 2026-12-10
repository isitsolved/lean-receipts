import HeZhangSphere.RelayNight222MiddleEntry

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem on_walk_seed_unique {c : Face G → ZMod 3}
    (proper : ∀ e, c (left G e) ≠ c (right G e))
    {j : ZMod 3} {p g h : Face G} (pColor : c p = j) (notRoot : c p ≠ c r)
    (none : saddles P r = ∅) {v w base base' : Fin n}
    {vs : List (Face G)} {es : List (Edge G)}
    (walk : RelayWalk P r c (c r) j r p vs es)
    (order : vs.map (relayRank P r c j) = List.range' 1 (es.length+1))
    (gPort : MixedPortSeed P r v p w g) (hPort : MixedPortSeed P r v p w h)
    (gOn : RelayNight222SourcePortOnWalk P r base v g vs es)
    (hOn : RelayNight222SourcePortOnWalk P r base' v h vs es) :
    g = h := by
  classical
  have ranked (f : Face G) (port : MixedPortSeed P r v p w f) :
      relayRank P r c j f = 2*(level P r v+1) := by
    have color : c f = j := by
      cases port with
      | third _ _ _ _ _ _ _ path _ => exact (path.endpoint P r c proper).1.symm.trans pColor
      | twoThirds _ _ _ _ _ _ path _ => exact (path.endpoint P r c proper).1.symm.trans pColor
    simp [relayRank,color,port.seed_height P r proper notRoot none]
  have onWalk {f : Face G} {b : Fin n}
      (entry : RelayNight222SourcePortOnWalk P r b v f vs es) : f ∈ vs := by
    obtain ⟨_,e,mem,side,_,_,_,_⟩ := entry
    exact walk.edges_on P r c _ j mem (by simp [side])
  have rankNodup : (vs.map (relayRank P r c j)).Nodup := by
    rw [order]
    exact List.nodup_range'
  have simple := List.Nodup.of_map _ rankNodup
  exact (List.nodup_map_iff_inj_on simple).mp rankNodup
    g (onWalk gOn) h (onWalk hOn) ((ranked g gPort).trans (ranked h hPort).symm)

/-- The ranked walks identify the seeds in the original source slots
with the seeds carrying all original outer strand prefixes. -/
theorem GuardedRelayResidual.source_ports_with_origins
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (ra : r.val ∈ A) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (pb : p.val ∈ B) (tc : t.val ∈ C)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut)
    (origins : RelayNight222SourceOrigins P r (A := A) (B := B)
      u v w p t cut.va cut.vc cut.ab cut.bt cut.ca) :
    ∃ seedP seedT, MixedPortSeed P r u p w seedP ∧ MixedPortSeed P r v t w seedT ∧
      RelayNight222SourcePortOnWalk P r source.baseA u seedP cut.va cut.ab ∧
      RelayNight222SourcePortOnWalk P r source.baseC v seedT cut.vc.reverse cut.ca.reverse ∧
      MiddleCaps P r (classColor A B) u v w seedP seedT p t cut.bt ∧
      (∀ e ∈ cut.bt, RelayNight222MiddleBand P r u v w p t e) ∧
      (∀ e ∈ cut.ab, RelayNight222SourceOrigin P r u seedP p e) ∧
      (∀ e ∈ cut.ca, RelayNight222SourceOrigin P r v seedT t e) := by
  classical
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  obtain ⟨abnd,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have pA : p.val ∉ A := fun ha => (List.pairwise_append.mp abnd).2.2 _ ha _ pb rfl
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have root : c r = 0 := by simp [c,classColor,ra]
  have p1 : c p = 1 := by simp [c,classColor,pA,pb]
  have t2 : c t = 2 := by simp [c,classColor,tA,tB]
  have pNe : c p ≠ c r := by rw [p1,root]; decide
  have tNe : c t ≠ c r := by rw [t2,root]; decide
  obtain ⟨pSeed,tSeed,pPort,tPort,pOn,tOn,caps,middle⟩ := source.ports
  obtain ⟨_,_,pSeed',tSeed',pPort',tPort',pOn',tOn',_,fromP,fromT⟩ := origins
  have walkP : RelayWalk P r c (c r) 1 r p cut.va cut.ab := root.symm ▸ cut.walkA
  have walkT : RelayWalk P r c (c r) 2 r t cut.vc.reverse cut.ca.reverse :=
    root.symm ▸ cut.walkC.reverse P r
  have orderT : cut.vc.reverse.map (relayRank P r c 2) = List.range' 1 (cut.ca.reverse.length+1) :=
    by simpa using cut.orderC
  have pSame := on_walk_seed_unique P r proper p1 pNe none walkP cut.orderA pPort pPort' pOn pOn'
  have tSame := on_walk_seed_unique P r proper t2 tNe none walkT orderT tPort tPort' tOn tOn'
  exact ⟨pSeed,tSeed,pPort,tPort,pOn,tOn,caps,middle,pSame.symm ▸ fromP,tSame.symm ▸ fromT⟩

#print axioms GuardedRelayResidual.source_ports_with_origins

end HeZhang.FacialMap.Sphere.Branch222
