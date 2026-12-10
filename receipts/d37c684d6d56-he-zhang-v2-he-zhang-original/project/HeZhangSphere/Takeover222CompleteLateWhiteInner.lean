import HeZhangSphere.Takeover222CompleteLateWhiteRim
import HeZhangSphere.Takeover222CompleteLateLong

namespace HeZhang.FacialMap.Sphere.Branch222

open Site Fold Seam Branch600 Branch330
open private two_thirds_higher from HeZhangSphere.Branch222FractionalCutTrace
open private high_join from HeZhangSphere.Takeover222CompleteHighProvenance
open private high_peak_partition from HeZhangSphere.Takeover222CompleteHighShore

variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private theorem late_white_plan_corner_eq {v b : Fin n} {q a g h : Face G} {z₁ z₂ : Site G}
    (two : TwoThirds P r q b v a) (vg : v ∈ g.val) (vh : v ∈ h.val)
    (th : Strand P r h z₁) (tg : Strand P r g z₂)
    (gHeight : height P r (corner g) = 6*(level P r v+1))
    (hHeight : height P r (corner h) = 6*(level P r v+1))
    (apart : ¬Via (fun z => 6*level P r v+4 < height P r z) z₁ z₂)
    {f : Face G} (vf : v ∈ f.val) (tf : Strand P r f z₂)
    (fHeight : height P r (corner f) = 6*(level P r v+1)) : f = g := by
  obtain ⟨_,k,_,qHeight,vHeight⟩ := two_thirds_trace P r two
  have aHeight := two.low.trans qHeight
  have vk : level P r v = k := by unfold level; omega
  have fa : f ≠ a := fun eq => by rw [eq,aHeight,vk] at fHeight; omega
  have ga : g ≠ a := fun eq => by rw [eq,aHeight,vk] at gHeight; omega
  have ha : h ≠ a := fun eq => by rw [eq,aHeight,vk] at hHeight; omega
  have fh : f ≠ h := by
    intro eq
    exact apart (high_join (via_symm (strand_above P r th (by omega))) (strand_above P r (eq ▸ tf) (by omega)))
  have gh : g ≠ h := by
    intro eq
    exact apart (high_join (via_symm (strand_above P r th (by omega))) (strand_above P r (eq ▸ tg) (by omega)))
  obtain ⟨L⟩ := link_exists (G := G) v
  obtain ⟨i,ia⟩ := L.corners a two.opposite
  obtain ⟨j,jh⟩ := L.corners h vh
  obtain ⟨l,lg⟩ := L.corners g vg
  obtain ⟨m,mf⟩ := L.corners f vf
  have ij : i ≠ j := by intro eq; exact ha (jh.symm.trans (eq.symm ▸ ia))
  have li : l ≠ i := by intro eq; exact ga (lg.symm.trans (eq.symm ▸ ia))
  have lj : l ≠ j := by intro eq; exact gh (lg.symm.trans (eq.symm ▸ jh))
  have mi : m ≠ i := by intro eq; exact fa (mf.symm.trans (eq.symm ▸ ia))
  have mj : m ≠ j := by intro eq; exact fh (mf.symm.trans (eq.symm ▸ jh))
  have eq : m = l := by omega
  exact mf.symm.trans (eq ▸ lg)

theorem GuardedRelayResidual.white_late_inner_plan
    {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (none : saddles P r = ∅)
    {u v w : Fin n} {p t : Face G} (uv : u ≠ v) (pb : p.val ∈ B) (tc : t.val ∈ C)
    (first : MixedExit P r u p w) (second : MixedExit P r v t w)
    (cut : GuardedRelayResidual P r A B C u v w p t)
    (source : RelayNight222Sources P r u v cut) (white : P.part v = true)
    {slot : ℕ → Option (Edge G)}
    (start : ∃ f : Face G, height P r (corner f) = 6*(level P r v+1) ∧
      v ∈ f.val ∧ StrandSlots P r f (center w) slot)
    (early : level P r u < level P r v) :
    ∃ (q a g h : Face G) (b : Fin n), TwoThirds P r q b v a ∧
      v ∈ g.val ∧ height P r (corner g) = 6*(level P r v+1) ∧ classColor A B g = 1 ∧
      StrandSlots P r g (center w) slot ∧
      v ∈ h.val ∧ b ∈ h.val ∧ b ∈ g.val ∧ g ≠ h ∧
      
      height P r (corner h) = 6*(level P r v+1) ∧ Strand P r h (corner t) ∧
      RelayNight222SourcePortOnWalk P r source.baseC v h cut.vc.reverse cut.ca.reverse := by
  let c := classColor (G := G) A B
  have proper := classColor_proper part ac bc cc
  have r0 : c r = 0 := by simp [c,classColor,ra]
  obtain ⟨_,_,sep⟩ := List.pairwise_append.mp (part.nodup_iff.mpr (faces_nodup G))
  have tA : t.val ∉ A := fun ha => sep _ (List.mem_append_left _ ha) _ tc rfl
  have tB : t.val ∉ B := fun hb => sep _ (List.mem_append_right _ hb) _ tc rfl
  have tC : c t = 2 := by simp [c,classColor,tA,tB]
  have uLow : height P r (center u) ≤ 6*level P r v+4 := by unfold level at early ⊢; omega
  have vLow : height P r (center v) ≤ 6*level P r v+4 := by
    have mod := height_mod P r (center v)
    simp [phase,white] at mod
    unfold level
    omega
  obtain ⟨_,_,_,tw⟩ := high_peak_partition P r part ac bc cc qa qb qc ra sq none pb tc first second uv uLow vLow
  obtain ⟨_,h,_,seed,_,entry,_⟩ := source.ports
  cases seed with
  | third _ _ _ _ third _ _ _ _ => simp [third.black] at white
  | @twoThirds b v w q a h g t two hg bh vh bg vg out inside =>
    obtain ⟨_,k,_,_,vHeight⟩ := two_thirds_trace P r two
    have vk : level P r v = k := by unfold level; omega
    have heightOf {d : Face G} (bd : b ∈ d.val) (vd : v ∈ d.val) :
        height P r (corner d) = 6*(level P r v+1) := by
      have rise := (two_thirds_higher P r two bd vd).1
      omega
    have hi := heightOf bh vh
    have gi := heightOf bg vg
    have h2 : c h = 2 := (out.endpoint P r c proper).1.symm.trans tC
    have q0 : c q = 0 := (fan_root_color P r c proper two.fan).trans r0
    have gq : g ≠ q := fun eq => two.outside (eq ▸ vg)
    have g0 : c g ≠ 0 := fun eq => gq (around_distinct G c proper bg two.fan.2.1 (eq.trans q0.symm))
    have g2 : c g ≠ 2 := fun eq => hg (around_distinct G c proper bh bg (h2.trans eq.symm))
    have g1 : c g = 1 := (by decide : ∀ x : ZMod 3, x ≠ 0 → x ≠ 2 → x = 1) _ g0 g2
    obtain ⟨f,fh,vf,path⟩ := start
    have eq := late_white_plan_corner_eq P r two vg vh out inside gi hi tw vf (path.route P r) fh
    have plan : StrandSlots P r g (center w) slot := eq ▸ path
    exact ⟨q,a,g,h,b,two,vg,gi,g1,plan,vh,bh,bg,hg.symm,hi,out,entry⟩

#print axioms GuardedRelayResidual.white_late_inner_plan

end HeZhang.FacialMap.Sphere.Branch222
