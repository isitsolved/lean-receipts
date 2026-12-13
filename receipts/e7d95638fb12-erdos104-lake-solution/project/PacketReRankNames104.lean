import PacketReTrackTyped104
/-! Full six- and eight-axis exclusions for PacketBoard.
The moving physical first point may be an algebraic lift of its packet.
All specialization arguments use actual finite witnesses from the links. -/
namespace UnitCircleNetwork.T4.QE.Packets
open Lean.Grind Chords Chords.Jets Chords.Jets.Marked Chords.T3Fiber Atoms

variable {F A D X Y : Type} [Field F] {n k b d h : Nat}
  {B C : Chords.Base F} {S : Algebra A F}
  {V : D → Link F} {W : Link F} {U : D → Allowed F}
  {a a' p p' q q' r t : Pt F} {l : List F}


def Marker (B : Chords.Base F) (W : Link F) :=
  ∀ a b q r, W a q r → Full B (xy a ++ xy b) →
    ∃ p c, Triple p q r c ∧ Over (hull B (xy a)) p ∧ Varies (hull B (xy b)) p

theorem markerId (tri : ∀ i a q r, V i a q r → ∃ c, Triple a q r c) :
    Bind (fun i B => Marker B (V i)) := by
  refine ⟨[],?_⟩
  intro i B _ a b q r e f
  obtain ⟨c,h⟩ := tri _ _ _ _ e
  exact ⟨a,c,h,pairOver,projection f⟩

theorem markerPrune (m : Bind (fun i B => Marker B (V i))) :
    Bind (fun i B => Marker B (pruned (V i))) :=
  m.imp (fun _ _ w a b q r h => w a b q r h.1)

/-- A free two-coordinate parameter cannot make a pre-existing scalar
algebraic. Work over the enlarged ground and count 3 axes against 2. -/
theorem eraseFresh (f : PlaneFree (hull B (xy a++l)) q')
    (s : Over (hull B (xy q'++l)) a) : Over (hull B l) a := by
  apply Marked.unpack
  intro z hz
  apply Classical.byContradiction
  intro n
  have one : Full (hull B l) [z] := by
    apply Fresh.full
    refine ⟨?_,trivial⟩
    intro bad
    have emp : InBase (hull (hull B l) []) (closure (hull B l)) :=
      hull.inc closure.incl relativeInv (by intro x e; contradiction)
    exact n (closure.join emp bad)
  have u : InBase (hull B l) (span B (xy a++l)) :=
    hull.inc span.base relativeInv
      (fun x hx => span.arg _ (List.mem_append.mpr (.inr hx)))
  have v : PlaneFree (hull (hull B l) [z]) q' := by
    apply f.weaken
    apply hull.inc u relativeInv
    intro x h
    have e : x=z := List.mem_singleton.mp h
    subst x
    exact span.arg _ (List.mem_append.mpr (.inl hz))
  have exchangeQ : InBase (hull B (xy q'++l)) (hull (hull B l) (xy q')) :=
    incTrans (Marked.split (A:=B) (l:=xy q') (r:=l)) Jets.join.swap
  have h : (span (hull B l) (xy q')).mem z :=
    closure.mono exchangeQ (Marked.pack s _ hz)
  have three : Full (hull B l) (xy q' ++ [z]) := Marked.Plane.full v one
  have count := three (xy q') (by
    intro x e
    rcases List.mem_append.mp e with y|y
    · exact span.arg _ y
    · exact (List.mem_singleton.mp y).symm ▸ h)
  simp [xy] at count

/-- The chain of three opposite finite fibers determines the first row
over q' and the other three row packets, and the other side determines q. -/
theorem pathForce (f : Forward B W)
    (m : Forward B (fun a r q => W a q r)) (v : Reverse B W)
    (e : W a q r) (e' : W a' q' r) (j : W p q t) (j' : W p' q' t) :
    Over (hull B (xy q' ++ (xy p++xy p'++xy a'))) a ∧
    Over (Jets.join B (xy q') (xy p++xy p')) q := by
  let small := xy q' ++ (xy p++xy p')
  let large := xy q' ++ (xy p++xy p'++xy a')
  have left : Over (hull B small) p := stored (by intro x y; simp [small,y])
  have right : Over (hull B small) p' := stored (by intro x y; simp [small,y])
  have col : Over (hull B small) q' := stored (by intro x y; simp [small,y])
  have z : Over (hull B small) q := m j small left (f j' small right col)
  have le : small ⊆ large := by
    intro x y
    simp only [small,large,List.mem_append] at y ⊢
    grind
  have secondEnd : Over (hull B large) a' := stored (by intro x y; simp [large,y])
  have found : Over (hull B large) r := f e' large secondEnd (overExtend col le)
  exact ⟨v e large (overExtend z le) found,
    z.lift (Marked.split (A:=B) (l:=xy q') (r:=xy p++xy p'))⟩

theorem noSix [IsCharP F 0] (cl : T3Fiber.Closed F) (n : Plenty B)
    (mark : Marker B W) (f : Forward B W)
    (m : Forward B (fun a r q => W a q r)) (v : Reverse B W)
    (row : Full B (xy a++xy a'++xy p')) : ¬projected W a a' p' := by
  rintro ⟨p,k⟩
  let L := xy p++xy p'++xy a'
  change Broad (share W a a' p p') at k
  have nil : Full (hull B (xy a++L)) [] := Fresh.full trivial
  obtain ⟨q',colHit,col⟩ := Broad.full k (n.extend (xy a++L)) nil
  obtain ⟨q,⟨r,e,e'⟩,t,j,j'⟩ := colHit
  have free : PlaneFree (hull B (xy a++L)) q' :=
    (fullPlane (p:=q') (l:=[]) col).weaken span.base
  have prime : PlaneFree (hull B L) q' := free.weaken
    (hull.inc span.base relativeInv
      (fun _ h => span.arg _ (List.mem_append.mpr (.inr h))))
  obtain ⟨u,c,tri,pos,moves⟩ := mark a a' q r e row.sublist
  have swap : Full B (xy a++xy p'++xy a') :=
    row.permute (by intro x h; simp at h ⊢; grind)
      (by simp only [List.length_append]; omega)
  obtain ⟨z,d⟩ := pathForce f m v e e' j j'
  have reduced : Over (hull B L) a := eraseFresh (l:=L) (a:=a) (q':=q') free z
  have third : Over (hull B (xy q'++xy a')) r :=
    f e' (xy q'++xy a') (stored (by intro x h; simp [h])) (stored (by intro x h; simp [h]))
  have fore : Over (hull B (xy r++xy a')) q' :=
    m e' (xy r++xy a') (stored (by intro x h; simp [h])) (stored (by intro x h; simp [h]))
  have back : Over (hull B (xy r++xy q')) a' :=
    v e' (xy r++xy q') (stored (by intro x h; simp [h])) (stored (by intro x h; simp [h]))
  exact Marked.contradiction (A:=B) (p:=u) (q:=q) (s:=r) (c:=c) (a:=a) (a':=a')
    (b:=p) (b':=p') (q':=q') (hasRoots cl) tri swap prime reduced pos moves
    (third.lift (Marked.split (A:=B) (l:=xy q') (r:=xy a')))
    (fore.lift (Marked.split (A:=B) (l:=xy r) (r:=xy a')))
    (back.lift (Marked.split (A:=B) (l:=xy r) (r:=xy q'))) d

theorem Uniform.sixth [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (g : Uniform V) (mark : Bind (fun i B => Marker B (V i))) (b : ∀ i, Bounded (V i) k)
    (i : D) :
    ∃ B, Plenty B ∧ ∀ a a' p', Full B (xy a++xy a'++xy p') → ¬projected (V i) a a' p' := by
  have x := g.forward cl big.infinite (fun j a q => ⟨k,(b j).right a q⟩)
  have y := g.swap.forward cl big.infinite (fun j a r => ⟨k,(b j).middle a r⟩)
  have z := g.reverse cl big.infinite (fun j q r => ⟨k,(b j).left q r⟩)
  obtain ⟨B,h,o,u,w,l⟩ := (mark.join (x.join (y.join z))).enough big i
  refine ⟨B,h,?_⟩
  intro a a' p' row
  exact noSix (a:=a) (a':=a') (p':=p') (W:=V i) cl h o u w l row

theorem Uniform.ninth [IsCharP F 0] (cl : T3Fiber.Closed F) (big : Large F)
    (g : Uniform V) (cyc : ∀ i q r, Small (fun a => V i a q r)) (i : D) :
    ∃ B, Plenty B ∧ ∀ a a' p p', Full B (xy a++xy a'++xy p++xy p') →
      ¬Packets.high (V i) a a' p p' := by
  obtain ⟨B,h,r⟩ := (g.reverse cl big.infinite cyc).enough big i
  refine ⟨B,h,?_⟩
  intro a a' p p' row
  let L := xy a++xy a'++xy p++xy p'
  have bound : Small (share (V i) a a' p p') := by
    refine (g.limits cl big.infinite).bound cl big.infinite (i,(a,a'),p,p') (h.extend L) ?_
    intro q' hit
    change share (V i) a a' p p' q' at hit
    obtain ⟨q,⟨s,e,t⟩,u,x,y⟩ := hit
    exact noNinth (A:=B) (a:=a) (a':=a') (b:=p) (b':=p') (q':=q') r row e t x y
  exact bound.avoid

end UnitCircleNetwork.T4.QE.Packets

#check UnitCircleNetwork.T4.QE.Packets.markerId
#print axioms UnitCircleNetwork.T4.QE.Packets.markerId
#check UnitCircleNetwork.T4.QE.Packets.markerPrune
#print axioms UnitCircleNetwork.T4.QE.Packets.markerPrune
#check UnitCircleNetwork.T4.QE.Packets.eraseFresh
#print axioms UnitCircleNetwork.T4.QE.Packets.eraseFresh
#check UnitCircleNetwork.T4.QE.Packets.pathForce
#print axioms UnitCircleNetwork.T4.QE.Packets.pathForce
#check UnitCircleNetwork.T4.QE.Packets.noSix
#print axioms UnitCircleNetwork.T4.QE.Packets.noSix
#check UnitCircleNetwork.T4.QE.Packets.Uniform.sixth
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.sixth
#check UnitCircleNetwork.T4.QE.Packets.Uniform.ninth
#print axioms UnitCircleNetwork.T4.QE.Packets.Uniform.ninth
