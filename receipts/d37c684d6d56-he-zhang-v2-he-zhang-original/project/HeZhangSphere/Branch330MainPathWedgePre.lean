import HeZhangSphere.Branch330MainPathRay
import HeZhangSphere.WedgeProfile

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n}
variable {P Q : Bipartition G} {r : Face G} {A B C : List (List (Fin n))}

private theorem inward_predecessor_unique {p q a : Face G} {b x y w z : Fin n}
    (one : Inward P r p a x w) (two : Inward P r q a y z) (high : HighWedge P r a b) :
    p = q ∧ x = y := by
  have away {f : Face G} {v t : Fin n} (m : Inward P r f a v t) : ¬Touch a.val b t :=
    fun touch => Nat.lt_asymm high.high (m.flankLow _ touch.symm)
  have wz : w = z := by
    by_contra ne
    obtain ⟨i,j,ij,bi,bj⟩ := two_neighbors (List.mem_toFinset.mp a.property) high.onFace
    have white {v : Fin n} (touch : Touch a.val b v) : P.part v = true := by
      simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp a.property) touch),high.black]
    have nodup : [i,j,w,z].Nodup := by
      simp [ij,ne,show i ≠ w from fun e => away one (e ▸ bi),
        show j ≠ w from fun e => away one (e ▸ bj),
        show i ≠ z from fun e => away two (e ▸ bi),
        show j ≠ z from fun e => away two (e ▸ bj)]
    have count := packing_length _ (a.val.filter P.part) nodup
      (by simp [(touch_ends bi).2,(touch_ends bj).2,one.target,two.target,
        one.white,two.white,white bi,white bj])
    have half := face_whites P a
    have len := (G.facial _ (List.mem_toFinset.mp a.property)).2
    simp at count
    omega
  subst z
  have xy := next_white_unique one.target (G.symmetric _ _ one.across)
    (G.symmetric _ _ two.across) ((one.tips P r a).2.mpr rfl).2 ((two.tips P r a).2.mpr rfl).2
  subst y
  obtain ⟨col,proper⟩ := face_three_color G
  exact ⟨around_distinct G col proper one.start.onFace two.start.onFace
    ((one.same_color P r col proper).trans (two.same_color P r col proper).symm),rfl⟩

/-- If a band contains no peaks or increase in the number of high wedges,
every upper high wedge has its actual preceding rhombus. -/
theorem high_wedge_predecessor_of_equal {h : ℕ} {g : Face G} {b : Fin n}
    (noCenter : ∀ x, ¬CenterPeak P r x)
    (noCorner : ∀ q : Face G, height P r (corner q) = 6*(h+1) → arity P r q ≠ 0)
    (count : (levelHighWedges P r h).card = (levelHighWedges P r (h+1)).card)
    (gh : height P r (corner g) = 6*(h+1)) (wedge : HighWedge P r g b) :
    ∃ (q : Face G) (x w : Fin n), height P r (corner q) = 6*h ∧ Inward P r q g x w := by
  classical
  let X := ↥(levelHighWedges P r h)
  let Y := ↥(levelHighWedges P r (h+1))
  have forward (p : X) : ∃ (q : Face G) (b w : Fin n),
      Inward P r p.val.1 q p.val.2 w ∧ height P r (corner q) = 6*(h+1) ∧ HighWedge P r q b := by
    obtain ⟨ph,pW⟩ := (mem_levelHighWedges P r).mp p.property
    rcases first_step P r pW with top|⟨w,_,top|⟨q,move⟩⟩
    · exact False.elim (noCenter _ top)
    · exact False.elim (noCenter _ top)
    have qH : height P r (corner q) = 6*(h+1) := by have := move.rise; omega
    obtain ⟨b,cont⟩ := (move.continues P r).resolve_left (noCorner q qH)
    exact ⟨q,b,w,move,qH,cont⟩
  choose q b' w move heights high using forward
  let advance (p : X) : Y :=
    ⟨(q p,b' p),(mem_levelHighWedges P r).mpr ⟨heights p,high p⟩⟩
  have inj : Function.Injective advance := by
    intro i j eq
    have faceEq : q i = q j := congrArg (fun t : Y => t.val.1) eq
    obtain ⟨sourceEq,centerEq⟩ := inward_predecessor_unique (move i)
      (faceEq.symm ▸ move j) (high i)
    exact Subtype.ext (Prod.ext sourceEq centerEq)
  have surj := ((Fintype.bijective_iff_injective_and_card advance).mpr
    ⟨inj,by simpa only [X,Y,Fintype.card_coe] using count⟩).2
  let out : Y := ⟨(g,b),(mem_levelHighWedges P r).mpr ⟨gh,wedge⟩⟩
  obtain ⟨i,eq⟩ := surj out
  have hi := ((mem_levelHighWedges P r).mp i.property).1
  have qg : q i = g := congrArg (fun t : Y => t.val.1) eq
  exact ⟨i.val.1,i.val.2,w i,hi,qg ▸ move i⟩

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.high_wedge_predecessor_of_equal
