import HeZhangSphere.Branch330Peer
import HeZhangSphere.Branch330First

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The actual anchor is a white first-residue tip or the incoming
black fan of a two-thirds saddle. -/
def FractionalAnchorGeometry (x : Fin n) : Prop :=
  WhiteAnchorLowPair P r x ∧
    (P.part x = false → ∃ (u t : Face G) (w : Fin n), TwoThirds P r u x w t)

def Filled (A B C : List (List (Fin n))) : Prop :=
  ∃ (x : Fin n) (p c : Face G) (f : Fin n → ℚ), p.val ∈ B ∧ c.val ∈ C ∧ x ∈ c.val ∧ arity P r p = 0 ∧
    Binary P f ∧ (supp P f).card = 2*A.length+B.length ∧ (∀ e, atVertex x e → load P f e = 1) ∧
    FractionalBands P r x f ∧ AnchorFirstInward P r x f ∧ FractionalAnchorGeometry P r x ∧
    ∀ q, occupancyQ P f q = arity P r q + (if q = r then 1 else 0) +
      (if q = p then 1 else 0) + (if q = c then 1 else 0)

private def OpenAt (v peer : Fin n) (z : Site G) :=
  height P r (center v) < height P r z ∨ z = center peer

private def Fork (v : Fin n) :=
  ∃ x y : Fin n, x ≠ y ∧ CenterPeak P r x ∧ CenterPeak P r y ∧
    Via (OpenAt P r v v) (center v) (center x) ∧ Via (OpenAt P r v v) (center v) (center y) ∧
    ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
      ¬Via (OpenAt P r v peer) (center x) (center y)

private theorem wider {D E : Site G → Prop} (incl : ∀ s, D s → E s) {a b} (p : Via D a b) :
    Via E a b := ⟨incl _ p.1,p.2.mono (fun _ _ e => ⟨e.1,incl _ e.2.1,incl _ e.2.2⟩)⟩

private theorem thenVia {D : Site G → Prop} {a b c} (p : Via D a b) (q : Via D b c) :
    Via D a c := ⟨p.1,p.2.trans q.2⟩

private theorem fork_of_sides {v x y : Fin n} {s t : Site G}
    (sx : Spoke (center v) s) (ty : Spoke (center v) t)
    (a : Via (fun z => height P r (center v) < height P r z) s (center x))
    (b : Via (fun z => height P r (center v) < height P r z) t (center y))
    (px : CenterPeak P r x) (py : CenterPeak P r y) (ne : x ≠ y)
    (sep : ∀ p, v ≠ p → height P r (center v) ≤ height P r (center p) → ¬Via (OpenAt P r v p) s t) :
    Fork P r v := by
  have walk {s : Site G} {x : Fin n} (st : Spoke (center v) s)
      (a : Via (fun z => height P r (center v) < height P r z) s (center x)) :
      Via (OpenAt P r v v) (center v) (center x) :=
    thenVia (⟨Or.inr rfl,Relation.ReflTransGen.single ⟨st,Or.inr rfl,Or.inl a.1⟩⟩) (wider (fun _ => Or.inl) a)
  refine ⟨x,y,ne,px,py,walk sx a,walk ty b,?_⟩
  intro p vp le path
  exact sep p vp le (thenVia (wider (fun _ => Or.inl) a) (thenVia path (via_symm (wider (fun _ => Or.inl) b))))

variable {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
variable (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
variable (ra : r.val ∈ A) (sq : r.val.length = 4)
include part ac bc cc qa qb qc ra sq

private theorem fill_or_fork {v : Fin n} (crit : Critical P r (center v)) :
    Filled P r A B C ∨ Fork P r v := by
  classical
  rcases crit with ⟨u,h⟩ | ⟨u,b,t,h⟩
  · obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp u.property) h.incident
    have fill {l g p} (tl : Touch u.val v l) (lg : l ∈ (g : Face G).val) (off : v ∉ g.val)
        (rise : height P r (corner g) = height P r (corner u)+6) (arm : Strand P r g (corner p)) :
        Filled P r A B C := by
      obtain ⟨w,p,c,F,touch,white,data⟩ := third_tip_fill P r part ac bc cc qa qb qc ra sq h tl lg off rise arm
      obtain ⟨pb,cm,wc,peak,bin,cost,full,bands,first,occ⟩ := data
      have wWhite : P.part w = true := by
        simp [P.cross _ _ (touch_adj (List.mem_toFinset.mp u.property) touch),h.black]
      exact ⟨w,p,c,F,pb,cm,wc,peak,bin,cost,full,bands,first,
        ⟨white,fun black => by simp [wWhite] at black⟩,occ⟩
    rcases follow_side P r h tx with ⟨s,ps,path⟩|⟨g,p,lg,off,rise,arm⟩
    · rcases follow_side P r h ty with ⟨t,pt,other⟩|⟨g,p,lg,off,rise,arm⟩
      · have ne : s ≠ t := by rintro rfl; exact third_split P r h tx ty xy (thenVia path (via_symm other))
        exact Or.inr (fork_of_sides P r (.across (touch_adj (List.mem_toFinset.mp u.property) tx))
          (.across (touch_adj (List.mem_toFinset.mp u.property) ty)) path other ps pt ne
          (fun _ => third_split_with_peer P r h tx ty xy))
      · exact Or.inl (fill ty lg off rise arm)
    · exact Or.inl (fill tx lg off rise arm)
  · obtain ⟨i,j,ij,bi,wi,bj,wj,⟨x,a⟩,⟨y,d⟩⟩ := two_thirds_strands P r h
    have fill {g p} (bg : b ∈ (g : Face G).val) (wg : v ∈ g.val) (arm : Strand P r g (corner p)) : Filled P r A B C :=
      by
        obtain ⟨p,c,F,pb,cm,bc',peak,bin,cost,full,bands,first,occ⟩ :=
          two_thirds_tip_fill P r part ac bc cc qa qb qc ra sq h bg wg arm
        exact ⟨b,p,c,F,pb,cm,bc',peak,bin,cost,full,bands,first,
          ⟨(fun white => by simp [h.fan.1] at white),(fun _ => ⟨u,t,v,h⟩)⟩,occ⟩
    obtain ⟨col,prop⟩ := face_three_color G
    have up {g : Face G} (bg : b ∈ g.val) (wg : v ∈ g.val) : height P r (center v) < height P r (corner g) := by
      have rise := h.fan.2.2 g bg (fun eq => h.outside (eq ▸ wg))
      obtain ⟨_,_,_,pk,vh⟩ := two_thirds_trace P r h
      omega
    cases x with
    | corner p => exact Or.inl (fill bi wi a)
    | center x =>
      cases y with
      | corner p => exact Or.inl (fill bj wj d)
      | center y =>
        refine Or.inr (fork_of_sides P r (.back wi) (.back wj) (strand_above P r a (up bi wi))
          (strand_above P r d (up bj wj)) (a.endpoint P r col prop) (d.endpoint P r col prop)
          (fun e => two_thirds_distinct P r h ij bi wi bj wj a d (congrArg center e)) ?_)
        intro peer ne le walk
        have sep := two_thirds_split_with_peer P r h ne le
        rcases two_thirds_sides P r h ij bi wi bj wj with ⟨l,k⟩|⟨l,k⟩
        · exact sep (l.symm ▸ k.symm ▸ walk)
        · exact sep (l.symm ▸ k.symm ▸ via_symm walk)

/-- With two distinct fractional saddles at least one side permits the full
integer-peak splice. The comparison allows equal heights and equal residues. -/
theorem double_fractional_fill {u v : Fin n} (uv : u ≠ v) (cu : Critical P r (center u))
    (cv : Critical P r (center v)) : Filled P r A B C := by
  classical
  by_contra none
  have fork {z} (h : Critical P r (center z)) :=
    (fill_or_fork P r part ac bc cc qa qb qc ra sq h).resolve_left none
  let peaks := Finset.univ.filter (CenterPeak P r)
  have count := fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  have lim := saddle_counts P r sq
  simp only [decide_eq_true_eq] at count
  have cap : peaks.card ≤ 2 := count.trans ((Nat.le_add_left _ _).trans lim)
  have conflict {a b : Fin n} (ne : a ≠ b) (lo : height P r (center a) ≤ height P r (center b))
      (early : Fork P r a) (late : Fork P r b) : False := by
    obtain ⟨s,t,st,ps,pt,_,_,sep⟩ := early
    obtain ⟨x,y,xy,px,py,ax,ay,_⟩ := late
    have pair (i j : Fin n) (ij : i ≠ j) (pi : CenterPeak P r i) (pj : CenterPeak P r j) :
        ({i,j} : Finset (Fin n)) = peaks := by
      apply Finset.eq_of_subset_of_card_le _ (by simpa [ij] using cap)
      intro z hz
      rcases Finset.mem_insert.mp hz with e|e
      · simp [peaks,e,pi]
      · simp [peaks,Finset.mem_singleton.mp e,pj]
    have same := (pair s t st ps pt).trans (pair x y xy px py).symm
    have walk := thenVia (via_symm ax) ay
    have lifted := wider (E := OpenAt P r a b) (fun z (hz : OpenAt P r b b z) => hz.imp (lo.trans_lt) id) walk
    have get {i : Fin n} (m : i ∈ ({s,t} : Finset (Fin n))) : i = x ∨ i = y := by
      rw [same] at m; simpa using m
    rcases get (i := s) (by simp) with e|e <;> rcases get (i := t) (by simp) with f|f
    · exact st (e.trans f.symm)
    · exact sep b ne lo (e.symm ▸ f.symm ▸ lifted)
    · exact sep b ne lo (e.symm ▸ f.symm ▸ via_symm lifted)
    · exact st (e.trans f.symm)
  rcases le_total (height P r (center u)) (height P r (center v)) with le|le
  · exact conflict uv le (fork cu) (fork cv)
  · exact conflict uv.symm le (fork cv) (fork cu)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.double_fractional_fill
