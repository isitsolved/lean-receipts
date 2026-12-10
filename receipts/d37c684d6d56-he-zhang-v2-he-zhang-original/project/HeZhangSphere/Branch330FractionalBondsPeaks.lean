import HeZhangSphere.Branch330FractionalBondsRays
import HeZhangSphere.Branch330Double

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600 Seam Branch411
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

private def Upper (v : Fin n) (t : Site G) := height P r (center v) < height P r t
private def UpperWith (v peer : Fin n) (t : Site G) := Upper P r v t ∨ t = center peer
private def PeakSite (p : Face G) (t : Site G) :=
  t = corner p ∨ ∃ v, t = center v ∧ CenterPeak P r v

private theorem via_mono {D E : Site G → Prop} {a b : Site G}
    (sub : ∀ t, D t → E t) (path : Via D a b) : Via E a b :=
  ⟨sub _ path.1,path.2.mono (fun _ _ e => ⟨e.1,sub _ e.2.1,sub _ e.2.2⟩)⟩

private theorem via_then {D : Site G → Prop} {a b c : Site G}
    (p : Via D a b) (q : Via D b c) : Via D a c := ⟨p.1,p.2.trans q.2⟩

private theorem via_end {D : Site G → Prop} {a b : Site G} (p : Via D a b) : D b :=
  (via_symm p).1

private theorem integer_endpoint {p g q : Face G} {v : Fin n}
    (slots : ∀ w : Face G, arity P r w = if w = r ∨ w = p then 0 else 1)
    (hi : Upper P r v (corner g)) (arm : Strand P r g (corner q)) :
    q = p := by
  obtain ⟨c,proper⟩ := face_three_color G
  have zero := (arm.endpoint P r c proper).2
  have hq := via_end (strand_above P r arm hi)
  have qr : q ≠ r := by
    intro eq
    change height P r (center v) < height P r (corner q) at hq
    rw [eq,root_height] at hq
    omega
  apply Classical.byContradiction
  intro qp
  rw [slots,if_neg (by simp [qr,qp])] at zero
  omega

/-- Either fractional saddle type has two actual upper endpoints, and
its two branches cannot be rejoined by admitting a later saddle. -/
private theorem fractional_fork_endpoints {v : Fin n} (crit : Critical P r (center v))
    {p : Face G} (slots : ∀ q : Face G, arity P r q = if q = r ∨ q = p then 0 else 1) :
    ∃ u t : Site G, u ≠ t ∧ PeakSite P r p u ∧ PeakSite P r p t ∧
      Upper P r v u ∧ Upper P r v t ∧
      Via (UpperWith P r v v) (center v) u ∧ Via (UpperWith P r v v) (center v) t ∧
      ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
        ¬Via (UpperWith P r v peer) u t := by
  have attach {i j u t : Site G} (si : Spoke (center v) i) (sj : Spoke (center v) j)
      (a : Via (Upper P r v) i u) (b : Via (Upper P r v) j t)
      (peakU : PeakSite P r p u) (peakT : PeakSite P r p t)
      (sep : ¬Via (Upper P r v) i j)
      (peerSep : ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
        ¬Via (UpperWith P r v peer) i j) :
      ∃ u t : Site G, u ≠ t ∧ PeakSite P r p u ∧ PeakSite P r p t ∧
        Upper P r v u ∧ Upper P r v t ∧
        Via (UpperWith P r v v) (center v) u ∧ Via (UpperWith P r v v) (center v) t ∧
        ∀ peer : Fin n, v ≠ peer → height P r (center v) ≤ height P r (center peer) →
          ¬Via (UpperWith P r v peer) u t := by
    have neq : u ≠ t := fun e => sep (via_then a (e.symm ▸ via_symm b))
    have beginAt {i u : Site G} (step : Spoke (center v) i) (path : Via (Upper P r v) i u) :
      Via (UpperWith P r v v) (center v) u :=
      via_then ⟨Or.inr rfl,Relation.ReflTransGen.single ⟨step,Or.inr rfl,Or.inl path.1⟩⟩
        (via_mono (fun _ => Or.inl) path)
    refine ⟨u,t,neq,peakU,peakT,via_end a,via_end b,beginAt si a,beginAt sj b,?_⟩
    intro peer ne le path
    exact peerSep peer ne le (via_then (via_mono (fun _ => Or.inl) a)
      (via_then path (via_symm (via_mono (fun _ => Or.inl) b))))
  rcases crit with ⟨q,third⟩|⟨q,b,d,second⟩
  · obtain ⟨i,j,ij,ti,tj⟩ := two_neighbors (List.mem_toFinset.mp q.property) third.incident
    have run {w : Fin n} (tw : Touch q.val v w) :
        ∃ z : Site G, PeakSite P r p z ∧ Via (Upper P r v) (center w) z := by
      rcases follow_side P r third tw with ⟨a,pk,path⟩ | ⟨g,q',wg,_,rise,arm⟩
      · exact ⟨center a,Or.inr ⟨a,rfl,pk⟩,path⟩
      have times := third_side_high P r third tw
      have hi : Upper P r v (corner g) := by unfold Upper; omega
      have wi : Upper P r v (center w) := by unfold Upper; omega
      have peak := integer_endpoint P r slots hi arm
      exact ⟨corner q',Or.inl (congrArg corner peak),
        via_then ⟨wi,Relation.ReflTransGen.single ⟨.back wg,wi,hi⟩⟩ (strand_above P r arm hi)⟩
    obtain ⟨u,pu,a⟩ := run ti
    obtain ⟨t,pt,b⟩ := run tj
    exact attach (.across (touch_adj (List.mem_toFinset.mp q.property) ti))
      (.across (touch_adj (List.mem_toFinset.mp q.property) tj)) a b pu pt
      (third_split P r third ti tj ij) (fun peer ne le => third_split_with_peer P r third ti tj ij ne le)
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨u,a⟩,⟨t,d⟩⟩ := two_thirds_strands P r second
    have run {g : Face G} {z : Site G} (bg : b ∈ g.val) (vg : v ∈ g.val) (arm : Strand P r g z) :
        PeakSite P r p z ∧ Via (Upper P r v) (corner g) z := by
      have rise := second.fan.2.2 g bg (fun e => second.outside (e ▸ vg))
      obtain ⟨_,_,_,base,cv⟩ := two_thirds_trace P r second
      have hi : Upper P r v (corner g) := by unfold Upper; omega
      refine ⟨?_,strand_above P r arm hi⟩
      cases z with
      | corner a => exact Or.inl (congrArg corner (integer_endpoint P r slots hi arm))
      | center a =>
        obtain ⟨c,proper⟩ := face_three_color G
        exact Or.inr ⟨a,rfl,arm.endpoint P r c proper⟩
    obtain ⟨pu,au⟩ := run bi vi a
    obtain ⟨pt,at'⟩ := run bj vj d
    have orient {D : Site G → Prop}
        (split : ¬Via D (corner (left G (undirected (dartOf G second.across))))
          (corner (right G (undirected (dartOf G second.across))))) :
        ¬Via D (corner i) (corner j) := by
      rcases two_thirds_sides P r second ij bi vi bj vj with ⟨l,h⟩|⟨l,h⟩ <;> rw [l,h] at split
      · exact split
      · exact fun walk => split (via_symm walk)
    exact attach (.back vi) (.back vj) au at' pu pt (orient (two_thirds_split P r second))
      (fun peer ne le => orient (two_thirds_split_with_peer P r second ne le))

variable {A B C : List (List (Fin n))}
variable (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
variable (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
include part ac bc cc qa qb qc

/-- When the only integer peak is B, all fractional peaks are above a
common lower bound on the actual fractional saddle heights. With two
saddles a shared pair of endpoints would violate peer separation. -/
theorem fractional_peaks_above_critical_floor (ra : r.val ∈ A) (sq : r.val.length = 4)
    {p : Face G} (slots : ∀ q : Face G, arity P r q = if q = r ∨ q = p then 0 else 1)
    (hit : ∃ v : Fin n, Critical P r (center v)) {H : ℕ}
    (floor : ∀ v : Fin n, Critical P r (center v) → H ≤ height P r (center v)) :
    ∀ x, CenterPeak P r x → H < height P r (center x) := by
  classical
  intro x px
  apply lt_of_not_ge
  intro low
  obtain ⟨v,cv⟩ := hit
  let peaks := Finset.univ.filter (CenterPeak P r)
  let critical := Finset.univ.filter (fun z : Fin n => Critical P r (center z))
  have count : peaks.card ≤ critical.card := by
    simpa [peaks,critical] using fractional_peaks_le P r part ac bc cc qa qb qc ra sq
  have all : critical.card ≤ 2 := by
    have lim := saddle_counts P r sq
    dsimp [critical]
    omega
  obtain ⟨a,b,ab,pa,pb,ha,hb,va,vb,split⟩ := fractional_fork_endpoints P r cv slots
  have atleast {v : Fin n} (cv : Critical P r (center v)) {a b : Site G}
      (ab : a ≠ b) (ap : PeakSite P r p a) (bp : PeakSite P r p b)
      (ah : Upper P r v a) (bh : Upper P r v b) :
      ∃ y, CenterPeak P r y ∧ H < height P r (center y) := by
    rcases ap with az|⟨y,ay,yp⟩
    · rcases bp with bz|⟨y,by',yp⟩
      · exact False.elim (ab (az.trans bz.symm))
      · exact ⟨y,yp,(floor v cv).trans_lt (by simpa [Upper,by'] using bh)⟩
    · exact ⟨y,yp,(floor v cv).trans_lt (by simpa [Upper,ay] using ah)⟩
  obtain ⟨y,py,yh⟩ := atleast cv ab pa pb ha hb
  have xy : x ≠ y := fun e => by rw [e] at low; omega
  have same {z : Fin n} (pz : CenterPeak P r z) (hi : H < height P r (center z)) : z = y := by
    apply Classical.byContradiction
    intro zy
    have xz : x ≠ z := fun e => by rw [e] at low; omega
    have sub : ({x,y,z} : Finset (Fin n)) ⊆ peaks := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl|rfl <;> simp [peaks,px,py,pz]
    have large := Finset.card_le_card sub
    have yz : y ≠ z := fun e => zy e.symm
    simp [xy,xz,yz] at large
    omega
  by_cases hSingle : ∀ w : Fin n, Critical P r (center w) → w = v
  · have small : critical.card ≤ 1 := (Finset.card_le_card (show critical ⊆ {v} from
      fun w wm => Finset.mem_singleton.mpr (hSingle w (Finset.mem_filter.mp wm).2))).trans_eq
      (Finset.card_singleton v)
    have sub : ({x,y} : Finset (Fin n)) ⊆ peaks := by
      intro w wm
      simp only [Finset.mem_insert,Finset.mem_singleton] at wm
      rcases wm with rfl|rfl <;> simp [peaks,px,py]
    have large := Finset.card_le_card sub
    simp [xy] at large
    omega
  push_neg at hSingle
  obtain ⟨w,cw,wv⟩ := hSingle
  obtain ⟨i,j,ij,pi,pj,hi,hj,wi,wj,split'⟩ := fractional_fork_endpoints P r cw slots
  have options {z : Site G} {u : Fin n} (cu : Critical P r (center u)) (pk : PeakSite P r p z)
      (height : Upper P r u z) : z = corner p ∨ z = center y := by
    rcases pk with pq|⟨m,zm,pm⟩
    · exact .inl pq
    · right
      rw [zm, same pm ((floor u cu).trans_lt (by simpa [Upper,zm] using height))]
  have matchEnd {a b i j : Site G} (as : a = corner p ∨ a = center y)
      (bs : b = corner p ∨ b = center y) (is : i = corner p ∨ i = center y)
      (js : j = corner p ∨ j = center y) (ab : a ≠ b) (ij : i ≠ j) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    rcases as with rfl|rfl <;> rcases bs with rfl|rfl <;>
    rcases is with rfl|rfl <;> rcases js with rfl|rfl <;> simp_all
  have pairs := matchEnd (options cv pa ha) (options cv pb hb) (options cw pi hi) (options cw pj hj) ab ij
  rcases le_total (height P r (center v)) (height P r (center w)) with le|le
  · have path := via_mono (D := UpperWith P r w w) (E := UpperWith P r v w)
      (fun t ht => ht.imp (fun gt => le.trans_lt gt) id) (via_then (via_symm wi) wj)
    apply split w wv.symm le
    rcases pairs with ⟨aEq,bEq⟩|⟨aEq,bEq⟩
    · exact aEq.symm ▸ bEq.symm ▸ path
    · exact aEq.symm ▸ bEq.symm ▸ via_symm path
  · have path := via_mono (D := UpperWith P r v v) (E := UpperWith P r w v)
      (fun t ht => ht.imp (fun gt => le.trans_lt gt) id) (via_then (via_symm va) vb)
    apply split' v wv le
    rcases pairs with ⟨aEq,bEq⟩|⟨aEq,bEq⟩
    · exact aEq ▸ bEq ▸ path
    · exact aEq ▸ bEq ▸ via_symm path

/-- In the remaining nine-edge configuration the old high shore is
connected, since its isolated component would peak too early for either
of the two actual source rays. -/
theorem two_ear_old_nine_connected (ra : r.val ∈ A) (sq : r.val.length = 4)
    {p : Face G} (slots : ∀ q : Face G, arity P r q = if q = r ∨ q = p then 0 else 1)
    (hit : ∃ v : Fin n, Critical P r (center v)) {s : Face G → Bool} {h : ℕ}
    (cut : BoundaryAt s (level P r) h) (ears : 2 ≤ (lowWhites P r s h).card)
    (width : boundaryLength (G := G) (highShore P r s h) = 9)
    (outside : ∃ v, highShore P r s h v = false)
    (noThree : ¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧
      largeShore R ∧ largeShore (fun v => !R v)) :
    (Disk.shoreGraph G (highShore P r s h)).Preconnected := by
  apply Classical.byContradiction
  intro disconnected
  obtain ⟨x,xPeak,xh⟩ := disconnected_old_nine_has_first_peak P r cut width outside noThree disconnected
  have all := fractional_peaks_above_critical_floor P r part ac bc cc qa qb qc ra sq slots hit
    (fun v cv => two_old_ears_before_fractional P r sq cut ears cv) x xPeak
  omega

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.fractional_peaks_above_critical_floor
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_ear_old_nine_connected
