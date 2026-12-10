import HeZhangSphere.Branch411Fraction
import HeZhangSphere.Branch330Above
import HeZhangSphere.Branch330Peer

namespace HeZhang.FacialMap.Sphere.Branch411
open Fold Branch330 Branch600 Site Classical
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- The first spoke can be recovered separately; the entire remaining path
is strictly above the starting saddle and uses no dual-ridge shortcuts. -/
def Exit (v : Fin n) (a : Site G) (p : Face G) :=
  Spoke (center v) a ∧ Via (fun t => height P r (center v) < height P r t) a (corner p)

def PeerRegion (v peer : Fin n) (t : Site G) :=
  height P r (center v) < height P r t ∨ t = center peer

def Apart (v : Fin n) (a b : Site G) := ∀ peer : Fin n, v ≠ peer →
  height P r (center v) ≤ height P r (center peer) → ¬Via (PeerRegion P r v peer) a b

private theorem apart_peaks {v a b p t} (ea : Exit P r v a p) (eb : Exit P r v b t)
    (sp : Apart P r v a b) : Apart P r v (corner p) (corner t) := by
  intro peer ne le path
  have lift {a q} (e : Exit P r v a q) : Via (PeerRegion P r v peer) a (corner q) :=
    ⟨Or.inl e.2.1,e.2.2.mono (fun _ _ h => ⟨h.1,Or.inl h.2.1,Or.inl h.2.2⟩)⟩
  exact sp peer ne le ⟨(lift ea).1,(lift ea).2.trans (path.2.trans (via_symm (lift eb)).2)⟩

theorem opposite_phase (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    {v w : Fin n} (S : Link (G := G) v) {i : Fin 3} (ei : S.nbr i = w)
    {g : Face G} (wg : w ∈ g.val) (ng : v ∉ g.val) : c g = c (S.face i) := by
  obtain ⟨j,k,jk,ji,ki⟩ := (by decide : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ k ∧ j ≠ i ∧ k ≠ i) i
  have diff {l} (li : l ≠ i) : c g ≠ c (S.face l) := by
    have touch := (S.touches l i).mpr li
    have wl : w ∈ (S.face l).val := ei ▸ (touch_ends touch).2
    intro eq
    exact ng ((around_distinct G c proper wg wl eq).symm ▸ S.incident l)
  have inj : Function.Injective (fun l => c (S.face l)) := fun i j e =>
    S.faces (around_distinct G c proper (S.incident i) (S.incident j) e)
  exact (by decide : ∀ x y a b : ZMod 3, x ≠ a → x ≠ b → y ≠ a → y ≠ b → a ≠ b → x = y)
    _ _ _ _ (diff ji) (diff ki) (fun h => ji (inj h).symm) (fun h => ki (inj h).symm)
    (fun h => jk (inj h))

private theorem integral_end (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    (none : ∀ v : Fin n, ¬CenterPeak P r v) {g t} (path : Strand P r g t) :
    ∃ p : Face G, t = corner p ∧ c p = c g ∧ arity P r p = 0 := by
  have h := path.endpoint P r c proper
  cases t with
  | center v => exact False.elim (none v h)
  | corner p => exact ⟨p,rfl,h⟩

/-- A fractional critical site, in the absence of centroid peaks, has two
different first spokes and reaches integer peaks of both non-root colors. -/
theorem fractional_exits (c : Face G → ZMod 3) (proper : ∀ e, c (left G e) ≠ c (right G e))
    (none : ∀ v : Fin n, ¬CenterPeak P r v) {v : Fin n} (crit : Critical P r (center v)) :
    ∃ (a b : Site G) (p t : Face G), a ≠ b ∧ Exit P r v a p ∧ Exit P r v b t ∧
      c p ≠ c t ∧ c p ≠ c r ∧ c t ≠ c r ∧ arity P r p = 0 ∧ arity P r t = 0 ∧ Apart P r v (corner p) (corner t) := by
  rcases crit with ⟨q,h⟩|⟨q,b,t,h⟩
  · obtain ⟨x,y,xy,tx,ty⟩ := two_neighbors (List.mem_toFinset.mp q.property) h.incident
    obtain ⟨S⟩ := link_exists (G := G) v
    obtain ⟨j,ej⟩ := S.corners q h.incident
    have color := fun (i k : Fin 3) (eq : c (S.face i) = c (S.face k)) =>
      S.faces (around_distinct G c proper (S.incident i) (S.incident k) eq)
    obtain ⟨_,z,_,_,wedge,_⟩ := third_terminal P r h
    obtain ⟨prior,u,fan,ar⟩ := low_wedge_predecessor P r wedge
    have qr := arrival_color P r c proper fan ar
    have go {w} (touch : Touch q.val v w) : ∃ p i, S.nbr i = w ∧ i ≠ j ∧ c p = c (S.face i) ∧
        arity P r p = 0 ∧ Exit P r v (center w) p := by
      have adj := touch_adj (List.mem_toFinset.mp q.property) touch
      obtain ⟨i,ei⟩ := S.neighbors w adj
      have ji : j ≠ i := (S.touches j i).mp (by simpa [ej,ei] using touch)
      obtain ⟨g,wg,ng,rise,d,path⟩ := (third_entrance P r h touch).resolve_left (none w)
      obtain ⟨p,rfl,cp,zp⟩ := integral_end P r c proper none path
      have close := height_of_radius P r h.incident
      have rad := height_of_radius P r (touch_ends touch).2
      have wh : P.part w = true := by simp [P.cross _ _ adj,h.black]
      simp [phase,h.black,wh] at close rad
      have up := h.rise w touch
      have above : height P r (center v) < height P r (center w) := by omega
      have high : height P r (center v) < height P r (corner g) := by omega
      have step : Spoke (center w) (corner g) := .back wg
      have tail := strand_above P r path high
      exact ⟨p,i,ei,ji.symm,cp.trans (opposite_phase c proper S ei wg ng),zp,
        .across adj,above,(Relation.ReflTransGen.single ⟨step,above,high⟩).trans tail.2⟩
    obtain ⟨p,i,ei,ij,ci,zp,ep⟩ := go tx
    obtain ⟨t,k,ek,kj,ck,zt,et⟩ := go ty
    refine ⟨_,_,p,t,fun e => xy (Site.center.inj e),ep,et,?_,?_,?_,zp,zt,apart_peaks P r ep et (fun _ => third_split_with_peer P r h tx ty xy)⟩
    · intro eq; have ik := color i k (ci.symm.trans (eq.trans ck))
      exact xy (ei.symm.trans ((congrArg S.nbr ik).trans ek))
    · intro eq; apply ij; apply color; rwa [ci.symm,ej,qr]
    · intro eq; apply kj; apply color; rwa [ck.symm,ej,qr]
  · obtain ⟨i,j,ij,bi,vi,bj,vj,⟨di,pi⟩,⟨dj,pj⟩⟩ := two_thirds_strands P r h
    obtain ⟨a,rfl,ca,za⟩ := integral_end P r c proper none pi
    obtain ⟨d,rfl,cd,zd⟩ := integral_end P r c proper none pj
    obtain ⟨_,k,_,base,ht⟩ := two_thirds_trace P r h
    have qr := fan_root_color P r c proper h.fan
    have go {g p : Face G} (bg : b ∈ g.val) (vg : v ∈ g.val) (path : Strand P r g (corner p)) :
        Exit P r v (corner g) p ∧ c g ≠ c q := by
      have ne : g ≠ q := fun eq => h.outside (eq ▸ vg)
      have high := h.fan.2.2 _ bg ne
      exact ⟨⟨.back vg,strand_above P r path (by omega)⟩,fun e =>
        ne (around_distinct G c proper bg h.fan.2.1 e)⟩
    obtain ⟨ea,neq⟩ := go bi vi pi
    obtain ⟨ed,neq'⟩ := go bj vj pj
    refine ⟨_,_,a,d,fun e => ij (Site.corner.inj e),ea,ed,
      fun e => ij (around_distinct G c proper bi bj (ca.symm.trans (e.trans cd))),
      fun e => neq (ca.symm.trans (e.trans qr.symm)),fun e => neq' (cd.symm.trans (e.trans qr.symm)),za,zd,apart_peaks P r ea ed ?_⟩
    intro peer diff le walk
    have sp := two_thirds_split_with_peer P r h diff le
    dsimp only at sp
    rcases two_thirds_sides P r h ij bi vi bj vj with ⟨hi,hj⟩|⟨hj,hi⟩ <;> rw [hi,hj] at sp
    · exact sp walk
    · exact sp (via_symm walk)

private theorem single_vacancy {X : List (List (Fin n))}
    (inside : ∀ f ∈ X, f ∈ G.faces) (one : slots P r 0 X = 1) :
    ∃ p : Face G, p.val ∈ X ∧ arity P r p = 0 ∧
      ∀ q : Face G, q.val ∈ X → arity P r q = 0 → q = p := by
  unfold slots at one
  rw [List.countP_eq_length_filter] at one
  obtain ⟨f,hf⟩ := List.length_eq_one_iff.mp one
  have hit : f ∈ X.filter (fun g => faceArity P r g == 0) := by simp [hf]
  obtain ⟨fx,zero⟩ := List.mem_filter.mp hit
  let p : Face G := ⟨f,List.mem_toFinset.mpr (inside _ fx)⟩
  refine ⟨p,fx,?_,?_⟩
  · simpa [p,faceArity,inside _ fx] using zero
  · intro q qx qz
    have mem : q.val ∈ X.filter (fun g => faceArity P r g == 0) :=
      List.mem_filter.mpr ⟨qx,by simp [faceArity,inside _ qx,qz]⟩
    exact Subtype.ext (by simpa [hf,p] using mem)

/-- The two fractional saddles forced by a vacancy reach the same actual B
and C peaks, by distinct spokes at each saddle. All heights on both returned
routes after their first step are strictly above that saddle. -/
theorem repeated_peak_pair {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (hole : 0 < slots P r 0 B) :
    ∃ (p t : Face G) (v w : Fin n), p.val ∈ B ∧ t.val ∈ C ∧ p ≠ t ∧
      arity P r p = 0 ∧ arity P r t = 0 ∧ v ≠ w ∧ Critical P r (center v) ∧ Critical P r (center w) ∧
      height P r (center v) ≤ height P r (center w) ∧
      ∀ u ∈ [v,w], ∃ a b, a ≠ b ∧ Exit P r u a p ∧ Exit P r u b t ∧ Apart P r u (corner p) (corner t) := by
  obtain ⟨ob,oc,_,np,sat⟩ := vacancy_saturation part ac bc cc qa qb qc P r ra sq hole
  obtain ⟨p,pb,zp,up⟩ := single_vacancy P r (fun f (hf : f ∈ B) => part.mem_iff.mp (by simp [hf])) ob
  obtain ⟨t,tc,zt,ut⟩ := single_vacancy P r (fun f (hf : f ∈ C) => part.mem_iff.mp (by simp [hf])) oc
  have nd := part.nodup_iff.mpr (faces_nodup G)
  have pt : p ≠ t := fun e => (List.pairwise_append.mp nd).2.2 _ (List.mem_append_right _ pb) _ tc (congrArg Subtype.val e)
  let c := classColor (G := G) A B
  have which {g : Face G} (ne : c g ≠ c r) (zero : arity P r g = 0) :
      (g = p ∧ c g = 1) ∨ (g = t ∧ c g = 2) := by
    have na : g.val ∉ A := fun h => ne (by simp [c,classColor,h,ra])
    by_cases b : g.val ∈ B
    · exact Or.inl ⟨up _ b zero,by simp [c,classColor,na,b]⟩
    have gc := part.mem_iff.mpr (List.mem_toFinset.mp g.property)
    exact Or.inr ⟨ut _ (by simpa [na,b] using gc) zero,by simp [c,classColor,na,b]⟩
  have both {u : Fin n} (crit : Critical P r (center u)) :
      ∃ a b, a ≠ b ∧ Exit P r u a p ∧ Exit P r u b t ∧ Apart P r u (corner p) (corner t) := by
    obtain ⟨a,b,q,g,ab,ea,eb,ne,nq,ng,zq,zg,apart⟩ :=
      fractional_exits P r c (classColor_proper part ac bc cc) np crit
    rcases which nq zq with ⟨rfl,aq⟩|⟨rfl,aq⟩ <;> rcases which ng zg with ⟨rfl,ag⟩|⟨rfl,ag⟩
    · exact False.elim (ne rfl)
    · exact ⟨a,b,ab,ea,eb,apart⟩
    · exact ⟨b,a,ab.symm,eb,ea,fun peer ne le path => apart peer ne le (via_symm path)⟩
    · exact False.elim (ne rfl)
  obtain ⟨v,w,ne,eq⟩ := Finset.card_eq_two.mp sat
  have cv : Critical P r (center v) := by
    have hit : v ∈ Finset.univ.filter (fun u : Fin n => Critical P r (center u)) := by rw [eq]; simp
    exact (Finset.mem_filter.mp hit).2
  have cw : Critical P r (center w) := by
    have hit : w ∈ Finset.univ.filter (fun u : Fin n => Critical P r (center u)) := by rw [eq]; simp
    exact (Finset.mem_filter.mp hit).2
  rcases le_total (height P r (center v)) (height P r (center w)) with h|h
  · refine ⟨p,t,v,w,pb,tc,pt,zp,zt,ne,cv,cw,h,?_⟩
    intro u hu
    rcases (by simpa using hu : u = v ∨ u = w) with rfl|rfl <;> apply both <;> assumption
  · refine ⟨p,t,w,v,pb,tc,pt,zp,zt,ne.symm,cw,cv,h,?_⟩
    intro u hu
    rcases (by simpa using hu : u = w ∨ u = v) with rfl|rfl <;> apply both <;> assumption

/-- The exact point-source profile for arbitrary actual (4,1,1) classes.
The peer version of the global separation theorem covers equal saddle heights. -/
theorem exact_point_profile {A B C : List (List (Fin n))} (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 4) (qb : squares B = 1) (qc : squares C = 1)
    (ra : r.val ∈ A) (sq : r.val.length = 4) :
    slots P r 0 B = 0 ∧ slots P r 0 C = 0 ∧ slots P r 0 A = 1 + slots P r 2 A ∧
      (Finset.univ.filter (selected P r)).card + 2 = 2*A.length+B.length := by
  have b : slots P r 0 B = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hole
    obtain ⟨p,t,v,w,_,_,_,_,_,vw,_,_,le,paths⟩ := repeated_peak_pair P r part ac bc cc qa qb qc ra sq hole
    obtain ⟨_,_,_,_,_,apart⟩ := paths v (by simp)
    obtain ⟨a,b,_,ea,eb,_⟩ := paths w (by simp)
    have fromPeer {a q} (e : Exit P r w a q) : Via (PeerRegion P r v w) (center w) (corner q) := by
      have incl {t : Site G} (h : height P r (center w) < height P r t) : PeerRegion P r v w t :=
        Or.inl (le.trans_lt h)
      refine ⟨Or.inr rfl,(Relation.ReflTransGen.single ⟨e.1,Or.inr rfl,incl e.2.1⟩).trans ?_⟩
      exact e.2.2.mono (fun _ _ h => ⟨h.1,incl h.2.1,incl h.2.2⟩)
    have left := via_symm (fromPeer ea)
    exact apart w vw le ⟨left.1,left.2.trans (fromPeer eb).2⟩
  have count := zero_slot_quota P r part ac bc cc qa qb qc ra sq
  have cost := Branch411.raw_budget part ac bc cc qa qb qc P r ra sq
  exact ⟨b,by omega,by omega,by omega⟩

end HeZhang.FacialMap.Sphere.Branch411
#print axioms HeZhang.FacialMap.Sphere.Branch411.fractional_exits
#print axioms HeZhang.FacialMap.Sphere.Branch411.repeated_peak_pair
#print axioms HeZhang.FacialMap.Sphere.Branch411.exact_point_profile
