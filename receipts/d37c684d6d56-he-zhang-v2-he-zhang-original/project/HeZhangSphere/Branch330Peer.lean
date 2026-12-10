import HeZhangSphere.Branch330ThirdSplit
import HeZhangSphere.FaceRim

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold
variable {n : ℕ} {G : Map n}

private theorem rim_without {T : Type} (L : Fin n → T) (f : List (Fin n)) (nd : f.Nodup) (skip : Fin n)
    (flat : ∀ d ∈ darts f, d.1 ≠ skip → d.2 ≠ skip → L d.1 = L d.2)
    {a b : Fin n} (af : a ∈ f) (bf : b ∈ f) (na : a ≠ skip) (nb : b ≠ skip) : L a = L b := by
  classical
  by_cases on : skip ∈ f
  · obtain ⟨l,t,h⟩ := List.mem_iff_append.mp on
    have rot : f.rotate l.length = skip :: (t ++ l) := by rw [h,List.rotate_append_length_eq]; rfl
    let xs := t ++ l
    have perm : (skip::xs).Perm f := rot ▸ List.rotate_perm f l.length
    have dp : (darts (skip::xs)).Perm (darts f) := rot ▸ (rotate_darts f l.length).symm ▸ List.rotate_perm (darts f) l.length
    have off := (List.nodup_cons.mp (perm.nodup_iff.mpr nd)).1
    have next : (skip::xs).rotateLeft 1 = xs ++ [skip] := by cases xs <;> simp [List.rotateLeft,Nat.mod_eq_of_lt]
    have af' := (List.mem_cons.mp (perm.mem_iff.mpr af)).resolve_left na
    have bf' := (List.mem_cons.mp (perm.mem_iff.mpr bf)).resolve_left nb
    cases eq : xs with
    | nil => simp [eq] at af'
    | cons y ys =>
      have edge (d) (hd : d ∈ (y::ys).zip (ys++[skip])) (a : d.1 ≠ skip) (b : d.2 ≠ skip) : L d.1 = L d.2 := by
        apply flat _ (dp.mem_iff.mp _) a b
        unfold darts; rw [next,eq]; simp [List.zip] at *; tauto
      have chain (x : Fin n) (zs : List (Fin n)) (none : skip ∉ x::zs)
          (adj : ∀ d ∈ (x::zs).zip (zs++[skip]), d.1 ≠ skip → d.2 ≠ skip → L d.1 = L d.2) :
          ∀ q ∈ x::zs, L x = L q := by
        induction zs generalizing x with
        | nil => simp
        | cons i is ih =>
          intro q hq
          rcases List.mem_cons.mp hq with rfl|tail
          · rfl
          · have xne : x ≠ skip := fun e => none (by simp [e])
            have ine : i ≠ skip := fun e => none (by simp [e])
            have first := adj (x,i) (by simp [List.zip]) xne ine
            exact first.trans (ih i (fun h => none (List.mem_cons_of_mem _ h))
              (fun d hd => adj d (by simpa [List.zip] using Or.inr hd)) _ tail)
      rw [eq] at off af' bf'
      exact (chain y ys off edge a af').symm.trans (chain y ys off edge b bf')
  · exact rim_value L f (fun d hd => flat _ hd (fun e => on (e ▸ (dart_ends hd).1))
      (fun e => on (e ▸ (dart_ends hd).2))) af bf

private theorem avoid_value {L : Fin n → ZMod 2} {D : Site G → Prop} (skip : Fin n) (outside : ¬D (center skip))
    (rim : ∀ g : Face G, D (corner g) → ∀ x ∈ g.val, x ≠ skip → ∀ y ∈ g.val, y ≠ skip → L x = L y)
    (near : ∀ x y, y ∈ G.neighbors x → D (center x) → D (center y) → L x = L y)
    {x t w} (path : Via D (center x) (corner t)) (wt : w ∈ t.val) (nw : w ≠ skip) : L x = L w := by
  have go {z} (walk : Relation.ReflTransGen (fun i j => Spoke i j ∧ D i ∧ D j) (center x) z) :
      ∀ v, Foot z v → v ≠ skip → L x = L v := by
    induction walk with
    | refl => rintro v rfl _; rfl
    | tail _ last ih =>
      obtain ⟨st,hi,hj⟩ := last
      cases st with
      | @out f x hx => rintro v rfl n; exact ih _ hx n
      | @back f x hx =>
        have nx : x ≠ skip := fun e => outside (e ▸ hi)
        exact fun v hv nv => (ih _ rfl nx).trans (rim f hj x hx nx v hv nv)
      | @across x y adj => rintro v rfl _; exact (ih _ rfl (fun e => outside (e ▸ hi))).trans (near _ _ adj hi hj)
  exact go path.2 w wt nw

variable (P : Bipartition G) (r : Face G)

theorem two_thirds_split_with_peer {p b w t} (h : TwoThirds P r p b w t) {peer : Fin n}
    (distinct : w ≠ peer) (peerHeight : height P r (center w) ≤ height P r (center peer)) :
    let e := undirected (dartOf G h.across)
    ¬ Via (fun z => height P r (center w) < height P r z ∨ z = center peer) (corner (left G e)) (corner (right G e)) := by
  classical
  let e := undirected (dartOf G h.across)
  let H := height P r (center w)
  let ht := height P r
  change ¬Via (fun z => H < ht z ∨ z = center peer) (corner (left G e)) (corner (right G e))
  intro path
  obtain ⟨_,k,_,pk,wh⟩ := two_thirds_trace P r h
  have bh := height_of_radius P r h.fan.2.1
  simp [phase,h.fan.1] at bh
  have blow : ht (center b) < H := by change height P r (center b) < height P r (center w); omega
  have tlow : ht (corner t) < H := by dsimp [ht,H]; have := h.low; omega
  have off {v : Fin n} (bound : ht (center v) ≤ H) (ne : v ≠ peer) :
      ¬(H < ht (center v) ∨ center (G := G) v = center peer) :=
    fun e => e.elim (Nat.not_lt_of_ge bound) (fun f => ne (Site.center.inj f))
  have peerHi : H ≤ ht (center peer) := peerHeight
  have lowNe {v : Fin n} (bound : ht (center v) < H) : v ≠ peer := by rintro rfl; omega
  obtain ⟨R,bw,hold⟩ := spoke_separator h.across (fun z => H < ht z ∨ z = center peer)
    (off blow.le (lowNe blow)) (off le_rfl distinct) path
  apply bw
  apply avoid_value (D := fun z => ht z < H) (L := R) peer (Nat.not_lt_of_ge peerHi) _ _
    (spoke_low_connected P r blow tlow) h.opposite distinct
  · intro g hg x xg nx y yg ny
    have gmod := height_mod P r (corner g)
    simp [phase] at gmod
    have small : height P r (corner g) ≤ 6*k := by change height P r (corner g) < height P r (center w) at hg; omega
    have vert {v} (vg : v ∈ g.val) : ht (center v) ≤ H := by
      have rr := height_le_step r (MeshStep.radius (P := P) vg)
      change height P r (center v) ≤ height P r (center w)
      cases cv : P.part v <;> simp [phase,cv] at rr <;> omega
    have excluded : ¬(b ∈ g.val ∧ w ∈ g.val) := by
      rintro ⟨bg,wg⟩
      have high := h.fan.2.2 g bg (fun e => h.outside (e ▸ wg))
      omega
    apply rim_without R g.val (G.facial _ (List.mem_toFinset.mp g.property)).1 peer _ xg yg nx ny
    intro d hd d1 d2
    have uv := dart_ends hd
    exact hold _ _ (dart_iff.mpr ⟨_,List.mem_toFinset.mp g.property,hd⟩) (off (vert uv.1) d1) (off (vert uv.2) d2) (by
      rintro (⟨a,c⟩|⟨a,c⟩)
      · exact excluded ⟨a ▸ uv.1,c ▸ uv.2⟩
      · exact excluded ⟨c ▸ uv.2,a ▸ uv.1⟩)
  · intro x y adj hx hy
    apply hold _ _ adj (off hx.le (lowNe hx)) (off hy.le (lowNe hy))
    rintro (⟨_,rfl⟩|⟨rfl,_⟩)
    · exact Nat.lt_irrefl _ hy
    · exact Nat.lt_irrefl _ hx

theorem third_split_with_peer {q b} (h : Third P r q b) {x y} (tx : Touch q.val b x) (ty : Touch q.val b y)
    (xy : x ≠ y) {peer : Fin n}
    (distinct : b ≠ peer) (peerHeight : height P r (center b) ≤ height P r (center peer)) : ¬Via (fun z => height P r (center b) < height P r z ∨ z = center peer) (center x) (center y) := by
  let H := height P r (center b)
  let ht := height P r
  have bx := touch_adj (List.mem_toFinset.mp q.property) tx
  have by' := touch_adj (List.mem_toFinset.mp q.property) ty
  let e := undirected (dartOf G bx)
  have pair : e.val.val = edge b x := edge_pair _
  have low {g : Face G} (side : g ∈ sides e) : ht (corner g) < H := by
    obtain ⟨i,j⟩ := side_contains side
    unfold src at i; unfold dst at j
    rw [pair] at i j; unfold edge at i j
    have bg : b ∈ g.val := by split at i <;> simp_all
    have f := h.flat g bg
    have hh := (third_side_high P r h tx).1
    dsimp [ht,H]; omega
  have highX := third_side_high P r h tx
  have highY := third_side_high P r h ty
  have aboveX : H < ht (center x) := by dsimp [H,ht]; omega
  have aboveY : H < ht (center y) := by dsimp [H,ht]; omega
  obtain ⟨R,jump,hold⟩ := spoke_separator bx (fun z => ht z < H) (Nat.lt_irrefl _) (Nat.not_lt_of_ge aboveX.le)
    (spoke_low_connected P r (low (g := left G e) (by simp [sides])) (low (g := right G e) (by simp [sides])))
  have byeq : R b = R y := hold _ _ by' (Nat.lt_irrefl _) (Nat.not_lt_of_ge aboveY.le)
    (by rintro (⟨_,yx⟩|⟨_,yb⟩); exact xy yx.symm; exact (G.simple b).2 (yb ▸ by'))
  intro path
  apply jump
  apply byeq.trans
  symm
  apply via_value (D := fun z => H < ht z ∨ z = center peer) (L := R) _ _ path (show Foot (center y) y from rfl)
  · intro g hg l lg m mg
    have gh : H < ht (corner g) := hg.resolve_right (by simp)
    have qm := height_mod P r (corner q)
    have gm := height_mod P r (corner g)
    simp [phase] at qm gm
    have limit : height P r (corner q)+6 ≤ height P r (corner g) := by
      change height P r (center b) < height P r (corner g) at gh; omega
    have rim {v} (vg : v ∈ g.val) : ¬ht (center v) < H := by
      have rad := height_of_radius P r vg
      change ¬ height P r (center v) < height P r (center b)
      cases col : P.part v <;> simp [phase,col] at rad <;> omega
    have noB : b ∉ g.val := by intro bg; have := h.flat g bg; omega
    apply rim_value R g.val _ lg mg
    intro d hd
    obtain ⟨s,t⟩ := dart_ends hd
    exact hold _ _ (dart_iff.mpr ⟨_,List.mem_toFinset.mp g.property,hd⟩) (rim s) (rim t) (by
      rintro (⟨eq,_⟩|⟨_,eq⟩)
      · exact noB (eq ▸ s)
      · exact noB (eq ▸ t))
  · intro l m adj hl hm
    have pp : H ≤ ht (center peer) := peerHeight
    have enough {z : Fin n} (hz : H < ht (center z) ∨ Site.center (G := G) z = center peer) :
        ¬ht (center z) < H ∧ z ≠ b := by
      rcases hz with gt|eq
      · exact ⟨Nat.not_lt_of_ge gt.le,fun e => Nat.lt_irrefl _ (e ▸ gt)⟩
      · cases Site.center.inj eq; exact ⟨Nat.not_lt_of_ge pp,distinct.symm⟩
    apply hold _ _ adj (enough hl).1 (enough hm).1
    exact fun alt => alt.elim (fun eq => (enough hl).2 eq.1) (fun eq => (enough hm).2 eq.2)

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.two_thirds_split_with_peer
#print axioms HeZhang.FacialMap.Sphere.Branch330.third_split_with_peer
