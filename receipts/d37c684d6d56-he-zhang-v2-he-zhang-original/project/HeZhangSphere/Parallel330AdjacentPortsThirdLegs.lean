import HeZhangSphere.Parallel330AdjacentPortsThird
import HeZhangSphere.Branch411TriangleSplice

namespace HeZhang.FacialMap.Sphere.Branch330
open Site TriangleRoot Branch411 Branch600
variable {n : ℕ} {G : Map n} (P : Bipartition G) (o : Fin n)

/-- The exact original loads on the five escaping legs of a residue-one
port are preserved by any repair fixed through its mother band. -/
theorem adjacent_one_third_splice_legs (white : P.part o = true)
    {i j : Face G} (oi : o ∈ i.val) (oj : o ∈ j.val) (ij : i ≠ j)
    (si : i.val.length = 4) (sj : j.val.length = 4)
    {q gx gy : Face G} {b x y : Fin n} (black : P.part b = false)
    (pos : 0 < dist P o (corner q))
    (plateau : ∀ g : Face G, b ∈ g.val → dist P o (corner g) = dist P o (corner q))
    (tx : Touch q.val b x) (ty : Touch q.val b y) (xy : x ≠ y)
    (xg : x ∈ gx.val) (yg : y ∈ gy.val)
    (hxg : dist P o (corner gx) = dist P o (corner q) + 6)
    (hyg : dist P o (corner gy) = dist P o (corner q) + 6)
    (f : Fin n → ℚ)
    (fixed : ∀ v, dist P o (center v) ≤ dist P o (corner q) + 4 →
      f v = trianglePotential P o v) :
    (∀ e, atVertex b e → ¬atVertex x e → ¬atVertex y e → load P f e = 1) ∧
    (∀ e, ¬atVertex b e → (atVertex x e ∨ atVertex y e) → load P f e = 0) := by
  classical
  let K := dist P o (corner q)
  have qm := List.mem_toFinset.mp q.property
  have bx := touch_adj qm tx
  have by' := touch_adj qm ty
  have wm {w} (bw : w ∈ G.neighbors b) : P.part w = true := by
    simp [P.cross _ _ bw,black]
  have sideHeight {w g} (t : Touch q.val b w) (wg : w ∈ (g : Face G).val)
      (gh : dist P o (corner g) = K + 6) : dist P o (center w) = K + 4 := by
    have wc := wm (touch_adj qm t)
    have old := triangle_radius P o (Fold.touch_ends t).2
    have new := triangle_radius P o wg
    simp [phase,wc,gh,K] at old new
    exact (by dsimp [K]; omega)
  have xh := sideHeight tx xg hxg
  have yh := sideHeight ty yg hyg
  have bh : dist P o (center b) = K + 2 := by
    have g := triangle_gap P o bx black
    have r := triangle_radius P o (Fold.touch_ends tx).1
    simp [phase,black] at r
    dsimp [K] at *
    omega
  have bo : b ≠ o := fun e => by simp [e,white] at black
  have roots {g : Face G} (bg : b ∈ g.val) : o ∉ g.val := fun og => by
    have h := (plateau g bg).symm.trans (at_corner P o og)
    omega
  have middle {w} (bw : w ∈ G.neighbors b) (wx : w ≠ x) (wy : w ≠ y) : f b = f w + 1 := by
    have wc := wm bw
    obtain ⟨g,h,_,bg,wg,_,_⟩ := Fold.edge_faces bw
    have wo : w ≠ o := fun e => roots bg (e ▸ wg)
    have r := triangle_radius P o wg
    simp [phase,wc,plateau g bg] at r
    have wl : dist P o (center w) + 2 = K := by
      rcases r with high|low
      · have nh {v} (bv : v ∈ G.neighbors b) : dist P o (center v) = K + 4 := by
          by_cases ex : v = x
          · exact ex.symm ▸ xh
          by_cases ey : v = y
          · exact ey.symm ▸ yh
          have vw : v = w := by
            by_contra ne
            have count := packing_length [v,w,x,y] (G.neighbors b)
              (by simp [List.nodup_cons,ne,ex,ey,wx,wy,xy]) (by simp [bv,bw,bx,by'])
            simp [G.cubic] at count
          exact vw.symm ▸ high
        obtain ⟨l,m,lm,bl,_,bm,_⟩ := Fold.edge_faces bx
        have wedge {t : Face G} (bt : b ∈ t.val) : ∃ z, faceLowWedge P o t z := by
          have tm := List.mem_toFinset.mp t.property
          obtain ⟨u,v,uv,tu,tv⟩ := two_neighbors tm bt
          have edgeU := touch_adj tm tu
          have edgeV := touch_adj tm tv
          have hu := nh edgeU
          have hv := nh edgeV
          have eq := plateau t bt
          exact two_high_face_wedge P o (roots bt) (Fold.touch_ends tu).2
            (Fold.touch_ends tv).2 uv (wm edgeU) (wm edgeV) (by dsimp [K] at *; omega) (by dsimp [K] at *; omega)
        obtain ⟨u,lu⟩ := wedge bl
        obtain ⟨v,mv⟩ := wedge bm
        exact False.elim (lm (one_face_wedge_at_height P o white oi oj ij si sj lu mv
          ((plateau l bl).trans (plateau m bm).symm)).1)
      · exact low
    have mod := residue P o (corner q)
    simp only [phase] at mod
    have fb := fixed b (by omega)
    have fw := fixed w (by omega)
    rw [fb,fw]
    have levels : triangleLevel P o b = triangleLevel P o w + 1 := by
      simp only [triangleLevel,if_neg bo,if_neg wo]
      dsimp [K] at *
      omega
    simpa [trianglePotential,Nat.cast_add,Nat.cast_one] using congrArg (fun z : ℕ => (z : ℚ)) levels
  have sides {a : Fin n} (ba : a ∈ G.neighbors b) (ah : dist P o (center a) = K + 4)
      (ao : a ≠ o) {v} (av : v ∈ G.neighbors a) : f v = f a := by
    have aw := wm ba
    have vb : P.part v = false := by simp [P.cross _ _ av,aw]
    have vo : v ≠ o := fun e => by simp [e,white] at vb
    obtain ⟨l,r,lr,bl,al,br,ar⟩ := Fold.edge_faces ba
    obtain ⟨g,h,gh,ag,vg,ah',vh⟩ := Fold.edge_faces av
    have meet : g = l ∨ g = r ∨ h = l ∨ h = r := by
      by_contra! no
      rcases Fold.triangle_faces ag al ar no.1 no.2.1 lr ah' with e|e|e
      · exact gh e.symm
      · exact no.2.2.1 e
      · exact no.2.2.2 e
    have bound {t : Face G} (vt : v ∈ t.val) (bt : b ∈ t.val) :
        dist P o (center v) ≤ K + 2 := by
      have radial := triangle_radius P o vt
      simp [phase,vb,plateau t bt] at radial
      dsimp [K]
      omega
    have up : dist P o (center v) ≤ K + 2 := by
      rcases meet with e|e|e|e
      · exact bound vg (e.symm ▸ bl)
      · exact bound vg (e.symm ▸ br)
      · exact bound vh (e.symm ▸ bl)
      · exact bound vh (e.symm ▸ br)
    have gap := triangle_gap P o (G.symmetric _ _ av) vb
    have vh' : dist P o (center v) = K + 2 := by omega
    rw [fixed v (by omega),fixed a (by omega)]
    have mod := residue P o (corner q)
    simp only [phase] at mod
    have levels : triangleLevel P o v = triangleLevel P o a := by
      simp only [triangleLevel,if_neg vo,if_neg ao]
      dsimp [K] at *
      omega
    simpa [trianglePotential] using congrArg (fun z : ℕ => (z : ℚ)) levels
  have eq_load {e : Edge G} {d a : Fin n} (db : P.part d = false) (aw : P.part a = true)
      (ends : (src G e = d ∧ dst G e = a) ∨ (src G e = a ∧ dst G e = d)) :
      load P f e = f d - f a := by
    rcases ends with ⟨s,t⟩|⟨s,t⟩ <;> simp [load,s,t,db,aw]
  have other {e : Edge G} {p : Fin n} (pe : atVertex p e) :
      ∃ w, w ∈ G.neighbors p ∧ atVertex w e ∧
        ((src G e = p ∧ dst G e = w) ∨ (src G e = w ∧ dst G e = p)) := by
    rcases pe with s|d
    · exact ⟨dst G e,s ▸ adjacent G e.val,.inr rfl,.inl ⟨s,rfl⟩⟩
    · exact ⟨src G e,d ▸ G.symmetric _ _ (adjacent G e.val),.inl rfl,.inr ⟨rfl,d⟩⟩
  have off {w} (wq : w ∈ q.val) : w ≠ o := fun e => roots (Fold.touch_ends tx).1 (e ▸ wq)
  refine ⟨?_,?_⟩
  · intro e be nx ny
    obtain ⟨w,bw,we,ends⟩ := other be
    have m := middle bw (fun eq => nx (eq ▸ we)) (fun eq => ny (eq ▸ we))
    linarith [eq_load black (wm bw) ends]
  · intro e _ xy'
    have zero {a : Fin n} (ba : a ∈ G.neighbors b) (ah : dist P o (center a) = K+4)
        (aq : a ∈ q.val) (ae : atVertex a e) : load P f e = 0 := by
      obtain ⟨v,av,_,ends⟩ := other ae
      have vb : P.part v = false := by simp [P.cross _ _ av,wm ba]
      have reversed := ends.elim Or.inr Or.inl
      have eq := eq_load vb (wm ba) reversed
      linarith [sides ba ah (off aq) av]
    exact xy'.elim (zero bx xh (Fold.touch_ends tx).2) (zero by' yh (Fold.touch_ends ty).2)

#print axioms adjacent_one_third_splice_legs
end HeZhang.FacialMap.Sphere.Branch330
