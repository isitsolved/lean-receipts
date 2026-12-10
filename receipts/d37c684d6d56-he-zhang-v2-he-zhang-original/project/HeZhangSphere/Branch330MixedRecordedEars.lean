import HeZhangSphere.Branch330MixedRecordedGate
import HeZhangSphere.Branch411Width

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
open private arrival_determined from HeZhangSphere.FoldSaddle
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- In the mixed case, the unique low wedge of the integer saddle
touches either chosen high wedge. Otherwise three black centroids
would be high and two distinct low wedges would use both root rays. -/
theorem mixed_integer_terminal_touches_high {s : Face G} {b z w : Fin n}
    (sq : r.val.length = 4) (integer : 2 ≤ arity P r s)
    (fractional : Critical P r (center w))
    (high : HighWedge P r s b) (low : LowWedge P r s z) :
    Touch s.val b z := by
  classical
  have face := List.mem_toFinset.mp s.property
  by_contra excluded
  obtain ⟨x,y,xy,zx,zy⟩ := two_neighbors face low.1
  have xb : x ≠ b := fun e => excluded (e ▸ zx.symm)
  have yb : y ≠ b := fun e => excluded (e ▸ zy.symm)
  have black {v : Fin n} (touch : Touch s.val z v) : P.part v = false := by
    simp [P.cross _ _ (touch_adj face touch),low.2.1]
  have blackHi {v : Fin n} (touch : Touch s.val z v) : v ∈ highs P r s false :=
    (high_mem P r).mpr ⟨(touch_ends touch).2,black touch,low.2.2.2 _ touch⟩
  have num : 3 ≤ (highs P r s false).length := by
    have est := packing_length [x,y,b] (highs P r s false)
      (by simp [xy,xb,yb])
      (by simp [blackHi zx,blackHi zy,(high_mem P r).mpr ⟨high.onFace,high.black,high.high⟩])
    simpa using est
  have lowBlack : lows P r s false = [] := by
    have bound := (caps P r s).2
    exact List.length_eq_zero_iff.mp (by omega)
  have other {v : Fin n} (vm : v ∈ lows P r s true) : LowWedge P r s v := by
    have f : v ∈ s.val ∧ P.part v = true ∧
        height P r (center v) < height P r (corner s) := by simpa [lows,below,and_assoc] using vm
    obtain ⟨vs,vw,vl⟩ := f
    refine ⟨vs,vw,vl,fun j tj => ?_⟩
    have bc : P.part j = false := by simp [P.cross _ _ (touch_adj face tj),vw]
    have js := (touch_ends tj).2
    have ne := radial_ne P r js
    by_contra h
    have mem : j ∈ lows P r s false := by
      simp [lows,below,js,bc,show height P r (center j) < height P r (corner s) by omega]
    simp [lowBlack] at mem
  have many : 2 ≤ (lows P r s true).length := by unfold arity at integer; omega
  have nd := (G.facial _ face).1.filter (fun v => (P.part v == true) && below P r s v)
  let L := lows P r s true
  have two : ∃ l ∈ L, ∃ m ∈ L, l ≠ m := by
    -- The two low whites are actual vertices of the nodup rim.
    rcases eqn : L with _|⟨l,tl⟩
    · rw [show lows P r s true = [] from eqn] at many
      simp at many
    cases tl with
    | nil =>
      rw [show lows P r s true = [l] from eqn] at many
      simp at many
    | cons m tl =>
      have shape : (l :: m :: tl).Nodup := by
        change L.Nodup at nd
        rw [eqn] at nd
        exact nd
      exact ⟨l,by simp,m,by simp,fun eq => (List.nodup_cons.mp shape).1 (by simp [eq])⟩
  obtain ⟨l,lm,m,mm,lmNe⟩ := two
  cases double_wedge_exhausts P r sq integer (other lm) (other mm) lmNe fractional

/-- A split at the first integer rhombus makes the terminating ray's
white at the previous band mixed. Only the other root ray can contribute
an ordinary low ear there. -/
theorem mixed_integer_previous_band_at_most_one_ear {s t : Face G} {b y w : Fin n}
    (sq : r.val.length = 4) (integer : 2 ≤ arity P r s)
    (fractional : Critical P r (center w)) (mv : Inward P r s t b y)
    {d : Face G → Bool} {k : ℕ} (sBand : height P r (corner s)/6 = k+1)
    (strict : Strict d (d t) y) (split : d s ≠ d t) :
    (Branch411.ordinaryEars P r d k).card ≤ 1 := by
  classical
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r integer
  have touch := mixed_integer_terminal_touches_high P r sq integer fractional mv.start wedge
  have adj := touch_adj (List.mem_toFinset.mp s.property) touch
  obtain ⟨l,m,lm,bl,zl,bm,zm⟩ := edge_faces adj
  obtain ⟨c,cs,bc,zc⟩ : ∃ c : Face G, c ≠ s ∧ b ∈ c.val ∧ z ∈ c.val := by
    by_cases ls : l = s
    · exact ⟨m,fun ms => lm (ls.trans ms.symm),bm,zm⟩
    · exact ⟨l,ls,bl,zl⟩
  have yOff := ((mv.tips P r s).1.mpr rfl).2
  have yc := other_corners_shared mv.across mv.start.onFace yOff bc cs
  have zMixed : ¬Strict d (!d r) z := fun p =>
    split ((p s wedge.1).trans ((p c zc).symm.trans (strict c yc)))
  obtain ⟨o,oroot,ob,j,a,q,run,arrival,_⟩ := saddle_wedge_on_terminal_arm P r integer wedge
  have jk : j = k := by
    have hh := arm_height P r run
    have rr := arrival.unitRise
    omega
  subst j
  let E := Branch411.ordinaryEars P r d k
  by_contra! more
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp more
  have use {q} (qE : q ∈ E) :
      ∃ o' p b, Arm P r o' k p b ∧ q ∈ G.neighbors b ∧ q ∉ p.val := by
    obtain ⟨p,b,fan,ph,bq,qp⟩ := Branch411.ordinary_ear_fan P r qE
    obtain ⟨o',j,walk,hh⟩ := every_fan_on_arm P r fan
    have eq : j = k := by omega
    subst j
    exact ⟨o',p,b,walk,bq,qp⟩
  obtain ⟨a,p,pb,pu,up,uoff⟩ := use hu
  obtain ⟨d',h,hb,pv,vp,voff⟩ := use hv
  have origins : a ≠ d' := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := pu.deterministic P r pv
    exact uv (next_white_unique (pu.fan P r).2.1 up vp uoff voff)
  have off {q o' p b} (qE : q ∈ E)
      (route : Arm P r o' k p b) (qNbr : q ∈ G.neighbors b) (qp : q ∉ p.val) :
      o' ≠ o := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := route.deterministic P r run
    have eq := next_white_unique (route.fan P r).2.1 qNbr arrival.across qp arrival.leftOld
    have pure := (Finset.mem_filter.mp (Finset.mem_filter.mp qE).1).2.1
    exact zMixed (eq ▸ pure)
  let base := r.val.filter (fun v => !P.part v)
  have len : base.length = 2 := by
    have length := (List.filter_append_perm P.part r.val).length_eq
    have whites := face_whites P r
    simp only [List.length_append] at length
    unfold base
    omega
  have mem {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ base := by
    simp [base,vr,vb]
  have ar := pu.base_fan P r
  have dr := pv.base_fan P r
  have count := packing_length [a,d',o] base
    (by simp [origins,off hu pu up uoff,off hv pv vp voff])
    (by simp [mem ar.2.1 ar.1,mem dr.2.1 dr.1,mem oroot ob])
  simp [len] at count

/-- Every earlier band of a transported ray has its actual raised pair.
At the target either the ray has completed or it still has an outgoing fan. -/
theorem active_source_band {m : ℕ} {u : Face G} {f : Fin n → ℚ}
    (ray : Branch411.Repaired P r m u f) {k : ℕ} (before : k < height P r (corner u)/6) :
    ∃ (p q : Face G) (b z : Fin n), Fan P r p b ∧ Arrival P r p b q z ∧
      height P r (corner p) = 6*k ∧ (q = u ∨ ∃ b', Fan P r q b') ∧
      f z = initial P r z+1 := by
  induction ray with
  | root => simp [root_height] at before
  | @extend j q b p y g prev fan arrival ih =>
    have rise := arrival.unitRise
    have qmod := height_mod P r (corner q)
    simp only [phase] at qmod
    obtain ⟨hb,hy,_⟩ := Branch411.arrival_levels P r fan arrival
    by_cases atQ : height P r (corner q) = 6*k
    · have ne : b ≠ y := unequal G (dartOf G arrival.across)
      have yBase := (prev.invariants P r).2.1 y hy.ge
      refine ⟨q,p,b,y,fan,arrival,atQ,Or.inl rfl,?_⟩
      simp [rhombusPotential,ne.symm,yBase,Branch411.initial,initial]
    · have earlier : k < height P r (corner q)/6 := by omega
      obtain ⟨a,d,c,z,cf,ar,ah,where',shift⟩ := ih earlier
      have old := (Branch411.arrival_levels P r cf ar).2.1
      have zOld : level P r z = k := by rw [ah] at old; omega
      have nb : z ≠ b := by rintro rfl; omega
      have ny : z ≠ y := by rintro rfl; omega
      have carries : d = p ∨ ∃ b', Fan P r d b' := by
        rcases where' with rfl|still
        · exact Or.inr ⟨b,fan⟩
        · exact Or.inr still
      exact ⟨a,d,c,z,cf,ar,ah,carries,by simpa [rhombusPotential,nb,ny] using shift⟩

/-- Below the integer saddle's crossed first gate, an ordinary ear on the
far shore is from the other root ray. That ray is still being raised
toward its fractional terminal, even at an integral tie of the saddles. -/
theorem mixed_integer_previous_band_ordinary_ear_raised
    {s t u : Face G} {b y w : Fin n} {m k : ℕ} {f : Fin n → ℚ}
    (sq : r.val.length = 4) (integer : 2 ≤ arity P r s)
    (fractional : Critical P r (center w)) (mv : Inward P r s t b y)
    (ray : Branch411.Repaired P r m u f) (uRegular : arity P r u ≤ 1)
    (before : k < height P r (corner u)/6) (sBand : height P r (corner s)/6 = k+1)
    {d : Face G → Bool} (strict : Strict d (d t) y) (split : d s ≠ d t)
    {v : Fin n} (ear : v ∈ Branch411.ordinaryEars P r d k) :
    f v = initial P r v+1 := by
  classical
  obtain ⟨z,wedge⟩ := saddle_has_wedge P r integer
  have touch := mixed_integer_terminal_touches_high P r sq integer fractional mv.start wedge
  obtain ⟨l,m,lm,bl,zl,bm,zm⟩ := edge_faces (touch_adj (List.mem_toFinset.mp s.property) touch)
  obtain ⟨c,cs,bc,zc⟩ : ∃ c : Face G, c ≠ s ∧ b ∈ c.val ∧ z ∈ c.val := by
    by_cases ls : l = s
    · exact ⟨m,fun ms => lm (ls.trans ms.symm),bm,zm⟩
    · exact ⟨l,ls,bl,zl⟩
  have yOff := ((mv.tips P r s).1.mpr rfl).2
  have yc := other_corners_shared mv.across mv.start.onFace yOff bc cs
  have zMixed : ¬Strict d (!d r) z := fun p =>
    split ((p s wedge.1).trans ((p c zc).symm.trans (strict c yc)))
  obtain ⟨o,oroot,ob,j,a,q,run,arrival,_⟩ := saddle_wedge_on_terminal_arm P r integer wedge
  have jk : j = k := by
    have hh := arm_height P r run
    have rr := arrival.unitRise
    omega
  subst j
  obtain ⟨p,t',b',z',f',ar',ph,place,zRaised⟩ := active_source_band P r ray before
  obtain ⟨o',k',walk,ph'⟩ := every_fan_on_arm P r f'
  have kk' : k' = k := by omega
  subst k'
  have distinct : o ≠ o' := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := run.deterministic P r walk
    have eq := (arrival_determined P r (run.fan P r) arrival ar').1
    rcases place with p|⟨next,hi⟩
    · have su := eq.trans p
      rw [su] at integer
      omega
    · exact saddle_ends_arm P r integer next (eq.symm ▸ hi)
  obtain ⟨a',c',vf,vh,cv,va⟩ := Branch411.ordinary_ear_fan P r ear
  obtain ⟨o'',j,route,ah⟩ := every_fan_on_arm P r vf
  have kj : j = k := by omega
  subst j
  have diverges : o'' ≠ o := by
    rintro rfl
    obtain ⟨rfl,rfl⟩ := route.deterministic P r run
    have eq := next_white_unique (route.fan P r).2.1 cv arrival.across va arrival.leftOld
    have pure := (Finset.mem_filter.mp (Finset.mem_filter.mp ear).1).2.1
    exact zMixed (eq ▸ pure)
  let base := r.val.filter (fun v => !P.part v)
  have len : base.length = 2 := by
    have length := (List.filter_append_perm P.part r.val).length_eq
    have whites := face_whites P r
    simp only [List.length_append] at length
    unfold base
    omega
  have mem {v : Fin n} (vr : v ∈ r.val) (vb : P.part v = false) : v ∈ base := by
    simp [base,vr,vb]
  have root' := walk.base_fan P r
  have root'' := route.base_fan P r
  have joins : o'' = o' := by
    by_contra disconnected
    have count := packing_length [o,o',o''] base
      (by simp [distinct,diverges.symm,Ne.symm disconnected])
      (by simp [mem oroot ob,mem root'.2.1 root'.1,mem root''.2.1 root''.1])
    simp [len] at count
  subst o''
  obtain ⟨rfl,rfl⟩ := route.deterministic P r walk
  have eq := next_white_unique (route.fan P r).2.1 cv ar'.across va ar'.leftOld
  exact eq.symm ▸ zRaised

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_terminal_touches_high
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_previous_band_at_most_one_ear

#print axioms HeZhang.FacialMap.Sphere.Branch330.active_source_band
#print axioms HeZhang.FacialMap.Sphere.Branch330.mixed_integer_previous_band_ordinary_ear_raised
