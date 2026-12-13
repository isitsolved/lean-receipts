import CapSlotTransfer101
namespace CapDeepChart101
open Filter Classical
noncomputable section

open CapAD101 CapVal101 CapPairCharts101 CapAnchorForms101 CapForm101 CapSlotTransfer101
  CapResidue101 CapBoundedForm101 CapProject101 CapProtect101 CapPackPatterns101
open CapBoundedCone101 (first Units)
open CapLattice101 (primitive primitive_height)
variable {K F A I : Type} [Field K] [Field F] {w : AbsoluteValue K ℝ}
  {v:Place F} {s:List A} {E:List (Quad A)} {Y:A→I→F}
  {n : ℕ} {a b c : A} {i : I} {f g : Form v I} {e : Quad A}
def bad (w:AbsoluteValue K ℝ) (n:ℕ) (X:A→I→K) (e:Quad A) :=
  ∃a b c, inner e a c ∧ inner e b c ∧ Cheap w n X a b c

def marked (v:Place F) (Y:A→I→F) (e:Quad A) :=
  ∃a b c, inner e a c ∧ inner e b c ∧ Deep v Y a b c

theorem equation (h : Chart s Y v f g) (ha : a∈s) (hb : b∈s) (hc : c∈s)
    {r t:F} (hr : Align Y a b c r t) :
    (scalar Y f g b-scalar Y f g c)*f.eval (Y b) =
    r*((scalar Y f g a-scalar Y f g c)*f.eval (Y a)) := by
  have eq (u:Form v I) : u.eval (Y b)=r*u.eval (Y a)+t*u.eval (Y c) := by
    rw [show Y b=(fun i => r*Y a i+t*Y c i) from funext hr, u.combo]
  have ev (x:A) (hx:x∈s) : scalar Y f g x*f.eval (Y x)=g.eval (Y x) :=
    div_mul_cancel₀ _ (h.denom x hx)
  rw [sub_mul,sub_mul,ev _ ha,ev _ hb,eq g,eq f,←ev _ hc]
  ring

theorem pay (h : Chart s Y v f g) (hf : ∀a∈s, Precise v (f.eval (Y a)) 0)
    (hp : proper e) (hm : e.a∈s ∧ e.b∈s ∧ e.c∈s ∧ e.d∈s)
    (hit : marked v Y e) : cost v Y f g e := by
  obtain ⟨a,b,c,ha,hb,r,t,hr,ht⟩ := hit
  obtain ⟨ma,mc,na⟩ := inner_data hp hm ha
  obtain ⟨mb,_,nb⟩ := inner_data hp hm hb
  have p := (h.exact _ ma _ mc na).atLeast.mul (hf a ma).atLeast
  have q := (h.exact _ mb _ mc nb).mul (hf b mb)
  have e' := ht.mul p
  rw [←equation h ma mb mc hr] at e'
  have le := e'.resolve_left q.nz
  rw [q.value] at le
  have hl := (inner_range h.close ma mc ha).1
  have hh := (inner_range h.close mb mc hb).2
  change 0 < hi (distance v (scalar Y f g)) e - lo (distance v (scalar Y f g)) e
  omega

theorem make [Fintype I] [CharZero F] (h : ∀a∈s,primitive v (Y a))
    (ne : ∀a∈s,∀b∈s,a≠b → ∀ z:F,Y a≠z • Y b)
    (hu : ∀N,Units (first v) N) (hv : ∃π,π≠0 ∧ At v π 1) :
    ∃ f g:Form v I, Chart s Y v f g ∧ (∀a∈s,Precise v (f.eval (Y a)) 0) := by
  obtain ⟨π,hπ,hp⟩ := hv
  obtain ⟨f,g,hf,_,hs,_⟩ := distinguish (hu _) (fun a ha => (primitive_height (h a ha)).1)
    ne π hπ hp (CapForm101.zero v I)
  have denom (a) (ha:a∈s) : Precise v (f.eval (Y a)) 0 := by
    have he := hf a ha
    rwa [(primitive_height (h a ha)).2] at he
  refine ⟨f,g,⟨fun a ha => (denom _ ha).nz,hs,?_⟩,denom⟩
  intro a ha
  exact div_at (g.bound _ 0 (h a ha).1) (denom a ha)

theorem threshold {J:ℕ} (aff : PhysicalAffine ℝ A) (hj : 0<J) :
    ∃ N:ℕ,0<N ∧ ∀ {F I:Type} [Field F] [CharZero F] [Countable F] [Fintype I]
      {s:List A} {E:List (Quad A)} {Y:A→I→F} {Z:A→XYZ→ℝ} {v:Place F},
      N≤s.length → FrameGraph s E Z → ThinLines s Z → Collinear Y E → NoFlat Y E →
      (∀ a∈s,primitive v (Y a)) → (∀a∈s,∀b∈s,a≠b → ∀ z:F,Y a≠z • Y b) →
      (∀N,Units (first v) N) → (∃π,π≠0 ∧ At v π 1) →
      J*pop E (marked v Y) ≤ s.length^2 := by
  obtain ⟨n,hn,run⟩ := uniform_chart hj
  obtain ⟨m,hm,small⟩ := bounded_affine aff (J:=CapAffineProject101.budget J)
    (by unfold CapAffineProject101.budget;positivity)
  refine ⟨n+m,by omega,?_⟩
  intro F I field cz ct fi s E Y Z v hsize real thin hcol nf hy hne hu hv
  obtain ⟨f,g,ch,hf⟩ := make hy hne hu hv
  obtain ⟨p,hp⟩ := small s.length F
  have h₁ := run (by omega) real hcol nf (hu _) (hp (by omega) le_rfl real thin (hu p)) ch
  apply le_trans _ h₁
  apply Nat.mul_le_mul_left
  unfold pop
  apply mass_mono
  intro e he
  by_cases ht : marked v Y e
  · rw [tick_true ht,tick_true (pay ch hf (real.g.properE e he) (real.g.vertices e he) ht)]
  rw [tick_false ht]
  exact Nat.zero_le _

variable {X:A→I→K} {M:ℕ}
structure Copy (w : AbsoluteValue K ℝ) (n:ℕ) (s:List A) (X:A→I→K) (v:Place F)
    (Y:A→I→F) : Prop where
  plain : ∀a∈s,primitive v (Y a)
  span : ∀a∈s,∀b∈s,∀c∈s, Span X a b c ↔ Span Y a b c
  low : ∀a∈s,∀b∈s,∀c∈s, Cheap w n X a b c → Deep v Y a b c
  units : ∀N,Units (first v) N
  active : ∃π,π≠0 ∧ At v π 1

def packed (s:List A) (X:A→I→K) (j:Slot M) := ((s.map X)[j.val]?).getD 0

theorem unpacked (hs : s.length≤M) (ha:a∈s) :
    packed s X (label hs a)=X a := by
  simp only [packed,label,List.getElem?_map,List.getElem?_idxOf ha]
  rfl

theorem packed_le (hx : ∀a∈s,∀i,w (X a i)≤1) (j:Slot M) (i:I) :
    w (packed s X j i)≤1 := by
  unfold packed
  cases h : (s.map X)[j.val]? with
  | none => simp
  | some y =>
    obtain ⟨a,ha,e⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact e ▸ hx a ha i

theorem transfer [CharZero K] [Fintype I] (w:AbsoluteValue K ℝ) (M:ℕ) :
    ∃n:ℕ,∀{s:List A} {X:A→I→K}, s.length≤M → (∀a∈s,∀i,w (X a i)≤1) →
      (∀a∈s,∃i,X a i=1) → (∃a∈s,∃b∈s,∃c∈s,Cheap w n X a b c) →
      ∃ (F:Type) (_:Field F) (_:CharZero F) (_:Countable F) (v:Place F)
        (Y:A→I→F), Copy w n s X v Y := by
  obtain ⟨n,run⟩ := CapSlotTransfer101.uniform w (Slot M) I
  refine ⟨n,?_⟩
  rintro s X hs hx hp ⟨a,ma,b,mb,c,mc,he⟩
  let W := packed (M:=M) s X
  have eq (i:A) (hi:i∈s) : W (label hs i) = X i := unpacked hs hi
  have test : ∃i j k,Cheap w n W i j k := by
    refine ⟨label hs a,label hs b,label hs c,?_⟩
    simpa only [Cheap,Align,eq a ma,eq b mb,eq c mc] using he
  obtain ⟨F,field,cz,ct,v,Y,h⟩ := run W (packed_le hx) test
  refine ⟨F,field,cz,ct,v,fun a => Y (label hs a),?_,?_,?_,h.units,h.active⟩
  · intro x hi
    obtain ⟨j,hj⟩ := hp x hi
    have e := h.pivot (label hs x) j (by rw [eq x hi,hj])
    refine ⟨h.entry _,j,?_⟩
    rw [e];exact ⟨one_ne_zero,v.one⟩
  · intro x mx y my z mz
    simpa only [Span,eq x mx,eq y my,eq z mz] using
      h.span (label hs x) (label hs y) (label hs z)
  intro x mx y my z mz hy
  apply h.low
  simpa only [Cheap,Align,eq x mx,eq y my,eq z mz] using hy

variable {Z:A→XYZ→ℝ}

theorem Copy.ne (h:Copy w n s X v Y) (rows : Rows s E X K) :
    ∀a∈s,∀b∈s,a≠b → ∀ z:F,Y a≠z • Y b := by
  intro a ha b hb ne z eq
  have hy : Span Y b b a := by
    refine ⟨z,0,?_⟩
    intro i;rw [eq,Pi.smul_apply,smul_eq_mul,zero_mul,add_zero]
  obtain ⟨r,t,hr⟩ := (h.span b hb b hb a ha).mpr hy
  apply rows.apart a ha b hb ne (r+t)
  funext i
  rw [Pi.smul_apply,smul_eq_mul,add_mul,hr]

theorem Copy.collinear (h:Copy w n s X v Y) (real:FrameGraph s E Z)
    (hl:Collinear X E) : Collinear Y E := by
  intro e he z hz
  obtain ⟨ma,mb,_⟩ := real.g.vertices e he
  exact (h.span e.a ma e.b mb z (incident_mem real he hz)).mp (hl e he z hz)

theorem Copy.noflat [Fintype I] (h:Copy w n s X v Y) (real:FrameGraph s E Z)
    (rows:Rows s E X K) (nf:NoFlat X E) : NoFlat Y E := by
  intro L sub hn a b _ all
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil L hn
  have mb := (real.g.vertices e (sub he)).2.1
  have ma := (real.g.vertices e (sub he)).1
  have ne := (CapBall101.convert_distinct (real.g.properE e (sub he))).1
  apply nf L sub hn e.a e.b ne
  intro p hp z hz
  apply (h.span _ ma _ mb z (incident_mem real (sub hp) hz)).mpr
  exact CapJointRows101.exchange (primitive_height (h.plain _ mb)).1
    (h.ne rows _ ma _ mb ne) (all e he _ (.inl rfl)) (all e he _ (.inr (.inl rfl)))
    (all p hp z hz)

theorem Copy.count (h:Copy w n s X v Y) (real:FrameGraph s E Z) :
    pop E (bad w n X) ≤ pop E (marked v Y) := by
  unfold pop
  apply mass_mono
  intro e he
  by_cases ht : bad w n X e
  · rw [tick_true ht]
    obtain ⟨a,b,c,ha,hb,hh⟩ := ht
    obtain ⟨ma,mc,_⟩ := inner_data (real.g.properE e he) (real.g.vertices e he) ha
    obtain ⟨mb,_,_⟩ := inner_data (real.g.properE e he) (real.g.vertices e he) hb
    have yes : marked v Y e := ⟨a,b,c,ha,hb,h.low _ ma _ mb _ mc hh⟩
    rw [tick_true yes]
  rw [tick_false ht]
  exact Nat.zero_le _

open CapBoundedResidue101 (localize scale Graphs)
theorem uniform [CharZero K] (w:AbsoluteValue K ℝ) (I:Type) [Fintype I]
    {J:ℕ} (aff : PhysicalAffine ℝ A) (hj : 0<J) :
    ∃ N n:ℕ, ∀ {s:List A} {E:List (Quad A)} {Z:A→XYZ→ℝ} {X:A→I→K},
      N≤s.length → FrameGraph s E Z → ThinLines s Z → Graphs s E →
      Rows s E X K → NoFlat X E → (∀a∈s,∀i,w (X a i)≤1) →
      (∀a∈s,∃i,X a i=1) → J*pop E (bad w n X) < s.length^2 := by
  obtain ⟨m,hm,small⟩ := threshold aff (J:=1536*J+1) (by omega)
  obtain ⟨n,run⟩ := transfer (A:=A) (I:=I) w (16*scale J m)
  refine ⟨scale J m,n,?_⟩
  intro s E Z X hs real thin gr rows nf hb hp
  by_contra! h
  obtain ⟨t,l,ts,le,f,lo,hi,den⟩ := localize real gr hj hs _ h
  have rows' : Rows t l X K :=
    ⟨fun _ ha => rows.nz _ (ts.subset ha),
      fun _ ha _ hb => rows.apart _ (ts.subset ha) _ (ts.subset hb),
      fun _ he => rows.line _ (le.subset he)⟩
  have col := CapJointRows101.collinear rows' f.g.properE
  have nf' : NoFlat X l := fun _ hmem => nf _ (fun _ he => le.subset (hmem he))
  have pos : 0<pop l (bad w n X) := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,mul_zero] at den
    exact not_lt_of_ge den (Nat.pow_pos (hm.trans_le lo))
  have hit : ∃a∈t,∃b∈t,∃c∈t, Cheap w n X a b c := by
    rw [pop_filter] at pos
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
    obtain ⟨hel,ht⟩ := List.mem_filter.mp he
    obtain ⟨a,b,c,ha,hb,hh⟩ := of_decide_eq_true ht
    obtain ⟨ma,mc,_⟩ := inner_data (f.g.properE _ hel) (f.g.vertices _ hel) ha
    obtain ⟨mb,_,_⟩ := inner_data (f.g.properE _ hel) (f.g.vertices _ hel) hb
    exact ⟨a,ma,b,mb,c,mc,hh⟩
  obtain ⟨F,field,cz,ct,v,Y,hv⟩ := run hi
    (fun a ha => hb a (ts.subset ha)) (fun a ha => hp a (ts.subset ha)) hit
  have h₁ := small lo f (thin.restrict f.nv ts.subset)
    (hv.collinear f col) (hv.noflat f rows' nf') hv.plain (hv.ne rows') hv.units hv.active
  have h₂ := (Nat.mul_le_mul_left (1536*J+1) (hv.count f)).trans h₁
  rw [Nat.add_mul,one_mul] at h₂
  omega


end
end CapDeepChart101
#print axioms CapDeepChart101.pay
#print axioms CapDeepChart101.make
#print axioms CapDeepChart101.threshold
#print axioms CapDeepChart101.transfer
#print axioms CapDeepChart101.Copy.noflat
#print axioms CapDeepChart101.Copy.count
#print axioms CapDeepChart101.uniform
