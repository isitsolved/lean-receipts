import CapAuxiliary101
/-!
# Rational retrieval for affine labels, including the direction symbols

An affine point is recovered by intersecting two assigned lines. If the new ID
is a direction instead, a single difference quotient suffices. No agreement of
auxiliary and physical realizations is assumed.
-/
namespace CapAuxiliary101.Lifted
open Classical Filter CapLift101 CapRef101 CapBits101 CapDefects101 CapCluster101
  CapEntry101 CapCanvas101 CapDiagonal101 CapPeriphery101 CapChart101 CapChosen101
open CapAD101 (Quad)
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type} {ν:Code} {F:Series V (Quad V) ℝ} {tests:ℕ→Tests (Quad V)}
  {L M:Ref→Prop} {d q:ℕ} {a b p r:Ref} {i j:Role}
  (W:Lifted F tests ν) {K:IntermediateField ℚ H}

def known (K:IntermediateField ℚ H) (W:Lifted F tests ν) (a:Ref) :=
  W.Y a∈K ∧ (W.color a≠.D → W.X a∈K)

def slope (W:Lifted F tests ν) (L M:Ref→Prop) (p:Ref) :=
  W.Y (W.site L M p).d

def offset (W:Lifted F tests ν) (L M:Ref→Prop) (p:Ref) :=
  W.Y (W.site L M p).a-W.slope L M p*W.X (W.site L M p).a

theorem from_inc (C:Core ν L M q) (h:Inc ν L M a p) (nd:W.color a≠.D) :
    W.Y a=W.slope L M p * W.X a+W.offset L M p := by
  obtain ⟨u,ha,hb,hc⟩ := W.inc C h.2.2.1
  have hd := (W.aligned C h.2.2.1).2.2.2
  unfold offset slope
  rcases (W.owner C h.2.2.1).mpr h with rfl|rfl|rfl|rfl
  · ring
  · rw [ha,hb]; ring
  · rw [ha,hc]; ring
  · contradiction

theorem retrieve (C:Core ν L M q) (hp:M p) (a:Ref)
    (hk:∀u,u≠a → Inc ν L M u p → known K W u) :
    W.slope L M p∈K ∧ W.offset L M p∈K := by
  have pick {i j:Role} (ni:i≠.D) (nj:j≠.D) (ne:i≠j)
      (hi:CapPairs101.slot i (W.site L M p)≠a) (hj:CapPairs101.slot j (W.site L M p)≠a) :
      W.slope L M p∈K ∧ W.offset L M p∈K := by
    let u := CapPairs101.slot i (W.site L M p)
    let v := CapPairs101.slot j (W.site L M p)
    obtain ⟨hu,ru⟩ := W.report C hp i
    obtain ⟨hv,rv⟩ := W.report C hp j
    have nu : W.color u≠.D := ru.symm ▸ ni
    have nv : W.color v≠.D := rv.symm ▸ nj
    have he : W.color u≠W.color v := by unfold u v; rw [ru,rv];exact ne
    have hx := W.away C ⟨hu.1,hu.2.1⟩ ⟨hv.1,hv.2.1⟩ nu nv he
    have h₁ := W.from_inc C hu nu
    have h₂ := W.from_inc C hv nv
    have h : W.slope L M p=(W.Y u-W.Y v)/(W.X u-W.X v) := by
      apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
      unfold u v
      rw [h₁,h₂]
      ring
    have ku := hk u hi hu
    have kv := hk v hj hv
    have hs : W.slope L M p∈K := h.symm ▸ K.div_mem (K.sub_mem ku.1 kv.1) (K.sub_mem (ku.2 nu) (kv.2 nv))
    have hb : W.offset L M p=W.Y u-W.slope L M p*W.X u := by
      unfold u;rw [h₁];ring
    exact ⟨hs,hb.symm ▸ K.sub_mem ku.1 (K.mul_mem hs (ku.2 nu))⟩
  obtain ⟨ab,ac,_,bc,_⟩ := (W.reorder C hp).1
  by_cases ha : (W.site L M p).a=a
  · subst a
    exact pick (i:=.B) (j:=.C) (by decide) (by decide) (by decide) ab.symm ac.symm
  by_cases hb : (W.site L M p).b=a
  · subst a
    exact pick (i:=.A) (j:=.C) (by decide) (by decide) (by decide) ha bc.symm
  exact pick (i:=.A) (j:=.B) (by decide) (by decide) (by decide) ha hb

theorem point (C:Core ν L M q) (hp:Inc ν L M a p) (hr:Inc ν L M a r) (hn:p≠r)
    (hk:∀u,u≠a → (Inc ν L M u p ∨ Inc ν L M u r) → known K W u) :
    known K W a := by
  obtain ⟨mp,bp⟩ := W.retrieve C hp.2.2.1 a (fun u hu h=> hk u hu (.inl h))
  obtain ⟨mr,br⟩ := W.retrieve C hr.2.2.1 a (fun u hu h=> hk u hu (.inr h))
  have h₁ : Inc ν L M (W.site L M p).d p := (W.report C hp.2.2.1 .D).1
  have h₂ : Inc ν L M (W.site L M r).d r := (W.report C hr.2.2.1 .D).1
  have c₁ : W.color (W.site L M p).d=.D := (W.report C hp.2.2.1 .D).2
  have c₂ : W.color (W.site L M r).d=.D := (W.report C hr.2.2.1 .D).2
  by_cases hd : W.color a=.D
  · have eq := W.same_color C hp h₁ (hd.trans c₁.symm)
    exact ⟨eq.symm ▸ mp,fun he=>(he hd).elim⟩
  have hne : W.slope L M p≠W.slope L M r := by
    intro he
    have eq := W.dirs C ⟨h₁.1,h₁.2.1⟩ ⟨h₂.1,h₂.2.1⟩ c₁ c₂ he
    have hh : a≠(W.site L M p).d := fun h => hd (h.symm ▸ c₁)
    rw [←eq] at h₂
    exact hn (CapEntry101.unique C.lim hh.symm hp h₁ hr h₂)
  have p₁ := W.from_inc C hp hd
  have p₂ := W.from_inc C hr hd
  have h : W.X a=(W.offset L M r-W.offset L M p)/(W.slope L M p-W.slope L M r) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    linear_combination p₂ - p₁
  have hx : W.X a∈K := h.symm ▸ K.div_mem (K.sub_mem br bp) (K.sub_mem mp mr)
  exact ⟨p₁.symm ▸ K.add_mem (K.mul_mem mp hx) bp,fun _=>hx⟩

theorem known_build (C:Core ν L M q) {seed:List Ref}
    (hk:∀a∈seed,known K W a) {n:ℕ} (h:CapSeed101.Built (Inc ν L M) seed n a) :
    known K W a := by
  induction n generalizing a with
  | zero => exact hk _ h
  | succ n ih =>
    rw [CapSeed101.Built] at h
    rcases h with ha|⟨p,r,hne,hp,hr,hx⟩
    · exact ih ha
    exact W.point C hp hr hne (fun u hu hm=>ih (hx u hu hm))

theorem member_ratio (C:Core ν L M q) (hp:M p)
    (hk:∀a,ID L a → known K W a) : W.R p∈K := by
  let z := W.site L M p
  have hi (i:Role) : ID L (CapPairs101.slot i z) :=
    ⟨(W.report C hp i).1.1,(W.report C hp i).1.2.1⟩
  have ia : ID L z.a := hi .A
  have ib : ID L z.b := hi .B
  have ic : ID L z.c := hi .C
  obtain ⟨A,B,C',_⟩ := W.aligned C hp
  have na : W.color z.a≠.D := by unfold z;rw [A];decide
  have nb : W.color z.b≠.D := by unfold z;rw [B];decide
  have nc : W.color z.c≠.D := by unfold z;rw [C'];decide
  have hne := W.away C ib ia nb na (by unfold z;rw [B,A];decide)
  have h : W.R p=(W.X z.c-W.X z.a)/(W.X z.b-W.X z.a) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).mpr
    unfold z
    rw [(W.equations C hp).1]
    ring
  have ka := (hk _ ia).2 na
  exact h.symm ▸ K.div_mem (K.sub_mem ((hk _ ic).2 nc) ka) (K.sub_mem ((hk _ ib).2 nb) ka)

theorem finite (C:Core ν L M q) (hg:Generated ν L M) :
    ∃ K:IntermediateField ℚ H,K.FG ∧
      (∀a,ID L a → known K W a) ∧ (∀p,M p → W.R p∈K) := by
  obtain ⟨seed,_,_,hs⟩ := hg
  let B := seed.toFinset.image W.Y ∪ seed.toFinset.image W.X
  let K := IntermediateField.adjoin ℚ (↑B:Set H)
  have h₀ : ∀a∈seed,known K W a := by
    intro a ha
    have hh := List.mem_toFinset.mpr ha
    exact ⟨IntermediateField.subset_adjoin ℚ (↑B:Set H)
      (show W.Y a∈B from Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh)),
      fun _=>IntermediateField.subset_adjoin ℚ (↑B:Set H)
      (show W.X a∈B from Finset.mem_union_right _ (Finset.mem_image_of_mem _ hh))⟩
  have h₁ : ∀a,ID L a → known K W a := by
    intro a ha
    obtain ⟨n,hn⟩ := hs a ha.1 ha.2
    exact W.known_build C h₀ hn
  exact ⟨K,IntermediateField.fg_adjoin_finset B,h₁,fun _ hp => W.member_ratio C hp h₁⟩

/-- A single field and a single choice of auxiliary roles for **all** windows of
the component. Its affine chart is independent of the physical real chart. -/
structure Fixed (ν:Code) (L M:Ref→Prop) where
  K : IntermediateField ℚ H
  fg : K.FG
  role : Ref→Role
  quad : Ref→CapBall101.Four Ref
  order : ∀p,M p → CapBall101.Reorder (CapBall101.convert (CapQuad101.E ν p)) (quad p)
  aligned : ∀p,M p → (quad p).Aligned role
  owner : ∀p,M p → ∀a,(quad p).Uses a ↔ Inc ν L M a p
  x : Ref→K
  y : Ref→K
  rat : Ref→K
  trans : ∀p,M p → Transcendental ℚ (rat p)
  inc : ∀p,M p → CapAffineSplit101.Incides x y (quad p)
  combo : ∀p,M p → let z:=quad p
    x z.c = (1-rat p)*x z.a+rat p*x z.b ∧
    y z.c = (1-rat p)*y z.a+rat p*y z.b
  away : ∀a,ID L a → ∀b,ID L b → role a≠.D → role b≠.D → role a≠role b → x a≠x b
  inject : ∀a,ID L a → ∀b,ID L b → role a≠.D → role b≠.D → x a=x b → y a=y b → a=b
  dirs : ∀a,ID L a → ∀b,ID L b → role a=.D → role b=.D → y a=y b → a=b

def lower (K:IntermediateField ℚ H) (f:Ref→H) (a:Ref) : K :=
  if h:f a∈K then ⟨f a,h⟩ else 0

theorem lower_eq {f:Ref→H} (h:f a∈K) : K.val (lower K f a)=f a := by
  rw [lower,dif_pos h]
  rfl

include W in
theorem fixed_model (C:Core ν L M q) (hg:Generated ν L M) :
    Nonempty (Fixed ν L M) := by
  obtain ⟨K,hK,mem,rat⟩ := W.finite C hg
  let x := lower K W.X
  let y := lower K W.Y
  let R := lower K W.R
  have hx {a:Ref} (ha:ID L a) (na:W.color a≠.D) : K.val (x a)=W.X a :=
    lower_eq ((mem _ ha).2 na)
  have hy {a:Ref} (ha:ID L a) : K.val (y a)=W.Y a :=
    lower_eq (mem _ ha).1
  have hr {p:Ref} (hp:M p) : K.val (R p)=W.R p := lower_eq (rat _ hp)
  have hpts {p:Ref} (hp:M p) :
      let z:=W.site L M p
      K.val (x z.a)=W.X z.a ∧ K.val (x z.b)=W.X z.b ∧ K.val (x z.c)=W.X z.c ∧
      K.val (y z.a)=W.Y z.a ∧ K.val (y z.b)=W.Y z.b ∧ K.val (y z.c)=W.Y z.c ∧ K.val (y z.d)=W.Y z.d := by
    have hi (i:Role) : ID L (CapPairs101.slot i (W.site L M p)) :=
      ⟨(W.report C hp i).1.1,(W.report C hp i).1.2.1⟩
    have h₁ (i:Role) (hne:i≠.D) : K.val (x (CapPairs101.slot i (W.site L M p)))=
        W.X (CapPairs101.slot i (W.site L M p)) :=
      hx (hi i) (by rw [(W.report C hp i).2]; exact hne)
    exact ⟨h₁ .A (by decide),h₁ .B (by decide),h₁ .C (by decide),
      hy (hi .A),hy (hi .B),hy (hi .C),hy (hi .D)⟩
  refine ⟨⟨K,hK,W.color,W.site L M,fun _ hp=>W.reorder C hp,fun _ hp=>W.aligned C hp,
    fun _ hp _=>W.owner C hp,x,y,R,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p hp h
    have := IsAlgebraic.algHom K.val h
    rw [hr hp] at this
    exact W.transcendental C hp this
  · intro p hp
    let z:=W.site L M p
    obtain ⟨x₁,x₂,x₃,y₁,y₂,y₃,y₄⟩ := hpts hp
    obtain ⟨b,h₁,h₂,h₃⟩ := W.inc C hp
    refine ⟨y z.a-y z.d*x z.a,by unfold z;ring,?_,?_⟩
    · apply K.val.injective
      unfold z
      erw [map_add,map_sub,map_mul,map_mul,x₁,x₂,y₁,y₂,y₄,h₁,h₂]
      ring
    · apply K.val.injective
      unfold z
      erw [map_add,map_sub,map_mul,map_mul,x₁,x₃,y₁,y₃,y₄,h₁,h₃]
      ring
  · intro p hp
    obtain ⟨x₁,x₂,x₃,y₁,y₂,y₃,_⟩ := hpts hp
    constructor <;> apply K.val.injective
    · erw [map_add,map_mul,map_mul,map_sub,map_one,hr hp,x₁,x₂,x₃]
      exact (W.equations C hp).1
    · erw [map_add,map_mul,map_mul,map_sub,map_one,hr hp,y₁,y₂,y₃]
      exact (W.equations C hp).2.1
  · intro a ha b hb na nb ne eq
    exact W.away C ha hb na nb ne ((hx ha na).symm.trans ((congrArg K.val eq).trans (hx hb nb)))
  · intro a ha b hb na nb ex ey
    exact W.inject C ha hb na nb ((hx ha na).symm.trans ((congrArg K.val ex).trans (hx hb nb)))
      ((hy ha).symm.trans ((congrArg K.val ey).trans (hy hb)))
  · intro a ha b hb na nb ey
    exact W.dirs C ha hb na nb ((hy ha).symm.trans ((congrArg K.val ey).trans (hy hb)))

open CapWide101 CapAtlasChosen101 CapProtect101 CapVal101 CapChosen101

def Realizable (ν:Code) (L M:Ref→Prop) (d:ℕ) :=
  ∀D,∃Y:Ref→XYZ→ℝ,
    FrameGraph (B ν L d D) (quads ν L M d D) Y ∧ ThinLines (B ν L d D) Y

theorem from_bad (hn:CapRank101.PositiveRoots ℝ) (ha:Accumulates ℝ)
    (hc:CapOrder101.Complete ℝ) (h:NoDenseAdd V) (bad:¬PhysicalAffine ℝ V) :
    ∃ν L M d q k,Sample ν L M d q k ∧ Realizable ν L M d ∧ Nonempty (Fixed ν L M) := by
  obtain ⟨F,U,hU,hall,⟨attach⟩⟩ := guarded_series hn ha hc h bad
  obtain ⟨d,H⟩ := snapshot ha F
  obtain ⟨q,ν,S⟩ := H (fun _ _ _=>False)
  obtain ⟨L,M,k,T,sample,_,_,_,_,back⟩ := chosen S
  obtain ⟨A,hA⟩ := late S
  let W : Lifted F _ ν := ⟨A,hA,U,hU,hall,attach⟩
  refine ⟨ν,L,M,d,_,k,sample,?_,W.fixed_model sample.core sample.generated⟩
  intro D
  obtain ⟨Y,real,thin,_⟩ := (back D).2.2 0
  exact ⟨Y,real,thin⟩

end
end CapAuxiliary101.Lifted

