import CapOccurrence101

namespace CapRef101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapSite101 CapChart101 CapPairs101 CapTrunc101 CapOccurrence101
variable {V I : Type} {B : Board V I} {h : Tests I} {s : Site}
  {a b c : Ref} {ν : Code} {v : V} {e : I} {k : ℕ}

def point (i : ℕ) : Ref := (zero,i)
def col (a : Ref) := a.1.1
def Step (ν : Code) (a b : Ref) (d : ℤ) := same ν a b ∧ col b = col a + d
def Cargo (ν : Code) (a b : Ref) := owns ν a b ∧ col b = col a
def Owner (ν : Code) (b : Ref) (i : Role) (a : Ref) := Cargo ν a b ∧ role ν a i

def Physical (ν : Code) := ∃ (V I : Type) (B : Board V I) (h : Tests I) (s : Site),
  B.Valid ∧ ν = shift s (encode B h)

structure Limit (ν : Code) : Prop where
  coherent : Coherent ν
  finite : FiniteAtAll ν
  backed : ∀ l : Finset Query, ∃ ω, Physical ω ∧ ∀ q∈l, yes ν q ↔ yes ω q

theorem limit_ae {A : ℕ → Board V I} {tests : ℕ → Tests I} {K : ℕ}
    {μ : ProbabilityMeasure Code} (hμ : Process A tests K μ) (hv : ∀ n, (A n).Valid) :
    ∀ᵐ ν ∂(μ : Measure Code), Limit ν := by
  filter_upwards [hμ.2.1] with ν hn
  refine ⟨hn.2.1, hn.2.2, ?_⟩
  intro l
  obtain ⟨n,_,s,hs⟩ := hn.1.base l 0
  exact ⟨_,⟨V,I,A n,tests n,s,hv n,rfl⟩,hs⟩

theorem Limit.chain (hn : Limit ν) :
    ∃ f : Finset Query → Code, (∀ j, Physical (f j)) ∧
      ∀ q : Query, ∀ᶠ j in atTop, yes ν q ↔ yes (f j) q := by
  choose f hp he using hn.backed
  refine ⟨f,hp,?_⟩
  intro q
  filter_upwards [eventually_ge_atTop ({q}:Finset Query)] with j hj
  exact he j _ (hj (by simp))

theorem tick_info (ha : tick B s a=some v) :
    v∈B.lines ∧ B.tick v (s.1+col a) = plus s a.1 :=
  Board.mem_ticksAt.mp (List.mem_of_getElem? ha)

theorem mark_info (hb : mark B s b=some e) : e∈B.marks ∧ B.mark e=plus s b.1 :=
  Board.mem_marksAt.mp (List.mem_of_getElem? hb)

theorem tick_here (ha : hasTick (shift s (encode B h)) a) :
    ∃ v, tick B s a=some v := by
  rw [tick_eq] at ha
  exact ⟨_,List.getElem?_eq_getElem ha⟩

theorem mark_here (ha : hasMark (shift s (encode B h)) a) :
    ∃ e, mark B s a=some e := by
  rw [mark_eq] at ha
  exact ⟨_,List.getElem?_eq_getElem ha⟩

theorem tick_valid (ha : tick B s a=some v) : hasTick (shift s (encode B h)) a :=
  (tick_eq _ _ _ _).mpr (List.getElem?_eq_some_iff.mp ha).choose

theorem mark_valid (ha : mark B s a=some e) : hasMark (shift s (encode B h)) a :=
  (mark_eq _ _ _ _).mpr (List.getElem?_eq_some_iff.mp ha).choose

theorem tick_unique (hv : B.Valid) (ha : tick B s a=some v)
    (hb : tick B s b=some v) (hc : col a=col b) : a=b := by
  have hx := (tick_info ha).2
  rw [hc,(tick_info hb).2] at hx
  have hz : a.1=b.1 := by
    have hx₁ := congrArg Prod.fst hx
    have hx₂ := congrArg Prod.snd hx
    dsimp only [plus] at hx₁ hx₂
    exact Prod.ext (by omega) (by omega)
  obtain ⟨j,hj⟩ := List.getElem?_eq_some_iff.mp hb
  refine Prod.ext hz ?_
  unfold tick at ha hb
  rw [hz] at ha
  obtain ⟨u,hu⟩ := List.getElem?_eq_some_iff.mp ha
  exact (hv.ticksAt_ids _).getElem_inj_iff.mp (hu.trans hj.symm)

theorem locate (hv : B.Valid) (hx : v ∈ B.lines) (n : ℤ) (s : Site) :
    ∃ a, tick B s a=some v ∧ col a=n := by
  let z := B.tick v (s.1+n)
  let t : Site := (n,z.2-s.2)
  have ht : plus s t=z :=
    Prod.ext (hv.column v hx (s.1+n)).symm (by dsimp only [plus,t];omega)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (hv.tick_at hx (s.1+n))
  exact ⟨(t,i),by change (B.ticksAt (plus s t))[i]?=some v; rw [ht];exact hi,rfl⟩

theorem physical_step (hv : Physical ν) (ha : hasTick ν a) (d : ℤ)
    (hd : d=1 ∨ d= -1) :
    ∃ b, b.1 ∈ square a.1 2 ∧ hasTick ν b ∧ Step ν a b d := by
  obtain ⟨V,I,B,h,s,hv,rfl⟩ := hv
  obtain ⟨v,he⟩ := tick_here ha
  obtain ⟨hx,h₁⟩ := tick_info he
  obtain ⟨b,hb,hc⟩ := locate hv hx (col a+d) s
  refine ⟨b,?_,tick_valid hb,(same_eq _ _ _ _ _).mpr ⟨v,he,hb⟩,hc⟩
  have h₂ := (tick_info hb).2
  rw [mem_square]
  rcases hd with rfl|rfl
  · have hy := hv.next v hx (s.1+col a)
    rw [h₁,show s.1+col a+1=s.1+col b by omega,h₂,mem_square] at hy
    dsimp only [plus] at hy
    omega
  have hy := hv.next v hx (s.1+col b)
  rw [h₂,show s.1+col b+1=s.1+col a by omega,h₁,mem_square] at hy
  dsimp only [plus] at hy
  omega

theorem physical_owner (hv : Physical ν) (hb : hasMark ν b) (i : Role) :
    ∃ a, a.1 ∈ square b.1 2 ∧ hasTick ν a ∧ Owner ν b i a := by
  obtain ⟨V,I,B,h,s,hv,rfl⟩ := hv
  obtain ⟨e,he⟩ := mark_here hb
  obtain ⟨hx,h₁⟩ := mark_info he
  obtain ⟨a,ha,hc⟩ := locate hv (hv.uses e hx i) (col b) s
  refine ⟨a,?_,tick_valid ha,⟨(owns_eq _ _ _ _ _).mpr
    ⟨_,e,ha,he,used _ _⟩,hc.symm⟩,(role_eq _ _ _ _ i).mpr ⟨_,ha,hv.roles _ hx i⟩⟩
  have h₂ := (tick_info ha).2
  have hy := hv.owner hx i
  rw [h₁,show (plus s b.1).1=s.1+col a from congrArg (s.1+·) hc.symm,h₂,mem_square] at hy
  dsimp only [plus] at hy
  rw [mem_square]
  omega

theorem usage_slot (hv : B.Valid) (he : e∈B.marks)
    (hu : (B.quad e).Uses v) {i : Role} (hi : B.role v=i) : v = slot i (B.quad e) := by
  have h : ∃ j, v = slot j (B.quad e) := by
    rcases hu with ha|ha|ha|ha
    · exact ⟨.A,ha⟩
    · exact ⟨.B,ha⟩
    · exact ⟨.C,ha⟩
    exact ⟨.D,ha⟩
  obtain ⟨j,rfl⟩ := h
  rw [hv.roles _ he j] at hi
  rw [hi]

theorem Physical.shifted (hν : Physical ν) (s : Site) : Physical (shift s ν) := by
  obtain ⟨V,I,B,h,t,hv,rfl⟩ := hν
  exact ⟨V,I,B,h,plus s t,hv,shift_add _ _ _⟩

theorem Physical.align (hν : Physical ν) : Coherent ν := by
  obtain ⟨V,I,B,h,t,_,rfl⟩ := hν
  exact coherent _ _ _

theorem Limit.shifted (hν : Limit ν) (s : Site) : Limit (shift s ν) := by
  refine ⟨?_,?_,?_⟩
  · intro t q
    rw [shift_add,hν.coherent,hν.coherent]
    have h : moveQuery (plus t s) q = moveQuery s (moveQuery t q) := by
      have he : plus t s=plus s t := by simp [plus,add_comm]
      simp [moveQuery,he,List.map_map,Function.comp_def,moveRef,plus_assoc]
    rw [h]
  · intro k hk z
    obtain ⟨n,hn⟩ := hν.finite k hk (plus s z)
    refine ⟨n,?_⟩
    intro i
    rw [hν.coherent]
    exact hn i
  intro l
  obtain ⟨ω,hω,he⟩ := hν.backed (l.image (moveQuery s))
  refine ⟨_,hω.shifted s,?_⟩
  intro q hq
  rw [hν.coherent,hω.align]
  exact he _ (Finset.mem_image_of_mem _ hq)

open Classical in
def lengthAt (k : ℕ) (z : Site) (ν : Code) :=
  if h : ∃ m, Size k z ν m then h.choose else 0

theorem Limit.length_iff (hν : Limit ν) (hk : k<3) (z : Site) (i : ℕ) :
    yes ν (indexed k z i) ↔ i < lengthAt k z ν := by
  unfold lengthAt
  rw [dif_pos (hν.finite k hk z)]
  exact (hν.finite k hk z).choose_spec i

def refs (ν : Code) (k : ℕ) (U : Finset Site) :=
  U.biUnion (fun z => (Finset.range (lengthAt k z ν)).image (fun i => (z,i)))

theorem mem_refs {U : Finset Site} :
    a ∈ refs ν k U ↔ a.1∈U ∧ a.2 < lengthAt k a.1 ν := by
  rcases a with ⟨z,i⟩
  simp [refs]

theorem Physical.bound (hv : Physical ν) {z : Site} {N : ℕ}
    (hk : k<3) (hn : ¬yes ν (indexed k z N)) :
    ∀ i, yes ν (indexed k z i) → i < N := by
  obtain ⟨V,I,B,h,s,_,rfl⟩ := hv
  intro i hi
  rw [count_eq _ _ _ hk] at hn hi
  omega

theorem Limit.lift_tick (hν : Limit ν) (q : Query) (hq : yes ν q)
    (U : Finset Site) (P : Code → Ref → Prop)
    (hc : ∀ f : Finset Query → Code, (∀ q, ∀ᶠ j in atTop, yes ν q ↔ yes (f j) q) →
      ∀ a : Ref, ∀ᶠ j in atTop, P ν a ↔ P (f j) a)
    (hp : ∀ ω, Physical ω → yes ω q → ∃ a, a.1∈U ∧ hasTick ω a ∧ P ω a) :
    ∃ a, a.1∈U ∧ P ν a := by
  obtain ⟨f,hf,he⟩ := hν.chain
  have h₁ : ∀ᶠ j in atTop, ∀ z∈U, ¬yes (f j) (indexed 0 z (lengthAt 0 z ν)) := by
    apply (eventually_all_finset U).mpr
    intro z _
    filter_upwards [he (indexed 0 z (lengthAt 0 z ν))] with j hj
    rw [←hj,hν.length_iff (by decide)]
    exact lt_irrefl _
  have h₂ : ∀ᶠ j in atTop, ∀ a∈refs ν 0 U, P ν a ↔ P (f j) a :=
    (eventually_all_finset _).mpr fun a _ => hc f he a
  obtain ⟨j,hj,hb,ht⟩ := ((he q).and (h₁.and h₂)).exists
  obtain ⟨a,ha,hx,hp'⟩ := hp _ (hf j) (hj.mp hq)
  have hu := (hf j).bound (by decide : 0<3) (hb _ ha) a.2 hx
  exact ⟨a,ha,(ht a (mem_refs.mpr ⟨ha,hu⟩)).mpr hp'⟩

theorem Limit.step (hν : Limit ν) (ha : hasTick ν a) (d : ℤ)
    (hd : d=1 ∨ d= -1) :
    ∃ b, b.1 ∈ square a.1 2 ∧ Step ν a b d := by
  have h := hν.lift_tick (0,[a]) ha (square a.1 2).toFinset (fun ω b => Step ω a b d)
    (by
      intro f he b
      filter_upwards [he (3,[a,b])] with j hj
      exact and_congr hj Iff.rfl)
    (by
      intro ω hw hq
      obtain ⟨b,hb,h₀,h₁⟩ := physical_step hw hq d hd
      exact ⟨b,List.mem_toFinset.mpr hb,h₀,h₁⟩)
  simpa only [List.mem_toFinset] using h

theorem Limit.owner (hν : Limit ν) (hb : hasMark ν b) (i : Role) :
    ∃ a, a.1 ∈ square b.1 2 ∧ Owner ν b i a := by
  have h := hν.lift_tick (1,[b]) hb (square b.1 2).toFinset (fun ω a => Owner ω b i a)
    (by
      intro f he a
      filter_upwards [he (4,[a,b]),he (roleID i+6,[a])] with j h₁ h₂
      exact and_congr (and_congr h₁ Iff.rfl) h₂)
    (by
      intro ω hw hq
      obtain ⟨a,ha,h₀,h₁⟩ := physical_owner hw hq i
      exact ⟨a,List.mem_toFinset.mpr ha,h₀,h₁⟩)
  simpa only [List.mem_toFinset] using h

theorem Limit.same_two (hν : Limit ν) (h : same ν a b) :
    hasTick ν a ∧ hasTick ν b ∧ same ν b a := by
  obtain ⟨f,hf,he⟩ := hν.chain
  obtain ⟨j,h₁,h₂,h₃,h₄⟩ :=
    ((he (3,[a,b])).and ((he (0,[a])).and ((he (0,[b])).and (he (3,[b,a]))))).exists
  obtain ⟨V,I,B,t,s,_,hx⟩ := hf j
  rw [hx] at h₁ h₂ h₃ h₄
  obtain ⟨v,ha,hb⟩ := (same_eq _ _ _ _ _).mp (h₁.mp h)
  exact ⟨h₂.mpr (tick_valid ha),h₃.mpr (tick_valid hb),
    h₄.mpr ((same_eq _ _ _ _ _).mpr ⟨v,hb,ha⟩)⟩

theorem Limit.same_self (hν : Limit ν) (ha : hasTick ν a) : same ν a a := by
  obtain ⟨ω,⟨V,I,B,h,s,_,rfl⟩,he⟩ := hν.backed {(0,[a]),(3,[a,a])}
  obtain ⟨v,hv⟩ := tick_here (he (0,[a]) (by simp) |>.mp ha)
  exact (he (3,[a,a]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨v,hv,hv⟩)

theorem Limit.same_trans (hν : Limit ν) (h : same ν a b) (h' : same ν b c) :
    same ν a c := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ := hν.backed {(3,[a,b]),(3,[b,c]),(3,[a,c])}
  obtain ⟨v,ha,hb⟩ := (same_eq _ _ _ _ _).mp ((he (3,[a,b]) (by simp)).mp h)
  obtain ⟨w,hb',hc⟩ := (same_eq _ _ _ _ _).mp ((he (3,[b,c]) (by simp)).mp h')
  have hw : v=w := Option.some.inj (hb.symm.trans hb')
  subst w
  exact (he (3,[a,c]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨v,ha,hc⟩)

theorem Limit.same_column (hν : Limit ν) (h : same ν a b) (he : col a=col b) :
    a=b := by
  obtain ⟨ω,⟨V,I,B,t,s,hv,rfl⟩,hm⟩ := hν.backed {(3,[a,b])}
  obtain ⟨_,ha,hb⟩ := (same_eq _ _ _ _ _).mp ((hm (3,[a,b]) (by simp)).mp h)
  exact tick_unique hv ha hb he

theorem Limit.step_unique (hν : Limit ν) {d : ℤ} (h : Step ν a b d) (h' : Step ν a c d) :
    b=c :=
  hν.same_column (hν.same_trans (hν.same_two h.1).2.2 h'.1) (h.2.trans h'.2.symm)

theorem Limit.cargo_info (hν : Limit ν) (h : Cargo ν a b) :
    hasTick ν a ∧ hasMark ν b ∧ a.1 ∈ square b.1 2 ∧ b.1∈square a.1 2 := by
  obtain ⟨ω,⟨V,I,B,t,s,hv,rfl⟩,he⟩ := hν.backed {(0,[a]),(1,[b]),(4,[a,b])}
  obtain ⟨v,e,ha,hb,hu⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,b]) (by simp)).mp h.1)
  refine ⟨(he (0,[a]) (by simp)).mpr (tick_valid ha),
    (he (1,[b]) (by simp)).mpr (mark_valid hb),?_⟩
  have hc := h.2
  have hw := (tick_info ha).2
  obtain ⟨hm,hb'⟩ := mark_info hb
  have hz := hv.owner hm (B.role v)
  rw [←usage_slot hv hm hu rfl,hb',
    show (plus s b.1).1=s.1+col a from congrArg (s.1+·) hc,hw,mem_square] at hz
  dsimp only [plus] at hz
  rw [mem_square,mem_square]
  omega

theorem Limit.owner_unique (hν : Limit ν) {i : Role} (h : Owner ν b i a)
    (h' : Owner ν b i c) : a=c := by
  let r := roleID i+6
  obtain ⟨ω,⟨V,I,B,t,s,hv,rfl⟩,he⟩ := hν.backed {(4,[a,b]),(4,[c,b]),(r,[a]),(r,[c])}
  have get : ∀ u, Owner ν b i u → (4,[u,b])∈({(4,[a,b]),(4,[c,b]),(r,[a]),(r,[c])}:Finset Query)
      → (r,[u])∈({(4,[a,b]),(4,[c,b]),(r,[a]),(r,[c])}:Finset Query)
      → ∃ e, mark B s b=some e ∧ tick B s u=some (slot i (B.quad e)) := by
    intro u hx h₁ h₂
    obtain ⟨v,e,ht,hm,hu⟩ := (owns_eq _ _ _ _ _).mp ((he _ h₁).mp hx.1.1)
    obtain ⟨w,ht',hw⟩ := (role_eq _ _ _ _ i).mp ((he _ h₂).mp hx.2)
    have heq := Option.some.inj (ht.symm.trans ht')
    subst w
    exact ⟨e,hm,by rw [←usage_slot hv (mark_info hm).1 hu hw];exact ht⟩
  obtain ⟨e,hm,ha⟩ := get a h (by simp) (by simp)
  obtain ⟨e',hm',hc⟩ := get c h' (by simp) (by simp)
  have heq := Option.some.inj (hm.symm.trans hm')
  subst e'
  exact tick_unique hv ha hc (h.1.2.symm.trans h'.1.2)

theorem Limit.role_exists (hν : Limit ν) (ht : hasTick ν a) :
    ∃ i, role ν a i := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ :=
    hν.backed {(0,[a]),(6,[a]),(7,[a]),(8,[a]),(9,[a])}
  obtain ⟨v,hv⟩ := tick_here ((he (0,[a]) (by simp)).mp ht)
  have hz (i : Role) : (roleID i+6,[a])∈
      ({(0,[a]),(6,[a]),(7,[a]),(8,[a]),(9,[a])}:Finset Query) := by
    cases i <;> simp [roleID]
  exact ⟨B.role v,(he _ (hz _)).mpr ((role_eq _ _ _ _ _).mpr ⟨v,hv,rfl⟩)⟩

theorem Limit.role_unique (hν : Limit ν) {i j : Role} (ha : role ν a i)
    (hb : role ν a j) : i=j := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ := hν.backed {(roleID i+6,[a]),(roleID j+6,[a])}
  obtain ⟨v,hv,hvi⟩ := (role_eq _ _ _ _ i).mp ((he _ (by simp : (roleID i+6,[a])∈
    ({(roleID i+6,[a]),(roleID j+6,[a])}:Finset Query))).mp ha)
  obtain ⟨w,hw,hwj⟩ := (role_eq _ _ _ _ j).mp ((he _ (by simp : (roleID j+6,[a])∈
    ({(roleID i+6,[a]),(roleID j+6,[a])}:Finset Query))).mp hb)
  have heq := Option.some.inj (hv.symm.trans hw)
  subst w
  exact hvi.symm.trans hwj

theorem Limit.same_role (hν : Limit ν) (h : same ν a b) {i : Role} (hr : role ν a i) :
    role ν b i := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ := hν.backed {(3,[a,b]),(roleID i+6,[a]),(roleID i+6,[b])}
  obtain ⟨v,ha,hb⟩ := (same_eq _ _ _ _ _).mp ((he (3,[a,b]) (by simp)).mp h)
  obtain ⟨w,ha',hw⟩ := (role_eq _ _ _ _ i).mp ((he (roleID i+6,[a]) (by simp)).mp hr)
  have heq := Option.some.inj (ha.symm.trans ha')
  subst w
  exact (he (roleID i+6,[b]) (by simp)).mpr ((role_eq _ _ _ _ i).mpr ⟨v,hb,hw⟩)

theorem Limit.same_owns (hν : Limit ν) (h : same ν a b) (hr : owns ν a c) :
    owns ν b c := by
  obtain ⟨ω,⟨V,I,B,t,s,_,rfl⟩,he⟩ := hν.backed {(3,[a,b]),(4,[a,c]),(4,[b,c])}
  obtain ⟨v,ha,hb⟩ := (same_eq _ _ _ _ _).mp ((he (3,[a,b]) (by simp)).mp h)
  obtain ⟨w,e,ha',hm,hu⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,c]) (by simp)).mp hr)
  have heq := Option.some.inj (ha.symm.trans ha')
  subst w
  exact (he (4,[b,c]) (by simp)).mpr ((owns_eq _ _ _ _ _).mpr ⟨v,e,hb,hm,hu⟩)

end
end CapRef101

#print axioms CapRef101.limit_ae
#print axioms CapRef101.Limit.chain
#print axioms CapRef101.Limit.shifted
#print axioms CapRef101.Limit.lift_tick
#print axioms CapRef101.Limit.step
#print axioms CapRef101.Limit.owner
#print axioms CapRef101.Limit.step_unique
#print axioms CapRef101.Limit.owner_unique
#print axioms CapRef101.Limit.cargo_info
#print axioms CapRef101.Limit.same_role
#print axioms CapRef101.Limit.same_owns
