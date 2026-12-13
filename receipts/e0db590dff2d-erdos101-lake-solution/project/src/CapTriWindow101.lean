import CapAuxRows101
import CapAuxX101
import CapTriBasis101
import CapGermField101
namespace CapTriWindow101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAD101 CapTriBasis101 CapTriRows101 CapTriStable101
  CapAuxRows101 CapAuxWindow101 CapAuxX101 CapBits101 CapChart101
open CapBall101 (convert convert_distinct)
set_option maxHeartbeats 1800000
variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {V:List Ref}
  {E:List (Quad Ref)} {W:Window K} {e f:Quad Ref}

def bundle (W:Window K) : Bundle Ref ℝ K :=
  ⟨W.ids,W.marks,W.Y,W.real,W.thin,W.quad,W.order,W.role,W.aligned,W.x,W.y,W.ratio,
    W.inc,W.combo,W.away,W.inject,W.dirs⟩

omit [FiniteDimensional RF K] in
theorem full_order (Z:Bundle Ref ℝ K) (he:e∈Z.marks) (a:Ref) (ha:attends e a) :
    attends (fix Z e) a := by
  let C (q:Quad Ref) := (CapWindowIX101.corners q).toFinset
  have sz (q:Quad Ref) (hp:proper q) : (C q).card=4 := List.toFinset_card_of_nodup hp
  have eq : C (fix Z e) = C e := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      exact List.mem_toFinset.mpr (CapWindowIX101.mem_corners.mpr
        (vp Z he (CapWindowIX101.mem_corners.mp (List.mem_toFinset.mp hb))))
    · rw [sz _ (Z.real.g.properE _ he),sz _ (properE Z he)]
  have mt : a∈C e := List.mem_toFinset.mpr (CapWindowIX101.mem_corners.mpr ha)
  rw [←eq] at mt
  exact CapWindowIX101.mem_corners.mp (List.mem_toFinset.mp mt)

omit [FiniteDimensional RF K] in
theorem real_frame (Z:Bundle Ref ℝ K) : FrameGraph Z.ids (works Z) Z.Y := by
  refine ⟨⟨Z.real.g.points, fun _ he=>(legal Z he).1,fun _ he=>(legal Z he).2⟩,?_,
    Z.real.nv,nodup Z,unique Z,?_⟩
  · intro e he a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have neq := (Z.order _ hf).1.1
    exact collinear_span Z.real.g Z.real.col hf (inner_of_attends
      (vp Z hf (.inl rfl)) (vp Z hf (.inr (.inl rfl))) neq) (vp Z hf ha)
  · intro e he f hf ne
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
    have neq := (Z.order _ hs).1.1
    have pair := inner_of_attends (vp Z hs (a:=(fix Z s).a) (.inl rfl))
      (vp Z hs (a:=(fix Z s).b) (.inr (.inl rfl))) neq
    obtain ⟨b,hb,_,off⟩ := off_survivor Z.real hr hs (fun eq=>ne (congrArg _ eq))
      (a:=s.a) (.inl rfl) pair
    exact ⟨b,full_order Z hr b hb,off⟩

def Canon (W:Window K) := ∀e∈W.marks,W.quad e=convert e

theorem standard (W:Window K) :
    ∃Z:Window K,Canon Z ∧ Z.ids=W.ids ∧ Z.marks.length=W.marks.length := by
  let B := bundle W
  have term (e:Quad Ref) (he:e∈works B) : W.quad (back B e)=convert e := by
    have eq := (recover B he).2
    rw [←eq,inverse B (recover B he).1]
    rfl
  refine ⟨⟨W.ids,works B,W.Y,real_frame B,W.thin,convert,fun e he =>
    ⟨convert_distinct (legal B he).1,fun _ h=>h⟩,W.role,?_,W.x,W.y,
    W.ratio ∘ back B,?_,?_,?_,W.away,W.inject,W.dirs⟩,
    fun _ _=>rfl,rfl,marks B⟩
  · intro e he
    rw [←term _ he]
    exact W.aligned _ (recover B he).1
  · intro e he
    rw [←term _ he]
    exact W.inc _ (recover B he).1
  · intro e he
    rw [←term _ he]
    exact W.combo _ (recover B he).1
  · exact fun _ he=>W.positive _ (recover B he).1

def A (W:Window K) (i:Ref) (j:Bool) : K :=
  if W.role i=.D then 0 else if j then W.y i else W.x i
def D (W:Window K) (i:Ref) (j:Bool) : K := if j then W.y i else 1

theorem roles (h:Canon W) (he:e∈W.marks) : W.role e.a=.A ∧ W.role e.b=.B ∧
    W.role e.c=.C ∧ W.role e.d=.D := by
  have eq := W.aligned _ he
  rw [h _ he] at eq
  exact eq

theorem segment (h:Canon W) (he:e∈W.marks) :
    W.x e.b-W.x e.a≠0 ∧
    W.y e.b-W.y e.a = (W.x e.b-W.x e.a)*W.y e.d := by
  obtain ⟨ha,hb,_,_⟩ := W.real.g.vertices _ he
  obtain ⟨r,s,_,_⟩ := roles h he
  have inc := W.inc _ he
  rw [h _ he] at inc
  obtain ⟨t,h₀,h₁,_⟩ := inc
  constructor
  · exact sub_ne_zero.mpr (W.away _ hb _ ha (by rw [s];decide)
      (by rw [r];decide) (by rw [s,r];decide))
  · simp only [convert] at h₀ h₁
    rw [h₀,h₁]
    ring

theorem sources (h:Canon W) : Sources W.marks W.ratio (A W) (D W) := by
  constructor
  · intro j e he
    obtain ⟨r,s,t,u⟩ := roles h he
    have eq := W.combo _ he
    rw [h _ he] at eq
    simp only [convert] at eq
    cases j <;> simp [A,r,s,t,u,eq]
  · intro e he
    obtain ⟨r,s,_,_⟩ := roles h he
    obtain ⟨hn,eq⟩ := segment h he
    refine ⟨_,hn,?_⟩
    intro j
    cases j <;> simp [A,D,r,s,eq]
  · exact fun _ _=>⟨false,one_ne_zero⟩
  · intro e he f hf ne
    have d := W.dirs _ (W.real.g.vertices _ hf).2.2.2 _ (W.real.g.vertices _ he).2.2.2
      (roles h hf).2.2.2 (roles h he).2.2.2
    refine ⟨false,true,?_⟩
    simp [wedge,D,sub_ne_zero,mt d ne.symm]

theorem cheap (W:Window K) : Cheap (ffDiv K) W.ratio W.marks (total W) := by
  intro e he
  have p := W.positive _ he
  exact ⟨fun h=>by simp [h] at p,fun h=>by simp [h] at p,
    mass_elem he (fun e=>sizeH (ffDiv K) (W.ratio e))⟩

theorem restrict (h:Canon W) (hs:V.Sublist W.ids) (hg:E.Sublist W.marks)
    (he:FrameGraph V E W.Y) :
    ∃Z:Window K,Canon Z ∧ Z.ids=V ∧ Z.marks=E ∧ Z.ratio=W.ratio ∧ A Z=A W := by
  exact ⟨⟨V,E,W.Y,he,W.thin.restrict he.nv hs.subset,W.quad,fun _ h₁=>W.order _ (hg.subset h₁),
    W.role,fun _ h₁=>W.aligned _ (hg.subset h₁),W.x,W.y,W.ratio,
    fun _ h₁=>W.inc _ (hg.subset h₁),fun _ h₁=>W.combo _ (hg.subset h₁),
    fun _ h₁=>W.positive _ (hg.subset h₁),
    fun _ ma _ mb=>W.away _ (hs.subset ma) _ (hs.subset mb),
    fun _ ma _ mb=>W.inject _ (hs.subset ma) _ (hs.subset mb),
    fun _ ma _ mb=>W.dirs _ (hs.subset ma) _ (hs.subset mb)⟩,
    fun _ h₁=>h _ (hg.subset h₁),rfl,rfl,rfl,rfl⟩

theorem theory {z:K} (hz:0<sizeH (ffDiv K) z) : Theory (ffDiv K) Ref z := by
  have hc := CapGermField101.complete_real
  have ha := CapProjectionIX101.complete_accumulates hc
  have root := CapProjectionIX101.complete_roots hc
  have coord := CapProjectionIX101.complex_coordinates (α:=Ref) (ffScalars K) root
  have p := CapProjectionIX101.model_placement (CapProjectionIX101.capacity_model root
    (CapProjectionIX101.arch_size ha) (CapProjectionIX101.flag_capacity ha hc coord))
  exact ⟨ffResidue K,hz,p⟩

theorem compressed (K:IntermediateField RF AC) [FiniteDimensional RF K]
    (J:ℕ) (hJ:0<J) : ∃B C N:ℕ,∀W:Window K,
    W.ids.length^2 ≤ J*W.marks.length → N ≤ W.marks.length →
      ∃Z:Window K,Canon Z ∧ Z.ids.length^2 ≤ 2*J*Z.marks.length ∧
        W.marks.length ≤ 2*Z.marks.length ∧ 0<Z.marks.length ∧
        minimal (ffDiv K) Z.ratio Z.marks Z.ids (A Z) B C := by
  by_cases nz:∃z:K,0<sizeH (ffDiv K) z
  · obtain ⟨z,hz⟩ := nz
    have th := theory hz
    let B := width (pruneJ J 2)
    let C := cost (pruneK J 2 B) (pruneJ J 2) (sizeH (ffDiv K) z)
    let n := pruneScale J 2 B
    refine ⟨B,C,n*n+1,?_⟩
    intro W den big
    obtain ⟨U,can,ids,len⟩ := standard W
    rw [←ids,←len] at den
    rw [←len] at big ⊢
    have hn : n≤U.ids.length := by
      have := count_marks U.real
      nlinarith
    obtain ⟨S,G,hs,hg,h',st,loss⟩ := CapTriStable101.extract th (cheap U)
      U.real hJ (by decide:0<2) den hn rfl
    have pos : 0<G.length := by omega
    have keep : U.marks.length≤2*G.length := by omega
    obtain ⟨Z,cz,h₁,h₂,h₃,h₄⟩ := restrict can hs hg h'
    refine ⟨Z,cz,?_⟩
    rw [h₁,h₂,h₃,h₄]
    refine ⟨(Nat.pow_le_pow_left hs.length_le _).trans (den.trans ?_),keep,pos,?_⟩
    · exact (Nat.mul_le_mul_left J keep).trans_eq (by ring)
    · exact compress th (cheap_mono hg.subset (cheap U)) h' pos st ((sources can).mono hg.subset)
        (fun _ he=>U.positive _ (hg.subset he))
  refine ⟨0,0,1,?_⟩
  intro W _ big
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos big)
  exact (nz ⟨_,W.positive _ he⟩).elim


end
end CapTriWindow101
#print axioms CapTriWindow101.standard
#print axioms CapTriWindow101.sources
#print axioms CapTriWindow101.theory
#print axioms CapTriWindow101.compressed
