import CapFrameGauge101
/-!
# One added coordinate realizes a mixed hyperplane

When all four corrected coefficients are fixed, the last coordinate
takes values v, -u, rv-tu, 0 on the four roles in the gauged frame.
Locally this is an ordinary linear form on every occupied line. Thus
the new rows remain a representation of the same incidence pattern
but the last coordinate cuts each marked line. This avoids a separate
growth or sumset obstruction for the coefficient labels.
-/
namespace CapAugment101
open Classical CapAD101 CapShortGauge101 CapAnchorForms101
open CapVal101 (attends inner_of_attends)
open CapBall101 (convert convert_distinct)
open CapChart101 (Role)
noncomputable section
variable {F α ι:Type} [Field F]
  {V:List α} {e:Quad α} {a b c:α} {E G:List (Quad α)}
  {X:α→ι→F} {σ:α→F} {A:Set F} {role:α→Role}

abbrev Profile (F:Type) := (F×F)×(F×F)

def MatchPair (X:α→ι→F) (σ:α→F) (e:Quad α) (c:α) (z:F×F) :=
  ∃r t:F,X c=r • X e.a+t • X e.b ∧ z.1=r*σ e.a/σ c ∧ z.2=t*σ e.b/σ c

def Match (X:α→ι→F) (σ:α→F) (z:Profile F) (e:Quad α) :=
  MatchPair X σ e e.c z.1 ∧ MatchPair X σ e e.d z.2

def label (z:Profile F) : Role → F
  | .A => z.2.2
  | .B => -z.2.1
  | .C => z.1.1 * z.2.2 - z.1.2 * z.2.1
  | .D => 0

def augment (X:α→ι→F) (σ:α→F) (role:α→Role) (z:Profile F) (a:α) :=
  (X a,σ a*label z (role a))


theorem two_forms {x y:ι→F} (hy:y≠0) (hxy:∀r:F,x≠r • y) (a b:F) :
    ∃f:(ι→F)→ₗ[F] F,f x=a ∧ f y=b := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j≠0 at hj
  have ex : ∃i,x i*y j-x j*y i≠0 := by
    by_contra! h
    apply hxy (x j/y j)
    ext i
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj]
    exact sub_eq_zero.mp (h i)
  obtain ⟨i,hi⟩ := ex
  let L := (a*y j-b*x j)/(x i*y j-x j*y i)
  let R := (b*x i-a*y i)/(x i*y j-x j*y i)
  refine ⟨L • LinearMap.proj i + R • LinearMap.proj j,?_,?_⟩
  · change L*x i + R*x j=a
    unfold L R
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hi]
    ring
  · change L*y i + R*y j=b
    unfold L R
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff hi]
    ring

variable {z:Profile F}

theorem linear_label (h:Rows V E X F) (hne:∀a,σ a≠0)
    (hp:proper e) (hv:e.a∈V ∧ e.b∈V ∧ e.c∈V ∧ e.d∈V)
    (hal:(convert e).Aligned role) (hm:Match X σ z e) :
    ∃f:(ι→F)→ₗ[F] F,∀a,attends e a → f (X a)=σ a*label z (role a) := by
  obtain ⟨ha,hb,hc,hd⟩ := hv
  obtain ⟨ra,rb,rc,rd⟩ := hal
  change role e.a=.A at ra
  change role e.b=.B at rb
  change role e.c=.C at rc
  change role e.d=.D at rd
  obtain ⟨f,fa,fb⟩ := two_forms (h.nz _ hb)
    (h.apart _ ha _ hb (convert_distinct hp).1)
    (σ e.a*z.2.2) (σ e.b*(-z.2.1))
  refine ⟨f,?_⟩
  rintro a (rfl|rfl|rfl|rfl)
  · rw [ra]; exact fa
  · rw [rb]; exact fb
  · obtain ⟨r,t,he,hr,ht⟩ := hm.1
    rw [rc,label,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fa,fb,hr,ht]
    have h₁ := hne e.c
    field_simp
    ring
  · obtain ⟨r,t,he,hr,ht⟩ := hm.2
    rw [rd,label,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,fa,fb,hr,ht]
    ring

theorem augmented_rows (h:Rows V E X F) (hne:∀a,σ a≠0)
    (hs:G⊆E) (hp:∀e∈G,proper e)
    (hv:∀e∈G,e.a∈V ∧ e.b∈V ∧ e.c∈V ∧ e.d∈V)
    (hal:∀e∈G,(convert e).Aligned role) (hm:∀e∈G,Match X σ z e) :
    Rows V G (augment X σ role z) F := by
  refine ⟨fun a ha he => h.nz a ha (congrArg Prod.fst he),
    fun a ha b hb hn r he => h.apart a ha b hb hn r (congrArg Prod.fst he),?_⟩
  intro e he a b c ha hb hc hn
  obtain ⟨f,hf⟩ := linear_label h hne (hp e he) (hv e he) (hal e he) (hm e he)
  obtain ⟨r,t,heq⟩ := h.line e (hs he) a b c ha hb hc hn
  refine ⟨r,t,Prod.ext heq ?_⟩
  change σ c*label z (role c)=r*(σ a*label z (role a))+t*(σ b*label z (role b))
  rw [←hf _ ha,←hf _ hb,←hf _ hc,heq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem augmented_mixed (h:Rows V E X F) (hne:∀a,σ a≠0)
    (hp:proper e) (hv:e.a∈V ∧ e.b∈V ∧ e.c∈V ∧ e.d∈V)
    (hal:(convert e).Aligned role) (hm:Match X σ z e) :
    Mixed (augment X σ role z) (LinearMap.snd F (ι→F) F) e := by
  obtain ⟨ra,_,_,rd⟩ := hal
  change role e.a=.A at ra
  change role e.d=.D at rd
  obtain ⟨r,t,heq,_,ht⟩ := hm.2
  have hn : t≠0 := by
    intro hz
    apply h.apart e.d hv.2.2.2 e.a hv.1 (convert_distinct hp).2.2.1.symm r
    simpa [hz] using heq
  refine ⟨e.d,e.a,.inr (.inr (.inr rfl)),.inl rfl,?_,?_⟩
  · change σ e.d*label z (role e.d)=0
    rw [rd,label,mul_zero]
  · change σ e.a*label z (role e.a)≠0
    rw [ra,label,ht]
    exact mul_ne_zero (hne _) (div_ne_zero (mul_ne_zero hn (hne _)) (hne _))

theorem match_pair (h:Rows V E X F) (hc:Coefficients X G σ A) (he:e∈E) (hg:e∈G)
    (hp:proper e) (hz:attends e c) (hza:e.a≠c) (hzb:e.b≠c) :
    ∃p∈A ×ˢ A,MatchPair X σ e c p := by
  have ha : attends e e.a := .inl rfl
  have hb : attends e e.b := .inr (.inl rfl)
  have hn : e.a≠e.b := (convert_distinct hp).1
  obtain ⟨r,t,heq⟩ := h.line e he e.a e.b c ha hb hz hn
  refine ⟨(r*σ e.a/σ c,t*σ e.b/σ c),⟨?_,?_⟩,r,t,heq,rfl,rfl⟩
  · exact hc _ hg _ _ _ (inner_of_attends ha hb hn)
      (inner_of_attends hz hb hzb.symm) r t (fun i => congrFun heq i)
  · rw [add_comm] at heq
    exact hc _ hg _ _ _ (inner_of_attends hb ha hn.symm)
      (inner_of_attends hz ha hza.symm) t r (fun i => congrFun heq i)

theorem match_profile (h:Rows V E X F) (hc:Coefficients X G σ A) (he:e∈E) (hg:e∈G)
    (hp:proper e) : ∃z∈(A ×ˢ A) ×ˢ (A ×ˢ A),Match X σ z e := by
  obtain ⟨_,hac,had,hbc,hbd,_⟩ := convert_distinct hp
  obtain ⟨p,hp',h₁⟩ := match_pair (c:=e.c) h hc he hg hp
    (.inr (.inr (.inl rfl))) hac hbc
  obtain ⟨q,hq',h₂⟩ := match_pair (c:=e.d) h hc he hg hp
    (.inr (.inr (.inr rfl))) had hbd
  exact ⟨(p,q),⟨hp',hq'⟩,h₁,h₂⟩

/-- A nonempty finite list of possible profiles. The padding element
keeps the conclusion valid even when there are no marked edges. -/
def profiles (h:A.Finite) : List (Profile F) :=
  ((0,0),(0,0))::((h.prod h).prod (h.prod h)).toFinset.toList

theorem common_profile (h:Rows V E X F) (hc:Coefficients X G σ A)
    (hs:G⊆E) (hp:∀e∈E,proper e) (hf:A.Finite) :
    ∃z:Profile F,∃U:List (Quad α),U.Sublist G ∧ (∀e∈U,Match X σ z e) ∧
      G.length≤(profiles hf).length*U.length := by
  let P := fun z => Match X σ z
  have hlow : mass G (fun _ => 1) ≤ mass G (fun e => mass (profiles hf)
      (fun z => tick (P z e))) := by
    apply mass_mono
    intro e he
    obtain ⟨z,hz,hm⟩ := match_profile h hc (hs he) he (hp _ (hs he))
    have hz' : z∈profiles hf := List.mem_cons_of_mem _ (Finset.mem_toList.mpr
      (by simpa only [Set.Finite.mem_toFinset] using hz))
    have hh := mass_elem hz' (fun z => tick (P z e))
    rwa [tick_true (show P z e from hm)] at hh
  rw [mass_const,Nat.mul_one,mass_comm] at hlow
  obtain ⟨z,_,hz⟩ := CapBall101.maximize (profiles hf)
    (by simp [profiles]) (fun z => pop G (P z))
  refine ⟨z,G.filter (fun e => decide (P z e)),List.filter_sublist,
    fun _ he => of_decide_eq_true (List.mem_filter.mp he).2,?_⟩
  rw [←CapVal101.pop_filter]
  apply hlow.trans
  rw [←mass_const]
  exact mass_mono hz

theorem one_pattern (h:Rows V E X F) (hne:∀a,σ a≠0)
    (hp:∀e∈E,proper e) (hv:∀e∈E,e.a∈V ∧ e.b∈V ∧ e.c∈V ∧ e.d∈V)
    (hs:G.Sublist E) (hc:Coefficients X G σ A) (hf:A.Finite) :
    ∃(U:List (Quad α)) (role:α→Role) (z:Profile F),U.Sublist G ∧
      G.length ≤ ((profiles hf).length*256)*U.length ∧
      Rows V U (augment X σ role z) F ∧
      U.length = pop U (Mixed (augment X σ role z) (LinearMap.snd F (ι→F) F)) := by
  obtain ⟨z,S,hS,hm,hcount⟩ := common_profile h hc hs.subset hp hf
  have he := hS.trans hs
  obtain ⟨role,U,hU,hsz,hal⟩ := CapRoles101.coherent_roles V S convert
    (fun _ hx => hv _ (he.subset hx))
    (fun _ hx => convert_distinct (hp _ (he.subset hx)))
  have hu := (hU.trans he).subset
  refine ⟨U,role,z,hU.trans hS,?_,augmented_rows h hne hu
    (fun _ hx => hp _ (hu hx)) (fun _ hx => hv _ (hu hx))
    hal (fun _ hx => hm _ (hU.subset hx)),?_⟩
  · rw [mul_assoc]
    exact hcount.trans (Nat.mul_le_mul_left _ hsz)
  · rw [CapVal101.pop_filter]
    have hmix : ∀e∈U,Mixed (augment X σ role z) (LinearMap.snd F (ι→F) F) e :=
      fun e hx => augmented_mixed h hne (hp _ (hu hx)) (hv _ (hu hx)) (hal _ hx)
        (hm _ (hU.subset hx))
    rw [List.filter_eq_self.mpr (fun _ hx => decide_eq_true (hmix _ hx))]

end
end CapAugment101

