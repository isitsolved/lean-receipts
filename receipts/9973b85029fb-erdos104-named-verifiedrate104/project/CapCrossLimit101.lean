import CapEntry101
import CapCrossBound101
/-!
# Passing crossing multiplicities and bounded locations to the site code
-/
namespace CapCrossLimit101
open MeasureTheory Filter CapSquare101 CapBits101 CapRef101 CapFoot101
  CapSite101 CapChart101 CapPairs101 CapCrossBound101 CapWide101 CapCanvas101
  CapTrunc101 CapOccurrence101 CapSignal101
noncomputable section
open Classical
variable {V I:Type} {B:Board V I} {o:Site} {p:V×V}
  {a b c r u:Ref} {ν:Code} {D d:ℕ} {i j:Role}
  {F:Series V I ℝ} {tests:ℕ→Tests I}

def Across (d:ℕ) (ν:Code) :=
  ∀ D:ℕ, 1≤D → ∀ a b:Ref, ∀ i j:Role, role ν a i → role ν b j → i≠j →
    delta D a.1 → delta D b.1 →
      ∃ r:Ref, crosses ν a r ∧ crosses ν b r ∧ delta (12*d*D) r.1

theorem pair_info (h:pair B o r=some p) : p∈B.pairs ∧ B.cross p=plus o r.1 :=
  Board.mem_pairsAt.mp (List.mem_of_getElem? h)

theorem pair_valid {h:Tests I} (he:pair B o r=some p) :
    hasPair (shift o (encode B h)) r :=
  (pair_eq _ _ _ _).mpr (List.getElem?_eq_some_iff.mp he).choose

theorem pair_unique (hv:B.Valid) (hp:pair B o r=some p) (hr:pair B o u=some p) : r=u := by
  have he := (pair_info hp).2.symm.trans (pair_info hr).2
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only [plus] at h₁ h₂
  have hs : r.1=u.1 := Prod.ext (by omega) (by omega)
  apply Prod.ext hs
  unfold pair at hp hr
  rw [hs] at hp
  obtain ⟨_,hx⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨_,hy⟩ := List.getElem?_eq_some_iff.mp hr
  exact (hv.pairsAt_ids _).getElem_inj_iff.mp (hx.trans hy.symm)

theorem info (hν:Limit ν) (h:crosses ν a r) : hasTick ν a ∧ hasPair ν r := by
  obtain ⟨ω,⟨V,I,B,T,o,_,rfl⟩,he⟩ := hν.backed {(5,[a,r]),(0,[a]),(2,[r])}
  obtain ⟨v,p,hv,hp,_⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[a,r]) (by simp)).mp h)
  exact ⟨(he (0,[a]) (by simp)).mpr (tick_valid hv),(he (2,[r]) (by simp)).mpr (pair_valid hp)⟩

theorem transport (hν:Limit ν) (h:same ν a b) (hc:crosses ν a r) :
    crosses ν b r := by
  obtain ⟨ω,⟨V,I,B,T,o,_,rfl⟩,he⟩ := hν.backed {(3,[a,b]),(5,[a,r]),(5,[b,r])}
  obtain ⟨v,ha,hb⟩ := (same_eq _ _ _ _ _).mp ((he (3,[a,b]) (by simp)).mp h)
  obtain ⟨w,p,ha',hp,hu⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[a,r]) (by simp)).mp hc)
  have eq : w=v := Option.some.inj (ha'.symm.trans ha)
  subst w
  exact (he (5,[b,r]) (by simp)).mpr ((crosses_eq _ _ _ _ _).mpr ⟨v,p,hb,hp,hu⟩)

theorem witness (ha:Accumulates ℝ) (hd:Rate F.η d) (hν:Limit ν)
    (hw:Witnessed (fun n => encode (F.B n) (tests n)) ν) : Across d ν := by
  intro D hD a b i j hi hj hij hz hu
  let U := (square zero (12*d*D)).toFinset
  let Q : Finset Query := {(roleID i+6,[a]),(roleID j+6,[b])}
  let cuts := U.image fun z => indexed 2 z (lengthAt 2 z ν)
  let acts := (refs ν 2 U).image fun p => (5,[a,p])
  let next := (refs ν 2 U).image fun p => (5,[b,p])
  obtain ⟨n,_,o,he⟩ := hw.base (Q ∪ cuts ∪ acts ∪ next) 0
  have hi' : role (shift o (encode (F.B n) (tests n))) a i :=
    (he (roleID i+6,[a]) (by simp [Q])).mp hi
  have hj' : role (shift o (encode (F.B n) (tests n))) b j :=
    (he (roleID j+6,[b]) (by simp [Q])).mp hj
  obtain ⟨r,hr,hr',hδ⟩ := finite_cross ha F.pos hd hD (F.realized n) hi' hj' hij hz hu
  have hi₀ : rel zero r.1=r.1 := by simp [rel,zero]
  have hu₁ : r.1∈U := List.mem_toFinset.mpr (delta_square (by rw [hi₀];exact hδ))
  have hc : indexed 2 r.1 (lengthAt 2 r.1 ν)∈cuts := Finset.mem_image_of_mem _ hu₁
  have hn := he (indexed 2 r.1 (lengthAt 2 r.1 ν)) (by simp [hc])
  rw [hν.length_iff (by decide),count_eq _ _ _ (by decide)] at hn
  obtain ⟨_,_,_,hp,_⟩ := (crosses_eq _ _ _ _ _).mp hr
  have hp' := (List.getElem?_eq_some_iff.mp hp).choose
  change r.2 < localSize (F.B n) 2 (plus o r.1) at hp'
  have hym : r∈refs ν 2 U := mem_refs.mpr ⟨hu₁,by omega⟩
  have hx : (5,[a,r])∈acts := Finset.mem_image_of_mem _ hym
  have hy : (5,[b,r])∈next := Finset.mem_image_of_mem _ hym
  exact ⟨r,(he (5,[a,r]) (by simp [hx])).mpr hr,(he (5,[b,r]) (by simp [hy])).mpr hr',hδ⟩

theorem both_ae (ha:Accumulates ℝ) (F:Series V I ℝ) :
    ∃ d:ℕ,1024≤d ∧ ∀ {tests:ℕ→Tests I} {μ:ProbabilityMeasure Code},
      Process F.B tests F.K μ → ∀ᵐ ν ∂(μ:Measure Code), Limit ν ∧ Beam d ν ∧ Across d ν := by
  obtain ⟨d,hd⟩ := CapFoot101.choose_rate ha F.pos
  refine ⟨d,hd.1,?_⟩
  intro ts ξ hξ
  filter_upwards [hξ.2.1,limit_ae hξ (fun n => (F.finite n).valid)] with ω hω h
  exact ⟨h,CapFootLimit101.witnessed ha hd hω.2.2 hω.1,witness ha hd h hω.1⟩

theorem before_asymm {i j:Role} (h:Before i j) (h':Before j i) : False := by
  cases i <;> cases j <;> simp [Before] at *

theorem pin {x y:V} (hne:x≠y) (hx:p.1=x ∨ p.2=x) (hy:p.1=y ∨ p.2=y) :
    p=(x,y) ∨ p=(y,x) := by
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · exact False.elim (hne (h₁.symm.trans h₂))
  · exact .inl (Prod.ext h₁ h₂)
  · exact .inr (Prod.ext h₂ h₁)
  exact False.elim (hne (h₁.symm.trans h₂))

theorem unique (hν:Limit ν) (hne:¬same ν a b)
    (ha:crosses ν a r) (hb:crosses ν b r) (hc:crosses ν a u) (hd:crosses ν b u) : r=u := by
  obtain ⟨ω,⟨V,I,B,T,o,hB,rfl⟩,he⟩ := hν.backed
    {(5,[a,r]),(5,[b,r]),(5,[a,u]),(5,[b,u]),(3,[a,b])}
  obtain ⟨x,p,hx,hp,hx'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[a,r]) (by simp)).mp ha)
  obtain ⟨y,p',hy,hp',hy'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[b,r]) (by simp)).mp hb)
  obtain ⟨v,q,hv,hq,hv'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[a,u]) (by simp)).mp hc)
  obtain ⟨w,q',hw,hq',hw'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[b,u]) (by simp)).mp hd)
  have h₁ := Option.some.inj (hp'.symm.trans hp)
  have h₂ := Option.some.inj (hq'.symm.trans hq)
  have h₃ := Option.some.inj (hv.symm.trans hx)
  have h₄ := Option.some.inj (hw.symm.trans hy)
  subst p' q' v w
  have hxy : x≠y := by
    rintro rfl
    exact hne ((he (3,[a,b]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨_,hx,hy⟩))
  have h₅ := (Board.mem_pairs.mp (pair_info hp).1).2.2
  have h₆ := (Board.mem_pairs.mp (pair_info hq).1).2.2
  rcases pin hxy hx' hy' with rfl|rfl <;> rcases pin hxy hv' hw' with rfl|rfl
  · exact pair_unique hB hp hq
  · exact False.elim (before_asymm h₅ h₆)
  · exact False.elim (before_asymm h₅ h₆)
  exact pair_unique hB hp hq

theorem twin (hν:Limit ν) (hne:¬same ν a b)
    (ha:crosses ν a r) (hb:crosses ν b r) (hc:crosses ν c r) :
    same ν a c ∨ same ν b c := by
  obtain ⟨ω,⟨V,I,B,T,o,_,rfl⟩,he⟩ := hν.backed
    {(5,[a,r]),(5,[b,r]),(5,[c,r]),(3,[a,b]),(3,[a,c]),(3,[b,c])}
  obtain ⟨x,p,hx,hp,hx'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[a,r]) (by simp)).mp ha)
  obtain ⟨y,p',hy,hp',hy'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[b,r]) (by simp)).mp hb)
  obtain ⟨z,q,hz,hq,hz'⟩ := (crosses_eq _ _ _ _ _).mp ((he (5,[c,r]) (by simp)).mp hc)
  have h₁ := Option.some.inj (hp'.symm.trans hp)
  have h₂ := Option.some.inj (hq.symm.trans hp)
  subst p' q
  have hxy : x≠y := by
    rintro rfl
    exact hne ((he (3,[a,b]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨_,hx,hy⟩))
  have heq : x=z ∨ y=z := by
    rcases pin hxy hx' hy' with rfl|rfl <;> dsimp only at hz' <;> tauto
  rcases heq with rfl|rfl
  · exact .inl ((he (3,[a,c]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨_,hx,hz⟩))
  exact .inr ((he (3,[b,c]) (by simp)).mpr ((same_eq _ _ _ _ _).mpr ⟨_,hy,hz⟩))

open CapDensity101

theorem near {L:Ref→Prop} (hν:Limit ν) (h:Across d ν) (hD:1≤D)
    (ha:a∈carriers ν L D) (hb:b∈carriers ν L D)
    (hi:role ν a i) (hj:role ν b j) (hne:i≠j) :
    ∃ r:Ref,crosses ν a r ∧ crosses ν b r ∧ delta (12*d*D) r.1 ∧
      ∀u:Ref,crosses ν a u → crosses ν b u → r=u := by
  obtain ⟨_,_,x,hx,hx'⟩ := (mem_carriers hν).mp ha
  obtain ⟨_,_,y,hy,hy'⟩ := (mem_carriers hν).mp hb
  obtain ⟨r,hr,hr',hz⟩ := h D hD x y i j (hν.same_role hx hi) (hν.same_role hy hj) hne hx' hy'
  have h₁ := transport hν (hν.same_two hx).2.2 hr
  have h₂ := transport hν (hν.same_two hy).2.2 hr'
  have hs : ¬same ν a b := fun he => hne (hν.role_unique (hν.same_role he hi) hj)
  exact ⟨r,h₁,h₂,hz,fun _ => unique hν hs h₁ h₂⟩

end
end CapCrossLimit101

