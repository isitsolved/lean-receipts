import CapDensity101
import CapSeed101
/-!
# Fixed carrier re-entry and finite incidence seeds

The windows here are all consecutive integers after the initial threshold.
An identity may be missed arbitrarily many times until its own pointwise
lower rate applies. Quantitative smallness of the exceptional list alone
would not imply the finite-generation conclusion.
-/
namespace CapEntry101
open CapSquare101 CapBits101 CapRef101 CapFoot101 CapSignal101 CapDensity101
  CapSite101 CapChart101 CapRoles101 CapPairs101 Filter
noncomputable section
open Classical
variable {ν:Code} {L M:Ref→Prop} {d D m q n J:ℕ}
  {a b p r:Ref} {z:Site} {V I:Type} {B:Board V I} {o:Site}
  {v w:V} {e f:I}

def Inc (ν:Code) (L M:Ref→Prop) (a p:Ref) :=
  L a ∧ col a=0 ∧ M p ∧ owns ν a p

theorem oriented {i j:Role} (h:i≠j) : Before i j ∨ Before j i := by
  cases i <;> cases j <;> simp [Before] at *

theorem pair_unique (h:B.Valid) (he:e∈B.marks) (hf:f∈B.marks)
    (hne:w≠v) (hx:(B.quad e).Uses v) (hy:(B.quad e).Uses w)
    (hu:(B.quad f).Uses v) (hz:(B.quad f).Uses w) : e=f := by
  have a₁ := (uses_role h he hx).2
  have a₂ := (uses_role h he hy).2
  have b₁ := (uses_role h hf hu).2
  have b₂ := (uses_role h hf hz).2
  have hr : B.role w≠B.role v := by
    intro hh
    rw [hh,a₁] at a₂
    exact hne a₂.symm
  rcases oriented hr with h₁|h₂
  · apply List.inj_on_of_nodup_map (h.unique _ _ h₁) he hf
    exact Prod.ext (a₂.trans b₂.symm) (a₁.trans b₁.symm)
  apply List.inj_on_of_nodup_map (h.unique _ _ h₂) he hf
  exact Prod.ext (a₁.trans b₁.symm) (a₂.trans b₂.symm)

theorem mark_unique (hv:B.Valid) (hp:mark B o p=some e) (hr:mark B o r=some e) : p=r := by
  have he := (mark_info hp).2.symm.trans (mark_info hr).2
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  dsimp only [plus] at h₁ h₂
  have hs : p.1=r.1 := Prod.ext (by omega) (by omega)
  apply Prod.ext hs
  unfold mark at hp hr
  rw [hs] at hp
  obtain ⟨_,hx⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨_,hy⟩ := List.getElem?_eq_some_iff.mp hr
  exact (hv.marksAt_ids _).getElem_inj_iff.mp (hx.trans hy.symm)

theorem unique (hν:Limit ν) : CapSeed101.PairUnique (Inc ν L M) := by
  intro a b p r hne hp hb hr hs
  obtain ⟨ω,⟨V,I,B,T,o,hB,rfl⟩,he⟩ := hν.backed
    {(4,[a,p]),(4,[b,p]),(4,[a,r]),(4,[b,r])}
  obtain ⟨v,e,hv,ha,hx⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,p]) (by simp)).mp hp.2.2.2)
  obtain ⟨w,e',hw,hb',hy⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[b,p]) (by simp)).mp hb.2.2.2)
  obtain ⟨v',f,hv',hr',hu⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,r]) (by simp)).mp hr.2.2.2)
  obtain ⟨w',f',hw',hs',hz⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[b,r]) (by simp)).mp hs.2.2.2)
  have he₁ : e'=e := Option.some.inj (hb'.symm.trans ha)
  have he₂ : f'=f := Option.some.inj (hs'.symm.trans hr')
  have he₃ : v'=v := Option.some.inj (hv'.symm.trans hv)
  have he₄ : w'=w := Option.some.inj (hw'.symm.trans hw)
  subst e' f' v' w'
  have hdiff : w≠v := by
    rintro rfl
    exact hne (tick_unique hB hw hv (hb.2.1.trans hp.2.1.symm))
  have heq := pair_unique hB (mark_info ha).1 (mark_info hr').1 hdiff hx hy hu hz
  subst f
  exact mark_unique hB ha hr'

theorem square_delta (hD:2*m≤D) (hz:z∈square zero m) : delta D z := by
  rw [mem_square] at hz
  dsimp only [zero] at hz
  have hx := axis_bound (a:=z.1) (b:=m) (by omega) (by omega)
  have hy := axis_bound (a:=z.2) (b:=m) (by omega) (by omega)
  have hh := axis_bound (a:=2*m) (b:=D) (by omega) (by omega)
  have hs := axis_sq m
  unfold delta
  grind

theorem carry (hν:Limit ν) (h:owns ν a p) :
    ∃ b:Ref, same ν a b ∧ Cargo ν b p := by
  obtain ⟨ω,⟨V,I,B,T,o,_,rfl⟩,he⟩ := hν.backed {(4,[a,p]),(0,[a])}
  obtain ⟨_,_,ha,_,_⟩ := (owns_eq _ _ _ _ _).mp ((he (4,[a,p]) (by simp)).mp h)
  have ht : hasTick ν a := (he (0,[a]) (by simp)).mpr (tick_valid ha)
  obtain ⟨b,hb,hc⟩ := reach hν ht (col p)
  exact ⟨b,hb,hν.same_owns hb h,hc.symm⟩

theorem fixed_entry (hν:Limit ν) (ha:hasTick ν a) (hc:col a=0)
    (hm:a.1∈square zero m) (hm':4≤m) (hd:32*m≤D)
    (hr:Counts ν M q m a) : Good ν M q D m a := by
  obtain ⟨H,hH,hn⟩ := hr
  refine ⟨H,?_,hn⟩
  intro p hp
  obtain ⟨hM,ho,hl,hu⟩ := hH p hp
  have hq : (col p).toNat<m := by omega
  obtain ⟨u,hs,hcu,hb⟩ := walk hν ha 1 (.inl rfl) (col p).toNat
  rw [mul_one] at hcu
  have ht : Cargo ν u p := ⟨hν.same_owns hs ho,by omega⟩
  have hz := (hν.cargo_info ht).2.2.2
  have hw : p.1∈square zero (4*m) := by
    rw [mem_square] at hm hb hz ⊢
    omega
  refine ⟨hM,ho,square_delta (by omega) hw,?_⟩
  intro b hbp
  obtain ⟨r,hs',ht'⟩ := carry hν hbp
  have hx := (hν.cargo_info ht').2.2.1
  have hr : r.1∈square zero (5*m) := by
    rw [mem_square] at hw hx ⊢
    omega
  constructor
  · intro he
    have he' := hν.same_column hs' (he.trans ht'.2)
    rw [he']
    exact square_delta (by omega) hr
  exact fun _ => ⟨r,hs',square_delta (by omega) hr⟩

theorem eventual_entry (hν:Limit ν) (hd:1024≤d) (ht:hasTick ν a) (ha:L a)
    (hc:col a=0) (hr:∃J:ℕ,∀ n:ℕ,J≤n → Counts ν M q n a) :
    ∀ᶠ D:ℕ in atTop, a∈carriers ν L D ∧ Good ν M q D (D/d) a := by
  obtain ⟨J,hJ⟩ := hr
  let S := J+a.1.1.natAbs+a.1.2.natAbs+4
  filter_upwards [eventually_ge_atTop (S*d)] with D hD
  have hm := (Nat.le_div_iff_mul_le (by omega : 0<d)).mpr hD
  have hc' : a.1∈square zero (D/d) := by
    rw [mem_square]
    dsimp only [zero,S] at *
    omega
  have hi := Nat.mul_le_mul_right (D/d) hd
  have hj := Nat.mul_div_le D d
  have hl : 32*(D/d)≤D := by omega
  constructor
  · exact (mem_carriers hν).mpr ⟨ha,hc,a,hν.same_self ht,square_delta (by omega) hc'⟩
  exact fixed_entry hν ht hc hc' (by unfold S at *;omega) hl (hJ _ (by unfold S at *;omega))

theorem delta_mono (hd:m≤D) (hz:delta m z) : delta D z := by
  have h := axis_bound (a:=m) (b:=D) (by omega) (by omega)
  exact Int.le_trans hz h

theorem friend_mem (hν:Limit ν) (hd:D-m≤n)
    (hc:col a=0) (hf:friends ν a p D m) (hne:b≠a) (hb:Inc ν L M b p) :
    b∈carriers ν L n := by
  have hn : ¬same ν a b := fun hs => hne (hν.same_column hs (hc.trans hb.2.1.symm)).symm
  obtain ⟨b',hh,hz⟩ := (hf b hb.2.2.2).2 hn
  exact (mem_carriers hν).mpr ⟨hb.1,hb.2.1,b',hh,delta_mono hd hz⟩

def win (ν:Code) (L:Ref→Prop) (J n:ℕ) := (carriers ν L (J+n)).toList
def lost (ν:Code) (L M:Ref→Prop) (q d J n:ℕ) :=
  (deficient ν L M q (J+n) ((J+n)/d)).toList

theorem surplus (hν:Limit ν) (hd:1024≤d) (hq:0<q) (hj:d≤J)
    (hs:∀D:ℕ,J≤D → q*((deficient ν L M q D (D/d)).card+2)≤D/d) :
    CapSeed101.Surplus (Inc ν L M) (win ν L J) (lost ν L M q d J) := by
  intro n a ha hn
  rw [win,Finset.mem_toList] at ha
  rw [lost,Finset.mem_toList,deficient,Finset.mem_filter] at hn
  have hg : Good ν M q (J+(n+1)) ((J+(n+1))/d) a :=
    Classical.byContradiction (fun hh => hn ⟨ha,hh⟩)
  obtain ⟨hl,hc,_⟩ := (mem_carriers hν).mp ha
  obtain ⟨H,hH,hu⟩ := hg
  refine ⟨H.toList,H.nodup_toList,?_,?_⟩
  · rw [lost,Finset.length_toList,Finset.length_toList]
    have ht := Nat.div_le_div_right (c:=d) (by omega : J+n≤J+(n+1))
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans (hs _ (by omega)) (Nat.le_trans ht hu)) hq
  intro p hp
  obtain ⟨hm,ho,_,hf⟩ := hH p (Finset.mem_toList.mp hp)
  refine ⟨⟨hl,hc,hm,ho⟩,?_⟩
  intro b hb hi
  rw [win,Finset.mem_toList]
  have ht := Nat.div_pos (by omega : d≤J+(n+1)) (by omega : 0<d)
  exact friend_mem hν (by omega) hc hf hb hi

theorem generate (hν:Limit ν) (hd:1024≤d) (hq:0<q)
    (hl:∀a:Ref,L a→hasTick ν a)
    (hr:∀a:Ref,L a→∃ J:ℕ,∀ n:ℕ,J≤n→Counts ν M q n a)
    (hs:∀ᶠ D:ℕ in atTop, q*((deficient ν L M q D (D/d)).card+2) ≤ D/d) :
    ∃ seed:List Ref, seed.Nodup ∧ (∀a∈seed,L a ∧ col a=0) ∧
      ∀a:Ref,L a→col a=0→∃n:ℕ,CapSeed101.Built (Inc ν L M) seed n a := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((eventually_ge_atTop d).and hs)
  have hw := surplus hν hd hq (hJ J (by omega)).1 (fun D hD => (hJ D hD).2)
  refine ⟨win ν L J 0,Finset.nodup_toList _,?_,?_⟩
  · intro a ha
    obtain ⟨h,h',_⟩ := (mem_carriers hν).mp (Finset.mem_toList.mp ha)
    exact ⟨h,h'⟩
  intro a ha hc
  obtain ⟨n,hn⟩ := eventually_atTop.mp (eventual_entry hν hd (hl a ha) ha hc (hr a ha))
  obtain ⟨hm,hg⟩ := hn (J+n) (by omega)
  refine ⟨n,CapSeed101.built_at _ (unique hν) _ _ hw n a (Finset.mem_toList.mpr hm) ?_⟩
  intro hn'
  exact (Finset.mem_filter.mp (Finset.mem_toList.mp hn')).2 hg

end
end CapEntry101

