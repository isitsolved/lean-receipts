import CapRecenter101
/-!
# A finite test for a good center and its invariance under change of labels

At each radius and each prime, a single good normalization separating the
four distinguished owners is enough. The quantifiers over arbitrary
arithmetic predicates stay inside the finite-label test.
-/
namespace CapLattice101
open CapVal101 Matrix CapBits101 CapRef101 CapDensity101 CapCluster101
  CapChosen101 CapMajority101 CapQuad101 CapEscape101 CapAD101 CapEntry101 Filter
  CapFoot101 CapSquare101 CapRoutes101 CapChart101
noncomputable section
open Classical
variable {F ι α β:Type} [Field F] [Fintype ι] [DecidableEq ι]
  {ν:Code} {L M N O:Ref→Prop} {d D q K g c m p₀:ℕ} {P:ℕ→Place F→Prop}
  {s:Site} {a b p u:Ref} {v:Place F}

def SplitFour (v:Place F) (X:α→ι→F) (z:Role→α) :=
  ∀i j:Role,i≠j → Separated v (X (z i)) (X (z j))

def Clear (v:Place F) (X:α→ι→F) (A:Finset α) (g:ℕ) (z:Role→α) :=
  ∃T:Matrix ι ι F,T.det≠0 ∧ Good v (act T X) A g ∧ SplitFour v (act T X) z

def Eligible (P:ℕ→Place F→Prop) (X:Ref→ι→F) (ν:Code) (L:Ref→Prop)
    (g c m p₀:ℕ) (p:Ref) :=
  ∀D≥m,D≤c*(A ν L D).length ∧ (∀i,corner ν p i∈A ν L D) ∧
    ∀l≥p₀,∀v,P l v → Clear v X (carriers ν L D) g (corner ν p)

variable {I:Finset α} {J:Finset β} {X:α→ι→F} {Y:β→ι→F} {e:α→β}
  {T U R:Matrix ι ι F} {z:Role→α} {w:Role→β}

theorem card_eq_bij (he:Set.BijOn e I J) : I.card=J.card :=
  Finset.card_bij (fun i _ => e i) (fun _ h => he.mapsTo h)
    (fun _ hi _ hj heq => he.injOn hi hj heq) (fun _ h => by obtain ⟨a,ha,hb⟩ := he.surjOn h; exact ⟨a,ha,hb⟩)

theorem filter_eq_bij (he:Set.BijOn e I J)
    {P:α→Prop} {Q:β→Prop} [DecidablePred P] [DecidablePred Q]
    (h:∀a∈I,Q (e a)↔P a) : (I.filter P).card=(J.filter Q).card := by
  apply Finset.card_bij (fun i _ => e i)
  · intro a ha
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨he.mapsTo hi,(h a hi).mpr hp⟩
  · intro a ha b hb eq
    exact he.injOn (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 eq
  · intro b hb
    obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hb
    obtain ⟨a,ha,rfl⟩ := he.surjOn hj
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,(h _ ha).mp hq⟩,rfl⟩

theorem FiniteMap.good_iff (hm:FiniteMap X Y e R I) (he:Set.BijOn e I J)
    (hn:∀a∈I,X a≠0) (hu:U.det≠0) :
    Good v (act (U*R) X) I g ↔ Good v (act U Y) J g := by
  unfold Good
  apply forall_congr'
  intro f
  have hf : (I.filter (inside v (act (U*R) X) f)).card =
      (J.filter (inside v (act U Y) f)).card :=
    filter_eq_bij he (fun _ hi => hm.inside_iff hu hi (hn _ hi))
  rw [hf,card_eq_bij he]

theorem FiniteMap.split_iff (hm:FiniteMap X Y e R I)
    (hn:∀a∈I,X a≠0) (hz:∀i,z i∈I) (hw:∀i,e (z i)=w i) (hu:U.det≠0) :
    SplitFour v (act (U*R) X) z ↔ SplitFour v (act U Y) w := by
  unfold SplitFour
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [←hw i,←hw j]
  have ht := hm.det hu
  exact imp_congr_right (fun _ => not_congr (hm.aligned (Compatible.refl v _) ht hu hn (hz i) (hz j) 1))

/-- The shifted finite label matrix may differ by one invertible map,
normalization per row, and ordering. None affect the arithmetic test. -/
theorem FiniteMap.clear_iff (hm:FiniteMap X Y e R I) (he:Set.BijOn e I J)
    (hn:∀a∈I,X a≠0) (hz:∀i,z i∈I) (hw:∀i,e (z i)=w i) :
    Clear v X I g z ↔ Clear v Y J g w := by
  constructor
  · rintro ⟨T,hT,hg,hs⟩
    let U := T*R⁻¹
    have hU : U.det≠0 := transition_det hm.1 hT
    have heq : U*R=T := by
      rw [show U=T*R⁻¹ from rfl,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm.1),mul_one]
    refine ⟨U,hU,(hm.good_iff he hn hU).mp ?_,(hm.split_iff hn hz hw hU).mp ?_⟩
    · rwa [heq]
    · rwa [heq]
  rintro ⟨U,hU,hg,hs⟩
  exact ⟨U*R,hm.det hU,(hm.good_iff he hn hU).mpr hg,(hm.split_iff hn hz hw hU).mpr hs⟩

theorem Clear.congr {Y:α→ι→F} (hn:∀a∈I,X a≠0) (hxy:∀a∈I,Y a=X a) (hz:∀i,z i∈I) :
    Clear v X I g z ↔ Clear v Y I g z :=
  (FiniteMap.equal (Y:=Y) (e:=id) hxy).clear_iff (Set.bijOn_id _) hn hz (fun _ => rfl)

omit [DecidableEq ι] in
theorem Good.weaken (h:Good v X I g) {g':ℕ} (hg:g'≤g) : Good v X I g' :=
  fun f hf => (Nat.mul_le_mul_right _ hg).trans_lt (h f hf)

theorem Clear.weaken (h:Clear v X I g z) {g':ℕ} (hg:g'≤g) : Clear v X I g' z := by
  obtain ⟨T,hT,hh,hs⟩ := h
  exact ⟨T,hT,hh.weaken hg,hs⟩

theorem Eligible.weaken {X:Ref→ι→F} (h:Eligible P X ν L g c m p₀ p)
    {g' c' m' p₀':ℕ} (hg:g'≤g) (hc:c≤c') (hm:m≤m') (hp:p₀≤p₀') :
    Eligible P X ν L g' c' m' p₀' p := by
  intro D hd
  obtain ⟨h₁,h₂,h₃⟩ := h D (hm.trans hd)
  exact ⟨h₁.trans (Nat.mul_le_mul_right _ hc),h₂,fun l hl v hv =>
    (h₃ l (hp.trans hl) v hv).weaken hg⟩

end
end CapLattice101
