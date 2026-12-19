import CapCluster101
import CapSpots101
/-!
# Robust connected finite incidence samples
A gap is tested before restricting to a component. Every connecting
chain that starts inside a component stays in it. Hence all sparse
exceptional-set bounds survive the restriction, even simultaneously.
-/
namespace CapRobust101
open CapSquare101 CapBits101 CapRef101 CapFoot101 CapSignal101 CapDensity101
  CapEntry101 CapChart101 CapPairs101 CapRoutes101 CapCluster101
  CapCrossLimit101 CapSpots101 Filter
noncomputable section
open Classical
variable {ν:Code} {L M χ:Ref→Prop} {d D m q n J K e:ℕ}
  {a b p r u:Ref} {z:Site} {i j:Role} {A X Y:Finset Ref}

def Mixed (ν:Code) (χ:Ref→Prop) (p:Ref) :=
  ∃i j:Role,χ (corner ν p i) ∧ ¬χ (corner ν p j)

def shade (ν:Code) (χ:Ref→Prop) (a:Ref) :=
  ∃x, same ν a x ∧ col x=0 ∧ χ x

theorem shade_eq (hν:Limit ν) (ha:hasTick ν a) (hc:col a=0) :
    shade ν χ a ↔ χ a := by
  constructor
  · rintro ⟨x,hx,hc',hχ⟩
    rwa [hν.same_column hx (hc.trans hc'.symm)]
  exact fun h => ⟨a,hν.same_self ha,hc,h⟩

theorem shade_step (hν:Limit ν) (ho:owns ν a p) (ho':owns ν b p)
    (hx:shade ν χ a) (hy:¬shade ν χ b) : Mixed ν χ p := by
  obtain ⟨x,hx,hc,hχ⟩ := hx
  obtain ⟨y,hy',hc'⟩ := reach hν (role_own hν ho').1 0
  have hp := (role_own hν ho).2
  obtain ⟨i,hi⟩ := (corner_iff hν hp).mp ⟨hc,hν.same_owns hx ho⟩
  obtain ⟨j,hj⟩ := (corner_iff hν hp).mp ⟨hc',hν.same_owns hy' ho'⟩
  refine ⟨i,j,?_⟩
  rw [hi,hj]
  exact ⟨hχ,fun h => hy ⟨y,hy',hc',h⟩⟩

theorem change (hν:Limit ν) (hr:Route ν (localMarks M z m) a b)
    (hu:Route ν M u a) (hx:shade ν χ a) (hy:¬shade ν χ b) :
    ∃p,localM ν M u p ∧ p.1∈square z m ∧ Mixed ν χ p := by
  induction hr with
  | stay hs =>
    obtain ⟨x,hx,hc,hχ⟩ := hx
    exact (hy ⟨x,hν.same_trans (hν.same_two hs).2.2 hx,hc,hχ⟩).elim
  | step hm ho ho' =>
    exact ⟨_,(local_iff hm.1 ho).mpr hu,hm.2,shade_step hν ho ho' hx hy⟩
  | @join a b c hab hbc ih ih' =>
    by_cases h:shade ν χ b
    · exact ih' (hu.join (hab.mono fun _ h => h.1)) h hy
    exact ih hu hx h

def scale (d:ℕ) := 2*(12*d+1)

theorem inside_square (C:Core ν L M q) (hp:M p)
    (hD:m+2≤D) (hr:r.1∈square zero (12*d*D)) (hz:p.1∈square r.1 m) :
    p∈inner ν L M (scale d*D) := by
  rw [mem_square] at hr hz
  have he : scale d*D=2*(12*d*D+D) := by
    rw [scale,Nat.mul_assoc,Nat.add_mul,one_mul]
  rw [he,C.mem_inner]
  refine ⟨hp,square_delta (m:=12*d*D+D) (by omega) ?_,?_⟩
  · rw [mem_square]
    omega
  intro i
  obtain ⟨hl,hc,_,ho⟩ := C.edge hp i
  obtain ⟨b,hb,hc'⟩ := carry C.lim ho
  have h := (C.lim.cargo_info hc').2.2.1
  rw [mem_square] at h
  exact (mem_carriers C.lim).mpr
    ⟨hl,hc,b,hb,square_delta (m:=12*d*D+D) (le_refl _) (by rw [mem_square];omega)⟩

theorem split_sum (S:Finset Ref) (P Q:Ref→Prop) [DecidablePred P] :
    ((S.filter Q).filter P).card + ((S.filter fun x => ¬Q x).filter P).card =
      (S.filter P).card := by
  have h := Finset.card_filter_add_card_filter_not (s:=S.filter P) Q
  simpa only [Finset.filter_filter,and_comm] using h

theorem either_large {a b k:ℕ} (h:D≤n*(a+b)) (hn:n≤k) :
    D≤2*k*a ∨ D≤2*k*b := by
  have hh := h.trans (Nat.mul_le_mul_right (a+b) hn)
  rw [Nat.mul_add] at hh
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

structure Contrast (ν:Code) (χ:Ref→Prop) (A X Y:Finset Ref) : Prop where
  left : ∀x∈X,x∈A ∧ χ x
  right : ∀y∈Y,y∈A ∧ ¬χ y
  split : ∀x∈X,∀y∈Y,role ν x .A ↔ ¬role ν y .A

theorem contrasts (hA:D≤n*(A.filter fun x => role ν x .A).card)
    (hB:D≤n*(A.filter fun x => role ν x .B).card)
    (hν:Limit ν)
    (hX:D≤e*(A.filter χ).card) (hY:D≤e*(A.filter fun y => ¬χ y).card) :
    ∃ X Y:Finset Ref,Contrast ν χ A X Y ∧ D≤2*(e+n)*X.card ∧ D≤2*(e+n)*Y.card := by
  let R := fun x => role ν x .A
  let T := fun x => ¬role ν x .A
  have hT : D≤n*(A.filter T).card := by
    apply hB.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,fun h => by cases hν.role_unique h hb⟩
  rw [←Finset.card_filter_add_card_filter_not χ] at hA hT
  rw [←split_sum A χ R] at hX
  rw [←split_sum A (fun x => ¬χ x) R] at hY
  have va := either_large hA (Nat.le_add_left n e)
  have vt := either_large hT (Nat.le_add_left n e)
  have vx := either_large hX (Nat.le_add_right e n)
  have vy := either_large hY (Nat.le_add_right e n)
  have choose :
      (D≤2*(e+n)*((A.filter R).filter χ).card ∧ D≤2*(e+n)*((A.filter T).filter (fun x => ¬χ x)).card) ∨
      (D≤2*(e+n)*((A.filter T).filter χ).card ∧ D≤2*(e+n)*((A.filter R).filter (fun x => ¬χ x)).card) := by
    by_cases h : D≤2*(e+n)*((A.filter R).filter χ).card
    · by_cases hh : D≤2*(e+n)*((A.filter T).filter (fun x => ¬χ x)).card
      · exact .inl ⟨h,hh⟩
      exact .inr ⟨vt.resolve_right hh,vy.resolve_right hh⟩
    exact .inr ⟨vx.resolve_left h,va.resolve_left h⟩
  have bound (r f:Ref→Prop) [DecidablePred r] [DecidablePred f] (x:Ref) (hx:x∈(A.filter r).filter f) :
      (x∈A∧f x) ∧ r x := by
    obtain ⟨hx,hf⟩ := Finset.mem_filter.mp hx
    have h := Finset.mem_filter.mp hx
    exact ⟨⟨h.1,hf⟩,h.2⟩
  rcases choose with h|h
  · refine ⟨(A.filter R).filter χ,(A.filter T).filter (fun x => ¬χ x),?_,h⟩
    exact ⟨fun x hx => (bound R χ x hx).1,fun y hy => (bound T (fun x => ¬χ x) y hy).1,
      fun x hx y hy => ⟨fun _ => (bound T (fun x => ¬χ x) y hy).2,fun _ => (bound R χ x hx).2⟩⟩
  refine ⟨(A.filter T).filter χ,(A.filter R).filter (fun x => ¬χ x),?_,h⟩
  exact ⟨fun x hx => (bound T χ x hx).1,fun y hy => (bound R (fun x => ¬χ x) y hy).1,
    fun x hx y hy => ⟨fun h => False.elim ((bound T χ x hx).2 h),
      fun h => False.elim (h (bound R (fun x => ¬χ x) y hy).2)⟩⟩

def records (ν:Code) (D:ℕ) := refs ν 2 (square zero D).toFinset

theorem mem_records (hν:Limit ν) :
    r∈records ν D ↔ r.1∈square zero D ∧ hasPair ν r := by
  rw [records,mem_refs,List.mem_toFinset,←hν.length_iff (by decide)]
  rfl

def Hits (ν:Code) (X Y:Finset Ref) (r:Ref) :=
  ∃x∈X,∃y∈Y,crosses ν x r ∧ crosses ν y r

theorem Contrast.witness (hc:Contrast ν χ (carriers ν L D) X Y)
    (hν:Limit ν) (h:Across d ν) (hD:1≤D) (hx:a∈X) (hy:b∈Y) :
    ∃r∈records ν (12*d*D),crosses ν a r ∧ crosses ν b r := by
  have ha := (hc.left a hx).1
  have hb := (hc.right b hy).1
  obtain ⟨_,_,x,hx',_⟩ := (mem_carriers hν).mp ha
  obtain ⟨_,_,y,hy',_⟩ := (mem_carriers hν).mp hb
  obtain ⟨i,hi⟩ := hν.role_exists (hν.same_two hx').1
  obtain ⟨j,hj⟩ := hν.role_exists (hν.same_two hy').1
  have hs := hc.split a hx b hy
  have hne : i≠j := by
    rintro rfl
    by_cases h':i=Role.A
    · subst i
      exact hs.mp hi hj
    have h'' : ¬role ν b .A := fun hb' => h' (hν.role_unique hj hb')
    exact h' (hν.role_unique hi (hs.mpr h''))
  obtain ⟨r,hr,hr',hz,_⟩ := CapCrossLimit101.near hν h hD ha hb hi hj hne
  refine ⟨r,(mem_records hν).mpr ⟨?_,(info hν hr).2⟩,hr,hr'⟩
  exact delta_square (by simpa [rel,zero] using hz)

theorem Contrast.inj (hc:Contrast ν χ (carriers ν L D) X Y)
    (hν:Limit ν) {a' b':Ref} (hx:a∈X) (hy:b∈Y) (hx':a'∈X) (hy':b'∈Y)
    (ha:crosses ν a r) (hb:crosses ν b r)
    (ha':crosses ν a' r) (hb':crosses ν b' r) : a=a' ∧ b=b' := by
  have ca := ((mem_carriers hν).mp (hc.left a hx).1).2.1
  have cb := ((mem_carriers hν).mp (hc.right b hy).1).2.1
  have ca' := ((mem_carriers hν).mp (hc.left a' hx').1).2.1
  have cb' := ((mem_carriers hν).mp (hc.right b' hy').1).2.1
  have forbid {x y:Ref} (h1:x∈X) (h2:y∈Y) (h3:col x=col y) (hs:same ν x y) : False := by
    obtain rfl := hν.same_column hs h3
    exact (hc.right x h2).2 (hc.left x h1).2
  have hne := forbid hx hy (ca.trans cb.symm)
  constructor
  · rcases twin hν hne ha hb ha' with h|h
    · exact hν.same_column h (ca.trans ca'.symm)
    exact (forbid hx' hy (ca'.trans cb.symm) (hν.same_two h).2.2).elim
  rcases twin hν hne ha hb hb' with h|h
  · exact (forbid hx hy' (ca.trans cb'.symm) h).elim
  exact hν.same_column h (cb.trans cb'.symm)

theorem Contrast.many (hc:Contrast ν χ (carriers ν L D) X Y)
    (hν:Limit ν) (h:Across d ν) (hD:1≤D) :
    X.card*Y.card ≤ ((records ν (12*d*D)).filter (Hits ν X Y)).card := by
  have hh : ∀p∈X ×ˢ Y, ∃r∈records ν (12*d*D),crosses ν p.1 r ∧ crosses ν p.2 r := by
    intro p hp
    exact hc.witness hν h hD (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  choose! f hf hw using hh
  rw [←Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨hf p hp,p.1,hx,p.2,hy,hw p hp⟩
  intro p hp u hu he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  obtain ⟨hx',hy'⟩ := Finset.mem_product.mp hu
  have h' := hw p hp
  rw [he] at h'
  have hz := hc.inj hν hx hy hx' hy' h'.1 h'.2 (hw u hu).1 (hw u hu).2
  exact Prod.ext hz.1 hz.2

/-- Good crossing IDs near a given mark. Not being busy bounds each
of these sets by K, even when several crossing IDs share one site. -/
def charged (ν:Code) (D m K:ℕ) (p:Ref) :=
  (records ν D).filter (fun r => ¬busy ν m K r ∧ p.1∈square r.1 m)

theorem congestion (hν:Limit ν) (D m K:ℕ) (p:Ref) :
    (charged ν D m K p).card≤K := by
  by_contra! h
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le K) h)
  obtain ⟨ha,hn,hz⟩ := Finset.mem_filter.mp hr
  refine hn ⟨((mem_records hν).mp ha).2,_,h,?_⟩
  intro u hu
  obtain ⟨ha',_,hz'⟩ := Finset.mem_filter.mp hu
  refine ⟨((mem_records hν).mp ha').2,?_⟩
  rw [mem_square] at hz hz' ⊢
  omega

theorem aggregate (hν:Limit ν) (D m K:ℕ) (T:Finset Ref) :
    (T.biUnion (charged ν D m K)).card≤K*T.card := by
  apply le_trans Finset.card_biUnion_le
  have h := Finset.sum_le_card_nsmul T (fun p => (charged ν D m K p).card) K
    (fun p _ => congestion hν D m K p)
  simpa only [smul_eq_mul,Nat.mul_comm] using h

def colored (ν:Code) (L M:Ref→Prop) (D:ℕ) (χ:Ref→Prop) :=
  (inner ν L M D).filter (Mixed ν χ)

theorem coverage (C:Core ν L M q) (hD:m+2≤D)
    (hc:Contrast ν χ (carriers ν (localL ν L M u) D) X Y)
    (hr:r∈(records ν (12*d*D)).filter (Hits ν X Y))
    (hg:¬gap ν M m r) (hb:¬busy ν m K r) :
    r∈(colored ν (localL ν L M u) (localM ν M u) (scale d*D) χ).biUnion
      (charged ν (12*d*D) m K) := by
  obtain ⟨hR,x,hx,y,hy,hx',hy'⟩ := Finset.mem_filter.mp hr
  obtain ⟨hz,hp⟩ := (mem_records C.lim).mp hR
  obtain ⟨ha,hχ⟩ := hc.left x hx
  obtain ⟨ha',hχ'⟩ := hc.right y hy
  obtain ⟨⟨hl,hux⟩,hx0,_⟩ := (mem_carriers C.lim).mp ha
  obtain ⟨⟨hl',huy⟩,hy0,_⟩ := (mem_carriers C.lim).mp ha'
  have hxy : Route ν (localMarks M r.1 m) x y := by
    by_contra h
    exact hg ⟨hp,x,y,hx',hy',(hux.flip C.lim).join huy,h⟩
  obtain ⟨p,hm,hz',hmix⟩ := change C.lim hxy hux
    ((shade_eq C.lim (C.tick x hl) hx0).mpr hχ)
    (fun h => hχ' ((shade_eq C.lim (C.tick y hl') hy0).mp h))
  have hi := inside_square (local_core C u) hm hD hz hz'
  exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hi,hmix⟩,
    Finset.mem_filter.mpr ⟨hR,hb,hz'⟩⟩

theorem count (C:Core ν L M q) (h:Across d ν) (hD:m+2≤D)
    (hc:Contrast ν χ (carriers ν (localL ν L M u) D) X Y) (K:ℕ) :
    X.card*Y.card ≤ ((records ν (12*d*D)).filter (gap ν M m)).card +
      ((records ν (12*d*D)).filter (busy ν m K)).card +
      K*(colored ν (localL ν L M u) (localM ν M u) (scale d*D) χ).card := by
  let R := records ν (12*d*D)
  let T := colored ν (localL ν L M u) (localM ν M u) (scale d*D) χ
  let U := R.filter (gap ν M m)
  let W := R.filter (busy ν m K)
  let F := T.biUnion (charged ν (12*d*D) m K)
  have sub : R.filter (Hits ν X Y) ⊆ U ∪ W ∪ F := by
    intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    by_cases hg:gap ν M m r
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨hr',hg⟩))))
    by_cases hb:busy ν m K r
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
        (.inr (Finset.mem_filter.mpr ⟨hr',hb⟩))))
    exact Finset.mem_union.mpr (.inr (coverage C hD hc hr hg hb))
  exact (hc.many C.lim h (by omega)).trans ((Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_union_le U W) (aggregate C.lim _ _ _ T))))

def Rare (ν:Code) (P:ℕ→Ref→Prop) :=
  ∀e:ℕ,∃m:ℕ,∀D:ℕ,1≤D → e*((records ν D).filter (P m)).card ≤ D*D

theorem scale_estimate {r a:ℕ} (hr:0<r)
    (h:4*(n*n)*(r*r)*a≤(r*D)*(r*D)) : 4*(n*n*a) ≤ D*D := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hr hr)
  calc
    r*r*(4*(n*n*a)) = 4*(n*n)*(r*r)*a := by ac_rfl
    _ ≤ _ := h
    _ = _ := by ac_rfl

theorem arithmetic {x y u w c:ℕ}
    (hx:D≤n*x) (hy:D≤n*y) (hxy:x*y≤u+w+K*c)
    (hu:4*(n*n*u)≤D*D) (hw:4*(n*n*w)≤D*D) :
    D^2 ≤ 2*(n*n)*K*c := by
  have h : D*D ≤ n*n*u + n*n*w + n*n*(K*c) := calc
    D*D ≤ (n*x)*(n*y) := Nat.mul_le_mul hx hy
    _ = n*n*(x*y) := by ac_rfl
    _ ≤ n*n*(u+w+K*c) := Nat.mul_le_mul_left _ hxy
    _ = _ := by rw [Nat.mul_add,Nat.mul_add]
  rw [Nat.pow_two,show 2*(n*n)*K*c=2*(n*n*(K*c)) by ac_rfl]
  omega

/-- A single pair of integer constants works for *all* colorings and
all sufficiently large windows, separately for each density threshold. -/
theorem robust (C:Core ν L M q) (h:Across d ν) (hd:1024≤d)
    (hp:localM ν M u p) (hg:Rare ν (gap ν M)) (hb:∀m,Rare ν (busy ν m)) (e:ℕ) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop, ∀χ:Ref→Prop,
      D≤e*((carriers ν (localL ν L M u) D).filter χ).card →
      D≤e*((carriers ν (localL ν L M u) D).filter fun x => ¬χ x).card →
      D^2≤k*(colored ν (localL ν L M u) (localM ν M u) (scale d*D) χ).card := by
  let n := 2*(e+2*d*q)
  let r := 12*d
  have hr : 0<r := by dsimp [r];omega
  obtain ⟨m,hm⟩ := hg (4*(n*n)*(r*r))
  obtain ⟨K,hK⟩ := hb m (4*(n*n)*(r*r))
  have C' := local_core C u
  refine ⟨2*(n*n)*K,?_⟩
  filter_upwards [C'.roles hd hp .A,C'.roles hd hp .B,eventually_ge_atTop (m+2)]
    with D hA hB hD χ hx hy
  obtain ⟨X,Y,hc,hX,hY⟩ := contrasts hA hB C.lim hx hy
  have hR : 1≤r*D := Nat.mul_pos hr (by omega)
  exact arithmetic hX hY (count C h hD hc K)
    (scale_estimate hr (hm (r*D) hR)) (scale_estimate hr (hK (r*D) hR))

theorem density (C:Core ν L M q) (h:Across d ν) (hd:1024≤d)
    (hp:localM ν M u p) (hg:Rare ν (gap ν M)) (hb:∀m,Rare ν (busy ν m)) :
    ∃k:ℕ,∀ᶠ D:ℕ in atTop,
      D^2≤k*(inner ν (localL ν L M u) (localM ν M u) (scale d*D)).card := by
  have C' := local_core C u
  obtain ⟨k,hk⟩ := robust C h hd hp hg hb (2*d*q)
  refine ⟨k,?_⟩
  filter_upwards [C'.roles hd hp .A,C'.roles hd hp .B,hk] with D hA hB hD
  have hT : D≤2*d*q*((carriers ν (localL ν L M u) D).filter fun x => ¬role ν x .A).card := by
    apply hB.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hb'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,fun hh => by cases C.lim.role_unique hh hb'⟩
  exact (hD (fun x => role ν x .A) hA hT).trans
    (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))

end
end CapRobust101

