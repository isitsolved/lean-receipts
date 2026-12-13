import CapGapRadii101

namespace CapProbeWeight101
open CapGapRadii101 CapRootGap101 Polynomial Finset
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {d:ℕ} {u v g:ℝ} {i j:Idx d} {c:Coeff d}

def val (c:Coeff d) (x y:ℂ) := ∑ j, ∑ i,c i j*x^i.val*y^j.val
def poly (a:Idx d→ℂ) : Polynomial ℂ := ∑ i,monomial i.val (a i)
def col (c:Coeff d) (x:ℂ) (j:Idx d) := ∑ i,c i j*x^i.val
def slice (c:Coeff d) (x:ℂ) := poly (col c x)

theorem coeff (a:Idx d→ℂ) (i:Idx d) : (poly a).coeff i.val=a i := by
  rw [poly,finsetSum_coeff]
  simp [coeff_monomial,Fin.val_inj]
theorem degree (a:Idx d→ℂ) : (poly a).natDegree≤d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
theorem eval (c:Coeff d) (x y:ℂ) : (slice c x).eval y = val c x y := by
  simp [slice,poly,col,eval_finsetSum,eval_monomial,val]
def flip (c:Coeff d) : Coeff d := fun i j=>c j i
theorem swapped (c:Coeff d) (x y:ℂ) : val (flip c) y x=val c x y := by
  unfold val flip
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring
theorem dominant {ι:Type} [Fintype ι] (f:ι→ℂ) (j:ι)
    (hg:1≤g) (hc:2*(Fintype.card ι:ℝ)≤g) (h:∀i,i≠j→g*‖f i‖≤‖f j‖) :
    ‖∑ i,f i‖≤2*‖f j‖ ∧ ∀i, ‖f i‖≤2*‖∑ i,f i‖ := by
  let U:Finset ι:=univ.erase j
  have hp:0<g:=by linarith
  have eq: (∑ i,f i)=f j+∑ i∈U,f i:=(add_sum_erase _ _ (mem_univ _)).symm
  have hs:g*‖∑ i∈U,f i‖ ≤ (Fintype.card ι:ℝ)*‖f j‖:=calc
    _ ≤ g*∑i∈U,‖f i‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp.le
    _ = ∑i∈U,g*‖f i‖:=mul_sum ..
    _ ≤ ∑_i∈U,‖f j‖:=sum_le_sum (fun _ hi=>h _ (mem_erase.mp hi).1)
    _ ≤ ∑_i:ι,‖f j‖:=sum_le_univ_sum_of_nonneg (fun _=>norm_nonneg _)
    _ = _:=by simp
  have short:2*‖∑ i∈U,f i‖≤‖f j‖:=by
    apply le_of_mul_le_mul_left _ hp
    have t:=mul_le_mul_of_nonneg_right hc (norm_nonneg (f j))
    linarith only [t,hs]
  have lo:‖f j‖≤‖∑i,f i‖+‖∑i∈U,f i‖:=by
    have t:=norm_sub_le (∑i,f i) (∑i∈U,f i)
    rwa [show (∑i,f i)-(∑i∈U,f i)=f j by rw [eq,add_sub_cancel_right]] at t
  constructor
  · rw [eq]
    have t:=norm_add_le (f j) (∑i∈U,f i)
    linarith only [t,short,norm_nonneg (f j)]
  intro i
  have t:‖f i‖≤‖f j‖:=by
    by_cases hj:i=j
    · rw [hj]
    exact (le_mul_of_one_le_left (norm_nonneg _) hg).trans (h _ hj)
  linarith only [t,lo,short]
def mass (c:Coeff d) (u v:ℝ) (i j:Idx d) := ‖c i j‖*u^i.val*v^j.val
def Corner (c:Coeff d) (g u v:ℝ) (i j:Idx d) :=
  0<mass c u v i j ∧ ∀k l,k≠i ∨ l≠j → g*mass c u v k l ≤ mass c u v i j

theorem column (hu:0<u) (hv:0<v) (hg:1<g) (hd:2*((d:ℝ)+1)≤g)
    (chief:∀k:Idx d,k≠i→g*(‖c k j‖*u^k.val)≤‖c i j‖*u^i.val) :
    w (slice c u) v j.val ≤ 2*mass c u v i j ∧
     ∀ l,mass c u v l j ≤ 2*w (slice c u) v j.val := by
  have bound:=dominant (fun k:Idx d=>c k j*(u:ℂ)^k.val) i hg.le
    (by simpa [Idx] using hd) (fun k hn=>by simpa only [norm_mul,norm_pow,Complex.norm_of_nonneg hu.le] using chief k hn)
  simp only [norm_mul,norm_pow,Complex.norm_of_nonneg hu.le] at bound
  simp only [w,slice,coeff,mass,col]
  constructor
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right bound.1 (by positivity)
  intro l
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (bound.2 l) (by positivity)

theorem win (hu:0<u) (hv:0<v) (hg:1<g) (hd:2*((d:ℝ)+1)≤g)
    (peak:Peak c g u) (chief:∀k:Idx d,k≠i→g*(‖c k j‖*u^k.val)≤‖c i j‖*u^i.val)
    (h:top (slice c u) v (4*g) j.val) : Corner c g u v i j := by
  have main:=(column hu hv hg hd chief).1
  refine ⟨by linarith only [main,h.1],?_⟩
  intro k l ne
  by_cases eq:l=j
  · subst l
    unfold mass
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (chief _ (ne.resolve_right (not_not.mpr rfl))) (by positivity)
  obtain ⟨_,z⟩:=peak l
  have h₁:=(column hu hv hg hd z).2 k
  have h₂:=h.2 l.val (by exact fun he=>eq (Fin.ext he))
  have h₃:=mul_le_mul_of_nonneg_left h₁ (show 0≤g by linarith only [hg])
  linarith only [main,h₂,h₃]

theorem Corner.unique {k l:Idx d} (h:Corner c g u v i j) (hg:1<g)
    (h':Corner c g u v k l) : i=k ∧ j=l := by
  by_contra! ne
  have left:=h.2 k l (by grind)
  have right:=h'.2 i j (by grind)
  have x:=lt_mul_of_one_lt_left h.1 hg
  have y:=lt_mul_of_one_lt_left h'.1 hg
  linarith only [left,right,x,y]

theorem Corner.flip (h:Corner c g u v i j) : Corner (CapProbeWeight101.flip c) g v u j i := by
  have eq (k l):mass (CapProbeWeight101.flip c) v u l k = mass c u v k l := by
    unfold mass CapProbeWeight101.flip;ring
  refine ⟨by rw [eq];exact h.1,?_⟩
  intro l k ne
  rw [eq,eq]
  exact h.2 k l ne.symm
theorem transfer {a b x y:ℝ} (hg:1<g) (h:Corner c g a b i j)
    (ha:0<a) (hb:0<b) (hx:0<x) (hy:0<y) (k l:Idx d) (ne:k≠i ∨ l≠j)
    (ex:x^k.val*a^i.val≤a^k.val*x^i.val)
    (ey:y^l.val*b^j.val≤b^l.val*y^j.val) :
    g*mass c x y k l ≤ mass c x y i j := by
  have pos:0<g:=by linarith only [hg]
  have z:=mul_le_mul_of_nonneg_left
    (mul_le_mul ex ey (by positivity) (by positivity))
    (show 0≤g*‖c k l‖ by positivity)
  apply le_of_mul_le_mul_right _
    (show 0<a^i.val*b^j.val by positivity)
  calc
    _ = g*‖c k l‖*(x^k.val*a^i.val*(y^l.val*b^j.val)) := by unfold mass;ring
    _ ≤ _ := z
    _ = g*mass c a b k l*(x^i.val*y^j.val) := by unfold mass;ring
    _ ≤ mass c a b i j*(x^i.val*y^j.val) :=
      mul_le_mul_of_nonneg_right (h.2 k l ne) (by positivity)
    _ = _ := by unfold mass;ring

theorem tilts {x y:ℝ} (hx:0<x) (hy:x≤y) {i k:ℕ} (hi:i≤k) :
    x^k*y^i≤y^k*x^i:= by
  have hy':0<y:=hx.trans_le hy
  rw [show k=i+(k-i) by omega,pow_add,pow_add]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx.le hy (k-i)) (show 0≤x^i*y^i by positivity)

theorem ends {a b x:ℝ} (ha:0<a) (hx:a≤x) (hb:x≤b) (i k:ℕ) :
    ∃u:ℝ,(u=a ∨ u=b) ∧ 0<u ∧ x^k*u^i≤u^k*x^i := by
  rcases le_total i k with h|h
  · exact ⟨b,.inr rfl,(ha.trans_le hx).trans_le hb,tilts (ha.trans_le hx) hb h⟩
  exact ⟨a,.inl rfl,ha,by simpa only [mul_comm] using tilts ha hx h⟩

theorem interior {a b r s x y:ℝ} (hg:1<g) (ha:0<a) (hb:0<b)
    (h₁:a≤x) (h₂:x≤r) (h₃:b≤y) (h₄:y≤s)
    (h:∀u v:ℝ,(u=a ∨ u=r)→(v=b ∨ v=s)→Corner c g u v i j) : Corner c g x y i j := by
  have hx:=ha.trans_le h₁
  have hy:=hb.trans_le h₃
  constructor
  · have hc:0<‖c i j‖:=by
      have h₀:=(h a b (.inl rfl) (.inl rfl)).1
      by_contra! hneg
      have he:‖c i j‖=0:=le_antisymm hneg (norm_nonneg _)
      simp [mass,he] at h₀
    unfold mass;positivity
  intro k l ne
  obtain ⟨u,hu,hu',tu⟩:=ends ha h₁ h₂ i.val k.val
  obtain ⟨v,hv,hv',tv⟩:=ends hb h₃ h₄ j.val l.val
  exact transfer hg (h _ _ hu hv) hu' hv' hx hy k l ne tu tv
theorem nonzero {x y:ℂ} (hg:1<g) (hd:2*((d:ℝ)+1)^2≤g)
    (h:Corner c g ‖x‖ ‖y‖ i j) : val c x y≠0 := by
  let f:=fun a:Idx d×Idx d=>c a.2 a.1*x^a.2.val*y^a.1.val
  have norm (a:Idx d×Idx d):‖f a‖=mass c ‖x‖ ‖y‖ a.2 a.1:=by simp [f,norm_pow,mass]
  have size:2*(Fintype.card (Idx d×Idx d):ℝ)≤g:=by simpa [Idx,pow_two] using hd
  have ok:=dominant f (j,i) hg.le size (by
    rintro ⟨l,k⟩ hne
    rw [norm,norm]
    exact h.2 k l (by grind))
  have eq:(∑a,f a)=val c x y:=by rw [Fintype.sum_prod_type];rfl
  have hu:=ok.2 (j,i)
  intro hz
  rw [eq,hz,norm_zero,mul_zero,norm] at hu
  exact not_lt_of_ge hu h.1
end
end CapProbeWeight101
#print axioms CapProbeWeight101.coeff
#print axioms CapProbeWeight101.degree
#print axioms CapProbeWeight101.eval
#print axioms CapProbeWeight101.dominant
#print axioms CapProbeWeight101.win
#print axioms CapProbeWeight101.Corner.unique
#print axioms CapProbeWeight101.interior
#print axioms CapProbeWeight101.nonzero
