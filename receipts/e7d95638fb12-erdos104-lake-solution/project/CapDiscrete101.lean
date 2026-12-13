import CapCompatible101
/-!
# Balancing with an arbitrary integral scaling of a discrete place

At a nontrivial integer place, find the least positive attained order.
The integral unit gap in the residue test is then automatically the full
minimal step.  No normalization or extension of the place is required.
-/
namespace CapLattice101
open CapVal101 Matrix
noncomputable section
open Classical
variable {F ι α : Type} [Field F] [Fintype ι]
  {v:Place F} {x y f:ι→F} {a b π:F} {m n:ℤ} {X:α→ι→F}
  {R S T:Matrix ι ι F} {A:Finset α} {u:α} {j:ι}

def MinimalStep (v:Place F) (π:F) :=
  π≠0 ∧ 0<v.ord π ∧ ∀a:F,a≠0 → 0<v.ord a → v.ord π≤v.ord a

theorem minimal_step (h:∃a:F,a≠0 ∧ 0<v.ord a) : ∃π,MinimalStep v π := by
  let P := fun m:ℤ => 0<m ∧ ∃a:F,a≠0 ∧ v.ord a=m
  obtain ⟨a,ha,hp⟩ := h
  obtain ⟨m,⟨hm,π,hπ,he⟩,hle⟩ := Int.exists_least_of_bdd (P:=P)
    ⟨0,fun _ h => h.1.le⟩ ⟨v.ord a,hp,a,ha,rfl⟩
  subst m
  exact ⟨π,hπ,hm,fun x hx hpos => hle _ ⟨hpos,x,hx,rfl⟩⟩

theorem MinimalStep.lift (h:MinimalStep v π) (hx:x≠0)
    (ha:At v a (height v x+1)) : At v a (height v x+v.ord π) := by
  by_cases hz:a=0
  · exact .inl hz
  obtain ⟨i,hi,he⟩ := height_hit v hx
  have hu := ha.resolve_left hz
  have hn := mul_ne_zero hz (inv_ne_zero hi)
  have ho : v.ord (a*(x i)⁻¹)=v.ord a+-height v x := by
    rw [v.prod _ _ hz (inv_ne_zero hi),ord_inv v hi,he]
  have hh := h.2.2 _ hn (by omega)
  exact .inr (by omega)

variable [DecidableEq ι]

theorem step_order (h:MinimalStep v π) (hj:f j≠0) (he:v.ord (f j)=0) :
    (squeeze π f j).det≠0 ∧
      v.ord (squeeze π f j).det = ((Fintype.card ι:ℤ)-1)*v.ord π := by
  rw [det_squeeze]
  have hr : 1≤Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  refine ⟨mul_ne_zero (pow_ne_zero _ h.1) hj,?_⟩
  rw [v.prod _ _ (pow_ne_zero _ h.1) hj,ord_pow v h.1,he,Nat.cast_sub hr]
  simp

theorem step_height (h:MinimalStep v π)
    (hf:primitive v f) (hj:f j≠0) (he:v.ord (f j)=0) (hx:x≠0) :
    height v x + (if At v (f ⬝ᵥ x) (height v x+1) then 1 else 0)*v.ord π ≤
      height v (squeeze π f j *ᵥ x) := by
  apply height_ge (mulVec_nz (step_order h hj he).1 hx)
  intro i
  rw [squeeze,←mulVec_mulVec,mulVec_diagonal,updateRow_mulVec,one_mulVec]
  by_cases hi:i=j
  · subst i
    rw [if_pos rfl,one_mul,Function.update_self]
    split
    · rw [one_mul]
      exact h.lift hx (by assumption)
    simpa using primitive_dot hf x
  rw [if_neg hi,Function.update_of_ne hi]
  have hπ' : At v π (v.ord π) := .inr (le_refl _)
  apply (hπ'.mul (height_at v x i)).lower
  have hp:=h.2.1
  split <;> simp only [one_mul,zero_mul] <;> omega

theorem step_sum (h:MinimalStep v π)
    (hf:primitive v f) (hj:f j≠0) (he:v.ord (f j)=0) (hT:T.det≠0)
    (hn:∀a∈A,X a≠0) :
    (∑a∈A,height v (act T X a)) + ((A.filter (inside v (act T X) f)).card:ℤ)*v.ord π
      ≤ (∑a∈A,height v (act (squeeze π f j*T) X a)) := by
  rw [←Finset.sum_boole (R:=ℤ),Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha
  rw [act_mul]
  exact step_height h hf hj he (mulVec_nz hT (hn a ha))

theorem step_arithmetic {s t z k:ℤ} {r n a b:ℕ} (hk:0<k)
    (hs:s+(a:ℤ)*k≤t)
    (h:(r:ℤ)*t-n*(((r:ℤ)-1)*k+z)≤(r:ℤ)*s-n*z) (he:a+b=n) : n≤r*b := by
  have h' := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg r)
  have he' : (a:ℤ)+b=n := by rw [←Nat.cast_add,he]
  have h'' := congrArg (fun x:ℤ => (r:ℤ)*x*k) he'
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul,←Int.mul_le_mul_iff_of_pos_right hk]
  linarith only [h,h',h'']

theorem discrete_optimum (hπ:MinimalStep v π)
    (hn:∀a∈A,X a≠0) (hT:T.det≠0)
    (h:∀U:Matrix ι ι F,U.det≠0 → objective v X A U≤objective v X A T) :
    Balanced v (act T X) A := by
  intro f hf
  obtain ⟨j,hj,he⟩ := hf.2
  obtain ⟨hnz,ho⟩ := step_order hπ hj he
  have h' := h (squeeze π f j*T) (by rw [Matrix.det_mul];exact mul_ne_zero hnz hT)
  rw [objective,objective,Matrix.det_mul,v.prod _ _ hnz hT,ho] at h'
  exact step_arithmetic hπ.2.1 (step_sum hπ hf hj he hT hn) h'
    (Finset.card_filter_add_card_filter_not (inside v (act T X) f))

/-- Common balancing over a nontrivial discrete valuation, even when its
order map has image a proper subgroup of the integers. -/
theorem discrete_balance [Nonempty ι] (hp:∃a:F,a≠0 ∧ 0<v.ord a) (hA:A.Nonempty)
    (hn:∀a∈A,X a≠0) (hs:Spanning X A) :
    ∃T:Matrix ι ι F,T.det≠0 ∧ Balanced v (act T X) A := by
  obtain ⟨π,hπ⟩ := minimal_step hp
  obtain ⟨T,hT,ho⟩ := optimum v hA hn hs
  exact ⟨T,hT,discrete_optimum hπ hn hT ho⟩

end
end CapLattice101
