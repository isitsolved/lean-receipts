import CapLattice101
import Mathlib.Data.Int.LeastGreatest
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
/-!
# A finite slope bound for the determinant-normalized height

One upper quantile can replace convex separation and the fractional
basis polytope. Select a basis from that quantile containing a maximizing
point. Its determinant controls the entire height sum.
-/
namespace CapLattice101
open CapVal101 Matrix Module
noncomputable section
open Classical
variable {F ι α : Type} [Field F] [Fintype ι]
  {v:Place F} {x y f:ι→F} {a b:F} {m n:ℤ} {X:α→ι→F}
  {R S T:Matrix ι ι F} {A:Finset α} {u:α}


def columns (X:α→ι→F) (a:ι→α) : Matrix ι ι F :=
  Matrix.of fun j i => X (a i) j

omit [Field F] [Fintype ι] in
theorem columns_col (X:α→ι→F) (a:ι→α) (i:ι) :
    (columns X a).col i = X (a i) := rfl

def Spanning (X:α→ι→F) (A:Finset α) :=
  ∀S:Finset α,S⊆A → A.card≤Fintype.card ι*S.card →
    Submodule.span F (X '' (S : Set α))=⊤

theorem basis_through [DecidableEq ι] (hu:u∈A) (hx:X u≠0)
    (hs:Submodule.span F (X '' (A : Set α))=⊤) :
    ∃a:ι→α,(∀i,a i∈A) ∧ (columns X a).det≠0 ∧ ∃j,X (a j)=X u := by
  have hi : LinearIndepOn F id {X u} := LinearIndepOn.singleton hx
  have hsub : {X u} ⊆ X '' (A : Set α) := Set.singleton_subset_iff.mpr ⟨u,hu,rfl⟩
  let B := Basis.extendLe hi hsub hs.ge
  let C := B.reindex (B.indexEquiv (Pi.basisFun F ι))
  have hC : Set.range C=Set.range B := Basis.range_reindex _ _
  have hout : Set.range C ⊆ X '' (A : Set α) :=
    hC.trans_subset (Basis.extendLe_subset hi hsub hs.ge)
  have hin : X u ∈ Set.range C := by
    rw [hC]
    exact Basis.subset_extendLe hi hsub hs.ge rfl
  have select : ∀i:ι, ∃b∈A,X b=C i := fun i => hout ⟨i,rfl⟩
  choose a ha he using select
  obtain ⟨j,hj⟩ := hin
  refine ⟨a,ha,?_,j,(he j).trans hj⟩
  have hc : (columns X a).col=⇑C := funext he
  apply isUnit_iff_ne_zero.mp
  rw [←Matrix.isUnit_iff_isUnit_det,←Matrix.linearIndependent_cols_iff_isUnit,hc]
  exact C.linearIndependent

theorem at_det [DecidableEq ι] {w:ι→ℤ} (h:∀i j,At v (T i j) (w j)) :
    At v T.det (∑i,w i) := by
  rw [Matrix.det_apply]
  apply at_sum
  intro σ _
  have ht : At v (∏i,T (σ i) i) (∑i,w i) := at_prod fun i _ => h (σ i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
  · simpa only [hσ,one_smul] using ht
  rw [hσ]
  simpa using ht.neg

theorem det_charge [DecidableEq ι] {a:ι→α}
    (hT:T.det≠0) (ha:(columns X a).det≠0) (v:Place F) :
    (∑i,height v (act T X (a i))) ≤ v.ord T.det + v.ord (columns X a).det := by
  have h : ∀i j,At v ((T * columns X a) i j) (height v (act T X (a j))) :=
    fun i j => height_at v (act T X (a j)) i
  have he := at_det h
  rw [Matrix.det_mul] at he
  have hh := he.resolve_left (mul_ne_zero hT ha)
  rwa [v.prod _ _ hT ha] at hh

theorem quantile {r:ℕ} (hr:1≤r) (hA:A.Nonempty) (w:α→ℤ) :
    ∃t:ℤ,A.card ≤ r*(A.filter (fun a => t≤w a)).card ∧
      r*(A.filter (fun a => t+1≤w a)).card < A.card := by
  let P := fun (z:ℤ) => A.card≤r*(A.filter (fun a => z≤w a)).card
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image A w hA
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image A w hA
  have hp : P (w a) := by
    unfold P
    rw [Finset.filter_true_of_mem ha]
    exact Nat.le_mul_of_pos_left _ hr
  have hu : ∀z,P z → z≤w b := by
    intro z hz
    by_contra! h
    have hnone : (A.filter (fun i => z≤w i))=∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi => not_le.mpr (lt_of_le_of_lt (hb i hi) h))
    unfold P at hz
    rw [hnone,Finset.card_empty,mul_zero] at hz
    exact (Nat.not_le.mpr (Finset.card_pos.mpr hA)) hz
  obtain ⟨t,ht,hmax⟩ := Int.exists_greatest_of_bdd ⟨w b,hu⟩ ⟨w a,hp⟩
  exact ⟨t,ht,lt_of_not_ge (fun h => by have := hmax (t+1) h;omega)⟩

theorem quantile_sum {r:ℕ} {t:ℤ} {w:α→ℤ}
    (hm:∀a∈A,w a≤m) (ht:t≤m)
    (hh:r*(A.filter (fun a => t+1≤w a)).card≤A.card) :
    (r:ℤ)*(∑a∈A,w a) ≤ A.card*((r:ℤ)*t+(m-t)) := by
  let H := A.filter (fun a => t+1≤w a)
  have hs : (∑a∈A,w a) ≤ (A.card:ℤ)*t + (H.card:ℤ)*(m-t) := by
    calc
      _ ≤ ∑a∈A, (t + if t+1≤w a then m-t else 0) := by
        apply Finset.sum_le_sum
        intro a ha
        have := hm a ha
        split <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const]
        simp only [nsmul_eq_mul]
        rfl
  have hx : (r:ℤ)*(H.card:ℤ)≤A.card := by
    rw [←Nat.cast_mul]
    exact Int.ofNat_le.mpr hh
  calc
    _ ≤ (r:ℤ)*(A.card*t + (H.card:ℤ)*(m-t)) :=
      mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg _)
    _ = A.card*((r:ℤ)*t) + (r*H.card:ℤ)*(m-t) := by ring
    _ ≤ A.card*((r:ℤ)*t) + A.card*(m-t) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hx (by omega : 0≤m-t)) _
    _ = _ := by rw [mul_add]

theorem through_sum [DecidableEq ι] {h:ι→ℤ} {t:ℤ} {j:ι}
    (hl:∀i,t≤h i) (he:h j=m) :
    (Fintype.card ι:ℤ)*t+(m-t) ≤ ∑i,h i := by
  calc
    _ = ∑i:ι, (t + if j=i then m-t else 0) := by
      rw [Finset.sum_add_distrib,Finset.sum_const]
      simp only [nsmul_eq_mul,Finset.card_univ,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split
      · subst i;omega
      have := hl i
      omega

variable [DecidableEq ι]

/-- The integer objective increases when too many residues are
concentrated in one primitive hyperplane. -/
def objective (v:Place F) (X:α→ι→F) (A:Finset α) (T:Matrix ι ι F) : ℤ :=
  (Fintype.card ι:ℤ)*(∑a∈A,height v (act T X a)) - (A.card:ℤ)*v.ord T.det

theorem bounded [Nonempty ι] (v:Place F)
    (hA:A.Nonempty) (hn:∀a∈A,X a≠0) (hs:Spanning X A) :
    ∃C:ℤ,∀T:Matrix ι ι F,T.det≠0 → objective v X A T≤C := by
  obtain ⟨u,hu⟩ := hA
  have hA : A.Nonempty := ⟨u,hu⟩
  let bs := Fintype.piFinset (fun _:ι => A)
  have hbs : bs.Nonempty := ⟨fun _ => u,Fintype.mem_piFinset.mpr (fun _ => hu)⟩
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image bs (fun a => v.ord (columns X a).det) hbs
  refine ⟨(A.card:ℤ)*v.ord (columns X b).det,?_⟩
  intro T ht
  let w := fun a => height v (act T X a)
  let r := Fintype.card ι
  obtain ⟨t,h₀,h₁⟩ := quantile (r:=r) Fintype.card_pos hA w
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image A w hA
  let H := A.filter (fun a => t≤w a)
  have hpos : 0<H.card := by
    by_contra! h
    have he : (A.filter (fun a => t≤w a)).card=0 := Nat.eq_zero_of_le_zero h
    rw [he,mul_zero] at h₀
    exact (Nat.not_le.mpr (Finset.card_pos.mpr hA)) h₀
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
  have hy' := Finset.mem_filter.mp hy
  have htm := hy'.2.trans (hm y hy'.1)
  have hx' : x∈H := Finset.mem_filter.mpr ⟨hx,htm⟩
  have hspan := hs H (Finset.filter_subset _ _) h₀
  obtain ⟨a,ha,ha',j,hj⟩ := basis_through hx' (hn x hx) hspan
  have hj' : w (a j) = w x := by unfold w act;rw [hj]
  have ho := through_sum (h:=fun i => w (a i))
    (fun i => (Finset.mem_filter.mp (ha i)).2) hj'
  have hc := det_charge ht ha' v
  have hmax := hb a (Fintype.mem_piFinset.mpr (fun i => (Finset.mem_filter.mp (ha i)).1))
  have hw : (r:ℤ)*t+(w x-t) ≤ v.ord T.det+v.ord (columns X b).det :=
    ho.trans (hc.trans (add_le_add_right hmax _))
  have h := (quantile_sum hm htm h₁.le).trans
    (mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg _))
  rw [objective,sub_le_iff_le_add,add_comm _ ((A.card:ℤ)*_),←mul_add]
  exact h

theorem optimum [Nonempty ι] (v:Place F)
    (hA:A.Nonempty) (hn:∀a∈A,X a≠0) (hs:Spanning X A) :
    ∃T:Matrix ι ι F,T.det≠0 ∧
      ∀U:Matrix ι ι F,U.det≠0 → objective v X A U≤objective v X A T := by
  obtain ⟨C,hC⟩ := bounded v hA hn hs
  let P := fun z:ℤ => ∃T:Matrix ι ι F,T.det≠0 ∧ z=objective v X A T
  have hu : ∀z,P z → z≤C := by
    rintro _ ⟨T,hT,rfl⟩
    exact hC T hT
  have he : ∃z,P z := ⟨_,1,by simp,rfl⟩
  obtain ⟨z,⟨T,hT,rfl⟩,hm⟩ := Int.exists_greatest_of_bdd ⟨C,hu⟩ he
  exact ⟨T,hT,fun U hU => hm _ ⟨U,hU,rfl⟩⟩

end
end CapLattice101

