import PoseActive104
import D2Original104

/-! Transfer record bills and the true P-star degree without first deleting
unfavorable rows. -/
namespace Erdos104.Anchor
open Finset Erdos104C4.FourEdge
open Erdos104C4.Link (Seats)
open scoped Classical
noncomputable section

variable {X Y Z α E : Type} {H:X→Y→Z→Prop}
    {V:Finset α} {A:Finset E} {s:E→Finset α}
    {γ:ℝ} {l:Seats V A s H}

def Complete (l:Seats V A s H) :=
  ∀e∈A, ∃x y z,H x y z ∧ l.c x y z=e

theorem Separate.exact_star [DecidableEq α] (a:Separate l) (cover:Complete l)
    {Vq:Finset Y} {Wr:Finset Z}
    (full:∀x y z,H x y z → y∈Vq ∧ z∈Wr) (x:X) :
    (edges H x Vq Wr).card = (A0.star A s (l.p x)).card := by
  refine card_bij (fun j _=>l.c x j.1 j.2) ?_ ?_ ?_
  · intro j hj
    have m: H x j.1 j.2 := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨l.edge _ _ _ m,(members l m).1⟩
  · intro i hi j hj eq
    have e:=a.unique (mem_filter.mp hi).2 (mem_filter.mp hj).2 eq
    exact Prod.ext e.2.1 e.2.2
  intro e he
  obtain ⟨t,b⟩:=mem_filter.mp he
  obtain ⟨x',y,z,h,k⟩:=cover e t
  rw [←k] at b
  have xeq:=a.p (((l.labels _ _ _ h _).mp b).resolve_right
    (fun c=>c.elim (a.pq _ _) (a.pr _ _)))
  subst x'
  exact ⟨(y,z),mem_filter.mpr ⟨mem_product.mpr (full _ _ _ h),h⟩,k⟩

theorem Separate.minimum [DecidableEq α] (a:Separate l) (cover:Complete l)
    (D:A0.Design A s V γ) {Vq:Finset Y} {Wr:Finset Z}
    (full:∀x y z,H x y z → y∈Vq ∧ z∈Wr) (x:X) :
    γ*(V.card:ℝ) ≤ (edges H x Vq Wr).card := by
  rw [a.exact_star cover full]
  exact D.dense _ (l.vertP x)

theorem Separate.minimum_all [DecidableEq α] [Fintype Y] [Fintype Z]
    (a:Separate l) (cover:Complete l) (D:A0.Design A s V γ) (x:X) :
    γ*(V.card:ℝ) ≤ (edges H x univ univ).card :=
  a.minimum cover D (fun _ _ _ _=>⟨mem_univ _,mem_univ _⟩) x

theorem Separate.bill_eq (a:Separate l) (cover:Complete l)
    {Up:Finset X} {Vq:Finset Y} {Wr:Finset Z}
    (full:∀x y z,H x y z → x∈Up ∧ y∈Vq ∧ z∈Wr)
    {M:Type*} [AddCommMonoid M] (b:E→M) :
    (∑x∈Up,∑j∈edges H x Vq Wr,b (l.c x j.1 j.2)) = ∑e∈A,b e := by
  rw [sum_sigma' Up (fun x=>edges H x Vq Wr)]
  refine sum_bij (fun t _=>l.c t.1 t.2.1 t.2.2) ?_ ?_ ?_ (fun _ _=>rfl)
  · intro t ht
    exact l.edge _ _ _ (mem_filter.mp (mem_sigma.mp ht).2).2
  · rintro ⟨x,y,z⟩ hx ⟨x',y',z'⟩ hx' eq
    have d:H x y z:=(mem_filter.mp (mem_sigma.mp hx).2).2
    have e:H x' y' z':=(mem_filter.mp (mem_sigma.mp hx').2).2
    obtain ⟨s,t,u⟩:=a.unique d e eq
    subst x'
    subst y'
    subst z'
    rfl
  intro e he
  obtain ⟨x,y,z,h,b⟩:=cover e he
  obtain ⟨p,q,r⟩:=full _ _ _ h
  exact ⟨⟨x,y,z⟩,mem_sigma.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨q,r⟩,h⟩⟩,b⟩

theorem design_mass [DecidableEq α] (D:A0.Design A s V γ) :
    γ*(V.card:ℝ)^2 ≤ 3*(A.card:ℝ) := by
  have e : (∑i∈V,(A0.star A s i).card)=3*A.card := by
    calc
      _ = ∑i∈V,∑e∈A,if i∈s e then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro i _
        unfold A0.star
        rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
      _ = ∑e∈A,∑i∈V,if i∈s e then (1:ℕ) else 0 := sum_comm
      _ = ∑ _∈A,3 := by
        apply sum_congr rfl
        intro e he
        rw [←sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter,
          inter_eq_right.mpr (D.ground _ he),D.three _ he]
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.mul_comm]
  have v:=sum_le_sum D.dense
  rw [sum_const,nsmul_eq_mul,←Nat.cast_sum,e] at v
  push_cast at v
  linarith only [v]

end
end Erdos104.Anchor
#print axioms Erdos104.Anchor.Separate.minimum
#print axioms Erdos104.Anchor.Separate.bill_eq
#print axioms Erdos104.Anchor.design_mass
