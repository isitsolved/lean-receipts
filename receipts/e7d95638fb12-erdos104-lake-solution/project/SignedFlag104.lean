import SignedLocal104
import SignedDom104

/-! Construct a primary label cheaply by the genuine design expansion
inequality. No ordering on the labels and no largest-class selector are needed. -/
namespace Erdos104.Anchor.Frame
open A0 A1 CapScaleVal101 Finset Erdos104Valuation
open scoped Classical
noncomputable section

variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

def flag (key:d.Site→Name V) (t:d.Site) (i:α) :=
  D3.bit (d.major t (.inl i) ≠ key t)

def loss (t:d.Site) (a:Name V) :=
  V.filter fun i=>d.major t (.inl i)≠a

def share (t:d.Site) := freq (functionPlaces d.K) d.m d.p d.c A s t

def charge (t:d.Site) (e:E) : ℝ :=
  ∑ i∈s e,D3.bit (nonprimary (functionPlaces d.K) d.m d.p d.c t ⟨e,i⟩)

def fine (γ:ℝ) := 3*(15*γ+12)/γ^2

theorem fine_pos (g:0<γ) : 0<fine γ := by unfold fine;positivity

theorem real_flag (key:d.Site→Name V) (t:d.Site) (i:α) :
    d.flag key t i=0 ∨ d.flag key t i=1 := by
  unfold flag D3.bit
  split <;> simp

theorem common (key:d.Site→Name V) (t:d.Site) {i j:α}
    (a:d.flag key t i=0) (b:d.flag key t j=0) :
    d.left t (.inl i)=d.left t (.inl j) ∨ d.right t (.inl i)=d.right t (.inl j) := by
  have same (k:α) (h:d.flag key t k=0) : d.major t (.inl k)=key t := by
    by_contra n
    simp [flag,D3.bit,n] at h
  have q:=(same i a).trans (same j b).symm
  unfold major at q
  split at q
  · exact .inr q
  exact .inl q

theorem charge_pos (t:d.Site) (e:E) : 0≤d.charge t e :=
  sum_nonneg fun _ _=>G1.pos _

theorem charge_osc (t:d.Site) {e:E} (he:e∈A) (a:Name V) {i j:α}
    (iv:i∈V) (jv:j∈V) (x:i∈s e) (y:j∈s e) :
    |D3.bit (d.major t (.inl i)≠a) - D3.bit (d.major t (.inl j)≠a)| ≤ d.charge t e := by
  have cap (v:α) (hv:v∈V) (h:v∈s e)
      (u:d.major t (.inl v)≠d.major t (.inr e)) : 1≤d.charge t e := by
    obtain ⟨q,b⟩:=d.incidence_names t he hv h
    have c:=b.mp (by_contradiction fun k=>u (q.mpr k))
    unfold charge
    exact le_trans (le_of_eq (show (1:ℝ)=D3.bit
      (nonprimary (functionPlaces d.K) d.m d.p d.c t ⟨e,v⟩) from (if_pos c).symm))
      (single_le_sum (f:=fun i=>D3.bit (nonprimary (functionPlaces d.K) d.m d.p d.c t ⟨e,i⟩))
        (fun _ _=>G1.pos _) h)
  have base : |D3.bit (d.major t (.inl i)≠a) - D3.bit (d.major t (.inl j)≠a)| ≤ 1 := by
    unfold D3.bit
    split_ifs <;> norm_num
  by_cases u:d.major t (.inl i)=d.major t (.inr e)
  · by_cases v:d.major t (.inl j)=d.major t (.inr e)
    · rw [u,v,sub_self,abs_zero]
      exact d.charge_pos t e
    exact base.trans (cap j jv y v)
  exact base.trans (cap i iv x u)

variable [DecidableEq α] (D:Design A s V γ)
include D

theorem charge_eq (t:d.Site) :
    ∑ e∈A,d.charge t e=3*(A.card:ℝ)*d.share t := by
  let g:=nonprimary (functionPlaces d.K) d.m d.p d.c t
  have e:((use A s).card:ℝ)=3*A.card:=by exact_mod_cast D.use_size
  have p:0<(A.card:ℝ):=by exact_mod_cast card_pos.mpr D.links
  unfold share freq
  rw [e,mul_div_cancel₀ _ (by positivity : (3:ℝ)*A.card≠0)]
  change _=(((use A s).filter g).card:ℝ)
  calc
    _ = ∑ j∈use A s, D3.bit (g j) := by rw [use,sum_sigma];rfl
    _ = _ := by unfold D3.bit;rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem affordable (small:(A.card:ℝ)≤(V.card:ℝ)^2) :
    ∃key:d.Site→Name V,∀ t,((d.loss t (key t)).card:ℝ) ≤ fine γ * V.card * d.share t := by
  choose x hx cheap using fun t=>D.cheap (d.charge t)
  let key:=fun t=>d.major t (.inl (x t))
  refine ⟨key,?_⟩
  intro t
  have u:=D.smallMean (hx t) (d.flag key t) (fun e _=>d.charge_pos t e) (cheap t)
    (by simp [flag,key,D3.bit]) (fun e he i hi j hj=>d.charge_osc t he _
      (D.ground _ he hi) (D.ground _ he hj) hi hj)
  have l:(∑i∈V,d.flag key t i)=((d.loss t (key t)).card:ℝ):=by
    calc
      _ = ∑ _i ∈ d.loss t (key t), (1 : ℝ) := by
        rw [loss, sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases a : d.major t (.inl i) = key t <;> simp [flag, D3.bit, a]
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [l,d.charge_eq D t] at u
  have pos:=D.pos
  have n:=D.size
  have b:0≤d.share t:=(d.med.range D t).1
  apply le_of_mul_le_mul_left _ (show 0<γ^2*V.card by positivity)
  calc
    _ ≤ _ := u
    _ ≤ (15*γ+12)*(3*(V.card:ℝ)^2*d.share t) := by gcongr
    _ = _ := by unfold fine;field_simp

end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.affordable
#print axioms Erdos104.Anchor.Frame.common
