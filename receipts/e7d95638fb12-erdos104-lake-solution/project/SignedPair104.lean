import SignedNames104
import D3Bill104

/-! Conservation and the positive part are separate equalities.
Only the latter is compared to the half-height diameter bill. -/
namespace Erdos104.Anchor.Frame
open A0 A1 CapScaleVal101 CapVal101 Finset Erdos104Valuation D3
open scoped Classical
noncomputable section

private theorem clipped (a b lo hi:ℤ)
    (_ : lo ≤ a) (v:a≤hi) (r:lo≤-b) (_ : -b ≤ hi) :
    ∑ j∈Ico lo hi, D3.bit (j<a ∧ -b≤j) = max ((a:ℝ)+b) 0 := by
  have h:(Ico lo hi).filter (fun j=>j<a ∧ -b≤j)=Ico (-b) a := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  have eq (j : ℤ) : D3.bit (j<a ∧ -b≤j) = if j<a ∧ -b≤j then (1 : ℝ) else 0 := by
    by_cases hj : j<a ∧ -b≤j <;> simp [D3.bit, hj]
  simp_rw [eq]
  rw [←sum_filter,h,sum_const,nsmul_eq_mul,mul_one]
  rcases le_total (-b) a with e|e
  · have q : 0 ≤ (a:ℝ)+b := by exact_mod_cast (show 0≤a+b by omega)
    have z:=congrArg (fun t:ℤ=>(t:ℝ)) (Int.card_Ico_of_le (-b) a e)
    push_cast at z
    rw [max_eq_left q,z]
    ring
  have q : (a:ℝ)+b ≤ 0 := by exact_mod_cast (show a+b≤0 by omega)
  rw [max_eq_right q,Ico_eq_empty_of_le e,card_empty,Nat.cast_zero]

variable {α E : Type} {V:Finset α} {A:Finset E} {s:E→Finset α}
  {P:α→ℂ × ℂ} {C:E→ℂ × ℂ} {k h:ℕ} {γ:ℝ}
  (d:Frame V A s P C k h γ)

def pair (t:d.Site) (i j:α) : ℝ :=
  D3.edge (d.major t (.inl i)) (d.major t (.inl j))
    (d.minorLabel t (.inl i)) (d.minorLabel t (.inl j))

theorem pair_cell (t:d.Site) {i j:α} (iV:i∈V) (jV:j∈V) (ne:i≠j) :
    d.pair t i j = (score (d.a i j t.1) (d.b i j t.1) t.2:ℝ) ∧
    (d.active t i j ↔ t.2<d.a i j t.1 ∧ -d.b i j t.1≤t.2) := by
  obtain ⟨x,y⟩:=d.separate iV jV ne
  obtain ⟨l,r⟩:=d.pair_raw t iV j
  rw [or_iff_right x] at l
  rw [or_iff_right y] at r
  have c : d.pair t i j =
      D3.edge (d.left t (.inl i)) (d.left t (.inl j))
        (d.right t (.inl i)) (d.right t (.inl j)) := by
    unfold pair major minorLabel D3.edge
    split <;> ring
  refine ⟨?_,?_⟩
  · rw [c]
    simp only [D3.edge,D3.bit,l,r,score,Int.cast_sub,Int.cast_add,Int.cast_ite,
      Int.cast_one,Int.cast_zero]
  rw [←d.middle t iV j]
  by_cases hj:0≤t.2
  · simp only [major,minorLabel,if_pos hj,l,r,and_comm]
  simp only [major,minorLabel,if_neg hj,l,r]

variable {d} {Z:Finset (Spot d.K)} {lo hi:Spot d.K→ℤ} {i j:α}

theorem Window.zero (w:Window d Z lo hi) (iV:i∈V) (jV:j∈V) (ne:i≠j) :
    ∑ t∈cells Z lo hi, d.pair t i j = 0 := by
  obtain ⟨u,v,_⟩:=w.bill iV jV
  obtain ⟨x,y⟩:=d.separate iV jV ne
  have pr:=functionPrincipal d.K
  have bal : ∑ p∈Z, ((ordAt p).ord (d.dx i j)+(ordAt p).ord (d.dy i j)) = 0 := by
    rw [sum_add_distrib]
    have e : ∑ p∈Z,(ordAt p).ord (d.dx i j)=0 :=
      good_total (pr.outside x) (pr.total x) u
    have f : ∑ p∈Z,(ordAt p).ord (d.dy i j)=0 :=
      good_total (pr.outside y) (pr.total y) v
    rw [e,f,add_zero]
  have z:=Erdos104Valuation.product_formula Z
    (fun p=>(ordAt p).ord (d.dx i j)) (fun p=>(ordAt p).ord (d.dy i j))
    d.m lo hi (fun p hp=>(w.first i iV j jV p hp).1)
    (fun p hp=>(w.second i iV j jV p hp).1)
    (fun p hp=>(w.first i iV j jV p hp).2)
    (fun p hp=>(w.second i iV j jV p hp).2) bal
  have c:=congrArg (fun z:ℤ=>(z:ℝ)) z
  rw [Int.cast_sum,Int.cast_zero] at c
  rw [cells,sum_sigma,←c]
  apply sum_congr rfl
  intro p _
  rw [Int.cast_sum]
  exact sum_congr rfl fun t _=>(d.pair_cell ⟨p,t⟩ iV jV ne).1

theorem Window.both (w:Window d Z lo hi) (iV:i∈V) (jV:j∈V) (ne:i≠j) :
    ∑ t∈cells Z lo hi, D3.bit (d.active t i j) =
      ∑ p∈Z, max (((ordAt p).ord (chord (d.p i) (d.p j))):ℝ) 0 := by
  rw [cells,sum_sigma]
  apply sum_congr rfl
  intro p hp
  obtain ⟨x,y⟩:=d.separate iV jV ne
  obtain ⟨u,v⟩:=w.first i iV j jV p hp
  obtain ⟨r,s₀⟩:=w.second i iV j jV p hp
  have e : (ordAt p).ord (chord (d.p i) (d.p j))=d.a i j p+d.b i j p := by
    change (ordAt p).ord (d.dx i j * d.dy i j)=_
    rw [(ordAt p).prod _ _ x y,a,b]
    ring
  rw [e,Int.cast_add,←clipped _ _ _ _ u v r s₀]
  exact sum_congr rfl fun t _=>congrArg D3.bit (propext (d.pair_cell ⟨p,t⟩ iV jV ne).2)

end
end Erdos104.Anchor.Frame
#print axioms Erdos104.Anchor.Frame.Window.zero
#print axioms Erdos104.Anchor.Frame.Window.both
