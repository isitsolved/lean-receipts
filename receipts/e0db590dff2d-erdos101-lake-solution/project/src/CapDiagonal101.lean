import Mathlib.Data.Finsupp.Encodable
import CapRealify101
import CapGuarded101

/-!
# Keeping the complex affine chart through diagonal thinning

Labels refer to the actual position identities, even if the choice of the physical
chart permutes the positions. Fixed-ratio slices are isolated as an explicit
finite additive input.
-/
namespace CapDiagonal101
open Classical CapPeriphery101 CapVal101 CapRecords101 CapSupply101 CapChart101
  CapCanvas101 CapGuarded101 CapPlane101 CapSite101 CapWide101
open CapAD101 (Quad pop proper)
open CapBall101 (Four Reorder)
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type} {S:List V} {E:List (Quad V)} {Y:V→XYZ→ℝ}
  {T:Diagram V} {a b c:V} {e:Quad V} {r:ℂ}


/-- The three active affine colors have injective additive labels.
The fourth role is only used for the real four-point incidences. -/
def Additive (S:List V) (E:List (Quad V)) (q:Quad V→Four V) (role:V→Role)
    (label:V→ℂ × ℂ) :=
  (∀ i∈S,∀j∈S,role i≠.D → role i=role j → label i=label j → i=j) ∧
   ∀e∈E, label (q e).a + label (q e).b = label (q e).c

def NoDenseAdd (V:Type) :=
  ∀J:ℕ,∃N:ℕ,∀{S:List V} {E:List (Quad V)} {Y:V→XYZ→ℝ}
     {q:Quad V→Four V} {role:V→Role} {label:V→ℂ × ℂ},
    N≤S.length → FrameGraph S E Y → ThinLines S Y →
    (∀e∈E,Reorder (CapBall101.convert e) (q e)) →
    (∀e∈E,(q e).Aligned role) → Additive S E q role label → J*E.length < S.length^2

def ratio (T:Diagram V) (e:Quad V) :=
  (T.x (T.quad e).c - T.x (T.quad e).a)/(T.x (T.quad e).b - T.x (T.quad e).a)

theorem vertices (he:e∈T.marks) :
    (T.quad e).InList T.ids := by
  have mem (z:V) (hz:(T.quad e).Uses z) : z∈T.ids := by
    have hv := T.real.g.vertices e he
    rcases (T.order e he).2 z hz with rfl|rfl|rfl|rfl <;> simp [CapBall101.convert] <;> tauto
  exact ⟨mem _ (.inl rfl),mem _ (.inr (.inl rfl)),mem _ (.inr (.inr (.inl rfl))),
    mem _ (.inr (.inr (.inr rfl)))⟩

theorem ratio_equations (he:e∈T.marks) :
    ratio T e≠0 ∧ ratio T e≠1 ∧
     T.x (T.quad e).c = (1-ratio T e)*T.x (T.quad e).a + ratio T e*T.x (T.quad e).b ∧
     T.y (T.quad e).c = (1-ratio T e)*T.y (T.quad e).a + ratio T e*T.y (T.quad e).b := by
  obtain ⟨ha,hb,hc,_⟩ := vertices he
  obtain ⟨A,B,C,_⟩ := T.aligned _ he
  have ab := T.away _ hb _ ha (by rw [B]; decide) (by rw [A]; decide) (by rw [A,B]; decide)
  have ac := T.away _ hc _ ha (by rw [C]; decide) (by rw [A]; decide) (by rw [A,C]; decide)
  have bc := T.away _ hc _ hb (by rw [C]; decide) (by rw [B]; decide) (by rw [B,C]; decide)
  have hx := div_mul_cancel₀ (T.x (T.quad e).c-T.x (T.quad e).a) (sub_ne_zero.mpr ab)
  change ratio T e * _ = _ at hx
  refine ⟨fun hz => ac (by rw [hz] at hx;linear_combination -hx),
    fun hz => bc (by rw [hz] at hx;linear_combination -hx),by linear_combination -hx,?_⟩
  obtain ⟨c,pa,pb,pc⟩ := T.inc _ he
  rw [pa,pb,pc]
  linear_combination -T.y (T.quad e).d * hx

def adjust (r:ℂ) : Role → ℂ
  | .A => 1-r
  | .B => r
  | _ => 1

def renamed (T:Diagram V) (r:ℂ) (i:V) : ℂ × ℂ :=
  (adjust r (T.role i)*T.x i,adjust r (T.role i)*T.y i)

theorem additive (h0:r≠0) (h1:r≠1) (E:List (Quad V)) (sub:E ⊆ T.marks)
    (hr:∀e∈E,ratio T e=r) : Additive T.ids E T.quad T.role (renamed T r) := by
  refine ⟨?_,?_⟩
  · intro i hi j hj nd eq hx
    have nz : adjust r (T.role j) ≠ 0 := by
      cases T.role j <;> simp [adjust, h0, sub_ne_zero.mpr h1.symm]
    simp only [renamed,eq,Prod.mk.injEq] at hx
    exact T.inject i hi j hj nd (eq ▸ nd) (mul_left_cancel₀ nz hx.1) (mul_left_cancel₀ nz hx.2)
  · intro e he
    obtain ⟨A,B,C,_⟩ := T.aligned _ (sub he)
    obtain ⟨_,_,x,y⟩ := ratio_equations (T:=T) (sub he)
    rw [hr e he] at x y
    apply Prod.ext <;> simp [renamed,A,B,C,adjust,x,y]

def slice (T:Diagram V) (r:ℂ) : List (Quad V) :=
  T.marks.filter fun e => decide (ratio T e=r)

theorem tested : ∃F:ℕ→Finset ℂ,
    Monotone F ∧ ∀z:ℂ,IsAlgebraic ℚ z → ∃n,z∈F n := by
  have hin : Function.Injective (@AddMonoidAlgebra.coeff ℚ ℕ _) :=
    fun ⟨_⟩ ⟨_⟩ h => by simp_all
  let : Countable (Polynomial ℚ) :=
    (hin.comp Polynomial.toFinsupp_injective).countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (Polynomial ℚ)
  refine ⟨fun n => (Finset.range n).biUnion (fun i => ((f i).aroots ℂ).toFinset),?_,?_⟩
  · intro m n mn z hz
    obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨i,Finset.range_mono mn hi,hz⟩
  · rintro z ⟨p,hp,hz⟩
    obtain ⟨i,rfl⟩ := hf p
    exact ⟨i+1,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),
      Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr ⟨hp,hz⟩)⟩⟩

theorem uniform_slices (h:NoDenseAdd V) (J:ℕ) :
    ∃N:ℕ,∀T:Diagram V,N≤T.ids.length → ∀r, J*(slice T r).length≤T.ids.length^2 := by
  obtain ⟨N,hN⟩ := h J
  refine ⟨N,?_⟩
  intro T ht r
  have sub : (slice T r).Sublist T.marks := List.filter_sublist
  have hr (e) (he:e∈slice T r) : ratio T e=r := of_decide_eq_true (List.mem_filter.mp he).2
  by_cases h0 : (slice T r).length=0
  · simp [h0]
  obtain ⟨e,he⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h0)
  obtain ⟨nz,no,_⟩ := ratio_equations (T:=T) (sub.subset he)
  rw [hr e he] at nz no
  have real := T.real.restrict (List.Sublist.refl _) sub (fun e he=>T.real.g.vertices e (sub.subset he))
  exact (hN ht real T.thin (fun e he=>T.order e (sub.subset he))
    (fun e he=> T.aligned e (sub.subset he)) (additive nz no _ sub.subset hr)).le

def reject (T:Diagram V) (U:Finset ℂ) (e:Quad V) : Bool := decide (ratio T e∈U)

theorem union_bound (T:Diagram V) (U:Finset ℂ) (J:ℕ)
    (h:∀r, J*(slice T r).length≤T.ids.length^2) :
    J*(T.marks.filter (reject T U)).length ≤ U.card*T.ids.length^2 := by
  have incl : (T.marks.filter (reject T U)).toFinset ⊆ U.biUnion (fun r=>(slice T r).toFinset) := by
    intro e he
    obtain ⟨hm,hr⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    exact Finset.mem_biUnion.mpr ⟨ratio T e,of_decide_eq_true hr,
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm,decide_eq_true rfl⟩)⟩
  rw [←List.toFinset_card_of_nodup (T.real.nd.filter _)]
  refine le_trans (Nat.mul_le_mul_left J ((Finset.card_le_card incl).trans Finset.card_biUnion_le)) ?_
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (T.ids.length^2) ?_) ?_
  · intro r _
    have nd:(slice T r).Nodup := T.real.nd.filter _
    rw [List.toFinset_card_of_nodup nd]
    exact h r
  · simp

def Kept (T:Diagram V) (U:Finset ℂ) : List (Quad V) :=
  T.marks.filter fun e => !reject T U e

theorem thinned (J:ℕ) (h:NoDenseAdd V) (U:Finset ℂ) :
    ∃N:ℕ,∀T:Diagram V,N≤T.ids.length → T.ids.length^2 ≤ J*T.marks.length →
       T.ids.length^2 ≤ (2*(J+1))*(Kept T U).length := by
  obtain ⟨N,hN⟩ := uniform_slices h ((U.card+1)*(2*J))
  refine ⟨N,?_⟩
  intro T ht hd
  have hb := union_bound T U _ (hN T ht)
  rw [Nat.mul_assoc] at hb
  have hle : 2*J*(T.marks.filter (reject T U)).length≤T.ids.length^2 :=
    Nat.le_of_mul_le_mul_left (hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))) (by omega)
  have hs := (List.filter_append_perm (reject T U) T.marks).length_eq
  rw [List.length_append] at hs
  change _ + (Kept T U).length = _ at hs
  rw [←hs] at hd
  nlinarith

open CapProtect101

def Guard (F:ℕ→Finset ℂ) (n:ℕ) (o:Original V (Quad V) ℝ) : Prop :=
  ∃T:Diagram V, o.s=T.ids ∧ o.lines.Sublist T.marks ∧
    ∀e∈o.lines, ratio T e∉F n ∧ ∀z,z∈lineHits o.s o.x o.y (o.L e) ↔ attends e z

theorem downward {F:ℕ→Finset ℂ} (hF:Monotone F) (n m:ℕ) (hn:n≤m)
    (o:Original V (Quad V) ℝ) (hg:Guard F m o) : Guard F n o := by
  obtain ⟨T,ht,hs,h⟩ := hg
  exact ⟨T,ht,hs,fun e he=>⟨fun hr=>(h e he).1 (hF hn hr),(h e he).2⟩⟩

theorem large (h:NoDenseAdd V) (bad:¬PhysicalAffine ℝ V) (F:ℕ→Finset ℂ) :
    ∃δ:ℝ,0<δ ∧ δ≤1 ∧ ∀ n:ℕ,∃o:Original V (Quad V) ℝ, n≤o.s.length ∧
        δ*(cnt ℝ o.s.length*cnt ℝ o.s.length)≤cnt ℝ o.lines.length ∧ Guard F n o := by
  obtain ⟨J,hJ⟩ := unbounded bad
  have pos : 0<(2*((J:ℝ)+1)) := by positivity
  refine ⟨1/(2*((J:ℝ)+1)),by positivity,(div_le_one pos).mpr (by linarith),?_⟩
  intro n
  obtain ⟨N,hN⟩ := thinned J h (F n)
  obtain ⟨T,hT,ht⟩ := hJ (N+n)
  have hh := hN T (by omega) ht
  have sub:(Kept T (F n)).Sublist T.marks := List.filter_sublist
  have real := T.real.restrict (List.Sublist.refl _) sub (fun e he=>T.real.g.vertices e (sub.subset he))
  obtain ⟨o,hs,he,hits⟩ := CapRealify101.original real T.thin
  refine ⟨o,by rw [hs];omega,?_,T,hs,he.symm ▸ sub,?_⟩
  · rw [hs,he,cnt_cast,cnt_cast,div_mul_eq_mul_div,one_mul,div_le_iff₀ pos]
    rw [mul_comm (↑(Kept T (F n)).length:ℝ),←pow_two]
    exact_mod_cast hh
  · intro e ho
    rw [he] at ho
    have hx := (List.mem_filter.mp ho).2
    exact ⟨by simpa [reject] using hx,hits e ho⟩

structure Attached (U:Finset ℂ) (B:Board V (Quad V)) where
  T : Diagram V
  lines : ∀a∈B.lines,a∈T.ids
  marks : ∀e∈B.marks,e∈T.marks
  same : ∀e∈B.marks,∀a,(B.quad e).Uses a ↔ (T.quad e).Uses a
  outside : ∀e∈B.marks,ratio T e ∉ U

theorem guarded_series (hn:CapRank101.PositiveRoots ℝ) (ha:Accumulates ℝ)
    (hc:CapOrder101.Complete ℝ) (h:NoDenseAdd V) (bad:¬PhysicalAffine ℝ V) :
    ∃(F:Series V (Quad V) ℝ) (U:ℕ→Finset ℂ), Monotone U ∧
     (∀z:ℂ,IsAlgebraic ℚ z → ∃n,z∈U n) ∧
     Nonempty (∀n,Attached (U n) (F.B n)) := by
  obtain ⟨U,hU,all⟩ := tested
  obtain ⟨δ,pos,le,hh⟩ := large h bad U
  obtain ⟨F,H⟩ := guarded (Guard U) (downward hU) hn ha hc pos le hh
  refine ⟨F,U,hU,all,Classical.nonempty_pi.mpr ?_⟩
  intro n
  obtain ⟨o,⟨T,eq,sub,hg⟩,vo,mo,hit⟩ := H n
  refine ⟨⟨T,fun a ha => eq ▸ vo a ha,fun e he => sub.subset (mo e he),?_,
        fun e he=>(hg e (mo e he)).1⟩⟩
  intro e he a
  rw [hit e he a,(hg e (mo e he)).2 a]
  exact ⟨restore (T.order e (sub.subset (mo e he))) a,(T.order e (sub.subset (mo e he))).2 a⟩

end
end CapDiagonal101

