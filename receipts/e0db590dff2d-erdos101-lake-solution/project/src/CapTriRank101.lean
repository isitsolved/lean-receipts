import CapTraceIX101
namespace CapTriRank101
open Classical Lean.Grind CapAD101 CapVal101 CapWindowIX101
noncomputable section

set_option maxHeartbeats 1800000
variable {F ω ι α : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {X Y : ι → F} {s : List F} {P : F → Prop}
  {A : α → ι → F} {V R : List α} {W D Z : List (ι → F)} {J p T : Nat} {e : Quad α} {E : List (Quad α)}


/- Adapted from the four-slot trace bound CapTraceIX101.  Neither
nonzero evaluations nor four genuine rows are necessary for the charge.
One sparse relation per vertex, zero coefficients allowed, suffices. -/
structure TriDesign (d:Divisors v) (V:List α) (E:List (Quad α)) (A:α→ι→F) (P:F→Prop)
    (J T:Nat) : Prop where
  nv : V.Nodup
  ne : E.Nodup
  properE : ∀e∈E,proper e
  vertices : ∀e∈E,e.a∈V ∧ e.b∈V ∧ e.c∈V ∧ e.d∈V
  pairs : UniquePairs E
  degree : Degree V E J
  rows : ∀e∈E,∀i,attends e i → ∃a c,attends e a ∧ a≠i ∧ attends e c ∧ c≠i ∧
    ∃r t:F,(∀f,A i f=r*A a f+t*A c f) ∧ ∃m≤2*T,Cut d P (Common P r t) m

theorem cover_one (b : Basis d P s) (h : TriDesign d V E A P J T) (W : List (ι → F))
    (he : e ∈ E) {i : α} (hi : attends e i) :
    ∃ D : List (ι → F), D.length+defect b (A i) W ≤ totalDefect b A (corners e) W + 2*T ∧
      familyFill d P A (corners e) W D := by
  let R := (corners e).erase i
  have hi' := mem_corners.mpr hi
  have sum : totalDefect b A (corners e) W = defect b (A i) W + totalDefect b A R W := by
    unfold totalDefect
    rw [mass_perm (List.perm_cons_erase hi'),mass_cons101]
  obtain ⟨D,hd,hD⟩ := cover_family b A R W
  obtain ⟨a,c,ha,hai,hc,hci,r,t,rel,m,hm,_,u,hu,_,cut⟩ := h.rows e he i hi
  let Z := u.map (fun x => times x (A i))
  refine ⟨Z++D,?_,?_⟩
  · unfold Z
    rw [List.length_append,List.length_map,hd,sum]
    omega
  have old : ∀ j, attends e j → j ≠ i → Fills d P (A j) W (Z ++ D) := by
    intro j hj hji x hx
    have mem : j ∈ R := (List.mem_erase_of_ne hji).mpr (mem_corners.mpr hj)
    apply (hD j mem x hx).mono
    intro y h'; simp only [List.mem_append] at h' ⊢; grind
  intro j hj
  by_cases hji : j=i
  · subst j
    intro x hx
    obtain ⟨y,⟨_,hyr,hyt⟩,rem⟩ := cut x hx
    have ha' := old a ha hai _ hyr
    have hc' := old c hc hci _ hyt
    have rem' : VSpan d (Z++D++W) (times (x-y) (A i)) := by
      apply (rem.map_times _).mono
      exact fun _ h' => List.mem_append_left W (List.mem_append_left D h')
    have hl := VSpan.linear d (Z++D++W)
    have hsum := hl.add rem' (hl.add ha' hc')
    rwa [show (fun k => times (x-y) (A i) k + (times (y*r) (A a) k + times (y*t) (A c) k))=
        times x (A i) by funext k; unfold times; rw [rel]; grind] at hsum
  exact old j (mem_corners.mp hj) hji


theorem pay_pairs (h : TriDesign d V E A P J T) (g : α × α → Nat) :
    mass E (fun e => mass (edges e) g) ≤ mass (orderedPairs V) g := by
  rw [←mass_flatMap]
  apply mass_subset (linear_shadow h.ne h.properE h.pairs)
  intro x hx
  obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hx
  obtain ⟨ha,hb⟩ := all_endpoints (h.vertices e he) x hp
  exact List.mem_flatMap.mpr ⟨x.1,ha,List.mem_map.mpr ⟨x.2,hb,rfl⟩⟩

theorem count_all (h : TriDesign d V E A P J T) :
    E.length ≤ V.length*V.length := by
  have h' := pay_pairs h (fun _ => 1)
  have six : ∀ e : Quad α, (edges e).length=6 := fun _ => rfl
  simp only [mass_const,six,pair_count,Nat.mul_one] at h'
  omega

theorem pay_slot (b : Basis d P s) (h : TriDesign d V E A P J T)
    {g : α × α → Nat} (price : Price b A V W p g) (he : e ∈ E) {i : α}
    (hi : attends e i) : defect b (A i) W ≤ 2*T+2*mass (edges e) g := by
  obtain ⟨D,len,hfill⟩ := cover_one b h W he hi
  have mem : ∀ j ∈ corners e, j ∈ V := by
    intro j hj
    have := h.vertices _ he
    simp [corners] at hj
    grind
  have := price.2 e (h.properE _ he) mem D hfill
  omega


theorem pay_all (b : Basis d P s) (h : TriDesign d V E A P J T)
    {g : α × α → Nat} (price : Price b A V W p g) :
    V.length*totalDefect b A V W ≤
      8*J*(T*(V.length*V.length)+mass (orderedPairs V) g) := by
  let f := fun i e => tick (attends e i) * defect b (A i) W
  have low : V.length*totalDefect b A V W ≤ J*mass V (fun i => mass E (f i)) := by
    unfold totalDefect
    rw [←mass_mul,←mass_mul]
    apply mass_mono
    intro i hi
    unfold f
    rw [mass_mulR,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (h.degree i hi)
  have high : ∀ e ∈ E, mass V (fun i => f i e) ≤ 8*(T+mass (edges e) g) := by
    intro e he
    let u := 2*T+2*mass (edges e) g
    have one : mass V (fun i => f i e) ≤ mass V (fun i => tick (attends e i)*u) := by
      apply mass_mono
      intro i _
      unfold f tick
      split
      · rename_i hi
        exact Nat.mul_le_mul_left _ (pay_slot b h price he hi)
      · simp
    rw [mass_mulR] at one
    have two := Nat.le_trans one (Nat.mul_le_mul_right u (incident_four h.nv e))
    unfold u at two
    omega
  rw [mass_comm V E f] at low
  have hh := mass_mono high
  rw [mass_mul,mass_add,mass_const] at hh
  have bound := Nat.le_trans low (Nat.mul_le_mul_left J hh)
  rw [show J*(8*(E.length*T + mass E (fun e => mass (edges e) g))) =
          8*J*(T*E.length + mass E (fun e => mass (edges e) g)) by grind] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left T (count_all h)) (pay_pairs h g)))

def TriRank (d : Divisors v) (α : Type) (J B L : Nat) :=
  ∀ (ι : Type) (V : List α) E (A : α → ι → F) (P : F → Prop) (T : Nat),
    Linear d P → (∃ s : List F, (∀ y ∈ s, P y) ∧ ∀ x, P x → Span d s x) →
    (∃ u : List F, L*(1+T) ≤ u.length ∧ (∀ x ∈ u, P x) ∧ Independent d u) →
    TriDesign d V E A P J T →
    ∃ W : List α, ∃ s : List Nat, ∃ ζ : Nat → ι → F,
      4*J*W.length ≤ V.length ∧ s.length ≤ B ∧
      ∀ i ∈ V, i ∉ W → Represented P A s ζ i

theorem placement_rank (place : Placement d α) (J : Nat) :
    TriRank d α J (2*chargeRate J) (windowRate J) := by
  intro ι V E A P T hp finite large h
  obtain ⟨s,b⟩ := make_basis d finite
  obtain ⟨u,hu,hmem,hi⟩ := large
  have size := Nat.le_trans hu (hi.le (fun x hx => b.span _ (hmem x hx)))
  have len : 0<s.length := by
    have pos : 0<windowRate J :=
      Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos J))
    exact Nat.lt_of_lt_of_le (Nat.mul_pos pos (by omega)) size
  have hp' : 0<chargeRate J := by unfold chargeRate; omega
  obtain ⟨W,hw,hs⟩ := saturation b A V (chargeRate J)
  apply recover b hp len hw
  by_cases hn : 0<V.length
  · obtain ⟨g,price⟩ := place ι P s b A V W _ hp h.nv hp' hs
    exact arithmetic_bound hn (pay_all b h price) price.1 size
  · have empty : V=[] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,totalDefect,mass]



end
end CapTriRank101
#print axioms CapTriRank101.cover_one
#print axioms CapTriRank101.pay_all
#print axioms CapTriRank101.placement_rank
