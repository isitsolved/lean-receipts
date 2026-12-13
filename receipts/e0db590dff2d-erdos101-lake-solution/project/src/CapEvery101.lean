import CapDetector101

namespace CapEvery101
open MeasureTheory Filter Topology CapBits101 CapSquare101
open scoped ENNReal
noncomputable section


open CapRef101 CapCanvas101 CapCluster101 CapLift101 CapSeedField101 CapWord101
  CapGermAlg101 CapChart101 CapDefects101 CapRoutes101 CapReturn101
  CapVal101 CapQuad101 CapViewAD101 CapChosen101 CapCircuit101 CapProtect101
  CapDetector101 CapAtlasAD101 CapWide101 Classical
variable {ν : Code} {L M : Ref → Prop} {q d D h m : ℕ}
  {V I : Type} {F : Series V I ℝ} {w : Word} {t : List Ref}

theorem det (x y z D c b : ℕ)
    (hd : 0<D) (hy : y≤x*x) (hx : x≤b*D) (hz : D*D≤c*(y-z)) :
    (b*b*c+1)*(y-z)>y := by
  have hh := calc
    y ≤ x*x := hy
    _ ≤ b*D*(b*D) := Nat.mul_le_mul hx hx
    _ = b*b*(D*D) := by ring
    _ ≤ b*b*(c*(y-z)) := Nat.mul_le_mul_left _ hz
    _ = b*b*c*(y-z) := by ring
  have hp := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.mul_pos hd hd) hz)
  rw [Nat.add_mul,one_mul]
  omega

theorem enough (x y D c b n₀ : ℕ)
    (hn : c*(n₀*n₀)<D) (hy : y≤x*x) (hx : x≤b*D) (hz : D*D≤c*y) :
    n₀≤x ∧ x^2≤(b*b*c+1)*y := by
  refine ⟨?_,?_⟩
  · by_contra! h
    have hh := calc
      D*D ≤ c*y := hz
      _ ≤ c*(x*x) := Nat.mul_le_mul_left _ hy
      _ ≤ c*(n₀*n₀) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h.le h.le)
    have hl : D≤D*D := Nat.le_mul_of_pos_left _ (by omega)
    omega
  calc
    _ = x*x := pow_two x
    _ ≤ b*D*(b*D) := Nat.mul_le_mul hx hx
    _ = b*b*(D*D) := by ring
    _ ≤ b*b*(c*y) := Nat.mul_le_mul_left _ hz
    _ = b*b*c*y := by ring
    _ ≤ (b*b*c+1)*y := Nat.mul_le_mul_right _ (by omega)

theorem exclude (H : Snapshot F (scan F) ν d q) (T : Global F ν q)
    (cut : Deletes T) (hr : Returns (Bad q (w,t)) ν) : False := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨m,hm⟩ := radius t
  obtain ⟨b,hb⟩ := H.line_bound
  let c := r*t.length
  let u := b*CapRobust101.scale d
  let N := u*u*c+1
  obtain ⟨n₀,hd⟩ := cut N N (by unfold N;omega) (by unfold N;omega)
  obtain ⟨n,hl,hn⟩ := (hr.and_eventually (eventually_ge_atTop (m+2+d+c*(n₀*n₀)))).exists
  let D : ℕ := 2^n
  have hv : n<D := Nat.lt_two_pow_self
  have hk : m+2≤D := by omega
  have hk' : d≤D := by omega
  have hu : c*(n₀*n₀)<D := by omega
  let W := zone q ν d D
  let R := edges q ν d D
  have hg := CapAtlasAD101.window T (core H) (CapRobust101.scale d * D)
  have hw : W.length ≤ u*D := by
    unfold W zone B A u
    rw [Finset.length_toList,Nat.mul_assoc]
    exact hb _ (hk'.trans (scale_bound d D))
  have hy : R.length≤W.length*W.length := count_marks hg.1
  have hh (A : List (CapAD101.Quad Ref)) (hs : A.Sublist R) (hq : Quiet T A) :
      D*D≤c*(R.length-A.length) := by
    unfold c
    rw [Nat.mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left r (centers_le (w:=w) H T hk hm hs hq))
  have hf : D*D≤c*R.length := by simpa using hh [] (List.nil_sublist _) (blank T)
  have hm' := enough W.length R.length D c u n₀ hu hy hw hf
  obtain ⟨A,hs,h₁,h₂⟩ := hd W R hm'.1 hg.1 hm'.2 hg.2.2
  exact (not_lt_of_ge h₁) (det W.length R.length A.length D c u (by omega) hy hw (hh A hs h₂))

def Clean (ν : Code) (q : ℕ) := ∀ f,¬Bad q f ν

def Supply (F : Series V I ℝ) (d q : ℕ) :=
  ∀ {ι : Type} [Countable ι] (P : ι → Code → Prop), (∀ i, Measurable (P i)) →
    ∃ ν, Snapshot F (scan F) ν d q ∧ Clean ν q ∧ ∀ i, P i ν → Returns (P i) ν

def Arithmetic := ∀ K : IntermediateField ℚ G, K.FG → Cuts K

theorem clean_shift (hν : Limit ν) (hc : Clean ν q) (s : Site) :
    Clean (shift s ν) q :=
  fun _ h => hc _ (bad_move hν s h)

theorem supply (h : Repeated F (scan F) d q) (hc : Arithmetic) :
    Supply F d q := by
  intro ι c P hm
  let test : (Word × List Ref) ⊕ ι → Code → Prop := Sum.elim (Bad q) P
  have ht : ∀ i,Measurable (test i) := by
    rintro (f|i)
    · exact bad_meas _ _
    exact hm _
  obtain ⟨ν,H,hr⟩ := h test ht
  obtain ⟨T⟩ := global_model H
  refine ⟨ν,H,?_,fun i => hr (.inr i)⟩
  rintro ⟨w,t⟩ hb
  exact exclude H T (deletes T (hc T.K T.finite)) (hr (.inl (w,t)) hb)

def AllCycles (T : Model F (scan F) ν L M) :=
  ∀ S : List (CapAD101.Quad Ref), (∀ e∈S,∃ p,M p ∧ E ν p=e) → Quiet T S

theorem connected (H : Snapshot F (scan F) ν d q) (hc : Clean ν q) :
    ∃ (L M : Ref → Prop) (k : ℕ) (T : Model F (scan F) ν L M),
      Sample ν L M d (CapDefects101.cost q) k ∧ (∀ a,L a → Lines q ν a) ∧
      (∀ p,M p → Marks q ν p) ∧ (∃ i : ℕ, M (CapRef101.point i)) ∧
      Backing ν L M (CapViewAD101.point T.X T.Y) ∧
      CapAtlasChosen101.Supported ν L M d (CapViewAD101.point T.X T.Y) ∧ AllCycles T := by
  obtain ⟨L,M,k,T,hs,hL,hM,ho,hb,hv⟩ := CapAtlasChosen101.chosen H
  exact ⟨L,M,k,T,hs,hL,hM,ho,hb,hv,fun _ h => quiet_of_no_bad T hs.core hM hc h⟩

theorem from_large (hn : CapRank101.PositiveRoots ℝ) (ha : Accumulates ℝ)
    (hc : CapOrder101.Complete ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : CapSupply101.Original V I ℝ, n ≤ o.s.length ∧
      δ*(cnt ℝ o.s.length*cnt ℝ o.s.length) ≤ cnt ℝ o.lines.length)
    (cut : Arithmetic) : ∃ (F : Series V I ℝ) (d q : ℕ), Supply F d q := by
  obtain ⟨F⟩ := series hn ha hc hδ hδ' large
  obtain ⟨d,h⟩ := repeated ha F
  obtain ⟨q,hr⟩ := h (scan F)
  exact ⟨F,d,q,supply hr cut⟩

end
end CapEvery101

#print axioms CapEvery101.det
#print axioms CapEvery101.enough
#print axioms CapEvery101.exclude
#print axioms CapEvery101.clean_shift
#print axioms CapEvery101.supply
#print axioms CapEvery101.connected
#print axioms CapEvery101.from_large
