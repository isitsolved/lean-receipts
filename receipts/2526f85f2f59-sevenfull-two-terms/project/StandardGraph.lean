import JoinBlocks
import LargeOptimality

/-!
The predicted construction exists throughout both parameter ranges,
including those cases where it is not optimal. For R ≥ 10 the
construction and the lower bound give the exact minimum.
-/
namespace Prizmic
namespace Construct.Shape
variable (T : Shape)

theorem two_degrees {R : ℕ} (hr : R=2*T.h+2) : TwoClass T.order R T.graph := by
  intro x hx
  rw [T.degree_formula hx]
  split <;> omega

theorem low_set {R : ℕ} (hr : R=2*T.h+2) :
    low R T.graph (List.range T.order) = List.range (2*T.p) := by
  have h₁ : (List.range (2*T.p)).filter (fun x => degree T.graph x == R-1) =
      List.range (2*T.p) := by
    apply List.filter_eq_self.mpr
    intro x hx
    have h := List.mem_range.mp hx
    have hv : x < T.order := by unfold order; omega
    simp only [beq_iff_eq,T.degree_formula hv,if_pos h]
    omega
  have h₂ : ((List.range (2*T.q)).map (2*T.p+·)).filter
      (fun x => degree T.graph x == R-1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hh := List.mem_range.mp hy
    have hv : 2*T.p+y < T.order := by unfold order; omega
    simp only [beq_iff_eq,T.degree_formula hv,if_neg (by omega : ¬2*T.p+y < 2*T.p)]
    omega
  unfold low order
  rw [List.range_add,List.filter_append,h₁,h₂,List.append_nil]

private theorem boundary_filter (S : List ℕ) (es : Edges) :
    boundary S es = (es.filter (fun p => decide (¬(p.1 ∈ S ↔ p.2 ∈ S)))).length := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    simp only [boundary,List.filter_cons,decide_eq_true_eq,ih]
    by_cases h : x ∈ S ↔ y ∈ S <;> simp [h]; omega

theorem cut_le_two {R : ℕ} (hr : R=2*T.h+2) :
    boundary (low R T.graph (List.range T.order)) T.graph ≤ 2 := by
  rw [T.low_set hr,boundary_filter]
  let pairs := [(0,2*T.p),(T.p,2*T.p+T.q)]
  change _ ≤ pairs.length
  apply List.Subperm.length_le
  apply List.subperm_of_subset (List.Pairwise.filter _ (simple _ _))
  rintro ⟨x,y⟩ h
  obtain ⟨he,hs⟩ := List.mem_filter.mp h
  obtain ⟨hxy,hy,ha⟩ := encode_mem.mp he
  simp only [decide_eq_true_eq,List.mem_range] at hs
  have hx : x < 2*T.p := by omega
  have hy' : ¬y < 2*T.p := by omega
  simp only [adj,if_pos hx,if_neg hy',link] at ha
  simp only [pairs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq]
  split at ha <;> omega

theorem valid_graph {R m : ℕ} (hr : R=2*T.h+2)
    (hm : 2*m+4*T.p=(R+1)*T.order) : Valid T.order m T.graph := by
  have hh : ∀ p ∈ T.graph, p.1 < p.2 ∧ p.2 < T.order := ordered T.order T.adj
  have hsum := low_size (R:=R) (by omega) (T.two_degrees hr) (List.range T.order)
    (fun _ hv => List.mem_range.mp hv)
  rw [T.low_set hr,List.length_range,List.length_range,handshake hh] at hsum
  exact ⟨by omega, simple _ _, hh, T.conn⟩

end Construct.Shape

theorem standard_parameters {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)) :
    ∃ T : Construct.Shape, R=2*T.h+2 ∧ n=T.order ∧ 2*m+4*T.p=(R+1)*T.order := by
  have hr : 6 ≤ R ∧ R%2=0 := by unfold EvenRange OddRange at h; omega
  have hq : ∃ p q, R ≤ 2*p ∧ R+2 ≤ 2*q ∧ n=2*p+2*q ∧ 2*m+4*p=(R+1)*n := by
    rcases h with ⟨he,rfl⟩|⟨ho,rfl⟩
    · unfold EvenRange at he
      have hp : R*n%2 = 0 := by rw [Nat.mul_mod,show R%2=0 by omega]; simp
      refine ⟨(n-s)/4,(n+s)/4,?_⟩
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · unfold OddRange at ho
      have hp : r*n%2 = n%2 := by
        rw [Nat.mul_mod,show r%2=1 by omega,Nat.one_mul,Nat.mod_mod]
      refine ⟨(2*n-s)/4,s/4,?_⟩
      rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul]
      omega
  obtain ⟨p,q,hp,hq,hn,hm⟩ := hq
  refine ⟨⟨R/2-1,p,q,by omega,by omega,by omega⟩,?_⟩
  dsimp only [Construct.Shape.order]
  rw [hn] at hm
  omega

theorem standard_construction {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1)) :
    ∃ E, Valid n m E ∧ TwoClass n R E ∧
      boundary (low R E (List.range n)) E = 2 ∧ dso E = predicted m R := by
  obtain ⟨T,hr,rfl,hm⟩ := standard_parameters h
  have hv := T.valid_graph hr hm
  have ht := T.two_degrees hr
  have hb := Nat.le_antisymm (T.cut_le_two hr) (two_class_boundary h hv ht)
  exact ⟨T.graph,hv,ht,hb,(two_class_optimality h hv ht).2.mpr hb⟩

theorem large_minimum {n m r s R : ℕ}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hR : 10 ≤ R) : IsMinimum n m (predicted m R) := by
  obtain ⟨E,hv,_,_,he⟩ := standard_construction h
  exact ⟨fun _ hv' => (large_optimality h hR hv').1, E,hv,he⟩

end Prizmic

#print axioms Prizmic.standard_construction
#print axioms Prizmic.large_minimum

