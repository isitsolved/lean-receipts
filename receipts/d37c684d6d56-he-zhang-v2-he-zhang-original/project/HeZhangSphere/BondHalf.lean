import HeZhangSphere.NiceCycle

namespace HeZhang.FacialMap.Sphere
open Matrix
open scoped Matrix
variable {n : ℕ} {G : Map n}

def orientedCrossing (P : Bipartition G) (s : Face G → Bool) (b : Bool) (e : Edge G) :=
  s (tail P e) = b ∧ s (head P e) = !b

noncomputable def incidentHalf (P : Bipartition G) (s : Face G → Bool) (b : Bool) (x : Fin n) : Finset (Edge G) := by
  classical exact Finset.univ.filter (fun d => atVertex x d ∧ orientedCrossing P s b d)

theorem oriented_is_crossing (P : Bipartition G) (s : Face G → Bool) (e : Edge G) :
    BondEdge s e ↔ orientedCrossing P s true e ∨ orientedCrossing P s false e := by
  cases col : P.part (src G e) <;> cases l : s (left G e) <;> cases r : s (right G e) <;>
    simp [BondEdge,orientedCrossing,tail,head,col,l,r]

theorem incident_half_count (P : Bipartition G) (s : Face G → Bool) (x : Fin n) :
    (incidentHalf P s true x).card = (incidentHalf P s false x).card ∧
    (incidentBondEdges s x).card = (incidentHalf P s true x).card + (incidentHalf P s false x).card := by
  classical
  let A := incidence (K := ℚ) (src G) (dst G)
  let B := incidence (K := ℚ) (left G) (right G)
  let p (f : Face G) : ℚ := if s f then 1 else 0
  let z (d : Edge G) := B.mulVecLin p d
  let T := incidentHalf P s true x
  let F := incidentHalf P s false x
  let I (U : Finset (Edge G)) (d : Edge G) : ℚ := if d ∈ U then 1 else 0
  have term (d : Edge G) :
      A d x * z d = (if P.part x then -1 else 1) * (I T d - I F d) := by
    have ne : src G d ≠ dst G d := unequal G d.val
    have cross : P.part (dst G d) = !P.part (src G d) := P.cross _ _ (adjacent G d.val)
    rw [show z d = p (left G d) - p (right G d) from incidence_apply _ _ _ _]
    by_cases l : src G d = x
    · subst x
      cases c : P.part (src G d) <;> cases a : s (left G d) <;> cases b : s (right G d) <;>
        simp [A,incidence,p,I,T,F,incidentHalf,atVertex,orientedCrossing,tail,head,c,a,b,ne.symm]
    · by_cases r : dst G d = x
      · subst x
        cases c : P.part (src G d) <;> cases a : s (left G d) <;> cases b : s (right G d) <;>
          simp [A,incidence,p,I,T,F,incidentHalf,atVertex,orientedCrossing,tail,head,c,a,b,ne,cross]
      · simp [A,incidence,I,T,F,incidentHalf,atVertex,l,r]
  have zero : Aᵀ.mulVecLin z = 0 :=
    LinearMap.mem_ker.mp ((dual_exactness (K := ℚ) G).le (LinearMap.mem_range_self _ p))
  have count := congrFun zero x
  change (∑ d : Edge G, A d x * z d) = 0 at count
  simp_rw [term] at count
  rw [← Finset.mul_sum,Finset.sum_sub_distrib] at count
  have card (U : Finset (Edge G)) : (∑ d, I U d) = (U.card : ℚ) := by simp [I]
  rw [card,card,mul_eq_zero] at count
  have nonzero : (if P.part x then (-1 : ℚ) else 1) ≠ 0 := by split <;> decide
  have eq : T.card = F.card := by exact_mod_cast (sub_eq_zero.mp (count.resolve_left nonzero))
  have disj : Disjoint T F := Finset.disjoint_left.mpr (fun d ht hf => by
    have one := (Finset.mem_filter.mp ht).2.2.1
    have zero := (Finset.mem_filter.mp hf).2.2.1
    simp [one] at zero)
  have union : incidentBondEdges s x = T ∪ F := by
    ext d
    simp only [incidentBondEdges,T,F,incidentHalf,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,
      oriented_is_crossing P s d]
    tauto
  exact ⟨eq,by rw [union,Finset.card_union_of_disjoint disj]⟩

theorem exactly_one_incident_half (P : Bipartition G) (s : Face G → Bool) (b : Bool) (x : Fin n)
    (live : ∃ e : Edge G, BondEdge s e ∧ atVertex x e) : (incidentHalf P s b x).card = 1 := by
  classical
  obtain ⟨d,gate,dx⟩ := live
  have nonzero : 0 < (incidentBondEdges s x).card := Finset.card_pos.mpr
    ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gate,dx⟩⟩
  have ⟨exact,combined⟩ := incident_half_count P s x
  have two := (even_boundary_degree s x).resolve_left (by omega)
  cases b <;> omega

end HeZhang.FacialMap.Sphere
#print axioms HeZhang.FacialMap.Sphere.exactly_one_incident_half
