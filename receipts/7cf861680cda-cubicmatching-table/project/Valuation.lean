import Std
namespace MatchOrder
set_option autoImplicit false
set_option maxHeartbeats 3000000

-- Orders of the matching invariant at a prime of good reduction.
def good (v : Int) : Prop :=
  (∃ i : Int, 0 ≤ i ∧ v=3*i) ∨ (∃ k : Int, v= -4*k) ∨ (∃ k : Int, v= -3*k)

-- At e=1 or e=7, neither 2m=e nor 3m=e occurs.
def oddCase (v e : Int) : Prop :=
  (∃ k : Int, 0 ≤ k ∧ v= -e-4*k) ∨
  (∃ m : Int, 0<m ∧ 2*m<e ∧
    ((e<3*m ∧ v=8*m-4*e) ∨ (e>3*m ∧ v= -m-e))) ∨
  (∃ m : Int, 0<m ∧ 3*m<e ∧ v=3*m-e) ∨
  (∃ i : Int, 0<v ∧ v=3*i-4*e)

theorem goodExclusion (v : Int) (h : good v) : v ≠ 1 ∧ v ≠ -7 := by
  rcases h with ⟨i,hi,eq⟩|⟨k,eq⟩|⟨k,eq⟩ <;> omega

theorem singleCusp (v : Int) (h : oddCase v 1) :
    (∃ k : Int, 0 ≤ k ∧ v= -1-4*k) ∨ (0<v ∧ v%3=2) := by
  rcases h with a|⟨m,hm,hm',_⟩|⟨m,hm,hm',_⟩|⟨i,hi,he⟩
  · exact Or.inl a
  all_goals omega

theorem bothCusps (v e : Int) (he : e=1 ∨ e=7) (h : oddCase v e) :
    v≠1 ∧ v≠ -2 ∧ v≠0 ∧ (v>0 → v%3=2) := by
  rcases h with ⟨k,hk,hv⟩|⟨m,hm,hm',h'⟩|⟨m,hm,hm',h'⟩|⟨i,hi,hi'⟩ <;> omega

theorem doubleCusp (v : Int)
    (h : good v ∨ (∃ k : Int, 0 ≤ k ∧ v= -2-4*k) ∨
      (∃ i : Int, 0<v ∧ v=3*i-8)) : v≠ -7 := by
  rcases h with a | ⟨k,hk,eq⟩ | ⟨i,hi,eq⟩
  · exact (goodExclusion v a).2
  all_goals omega

theorem simpleBound (d a b c r m : Int)
    (degree : 6*d = a+b+c+r+m) (cost : m≤r) (rh : r≤2*d-2) :
    2*d+4 ≤ a+b+c := by omega

-- a,b,c count simple points over individual rational cusps.
theorem lowDegree (d a b c f : Nat)
    (hd : 0<d) (cap : a+b+c≤6) (other : f≤2 ∧ f+1≠d)
    (cost : 2*d+4≤a+b+c+3*f)
    (sa : 3∣a ∧ a≤d ∧ a+1≠d)
    (sb : 3∣b ∧ b≤d ∧ b+1≠d)
    (sc : 3∣c ∧ c≤d ∧ c+1≠d) : False := by omega

theorem smallTateDegree (d m r : Nat)
    (hd : 0<d) (he : d≤2) (count : 3*d=m+r) (cost : m≤r)
    (rh : r+2≤2*d) : False := by omega

#print axioms goodExclusion
#print axioms singleCusp
#print axioms bothCusps
#print axioms doubleCusp
#print axioms simpleBound
#print axioms lowDegree
#print axioms smallTateDegree
end MatchOrder
