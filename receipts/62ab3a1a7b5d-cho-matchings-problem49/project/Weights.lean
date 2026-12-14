import Matching
namespace Cho
open H Letter
variable {n k j : Nat}
def above (j : Nat) (l : List Nat) := (l.filter (fun x => decide (j<x))).length
theorem above_index {l : List Nat} (s : l.Pairwise (· > ·)) (a : j∈l) :
    above j l = l.idxOf j := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨less,r⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp a with e|m
    · subst x
      have u : l.filter (fun x => decide (j<x)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x h
        obtain ⟨b,t⟩ := List.mem_filter.mp h
        exact Nat.lt_asymm (less x b) (of_decide_eq_true t)
      simp [above,u]
    · have h : j<x := less j m
      have v : (x==j)=false := by simp [Nat.ne_of_gt h]
      simp only [above] at *
      simp [h,ih r m,List.idxOf_cons,v]

def opens : Word → Nat
 | [] => 0
 | dot::p => opens p+1
 | edge _ _ _::p => opens p
def closes : Word → Nat
 | [] => 0
 | dot::p => closes p
 | edge _ _ _::p => closes p+1

-- The extra argument counts starting points and fixed points to the right.
def scoreFrom : Word → Nat → W
 | [],_ => ⟨0,0,0⟩
 | dot::p,s => scoreFrom p (s+1)
 | edge j a b::p,s =>
   let w := scoreFrom p s
   ⟨w.a+bit a,w.c+bit b,w.w+above j (free p)+
      (if a then opens p-closes p-1 else 0)+(if b then 2*s else 0)⟩
def score (x : Match n k) := scoreFrom x.val 0
def shape : Word → List Bool
 | [] => []
 | dot::p => true::shape p
 | edge _ _ _::p => false::shape p

theorem sizes (p : H n k) :
    opens (code p) = k+downs p ∧ closes (code p) = downs p ∧ shape (code p) = path p := by
  induction p <;> simp [code,opens,closes,downs,shape,path, *] <;> omega
theorem direct (p : H n k) (s : Nat) :
    scoreFrom (code p) s = (val p).raise (2*s*(val p).c) := by
  induction p generalizing s with
  | nil => simp [code,scoreFrom,val,W.raise]
  | up p ih =>
    simp [code,scoreFrom,ih,val,W.raise,Nat.mul_add,Nat.add_mul]; omega
  | @dn n k p t b ih =>
    let j := (free (code p))[t.rank]?.getD 0
    have q : j ∈ free (code p) := by
      apply List.idxOf_lt_length_iff.mp
      rw [index_code,(code_ok p).2.2]; exact Nat.lt_succ_of_le (rank_le t)
    have e : above j (free (code p)) = t.rank :=
      (above_index (sortedFree _) q).trans (index_code p t)
    change scoreFrom (edge j t.a b::code p) s = _
    cases b <;> simp [scoreFrom,ih,e,val,W.raise,(sizes p).1,(sizes p).2,Tile.cost,Nat.mul_add] <;> omega

@[simp] theorem score_decode (p : H n k) : score (decode p) = val p := by
  change scoreFrom (code p) 0 = _
  simp [direct,W.raise]
theorem score_eq (x : Match n k) : val (encode x) = score x := by
  rw [← score_decode,decode_encode]
def S (x : Match n k) := decode (symmH (encode x))
def R (x : Match n k) := decode (dual (encode x))
@[simp] theorem S_twice (x : Match n k) : S (S x)=x := by
  simp [S,encode_decode,symm_twice,decode_encode]
@[simp] theorem R_twice (x : Match n k) : R (R x)=x := by
  simp [R,encode_decode,decode_encode]
theorem commuting (x : Match n k) : S (R x)=R (S x) := by
  simp [S,R,encode_decode,commute]
theorem symmetry (x : Match n k) : score (S x)=(score x).sw := by
  simp [S,symm_val,score_eq]
theorem reciprocal (x : Match n k) :
    (score x).a + (score (R x)).a = (n-k)/2 ∧
    (score x).c + (score (R x)).c = (n-k)/2 ∧
    (score x).w + (score (R x)).w = deg k ((n-k)/2) ∧
    shape (R x).val = shape x.val := by
  have u := reciprocity (encode x)
  have f : ∀ p : H n k, shape (decode p).val = path p := fun p => (sizes p).2.2
  have b := f (encode x)
  rw [decode_encode] at b
  rw [R,score_decode,← score_eq x,f,dual_path]
  have := lengthH (encode x)
  rw [show (n-k)/2=downs (encode x) by omega]
  exact ⟨u.1,u.2.1,u.2.2,b.symm⟩
end Cho
