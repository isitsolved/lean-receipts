import CapAuxSpec101
namespace CapAuxLink101
open Filter Classical
noncomputable section

open CapScaleVal101 CapVal101 CapAuxTest101 CapAuxSpec101 CapAuxScale101
set_option maxHeartbeats 1600000
attribute [instance] Result.finite
variable {K:IntermediateField RF AC} [FiniteDimensional RF K] {S:Finset K}
    {β:Type} {u:β→K} {C M N j k:ℕ}

def rate (C M j:ℕ) := 2^j*((C+1)*M)
theorem rate_mono (C M:ℕ) (h:j≤k) : rate C M j≤rate C M k :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
theorem rate_succ (C M j:ℕ) : rate C M (j+1) = rate C M j+rate C M j := by
  unfold rate
  rw [pow_succ]
  ring

structure Linked (R:Result K C M S u N) (j:ℕ) (x:K) (y:R.L) : Prop where
  track : stage (S.image Subtype.val) (fun i=>(u i:AC)) (fun i=>(R.w i:AC)) j (x:AC) (y:AC)
  cost : fac K * sizeH (ffDiv R.L) y ≤ R.c * rate C M j

variable {R:Result K C M S u N} {x x':K} {y y':R.L}

theorem Linked.step (a:Linked R j x y) (b:Linked R j x' y') (s:Step) :
    Linked R (j+1) (s.calc x x') (s.calc y y') := by
  constructor
  · exact ⟨s,x,y,x',y',a.track,b.track,by cases s <;>rfl,by cases s <;>rfl⟩
  · have h : sizeH (ffDiv R.L) (s.calc y y')≤sizeH (ffDiv R.L) y+sizeH (ffDiv R.L) y' := by
      cases s with
      | keep => exact Nat.le_add_right _ _
      | add => exact sizeH_add _ _ _
      | sub => exact sizeH_sub _ _ _
      | mul => exact sizeH_mul _ _ _
      | div =>
        by_cases hz:y'=0
        · simp [Step.calc,hz]
        exact sizeH_solve _ hz (div_mul_cancel₀ _ hz)
    apply (Nat.mul_le_mul_left (fac K) h).trans
    rw [mul_add,rate_succ,mul_add]
    exact Nat.add_le_add a.cost b.cost

theorem Linked.up (h:Linked R j x y) (hj:j≤k) : Linked R k x y := by
  induction k, hj using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.step ih .keep

theorem Linked.eq (h:Linked R j x y) (h':Linked R j x' y') (hj:j≤N) :
    x=x' ↔ y=y' := by
  have hh := R.good _ _ _ _ (h.up hj).track (h'.up hj).track
  simpa using hh

theorem param (R:Result K C M S u N) (i:β) : Linked R 0 (u i) (R.w i) := by
  constructor
  · exact .inr ⟨i,rfl,rfl⟩
  · apply (R.low i).trans
    simp [rate,Nat.mul_le_mul_left,Nat.mul_le_mul_right]

theorem scalar (R:Result K C M S u N) (hx:x∈S) (h:sizeH (ffDiv K) x≤M) :
    Linked R 0 x (IntermediateField.inclusion R.ext x) := by
  constructor
  · exact .inl ⟨Finset.mem_image_of_mem _ hx,rfl⟩
  · rw [R.eqn]
    apply Nat.mul_le_mul_left
    simp only [rate,pow_zero,one_mul]
    exact h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem Linked.add (h:Linked R j x y) (h':Linked R j x' y') :
    Linked R (j+1) (x+x') (y+y') := h.step h' .add

theorem Linked.sub (h:Linked R j x y) (h':Linked R j x' y') :
    Linked R (j+1) (x-x') (y-y') := h.step h' .sub

theorem Linked.mul (h:Linked R j x y) (h':Linked R j x' y') :
    Linked R (j+1) (x*x') (y*y') := h.step h' .mul

theorem Linked.div (h:Linked R j x y) (h':Linked R j x' y') :
    Linked R (j+1) (x/x') (y/y') := h.step h' .div

theorem accumulation (R:Result K C M S u N) (s:List ℕ) (f:ℕ→K) (g:ℕ→R.L)
    (zero:Linked R 0 0 0) (h:∀i∈s,Linked R 1 (f i) (g i)) :
    Linked R (s.length+1) (fs s f) (fs s g) := by
  induction s with
  | nil => exact zero.up (by simp)
  | cons a l ih =>
    rw [fs_cons,fs_cons,List.length_cons]
    exact ((h a (by simp)).up (by omega:1≤l.length+1)).add (ih
      (fun i hi=>h i (List.mem_cons_of_mem _ hi)))

abbrev Params (B:ℕ) := Bool × Fin (B+1)
variable {s:List ℕ} {B:ℕ}
def pack (B:ℕ) (s:List ℕ) (π:Bool→ℕ→K) (i:Params B) := π i.1 (s[i.2.val]?.getD 0)
def slot (B:ℕ) (s:List ℕ) (k:ℕ) : Fin (B+1) := ⟨min (s.idxOf k) B,by omega⟩
def repl {F:Type} (B:ℕ) (s:List ℕ) (w:Params B→F) (j:Bool) (k:ℕ) := w (j,slot B s k)

theorem proj {π:Bool→ℕ→K} (T:Result K C M S (pack B s π) N)
    {f:ℕ→K} (hs:s.length≤B) (hz:0∈S)
    (hf:∀i∈s,f i∈S ∧ sizeH (ffDiv K) (f i)≤M) (j:Bool) :
    Linked T (B+1) (projectRows s π f j)
      (projectRows s (repl B s T.w) (fun i=>IntermediateField.inclusion T.ext (f i)) j) := by
  unfold projectRows
  apply Linked.up _ (Nat.add_le_add_right hs 1)
  apply accumulation
  · simpa using scalar T hz (by simp)
  intro i hi
  have lt := List.idxOf_lt_length_iff.mpr hi
  have eq : pack B s π (j,slot B s i)=π j i := by
    simp only [pack,slot,min_eq_left (show s.idxOf i≤B by omega),List.getElem?_idxOf hi,
      Option.getD_some]
  have h := param T (j,slot B s i)
  rw [eq] at h
  exact h.mul (scalar T (hf i hi).1 (hf i hi).2)


end
end CapAuxLink101
#print axioms CapAuxLink101.Linked.eq
#print axioms CapAuxLink101.accumulation
#print axioms CapAuxLink101.proj
