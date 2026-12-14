import Floors
namespace FL

def sample (b : Seq) : Seq → Seq
  | [] => []
  | n::ns => val b 0 :: sample (b.drop n) ns

@[simp] theorem sample_len (b l : Seq) : (sample b l).length = l.length := by
  induction l generalizing b with
  | nil => rfl
  | cons n ns ih => simp [sample,ih]

theorem sample_ok {b l : Seq} (hb : Weak b) (pl : Positive l) (e : l.sum = b.length) :
    Weak (sample b l) ∧ ∀ x ∈ sample b l, x ∈ b := by
  induction l generalizing b with
  | nil => simp [sample,Weak]
  | cons n ns ih =>
    simp only [Positive,List.forall_mem_cons] at pl
    simp only [List.sum_cons] at e
    obtain ⟨w,m⟩ := ih (b:=b.drop n) (List.Pairwise.drop hb) pl.2
      (by rw [List.length_drop]; omega)
    have mem : ∀ x ∈ sample (b.drop n) ns, x ∈ b :=
      fun x h => List.mem_of_mem_drop (m x h)
    rw [sample]
    constructor
    · apply List.pairwise_cons.mpr
      refine ⟨?_,w⟩
      intro x h
      obtain ⟨i,hi,rfl⟩ := member (mem x h)
      exact hb.mono (Nat.zero_le _) hi
    · simp only [List.forall_mem_cons]
      exact ⟨at_mem (by omega),mem⟩

def Below (x b : Seq) := ∀ i, i < x.length → val x i ≤ val b i

theorem floor_bound {b x : Seq} {a n : Nat} (w : Weak b) (pn : 0 < n)
    (len : n + x.length = b.length) :
    Below (List.replicate n a ++ x) b ↔ a ≤ val b 0 ∧ Below x (b.drop n) := by
  have shift (i : Nat) : val (b.drop n) i = val b (n+i) := by
    simp [val]
  have lt (i : Nat) (h : i < n) :
      val (List.replicate n a ++ x) i = a := by
    rw [at_lt (by simp; omega : i < (List.replicate n a ++ x).length)]
    rw [List.getElem_append_left (by simpa using h),List.getElem_replicate]
  have ge (i : Nat) (h : i < x.length) :
      val (List.replicate n a ++ x) (n+i) = val x i := by
    rw [at_lt (by simp; omega : n+i < (List.replicate n a ++ x).length)]
    rw [List.getElem_append_right (by simp)]
    simp [val,h]
  constructor
  · intro f
    have r := f 0 (by simp; omega)
    rw [lt 0 pn] at r
    refine ⟨r,?_⟩
    intro i hi
    rw [shift,← ge i hi]
    apply f; simp; omega
  · rintro ⟨a0,g⟩ i hi
    simp only [List.length_append,List.length_replicate] at hi
    by_cases h : i < n
    · rw [lt i h]
      exact Nat.le_trans a0 (w.mono (Nat.zero_le _) (by omega))
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      rw [ge j (by omega),← shift]
      exact g j (by omega)

theorem sample_iff {b p l : Seq} (hb : Weak b) (pl : Positive l) (e : l.sum = b.length)
    (s : p.length = l.length) :
    Below (expand l p) b ↔ Below p (sample b l) := by
  induction l generalizing p b with
  | nil => cases p <;> simp [Below,expand] at *
  | cons n ns ih =>
    cases p with
    | nil => simp at s
    | cons a as =>
      simp only [Positive,List.forall_mem_cons] at pl
      simp only [List.sum_cons] at e
      have l' : as.length = ns.length := by simpa using s
      rw [expand,floor_bound hb pl.1 (by rw [(expansion l').1,e]),
          ih (List.Pairwise.drop hb) pl.2 (by rw [List.length_drop]; omega) l',sample]
      constructor
      · rintro ⟨h,f⟩ (_|i) hi
        · exact h
        · exact f i (by simpa using hi)
      · intro f; exact ⟨f 0 (by simp),fun i hi => f (i+1) (by simpa using hi)⟩
end FL
