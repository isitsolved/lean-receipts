import Contact
namespace FL
def Strict (s : Seq) := s.Pairwise (· < ·)
def Weak (s : Seq) := s.Pairwise (· ≤ ·)
def val (s : Seq) (i : Nat) := s[i]?.getD 0
theorem at_lt {s : Seq} {i : Nat} (h : i < s.length) : val s i = s[i] := by
  simp [val,h]
@[simp] theorem at_zero (a : Nat) (s : Seq) : val (a::s) 0 = a := rfl
@[simp] theorem at_succ (a : Nat) (s : Seq) (i : Nat) :
    val (a::s) (i+1) = val s i := rfl
theorem at_mem {s : Seq} {i : Nat} (h : i < s.length) : val s i ∈ s := by
  rw [at_lt h]; exact List.getElem_mem h
theorem member {s : Seq} {a : Nat} (m : a ∈ s) :
    ∃ i, i < s.length ∧ val s i = a := by
  obtain ⟨i,h,e⟩ := List.getElem_of_mem m
  exact ⟨i,h,(at_lt h).trans e⟩
theorem same {s t : Seq} (l : s.length = t.length)
    (e : ∀ i, i < s.length → val s i = val t i) : s = t := by
  apply List.ext_getElem l
  intro i hi hj
  rw [← at_lt hi,← at_lt hj]; exact e i hi
theorem Strict.inc {s : Seq} (h : Strict s) {i j : Nat} (ij : i < j)
    (hj : j < s.length) : val s i < val s j := by
  have hi := Nat.lt_trans ij hj
  rw [at_lt hi,at_lt hj]
  exact List.pairwise_iff_getElem.mp h i j hi hj ij
theorem Weak.mono {s : Seq} (h : Weak s) {i j : Nat} (ij : i ≤ j)
    (hj : j < s.length) : val s i ≤ val s j := by
  rcases Nat.eq_or_lt_of_le ij with rfl|e
  · exact Nat.le_refl _
  have hi := Nat.lt_trans e hj
  rw [at_lt hi,at_lt hj]
  exact List.pairwise_iff_getElem.mp h i j hi hj e
theorem strict_of {s : Seq} (h : ∀ i j, i < j → j < s.length → val s i < val s j) :
    Strict s := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  rw [← at_lt hi,← at_lt hj]; exact h i j ij hj
theorem weak_of {s : Seq} (h : ∀ i j, i < j → j < s.length → val s i ≤ val s j) :
    Weak s := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  rw [← at_lt hi,← at_lt hj]; exact h i j ij hj
theorem Strict.weak {s : Seq} (h : Strict s) : Weak s :=
  List.Pairwise.imp (fun e => Nat.le_of_lt e) h

def rank (s : Seq) (h : Nat) := (s.filter (· < h)).length

theorem rank_le (s : Seq) (h : Nat) : rank s h ≤ s.length :=
  List.length_filter_le _ _
theorem rank_spec {s : Seq} (hs : Weak s) {i : Nat} (hi : i < s.length) (h : Nat) :
    i < rank s h ↔ val s i < h := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    simp only [Weak,List.pairwise_cons] at hs
    by_cases e : a < h
    · have eq : rank (a::s) h = rank s h + 1 := by simp [rank,e]
      rw [eq]
      cases i with
      | zero => simp [e]
      | succ i => simpa using ih hs.2 (i:=i) (by simpa using hi)
    · have eq : rank (a::s) h = 0 := by
        unfold rank
        rw [List.filter_eq_nil_iff.mpr]
        · rfl
        intro x hx
        have ax : a ≤ x := by
          rcases List.mem_cons.mp hx with rfl|m
          · exact Nat.le_refl _
          · exact hs.1 x m
        simp; omega
      have ax : a ≤ val (a::s) i :=
        Weak.mono (s:=a::s) (List.pairwise_cons.mpr hs) (Nat.zero_le i) hi
      rw [eq]; omega

theorem rank_val {s : Seq} (hs : Strict s) {i : Nat} (hi : i < s.length) :
    rank s (val s i) = i := by
  have u := rank_spec hs.weak hi (val s i)
  apply Nat.le_antisymm (by omega)
  apply Nat.le_of_not_gt; intro e
  have l := Nat.lt_trans e hi
  have r := (rank_spec hs.weak l (val s i)).mpr (hs.inc e hi)
  omega

theorem rank_mem {s : Seq} (hs : Strict s) {a : Nat} (m : a ∈ s) :
    rank s a < s.length ∧ val s (rank s a) = a := by
  obtain ⟨i,h,rfl⟩ := member m
  rw [rank_val hs h]
  exact ⟨h,rfl⟩

theorem rank_order {s : Seq} (hs : Strict s) {a : Nat} (m : a ∈ s) (h : Nat) :
    rank s a < rank s h ↔ a < h := by
  obtain ⟨hi,e⟩ := rank_mem hs m
  simpa only [e] using rank_spec hs.weak hi h

theorem rise_iff (l : Nat) (s : Seq) :
    Rise l s ↔ Weak s ∧ ∀ x ∈ s, l ≤ x := by
  induction s generalizing l with
  | nil => simp [Rise,Weak]
  | cons a s ih =>
    rw [Rise,ih]
    simp only [Weak,List.pairwise_cons,List.forall_mem_cons]
    constructor
    · rintro ⟨la,r,b⟩; exact ⟨⟨b,r⟩,la,fun x m => Nat.le_trans la (b x m)⟩
    · rintro ⟨⟨b,r⟩,la,_⟩; exact ⟨la,r,b⟩

theorem fits_iff (l : Nat) (u x : Seq) :
    Fits l u x ↔ Rise l x ∧ x.length = u.length ∧
      ∀ i, i < x.length → val x i ≤ val u i := by
  induction u generalizing l x with
  | nil => cases x <;> simp [Fits,Rise]
  | cons a us ih =>
    cases x with
    | nil => simp [Fits]
    | cons b xs =>
      simp only [Fits,ih,Rise,List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨lb,ba,r,e,h⟩
        refine ⟨⟨lb,r⟩,e,?_⟩
        rintro (_|i) hi
        · exact ba
        · exact h i (by omega)
      · rintro ⟨⟨lb,r⟩,e,h⟩
        exact ⟨lb,h 0 (by omega),r,e,fun i hi => h (i+1) (by omega)⟩
end FL
