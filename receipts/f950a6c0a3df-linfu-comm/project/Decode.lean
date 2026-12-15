import Counts
namespace LF
def enc (w : W) := w.map Nat.succ
def dec (w : W) := w.map Nat.pred
def alphabet (n : Nat) := enc (List.range n)
def inversions (n : Nat) := (ipool (alphabet n)).map dec
def repeatsR : W → Nat
 | [] => 0
 | a::w => (if a ∈ w then 1 else 0) + repeatsR w
def rep (w : W) := repeatsR w.reverse
def S (n : Nat) : score := fun w =>
  let h := enc (hits (List.range n) w)
  ⟨⟨w.count 0,h.length,rmin w,rep w⟩,mex (alphabet n) (enc w),hi h⟩

variable {s w : W} {n : Nat}
theorem alpha_eq (n : Nat) : alphabet n = List.range' 1 n := by
  unfold alphabet enc
  rw [List.range_eq_range',show Nat.succ = fun i => 1+i by funext i; omega,
    List.map_add_range']
theorem alpha_good (n : Nat) : good (alphabet n) := by
  rw [alpha_eq]; exact List.pairwise_lt_range' 1
theorem alpha_pos (n : Nat) : pos (alphabet n) := by
  intro i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  omega
theorem dec_enc (w : W) : dec (enc w) = w := by simp [enc,dec,Function.comp_def]
theorem enc_dec (h : pos w) : enc (dec w) = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have u := h i List.mem_cons_self
    have e : enc (dec w) = w := ih (fun j a => h _ (List.mem_cons_of_mem _ a))
    change i.pred.succ :: enc (dec w) = _
    rw [e,Nat.succ_pred_eq_of_pos u]
theorem bound_enc (s w : W) : bound (enc s) (enc w) ↔ bound s w := by
  induction s generalizing w with
  | nil => cases w <;> rfl
  | cons i s ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      change (a+1 ≤ i+1 ∧ bound (enc s) (enc w)) ↔ _
      rw [ih,Nat.succ_le_succ_iff]; rfl
theorem check_enc (i b : Nat) (w : W) : checkAt (i+1) b (enc w) ↔ checkAt i b w := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    rw [show enc (a::w) = (a+1)::enc w from rfl,checkAt,checkAt]
    simp only [Nat.succ_lt_succ_iff,Nat.succ.injEq,ih]
theorem inv_enc (s w : W) : inv (enc s) (enc w) ↔ inv s w := by
  have t : enc w ⊆ enc s ↔ w ⊆ s := by
    simp [enc,List.subset_def]
  rw [inv,inv,t,bound_enc]
  have e : ∀ i, checkAt (Nat.succ i) 0 (enc w) ↔ checkAt i 0 w := fun i => check_enc i 0 w
  simp only [enc,List.forall_mem_map] at e ⊢
  simp only [e]
theorem encoded_pos (h : w ∈ ipool (alphabet n)) : pos w :=
  fun i a => alpha_pos n i ((((ipool_ok (alpha_good n)).2 _).mp h).1 a)

theorem inv_ok (n : Nat) : (inversions n).Nodup ∧ ∀ w, w ∈ inversions n ↔ inv (List.range n) w := by
  have h := ipool_ok (alpha_good n)
  constructor
  · apply unique_map h.1
    intro a u b v e
    rw [← enc_dec (encoded_pos u),← enc_dec (encoded_pos v),e]
  intro w
  rw [inversions,List.mem_map,← inv_enc,← show alphabet n = enc (List.range n) from rfl,← h.2]
  constructor
  · rintro ⟨y,a,rfl⟩; rw [enc_dec (encoded_pos a)]; exact a
  · exact fun a => ⟨enc w,a,dec_enc w⟩

theorem absent_rep (hs : s.Nodup) (hw : w ⊆ s) :
    (absent s w).length + w.length = s.length + repeatsR w := by
  induction w with
  | nil => simp [absent,repeatsR]
  | cons a w ih =>
    have t : a ∈ s := hw List.mem_cons_self
    have d : (absent s w).Nodup := hs.sublist List.filter_sublist
    have e : absent s (a::w) = (absent s w).erase a := by
      rw [d.erase_eq_filter]
      simp only [absent,List.filter_filter]
      congr 1; funext i
      by_cases h : i=a <;> simp [h, bne_iff_ne]
    have p : a ∈ absent s w ↔ a ∉ w := by simp [absent,t]
    have j := ih (fun _ u => hw (List.mem_cons_of_mem _ u))
    rw [e,List.length_erase,List.length_cons,repeatsR]
    by_cases v : a ∈ w
    · simp [v,show a ∉ absent s w by simp [p,v]]; omega
    · have a' := p.mpr v
      have := List.length_pos_of_mem a'
      rw [if_pos a',if_neg v]; omega

theorem rep_eq (hs : s.Nodup) (hw : w ⊆ s) (he : w.length=s.length) :
    (absent s w).length = rep w := by
  have r := absent_rep (w:=w.reverse) hs (by simpa using hw)
  have e : absent s w.reverse = absent s w := by simp [absent]
  rw [e,List.length_reverse,he] at r
  unfold rep; omega

theorem hits_enc (s w : W) : hits (enc s) (enc w) = enc (hits s w) := by
  induction s generalizing w with
  | nil => rfl
  | cons i s ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      rw [show enc (i::s) = (i+1)::enc s from rfl,show enc (a::w) = (a+1)::enc w from rfl,
        hits,hits,ih]
      simp only [Nat.succ.injEq]
      split <;> rfl
theorem rmin_enc (w : W) : rmin (enc w) = rmin w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [show enc (i::w) = (i+1)::enc w from rfl,rmin_cons,rmin_cons,ih]
    simp [small,enc]; grind
theorem score_eq (h : inv (List.range n) w) : I (alphabet n) (enc w) = S n w := by
  have e : (absent (alphabet n) (enc w)).length = (absent (List.range n) w).length := by
    simp [alphabet,absent,enc,List.filter_map,Function.comp_def]
  have a : (enc w).count ((alphabet n).headD 0) = w.count 0 := by
    cases n with
    | zero =>
      have l := bound_len h.2.1
      simp at l; simp [l,enc]
    | succ n =>
      have q : (alphabet (n+1)).headD 0 = 1 := by simp [alphabet,List.range_succ_eq_map,enc]
      rw [q]; clear h e
      induction w <;> simp_all [enc,List.count_cons]
  simp only [I,S,a,rmin_enc,e,rep_eq List.nodup_range h.1 (bound_len h.2.1)]
  simp only [alphabet,hits_enc]
end LF
