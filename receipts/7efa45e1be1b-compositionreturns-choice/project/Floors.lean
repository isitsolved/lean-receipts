import Bijection
namespace FL

def push (a : Nat) : Seq × Seq → Seq × Seq
  | (n::ns,b::bs) => if a = b then ((n+1)::ns,b::bs) else (1::n::ns,a::b::bs)
  | _ => ([1],[a])

def split : Seq → Seq × Seq
  | [] => ([],[])
  | a::as => push a (split as)

def expand : Seq → Seq → Seq
  | n::ns,a::as => List.replicate n a ++ expand ns as
  | _,_ => []

def Positive (s : Seq) : Prop := ∀ n ∈ s, 0 < n

theorem expansion {l p : Seq} (e : p.length = l.length) :
    (expand l p).length = l.sum ∧ ∀ x ∈ expand l p, x ∈ p := by
  induction l generalizing p with
  | nil => cases p <;> simp [expand] at *
  | cons n ns ih =>
    cases p with
    | nil => simp at e
    | cons a as =>
      obtain ⟨len,mem⟩ := ih (p:=as) (by simpa using e)
      rw [expand]
      refine ⟨by simp [len],?_⟩
      intro x m
      rcases List.mem_append.mp m with h|h
      · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp h).2)
      · exact List.mem_cons.mpr (Or.inr (mem x h))

theorem expand_weak {l p : Seq} (e : p.length = l.length) (hp : Strict p) :
    Weak (expand l p) := by
  induction l generalizing p with
  | nil => simp [expand,Weak]
  | cons n ns ih =>
    cases p with
    | nil => simp at e
    | cons a as =>
      have t : as.length = ns.length := by simpa using e
      rw [expand,Weak,List.pairwise_append]
      obtain ⟨lt,st⟩ := List.pairwise_cons.mp hp
      refine ⟨List.pairwise_replicate.mpr (Or.inr (Nat.le_refl _)),ih t st,?_⟩
      intro x m y r
      rw [(List.mem_replicate.mp m).2]
      exact Nat.le_of_lt (lt y ((expansion t).2 y r))

theorem split_ok {s l p : Seq} (w : Weak s) (h : split s = (l,p)) :
    Positive l ∧ Strict p ∧ p.length = l.length ∧ expand l p = s ∧
    ∀ x ∈ p, x ∈ s := by
  induction s generalizing l p with
  | nil =>
    simp [split] at h
    obtain ⟨rfl,rfl⟩ := h
    simp [Positive,Strict,expand]
  | cons a s ih =>
    obtain ⟨ws,rs⟩ := List.pairwise_cons.mp w
    obtain ⟨ns,bs,r⟩ : ∃ ns bs, split s = (ns,bs) := ⟨_,_,rfl⟩
    obtain ⟨pos,st,len,ex,mem⟩ := ih rs r
    rw [split,r] at h
    cases ns <;> cases bs <;> try simp at len; done
    · simp [push] at h
      obtain ⟨rfl,rfl⟩ := h
      simp [expand] at ex
      simp [Positive,Strict,expand,ex]
    · rename_i n ns b bs
      have ab := ws b (mem b (by simp))
      rw [push] at h
      split at h
      · rename_i eq
        subst a
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨?_,st,len,?_,fun x m => List.mem_cons_of_mem _ (mem x m)⟩
        · simp [Positive] at pos ⊢; exact pos.2
        · rw [expand,List.replicate_succ,List.cons_append]
          exact congrArg (List.cons b) ex
      · rename_i ne
        simp at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨by simpa [Positive] using pos,?_,by simpa using len,?_,?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨?_,st⟩
          intro x m
          rcases List.mem_cons.mp m with rfl|v
          · omega
          · have t := (List.pairwise_cons.mp st).1 x v; omega
        · rw [expand,ex]; rfl
        · intro x m
          rcases List.mem_cons.mp m with rfl|v
          · simp
          · exact List.mem_cons_of_mem _ (mem x v)

theorem split_expand {l p : Seq} (pos : Positive l) (st : Strict p)
    (len : p.length = l.length) : split (expand l p) = (l,p) := by
  induction l generalizing p with
  | nil => cases p <;> simp [split,expand] at *
  | cons n ns ih =>
    cases p with
    | nil => simp at len
    | cons a as =>
      simp only [Positive,List.forall_mem_cons] at pos
      obtain ⟨lt,ts⟩ := List.pairwise_cons.mp st
      have l' : as.length = ns.length := by simpa using len
      have rec' := ih pos.2 ts l'
      rw [expand]
      cases n with
      | zero => omega
      | succ n =>
        clear pos len
        induction n with
        | zero =>
          rw [List.replicate_succ,List.cons_append,List.replicate_zero,List.nil_append,split,rec']
          cases ns <;> cases as <;> try simp at l'; done
          · rfl
          · rename_i k ks b bs
            simp [push, Nat.ne_of_lt (lt b (by simp))]
        | succ n ih' =>
          rw [List.replicate_succ,List.cons_append,split,ih',push,if_pos rfl]
end FL
