import Stage
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
namespace Trip.A486
theorem exchange (i j : Start) (p c q : W) (m : Mat) (a b d : Nat)
    (h : Top i j (p ++ ys a ++ c ++ ys b ++ q))
    (hm : ∀ v, play c v = ap m v)
    (hf : Favors d (play p (init i)) (play q.reverse (init j)) m) :
    a ≤ b+d := by
  cases a with
  | zero => omega
  | succ a =>
    by_cases ha : b+d ≤ a
    · have h' := h i j (p ++ ys a ++ c ++ ys (b+1) ++ q)
        (by simp only [size,wt_cat,wt_ys]; omega)
      unfold val at h'
      rw [play_cat,play_cat _ q,back q,back q] at h'
      simp only [play_cat,play_ys,hm] at h'
      exact False.elim (Int.not_le.mpr (hf a b ha) h')
    · omega
theorem revertTop {i j : Start} {w : W} (h : Top i j w) : Top j i w.reverse := by
  intro i' j' w' e
  rw [← reverseVal]
  exact h _ _ _ (e.trans (reverseSize _ _ _).symm)
theorem ctxt0 (n : Nat) : Context (ap (pow n) a0) := by
  rw [← play_ys]; exact ctx .z _
theorem ctxt1 (n k : Nat) : Context (ap (pow n) (ap A (ap (pow k) a0))) := by
  have h := ctx .z (ys k ++ [.z] ++ ys n)
  simp only [play_cat,play_ys,play,mat,init] at h
  exact h
theorem ctxtP (k : Nat) : Context (ap (pow k) (ap A a3)) := by
  have h := ctx .a ([.z] ++ ys k)
  simp only [play_cat,play_ys,play,mat,init] at h
  exact h
theorem arrange0 (a b : Nat) (h : Top .z .z (ys a ++ [.z] ++ ys b)) :
    a ≤ b+1 ∧ b ≤ a+1 := by
  have t0 : a ≤ b+1 := by
    apply exchange .z .z (([] : W)) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact oo
  have t1 : b ≤ a+1 := by
    apply exchange .z .z (([] : W)) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact oo
  exact ⟨t0,t1⟩
theorem arrange2 (a b : Nat) (h : Top .z .z ([.b] ++ ys a ++ [.b] ++ ys b ++ [.b])) :
    a ≤ b+1 ∧ b ≤ a+1 := by
  have t0 : a ≤ b+1 := by
    apply exchange .z .z ([.b]) ([.b]) ([.b]) B4
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact bb
  have t1 : b ≤ a+1 := by
    apply exchange .z .z ([.b]) ([.b]) ([.b]) B4
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact bb
  exact ⟨t0,t1⟩
theorem arrange5 (a b : Nat) (h : Top .b .z (ys a ++ [.b] ++ ys b ++ [.b])) :
    a ≤ b+1 ∧ b ≤ a+0 := by
  have t0 : a ≤ b+1 := by
    apply exchange .b .z (([] : W)) ([.b]) ([.b]) B4
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact zb
  have t1 : b ≤ a+0 := by
    apply exchange .z .b ([.b]) ([.b]) (([] : W)) B4
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact bz
  exact ⟨t0,t1⟩
theorem arrange6 (a b c d : Nat) (h : Top .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)) :
    a ≤ b+1 ∧ b ≤ a+0 ∧ a ≤ c+1 ∧ c ≤ a+0 ∧ d ≤ b+1 ∧ b ≤ d+0 ∧ d ≤ c+1 ∧ c ≤ d+0 := by
  have t0 : a ≤ b+1 := by
    apply exchange .z .z (([] : W)) ([.z]) ([.z] ++ ys c ++ [.z] ++ ys d) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou (ctxt1 c d)
  have t1 : b ≤ a+0 := by
    apply exchange .z .z (ys d ++ [.z] ++ ys c ++ [.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo (ctxt1 c d)
  have t2 : a ≤ c+1 := by
    apply exchange .z .z (([] : W)) ([.z] ++ ys b ++ [.z]) ([.z] ++ ys d) (twice (pow b))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou2 b (ctxt0 d)
  have t3 : c ≤ a+0 := by
    apply exchange .z .z (ys d ++ [.z]) ([.z] ++ ys b ++ [.z]) (([] : W)) (twice (pow b))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo2 b (ctxt0 d)
  have t4 : d ≤ b+1 := by
    apply exchange .z .z (([] : W)) ([.z] ++ ys c ++ [.z]) ([.z] ++ ys a) (twice (pow c))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou2 c (ctxt0 a)
  have t5 : b ≤ d+0 := by
    apply exchange .z .z (ys a ++ [.z]) ([.z] ++ ys c ++ [.z]) (([] : W)) (twice (pow c))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo2 c (ctxt0 a)
  have t6 : d ≤ c+1 := by
    apply exchange .z .z (([] : W)) ([.z]) ([.z] ++ ys b ++ [.z] ++ ys a) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou (ctxt1 b a)
  have t7 : c ≤ d+0 := by
    apply exchange .z .z (ys a ++ [.z] ++ ys b ++ [.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo (ctxt1 b a)
  exact ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩
theorem arrange9 (a b c : Nat) (h : Top .a .z ([.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) :
    a ≤ b+0 ∧ b ≤ a+1 ∧ b ≤ c+0 ∧ c ≤ b+1 ∧ a ≤ c+0 ∧ c ≤ a+1 := by
  have t0 : a ≤ b+0 := by
    apply exchange .a .z ([.z]) ([.z]) ([.z] ++ ys c) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact pu c
  have t1 : b ≤ a+1 := by
    apply exchange .z .a (ys c ++ [.z]) ([.z]) ([.z]) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact up c
  have t2 : b ≤ c+0 := by
    apply exchange .a .z ([.z] ++ ys a ++ [.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo (ctxtP a)
  have t3 : c ≤ b+1 := by
    apply exchange .z .a (([] : W)) ([.z]) ([.z] ++ ys a ++ [.z]) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou (ctxtP a)
  have t4 : a ≤ c+0 := by
    apply exchange .a .z ([.z]) ([.z] ++ ys b ++ [.z]) (([] : W)) (twice (pow b))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact po2 b
  have t5 : c ≤ a+1 := by
    apply exchange .z .a (([] : W)) ([.z] ++ ys b ++ [.z]) ([.z]) (twice (pow b))
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact op2 b
  exact ⟨t0,t1,t2,t3,t4,t5⟩
theorem arrange10 (a b c : Nat) (h : Top .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) :
    a ≤ b+1 ∧ b ≤ a+0 ∧ b ≤ c+0 ∧ c ≤ b+1 := by
  have t0 : a ≤ b+1 := by
    apply exchange .z .z (([] : W)) ([.z]) ([.z] ++ ys c) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou (ctxt0 c)
  have t1 : b ≤ a+0 := by
    apply exchange .z .z (ys c ++ [.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo (ctxt0 c)
  have t2 : b ≤ c+0 := by
    apply exchange .z .z (ys a ++ [.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact uo (ctxt0 a)
  have t3 : c ≤ b+1 := by
    apply exchange .z .z (([] : W)) ([.z]) ([.z] ++ ys a) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact ou (ctxt0 a)
  exact ⟨t0,t1,t2,t3⟩
theorem arrange13 (a b : Nat) (h : Top .a .z ([.z] ++ ys a ++ [.z] ++ ys b)) :
    a ≤ b+0 ∧ b ≤ a+1 := by
  have t0 : a ≤ b+0 := by
    apply exchange .a .z ([.z]) ([.z]) (([] : W)) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact po
  have t1 : b ≤ a+1 := by
    apply exchange .z .a (([] : W)) ([.z]) ([.z]) A
    · simpa only [List.reverse_append,ysrev,List.reverse_singleton,List.append_assoc,List.append_nil,List.nil_append] using revertTop h
    · intro v; simp only [play_cat,play_ys,play,mat,twice,evmm]
    · simp only [List.reverse_append,ysrev,List.reverse_singleton,List.reverse_nil,play_cat,play_ys,play,mat,init]
      exact op
  exact ⟨t0,t1⟩
end Trip.A486
