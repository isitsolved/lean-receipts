import Few
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
namespace Trip.A486
abbrev success (a b : Mat) (x y z w : Vec) := pair (ap a x) y < pair (ap b z) w
theorem testDiff (p : Probe) (x y z w : Vec)
    (h : ∀ a b, p a b = true → success a b x y z w)
    (l : List (Mat × Mat)) (ks : List Nat) (e : ks.length = l.length) (a b : Mat)
    (ok : scan p l a b = true) : success (evalsM l ks a b).1 (evalsM l ks a b).2 x y z w := by
  induction l generalizing ks a b with
  | nil => exact h _ _ ok
  | cons cd l ih =>
    obtain ⟨c,d⟩ := cd
    cases ks with
    | nil => simp at e
    | cons k ks =>
      simp only [scan,Bool.and_eq_true] at ok
      simp only [List.length_cons,Nat.succ.injEq] at e
      let g := fun m => evalsM l ks (c ⬝ (m ⬝ a)) (d ⬝ (m ⬝ b))
      refine gap (fun m => success (g m).1 (g m).2 x y z w) ?_ ?_ ?_ ?_ k
      · intro t u ht hu
        simp only [g,success,sumL,sumR,evalplus,EvSum,pairAdd] at ht hu ⊢
        omega
      · simp only [g,one_mul]; exact ih ks e _ _ ok.1.1
      · exact ih ks e _ _ ok.1.2
      · exact ih ks e _ _ ok.2

theorem finishDiff (x y z w : Vec) (l : List (Mat × Mat)) (ks : List Nat) (a b : Mat)
    (e : ks.length = l.length)
    (ok : scan (fun c d => decide (success c d x y z w)) l a b = true) :
    success (evalsM l ks a b).1 (evalsM l ks a b).2 x y z w :=
  testDiff (fun c d => decide (success c d x y z w)) x y z w
    (fun _ _ h => of_decide_eq_true h) l ks e a b ok
inductive Canon : Start → Start → W → Prop
 | r0 (a b : Nat) : Canon .z .z (ys a ++ [.z] ++ ys b)
 | r1 (a b : Nat) : Canon .b .z (ys a ++ [.b] ++ ys b)
 | r2 (a b c d : Nat) : Canon .z .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)
 | r3 (a b : Nat) : Canon .a .z (ys a ++ [.z] ++ ys b)
 | r4 (a : Nat) : Canon .z .z (ys a)
 | r5 (a b c : Nat) : Canon .b .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)
 | r6 (a b c d : Nat) : Canon .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)
 | r7 (a : Nat) : Canon .a .z (ys a)
 | r8 (a b : Nat) : Canon .z .z (ys a ++ [.b] ++ ys b)
 | r9 (a b c d : Nat) : Canon .a .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)
 | r10 (a b c : Nat) : Canon .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)
 | r11 (a : Nat) : Canon .b .z (ys a)
 | r12 (a b c : Nat) : Canon .z .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)
 | r13 (a b c : Nat) : Canon .a .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)
theorem ep0 (a b : Nat) (h : Top .a .z (ys a ++ [.b] ++ ys b))
    (hn : 100 ≤ size .a .z (ys a ++ [.b] ++ ys b)) : False := by
  have hh := h .b .z ([.a] ++ ys a ++ ys b) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .z) (init .b) (init .z) [(B4,I),(I,I)] [a,b] (I) (Y) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep1 (a b c : Nat) (h : Top .a .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c))
    (hn : 100 ≤ size .a .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)) : False := by
  have hh := h .b .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .z) (init .b) (init .z) [(B4,I),(B4,I),(I,Y ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep2 (a b c d : Nat) (h : Top .a .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d))
    (hn : 100 ≤ size .a .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)) : False := by
  have hh := h .b .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .z) (init .b) (init .z) [(B4,I),(B4,I),(B4,I),(I,Y ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep3 (a : Nat) (h : Top .a .a (ys a))
    (hn : 100 ≤ size .a .a (ys a)) : False := by
  simp only [size,age,wt_cat,wt,wt_ys,cost] at hn
  have cases_n : (1 ≤ a) := by omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
  have hh := h .z .z (ys a ++ [.z] ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(Y,A ⬝ A)] [a] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep4 (a b : Nat) (h : Top .a .a (ys a ++ [.z] ++ ys b))
    (hn : 100 ≤ size .a .a (ys a ++ [.z] ++ ys b)) : False := by
  simp only [size,age,wt_cat,wt,wt_ys,cost] at hn
  have cases_n : (1 ≤ a) ∨ (1 ≤ b) := by omega
  rcases cases_n with e|e
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    have hh := h .z .z (ys a ++ ys b ++ [.z] ++ [.z] ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A ⬝ Y,I),(I,A ⬝ A ⬝ A)] [a,b] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have hh := h .z .z (ys a ++ ys b ++ [.z] ++ [.z] ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A,I),(Y,A ⬝ A ⬝ A)] [a,b] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
theorem ep5 (a b c : Nat) (h : Top .a .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c))
    (hn : 100 ≤ size .a .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) : False := by
  simp only [size,age,wt_cat,wt,wt_ys,cost] at hn
  have cases_n : (2 ≤ a) ∨ (2 ≤ b) ∨ (2 ≤ c) ∨ (1 ≤ a ∧ 1 ≤ b) ∨ (1 ≤ a ∧ 1 ≤ c) ∨ (1 ≤ b ∧ 1 ≤ c) := by omega
  rcases cases_n with e|e|e|e|e|e
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A ⬝ Y ⬝ Y,I),(A,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ b by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A,I),(A ⬝ Y ⬝ Y,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ c by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A,I),(A,I),(Y ⬝ Y,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A ⬝ Y,I),(A ⬝ Y,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A ⬝ Y,I),(A,I),(Y,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A,I),(A ⬝ Y,I),(Y,B4 ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
theorem ep6 (a b c d : Nat) (h : Top .a .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d))
    (hn : 100 ≤ size .a .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(A,I),(A,I),(A,I),(I,B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep7 (a b : Nat) (h : Top .a .a (ys a ++ [.b] ++ ys b))
    (hn : 100 ≤ size .a .a (ys a ++ [.b] ++ ys b)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(B4,I),(I,Y ⬝ A)] [a,b] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep8 (a b c : Nat) (h : Top .a .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c))
    (hn : 100 ≤ size .a .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)) : False := by
  have hh := h .z .z ([.a] ++ [.a] ++ [.a] ++ ys a ++ ys b ++ ys c) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(B4,I),(B4,I),(I,I)] [a,b,c] (I) (Y ⬝ Y ⬝ Y) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep9 (a b c d : Nat) (h : Top .a .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d))
    (hn : 100 ≤ size .a .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.a] ++ [.a] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .a) (init .a) (init .z) (init .z) [(B4,I),(B4,I),(B4,I),(I,Y ⬝ Y ⬝ Y ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep10 (a b : Nat) (h : Top .b .z (ys a ++ [.z] ++ ys b))
    (hn : 100 ≤ size .b .z (ys a ++ [.z] ++ ys b)) : False := by
  have hh := h .a .z ([.a] ++ ys a ++ ys b) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .z) (init .a) (init .z) [(A,I),(I,I)] [a,b] (I) (Y) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep11 (a b c : Nat) (h : Top .b .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c))
    (hn : 100 ≤ size .b .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) : False := by
  have hh := h .a .z (ys a ++ ys b ++ ys c ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .z) (init .a) (init .z) [(A,I),(A,I),(I,Y ⬝ A)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep12 (a b c d : Nat) (h : Top .b .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d))
    (hn : 100 ≤ size .b .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)) : False := by
  have hh := h .a .z (ys a ++ ys b ++ ys c ++ ys d ++ [.z] ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .z) (init .a) (init .z) [(A,I),(A,I),(A,I),(I,Y ⬝ A ⬝ A)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep13 (a b c d : Nat) (h : Top .b .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d))
    (hn : 100 ≤ size .b .z (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)) : False := by
  have hh := h .a .z ([.z] ++ ys a ++ ys b ++ ys c ++ ys d ++ [.z] ++ [.z] ++ [.a] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .z) (init .a) (init .z) [(B4,I),(B4,I),(B4,I),(I,Y ⬝ Y ⬝ A ⬝ A)] [a,b,c,d] (I) (A) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep14 (a : Nat) (h : Top .b .a (ys a))
    (hn : 100 ≤ size .b .a (ys a)) : False := by
  have hh := h .z .z (ys a ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(I,A)] [a] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep15 (a b : Nat) (h : Top .b .a (ys a ++ [.z] ++ ys b))
    (hn : 100 ≤ size .b .a (ys a ++ [.z] ++ ys b)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ [.z] ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A,I),(I,A ⬝ A)] [a,b] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep16 (a b c : Nat) (h : Top .b .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c))
    (hn : 100 ≤ size .b .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.z] ++ [.z] ++ [.z]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A,I),(A,I),(I,A ⬝ A ⬝ A)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep17 (a b c d : Nat) (h : Top .b .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d))
    (hn : 100 ≤ size .b .a (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)) : False := by
  simp only [size,age,wt_cat,wt,wt_ys,cost] at hn
  have cases_n : (1 ≤ a) ∨ (1 ≤ b) ∨ (1 ≤ c) ∨ (1 ≤ d) := by omega
  rcases cases_n with e|e|e|e
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A ⬝ Y,I),(A,I),(A,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A,I),(A ⬝ Y,I),(A,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A,I),(A,I),(A ⬝ Y,I),(I,B4 ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.b]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
    have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(A,I),(A,I),(A,I),(Y,B4 ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
    simp only [success,evalsM,evmm,evI] at q
    simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
    exact Int.not_le.mpr q hh
theorem ep18 (a b : Nat) (h : Top .b .a (ys a ++ [.b] ++ ys b))
    (hn : 100 ≤ size .b .a (ys a ++ [.b] ++ ys b)) : False := by
  have hh := h .z .z ([.a] ++ [.a] ++ ys a ++ ys b) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(B4,I),(I,I)] [a,b] (I) (Y ⬝ Y) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep19 (a b c : Nat) (h : Top .b .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c))
    (hn : 100 ≤ size .b .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.a] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(B4,I),(B4,I),(I,Y ⬝ Y ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep20 (a b c d : Nat) (h : Top .b .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d))
    (hn : 100 ≤ size .b .a (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.a] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .a) (init .z) (init .z) [(B4,I),(B4,I),(B4,I),(I,Y ⬝ Y ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep21 (a : Nat) (h : Top .b .b (ys a))
    (hn : 100 ≤ size .b .b (ys a)) : False := by
  have hh := h .z .z ([.a] ++ ys a) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(I,I)] [a] (I) (Y) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep22 (a b : Nat) (h : Top .b .b (ys a ++ [.z] ++ ys b))
    (hn : 100 ≤ size .b .b (ys a ++ [.z] ++ ys b)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(A,I),(I,Y ⬝ A)] [a,b] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep23 (a b c : Nat) (h : Top .b .b (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c))
    (hn : 100 ≤ size .b .b (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.z] ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(A,I),(A,I),(I,Y ⬝ A ⬝ A)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep24 (a b c d : Nat) (h : Top .b .b (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d))
    (hn : 100 ≤ size .b .b (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.z] ++ [.z] ++ [.z] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(A,I),(A,I),(A,I),(I,Y ⬝ A ⬝ A ⬝ A)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep25 (a b : Nat) (h : Top .b .b (ys a ++ [.b] ++ ys b))
    (hn : 100 ≤ size .b .b (ys a ++ [.b] ++ ys b)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ [.b] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(B4,I),(I,Y ⬝ B4)] [a,b] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep26 (a b c : Nat) (h : Top .b .b (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c))
    (hn : 100 ≤ size .b .b (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ [.b] ++ [.b] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(B4,I),(B4,I),(I,Y ⬝ B4 ⬝ B4)] [a,b,c] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem ep27 (a b c d : Nat) (h : Top .b .b (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d))
    (hn : 100 ≤ size .b .b (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)) : False := by
  have hh := h .z .z (ys a ++ ys b ++ ys c ++ ys d ++ [.b] ++ [.b] ++ [.b] ++ [.a]) (by simp only [size,age,wt_cat,wt_ys,wt,cost]; omega)
  have q := finishDiff (init .b) (init .b) (init .z) (init .z) [(B4,I),(B4,I),(B4,I),(I,Y ⬝ B4 ⬝ B4 ⬝ B4)] [a,b,c,d] (I) (I) (by rfl) (by decide +kernel)
  simp only [success,evalsM,evmm,evI] at q
  simp only [val,play_cat,play_ys,play,mat,pow,evmm] at hh
  exact Int.not_le.mpr q hh
theorem canon {n : Nat} {i j : Start} {w : W} (hn : 100 ≤ n) (att : Attains n i j w)
    (hij : age j ≤ age i) : Canon i j w := by
  have h := top (by omega) att
  have ht : 100 ≤ size i j w := by rw [att.1]; exact hn
  cases few hn att with
  | g0 a =>
    cases i <;> cases j
    · exact .r4 a
    · simp [age] at hij
    · simp [age] at hij
    · exact .r7 a
    · exact False.elim (ep3 a h ht)
    · simp [age] at hij
    · exact .r11 a
    · exact False.elim (ep14 a h ht)
    · exact False.elim (ep21 a h ht)
  | g1 a b =>
    cases i <;> cases j
    · exact .r0 a b
    · simp [age] at hij
    · simp [age] at hij
    · exact .r3 a b
    · exact False.elim (ep4 a b h ht)
    · simp [age] at hij
    · exact False.elim (ep10 a b h ht)
    · exact False.elim (ep15 a b h ht)
    · exact False.elim (ep22 a b h ht)
  | g2 a b c =>
    cases i <;> cases j
    · exact .r10 a b c
    · simp [age] at hij
    · simp [age] at hij
    · exact .r13 a b c
    · exact False.elim (ep5 a b c h ht)
    · simp [age] at hij
    · exact False.elim (ep11 a b c h ht)
    · exact False.elim (ep16 a b c h ht)
    · exact False.elim (ep23 a b c h ht)
  | g3 a b c d =>
    cases i <;> cases j
    · exact .r6 a b c d
    · simp [age] at hij
    · simp [age] at hij
    · exact .r9 a b c d
    · exact False.elim (ep6 a b c d h ht)
    · simp [age] at hij
    · exact False.elim (ep12 a b c d h ht)
    · exact False.elim (ep17 a b c d h ht)
    · exact False.elim (ep24 a b c d h ht)
  | g4 a b =>
    cases i <;> cases j
    · exact .r8 a b
    · simp [age] at hij
    · simp [age] at hij
    · exact False.elim (ep0 a b h ht)
    · exact False.elim (ep7 a b h ht)
    · simp [age] at hij
    · exact .r1 a b
    · exact False.elim (ep18 a b h ht)
    · exact False.elim (ep25 a b h ht)
  | g5 a b c =>
    cases i <;> cases j
    · exact .r12 a b c
    · simp [age] at hij
    · simp [age] at hij
    · exact False.elim (ep1 a b c h ht)
    · exact False.elim (ep8 a b c h ht)
    · simp [age] at hij
    · exact .r5 a b c
    · exact False.elim (ep19 a b c h ht)
    · exact False.elim (ep26 a b c h ht)
  | g6 a b c d =>
    cases i <;> cases j
    · exact .r2 a b c d
    · simp [age] at hij
    · simp [age] at hij
    · exact False.elim (ep2 a b c d h ht)
    · exact False.elim (ep9 a b c d h ht)
    · simp [age] at hij
    · exact False.elim (ep13 a b c d h ht)
    · exact False.elim (ep20 a b c d h ht)
    · exact False.elim (ep27 a b c d h ht)
end Trip.A486
