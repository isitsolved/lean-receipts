import Rules
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 3200000
namespace Trip.A486
theorem peel (w : W) : (∃ i, w = ys i) ∨ (∃ i t, w = ys i ++ [.z] ++ t) ∨
    (∃ i t, w = ys i ++ [.b] ++ t) := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons j w ih =>
    cases j with
    | z => exact .inr (.inl ⟨0,w,rfl⟩)
    | b => exact .inr (.inr ⟨0,w,rfl⟩)
    | a =>
      rcases ih with ⟨i,rfl⟩|⟨i,t,rfl⟩|⟨i,t,rfl⟩
      · exact .inl ⟨i+1,by simp [ys,List.replicate_succ]⟩
      · exact .inr (.inl ⟨i+1,t,by simp [ys,List.replicate_succ]⟩)
      · exact .inr (.inr ⟨i+1,t,by simp [ys,List.replicate_succ]⟩)
inductive Few : W → Prop
 | g0 (a : Nat) : Few (ys a)
 | g1 (a b : Nat) : Few (ys a ++ [.z] ++ ys b)
 | g2 (a b c : Nat) : Few (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c)
 | g3 (a b c d : Nat) : Few (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d)
 | g4 (a b : Nat) : Few (ys a ++ [.b] ++ ys b)
 | g5 (a b c : Nat) : Few (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c)
 | g6 (a b c d : Nat) : Few (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c ++ [.b] ++ ys d)
theorem few {n : Nat} {i j : Start} {w : W} (hn : 100 ≤ n) (att : Attains n i j w) : Few w := by
  have H := top (by omega) att
  have ht := att.1
  have hi : age i ≤ 7 := by cases i <;> decide
  have hj : age j ≤ 7 := by cases j <;> decide
  rcases peel w with ⟨a,rfl⟩|⟨a,t1,rfl⟩|⟨a,t1,rfl⟩
  · simpa only [List.append_assoc] using Few.g0 a
  · rcases peel t1 with ⟨b,rfl⟩|⟨b,t2,rfl⟩|⟨b,t2,rfl⟩
    · simpa only [List.append_assoc] using Few.g1 a b
    · rcases peel t2 with ⟨c,rfl⟩|⟨c,t3,rfl⟩|⟨c,t3,rfl⟩
      · simpa only [List.append_assoc] using Few.g2 a b c
      · rcases peel t3 with ⟨d,rfl⟩|⟨d,t4,rfl⟩|⟨d,t4,rfl⟩
        · simpa only [List.append_assoc] using Few.g3 a b c d
        · rcases peel t4 with ⟨e,rfl⟩|⟨e,t5,rfl⟩|⟨e,t5,rfl⟩
          · cases a with
            | succ a =>
              rw [show ys (a+1) = ys a ++ [.a] by simp [ys,List.replicate_succ']] at H
              apply False.elim
              apply exclude (i := i) (j := j) (p := ys a) (q := ys e) _ (fourA0 b c d)
              simpa only [List.append_assoc,List.append_nil] using H
            | zero =>
              cases b with
              | succ b =>
                rw [show ys (b+1) = ys b ++ [.a] by simp [ys,List.replicate_succ']] at H
                apply False.elim
                apply exclude (i := i) (j := j) (p := ys 0) (q := ys e) _ (fourA1 b c d)
                simpa only [List.append_assoc,List.append_nil] using H
              | zero =>
                cases c with
                | succ c =>
                  rw [show ys (c+1) = ys c ++ [.a] by simp [ys,List.replicate_succ']] at H
                  apply False.elim
                  apply exclude (i := i) (j := j) (p := ys 0) (q := ys e) _ (fourA2 0 c d)
                  simpa only [List.append_assoc,List.append_nil] using H
                | zero =>
                  cases d with
                  | succ d =>
                    rw [show ys (d+1) = ys d ++ [.a] by simp [ys,List.replicate_succ']] at H
                    apply False.elim
                    apply exclude (i := i) (j := j) (p := ys 0) (q := ys e) _ (fourA3 0 0 d)
                    simpa only [List.append_assoc,List.append_nil] using H
                  | zero =>
                    cases e with
                    | succ e =>
                      rw [show ys (e+1) = [.a] ++ ys e by simp [ys,List.replicate_succ]] at H
                      apply False.elim
                      apply exclude (i := i) (j := j) (p := ys 0) (q := ys e) _ (fourA4 0 0 0)
                      simpa only [List.append_assoc,List.append_nil] using H
                    | zero =>
                      simp only [size,wt_cat,wt_ys,wt,cost] at ht; omega
          · apply False.elim
            apply exclude (i := i) (j := j) (p := ys a) (q := t5) _ (longA b c d e)
            simpa only [List.append_assoc,List.append_nil] using H
          · apply False.elim
            apply exclude (i := i) (j := j) (p := ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d) (q := t5) _ (mix e)
            simpa only [List.append_assoc,List.append_nil] using H
        · apply False.elim
          apply exclude (i := i) (j := j) (p := ys a ++ [.z] ++ ys b ++ [.z] ++ ys c) (q := t4) _ (mix d)
          simpa only [List.append_assoc,List.append_nil] using H
      · apply False.elim
        apply exclude (i := i) (j := j) (p := ys a ++ [.z] ++ ys b) (q := t3) _ (mix c)
        simpa only [List.append_assoc,List.append_nil] using H
    · apply False.elim
      apply exclude (i := i) (j := j) (p := ys a) (q := t2) _ (mix b)
      simpa only [List.append_assoc,List.append_nil] using H
  · rcases peel t1 with ⟨b,rfl⟩|⟨b,t2,rfl⟩|⟨b,t2,rfl⟩
    · simpa only [List.append_assoc] using Few.g4 a b
    · apply False.elim
      apply exclude (i := i) (j := j) (p := ys a) (q := t2) _ (mixR b)
      simpa only [List.append_assoc,List.append_nil] using H
    · rcases peel t2 with ⟨c,rfl⟩|⟨c,t3,rfl⟩|⟨c,t3,rfl⟩
      · simpa only [List.append_assoc] using Few.g5 a b c
      · apply False.elim
        apply exclude (i := i) (j := j) (p := ys a ++ [.b] ++ ys b) (q := t3) _ (mixR c)
        simpa only [List.append_assoc,List.append_nil] using H
      · rcases peel t3 with ⟨d,rfl⟩|⟨d,t4,rfl⟩|⟨d,t4,rfl⟩
        · simpa only [List.append_assoc] using Few.g6 a b c d
        · apply False.elim
          apply exclude (i := i) (j := j) (p := ys a ++ [.b] ++ ys b ++ [.b] ++ ys c) (q := t4) _ (mixR d)
          simpa only [List.append_assoc,List.append_nil] using H
        · apply False.elim
          apply exclude (i := i) (j := j) (p := ys a) (q := t4) _ (longB b c d)
          simpa only [List.append_assoc,List.append_nil] using H
end Trip.A486
