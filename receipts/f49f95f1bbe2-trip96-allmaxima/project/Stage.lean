import Edge
set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
namespace Trip.A486
inductive Stage (n : Nat) : Prop
 | r0 (a b : Nat) : Attains n .z .z (ys a ++ [.z] ++ ys b) → Stage n
 | r1 (a : Nat) : Attains n .b .z (ys a ++ [.b]) → Stage n
 | r2 (a b : Nat) : Attains n .z .z ([.b] ++ ys a ++ [.b] ++ ys b ++ [.b]) → Stage n
 | r3 (a : Nat) : Attains n .a .z ([.z] ++ ys a) → Stage n
 | r4 (a : Nat) : Attains n .z .z (ys a) → Stage n
 | r5 (a b : Nat) : Attains n .b .z (ys a ++ [.b] ++ ys b ++ [.b]) → Stage n
 | r6 (a b c d : Nat) : Attains n .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c ++ [.z] ++ ys d) → Stage n
 | r7 (a : Nat) : Attains n .a .z (ys a) → Stage n
 | r8 (a : Nat) : Attains n .z .z (ys a ++ [.b]) → Stage n
 | r9 (a b c : Nat) : Attains n .a .z ([.z] ++ ys a ++ [.z] ++ ys b ++ [.z] ++ ys c) → Stage n
 | r10 (a b c : Nat) : Attains n .z .z (ys a ++ [.z] ++ ys b ++ [.z] ++ ys c) → Stage n
 | r11 (a : Nat) : Attains n .b .z (ys a) → Stage n
 | r12 (a : Nat) : Attains n .z .z ([.b] ++ ys a ++ [.b]) → Stage n
 | r13 (a b : Nat) : Attains n .a .z ([.z] ++ ys a ++ [.z] ++ ys b) → Stage n
theorem orient (n : Nat) (hn : 100 ≤ n) : ∃ i j w, Attains n i j w ∧ Canon i j w := by
  obtain ⟨i,j,w,h⟩ := attained n (by omega)
  by_cases e : age j ≤ age i
  · exact ⟨i,j,w,h,canon hn h e⟩
  · exact ⟨j,i,_,revAttain h,canon hn (revAttain h) (by omega)⟩
theorem stage (n : Nat) (hn : 100 ≤ n) : Stage n := by
  obtain ⟨i,j,w,h,e⟩ := orient n hn
  have ea : Edge .a .z := .inl ⟨rfl,rfl⟩
  have eb : Edge .z .b := .inr ⟨rfl,rfl⟩
  cases e with
  | r0 a b =>
    apply Stage.r0 a b
    simpa only [← yadd,List.append_assoc] using h
  | r1 a b =>
    have r := pushR hn eb b (ys a) h
    apply Stage.r1 (a+b)
    simpa only [← yadd,List.append_assoc] using r
  | r2 a b c d =>
    have r := pushR hn eb d (ys a ++ [.b] ++ ys b ++ [.b] ++ ys c) h
    have t := push hn eb a (ys b ++ [.b] ++ ys c ++ ys d ++ [.b]) (j := .z) (by simpa only [List.append_assoc] using r)
    apply Stage.r2 (a+b) (c+d)
    simpa only [← yadd,List.append_assoc] using t
  | r3 a b =>
    have r := push hn ea a (ys b) (j := .z) (by simpa only [List.append_assoc] using h)
    apply Stage.r3 (a+b)
    simpa only [← yadd,List.append_assoc] using r
  | r4 a =>
    apply Stage.r4 a
    simpa only [← yadd,List.append_assoc] using h
  | r5 a b c =>
    have r := pushR hn eb c (ys a ++ [.b] ++ ys b) h
    apply Stage.r5 a (b+c)
    simpa only [← yadd,List.append_assoc] using r
  | r6 a b c d =>
    apply Stage.r6 a b c d
    simpa only [← yadd,List.append_assoc] using h
  | r7 a =>
    apply Stage.r7 a
    simpa only [← yadd,List.append_assoc] using h
  | r8 a b =>
    have r := pushR hn eb b (ys a) h
    apply Stage.r8 (a+b)
    simpa only [← yadd,List.append_assoc] using r
  | r9 a b c d =>
    have r := push hn ea a (ys b ++ [.z] ++ ys c ++ [.z] ++ ys d) (j := .z) (by simpa only [List.append_assoc] using h)
    apply Stage.r9 (a+b) c d
    simpa only [← yadd,List.append_assoc] using r
  | r10 a b c =>
    apply Stage.r10 a b c
    simpa only [← yadd,List.append_assoc] using h
  | r11 a =>
    apply Stage.r11 a
    simpa only [← yadd,List.append_assoc] using h
  | r12 a b c =>
    have r := pushR hn eb c (ys a ++ [.b] ++ ys b) h
    have t := push hn eb a (ys b ++ ys c ++ [.b]) (j := .z) (by simpa only [List.append_assoc] using r)
    apply Stage.r12 (a+(b+c))
    simpa only [← yadd,List.append_assoc] using t
  | r13 a b c =>
    have r := push hn ea a (ys b ++ [.z] ++ ys c) (j := .z) (by simpa only [List.append_assoc] using h)
    apply Stage.r13 (a+b) c
    simpa only [← yadd,List.append_assoc] using r
end Trip.A486
