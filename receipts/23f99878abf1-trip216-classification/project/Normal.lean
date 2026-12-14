import Reduce
set_option autoImplicit false
namespace Trip.A488
theorem rt {v w : P} (h : R v w) : T 2 v ≤ T 2 w := by
  simp only [R,T] at *; omega
theorem sg {n m : Nat} {v : P} (i : Nat) (h : Score n (G i v) m) :
    Score (4*i+n) v m := by
  induction i generalizing v with
  | zero => simpa [G] using h
  | succ i ih =>
    rw [← gx] at h
    rw [show 4*(i+1)+n=4*i+n+4 by omega]
    exact .x (ih h)
inductive Norm : Nat → P → Nat → Prop
 | z (i t : Nat) (v : P) : 2 ≤ t → t ≤ 4 → Norm (4*i+t) v (T t (G i v))
 | u (i j : Nat) (p : P) : Norm (4*(i+j)+5) p (T 2 (G j (D (G i p))))
 | v (i j k : Nat) (p : P) : Norm (4*(i+j+k)+8) p (T 2 (G k (D (G j (D (G i p))))))
 | w (i j k l : Nat) (p : P) : Norm (4*(i+j+k+l)+11) p (T 2 (G l (D (G k (D (G j (D (G i p))))))))
theorem valid {n m : Nat} {p : P} (h : Norm n p m) : Score n p m := by
  cases h with
  | z i t p a b => exact sg i (.stop a b)
  | u i j p =>
    rw [show 4*(i+j)+5=(4*i+((4*j+2)+3)) by omega]
    exact (sg (v := p) i (.d (sg (v := (D (G i p))) j (.stop (v := (G j (D (G i p)))) (t := 2) (by decide) (by decide)))))
  | v i j k p =>
    rw [show 4*(i+j+k)+8=(4*i+((4*j+((4*k+2)+3))+3)) by omega]
    exact (sg (v := p) i (.d (sg (v := (D (G i p))) j (.d (sg (v := (D (G j (D (G i p))))) k (.stop (v := (G k (D (G j (D (G i p)))))) (t := 2) (by decide) (by decide)))))))
  | w i j k l p =>
    rw [show 4*(i+j+k+l)+11=(4*i+((4*j+((4*k+((4*l+2)+3))+3))+3)) by omega]
    exact (sg (v := p) i (.d (sg (v := (D (G i p))) j (.d (sg (v := (D (G j (D (G i p))))) k (.d (sg (v := (D (G k (D (G j (D (G i p))))))) l (.stop (v := (G l (D (G k (D (G j (D (G i p)))))))) (t := 2) (by decide) (by decide)))))))))

def Bound (n : Nat) (p : P) (m : Nat) := ∃ t, Norm n p t ∧ m ≤ t
theorem liftBound {n m k : Nat} {p : P} (h : m ≤ k) (s : Bound n p k) : Bound n p m := by
  obtain ⟨t,a,b⟩ := s
  exact ⟨t,a,Nat.le_trans h b⟩
theorem nx {n m : Nat} {p : P} (a : Norm n (X p) m) : Bound (n+4) p m := by
  refine ⟨m,?_,Nat.le_refl _⟩
  cases a with
  | z i t _ l u =>
    rw [gx,show 4*i+t+4=4*(i+1)+t by omega]
    exact .z _ _ _ l u
  | u i j =>
    rw [gx,show 4*(i+j)+5+4=4*(i+1+j)+5 by omega]
    exact .u _ _ _
  | v i j k =>
    rw [gx,show 4*(i+j+k)+8+4=4*(i+1+j+k)+8 by omega]
    exact .v _ _ _ _
  | w i j k l =>
    rw [gx,show 4*(i+j+k+l)+11+4=4*(i+1+j+k+l)+11 by omega]
    exact .w _ _ _ _ _
theorem nd {n m : Nat} {p : P} (hp : cone p) (a : Norm n (D p) m) : Bound (n+3) p m := by
  cases a with
  | z i t _ l u =>
    rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl
    · rw [show 4*i+2+3=4*(0+i)+5 by omega]
      exact ⟨_,.u 0 i p,Nat.le_refl _⟩
    · rw [show 4*i+3+3=4*(i+1)+2 by omega]
      exact ⟨_,.z _ _ _ (by decide) (by decide),by rw [← gx]; exact endD3 i p hp⟩
    · rw [show 4*i+4+3=4*(i+1)+3 by omega]
      exact ⟨_,.z _ _ _ (by decide) (by decide),by rw [← gx]; exact endD4 i p hp⟩
  | u i j =>
    rw [show 4*(i+j)+5+3=4*(0+i+j)+8 by omega]
    exact ⟨_,.v 0 i j p,Nat.le_refl _⟩
  | v i j k =>
    rw [show 4*(i+j+k)+8+3=4*(0+i+j+k)+11 by omega]
    exact ⟨_,.w 0 i j k p,Nat.le_refl _⟩
  | w i j k l =>
    have h := rt (rg l (four i j k p hp))
    simp only [gg] at h
    rw [show 4*(i+j+k+l)+11+3=4*(3+i+j+k+l)+2 by omega]
    exact ⟨_,.z _ _ _ (by decide) (by decide),h⟩
theorem neB {n m : Nat} {p : P} (hp : cone p) (a : Norm n (E p) m) : Bound (n+5) p m := by
  cases a with
  | z i t _ l u =>
    rcases (show t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl
    · rw [show 4*i+2+5=4*(i+1)+3 by omega]
      exact ⟨_,.z _ _ _ (by decide) (by decide),by rw [← gx]; exact endE2 i p hp⟩
    · rw [show 4*i+3+5=4*(0+0+i)+8 by omega]
      exact ⟨_,.v 0 0 i p,endE3 i p hp⟩
    · have h := Nat.le_trans (endE4 i p hp) (endD3 i (D p) (cd p))
      rw [gx] at h
      rw [show 4*i+4+5=4*(0+(i+1))+5 by omega]
      exact ⟨_,.u 0 (i+1) p,h⟩
  | u i j =>
    have h := rt (rg j (ed i p hp))
    simp only [gg] at h
    rw [show 4*(i+j)+5+5=4*(2+i+j)+2 by omega]
    exact ⟨_,.z _ _ _ (by decide) (by decide),h⟩
  | v i j k =>
    have h := rt (rg k (rd (rg j (ed i p hp))))
    simp only [gg] at h
    rw [show 4*(i+j+k)+8+5=4*(2+i+j+k)+5 by omega]
    exact ⟨_,.u (2+i+j) k p,h⟩
  | w i j k l =>
    have h := rt (rg l (rd (rg k (rd (rg j (ed i p hp))))))
    simp only [gg] at h
    rw [show 4*(i+j+k+l)+11+5=4*(2+i+j+k+l)+8 by omega]
    exact ⟨_,.v (2+i+j) k l p,h⟩
theorem compress {n m : Nat} {p : P} (s : Score n p m) (hp : cone p) : Bound n p m := by
  induction s with
  | @stop v t l u => simpa [G] using (show Bound (4*0+t) v (T t (G 0 v)) from ⟨_,.z 0 t v l u,Nat.le_refl _⟩)
  | d _ ih =>
    obtain ⟨_,a,b⟩ := ih (cd _)
    exact liftBound b (nd hp a)
  | x _ ih =>
    obtain ⟨_,a,b⟩ := ih (cx _)
    exact liftBound b (nx a)
  | e _ ih =>
    obtain ⟨_,a,b⟩ := ih (ce _)
    exact liftBound b (neB hp a)
theorem normal (n : Nat) (hn : 2 ≤ n) : Norm n (1,1) (M f n) := by
  obtain ⟨_,a,b⟩ := compress (attain n (1,1) (by unfold cone; decide) hn) (by unfold cone; decide)
  rw [← HM, Nat.le_antisymm b (score_le (valid a))]
  exact a
#print axioms normal
end Trip.A488
