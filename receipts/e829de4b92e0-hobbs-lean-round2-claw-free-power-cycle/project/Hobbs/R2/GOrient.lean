import Hobbs.R2.GShape

/-! How one or two cuts of the same row behave on reversing the row.
The two new branch numbers may be exchanged. -/
namespace Hobbs.MiddleGraph.Reindex
variable {T U : Table} {k i a b l d e : Nat} {P Q : Row} {f : Nat → Nat}

def ext (f : Nat → Nat) (k a b x : Nat) : Nat :=
  if x = k then a else if x = k+1 then b else f x

theorem old (f : Nat → Nat) (a b : Nat) {i k} (hi : i < k) :
    ext f k a b i = f i := by simp [ext,show i ≠ k by omega,show i ≠ k+1 by omega]

theorem fresh (f : Nat → Nat) (k a b : Nat) : ext f k a b k = a := by simp [ext]
theorem fresh' (f : Nat → Nat) (k a b : Nat) : ext f k a b (k+1) = b := by simp [ext]

theorem ext_perm (perm : ((List.range k).map f).Perm (List.range k)) (pair : Pair k a b) :
    ((List.range (k+2)).map (ext f k a b)).Perm (List.range (k+2)) := by
  have eq : (List.range k).map (ext f k a b) = (List.range k).map f :=
    List.map_congr_left (fun _ hi => old _ _ _ (List.mem_range.mp hi))
  have s : [a,b].Perm [k,k+1] := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact List.Perm.refl _
    · exact List.Perm.swap ..
  simp only [List.range_succ,List.map_append,List.map_singleton,eq,fresh,fresh',
    List.append_assoc]
  exact perm.append s

theorem ext_last (f : Nat → Nat) (p : Pair k a b) (e : Nat) :
    norm (ext f k a b) (k,k+1,e) = norm id (k,k+1,e) := by
  apply norm_iff.mpr
  rcases p with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.inl ⟨(fresh ..).symm,(fresh' ..).symm⟩,rfl⟩
  · exact ⟨.inr ⟨(fresh' ..).symm,(fresh ..).symm⟩,rfl⟩

theorem match_old (r : Relabel T U k) (hi : i < T.length) (a b : Nat) :
    norm (ext r.vert k a b) (atR T i) = norm id (atR U (r.edge i)) := by
  obtain ⟨u,v⟩ := r.numbered i hi
  apply norm_iff.mpr
  change ((fromAt U _ = ext r.vert k a b (fromAt T i) ∧ toAt U _ = ext r.vert k a b (toAt T i)) ∨
    (fromAt U _ = ext r.vert k a b (toAt T i) ∧ toAt U _ = ext r.vert k a b (fromAt T i))) ∧ _
  rw [old _ _ _ u,old _ _ _ v]
  exact ⟨r.ends hi,(r.same _ hi).2⟩

theorem orient (h : norm f P = norm id Q) (ok : 0 < l ∧ l < Q.2.2)
    (eq : f k = a) :
    ∃ x, (0 < x ∧ x < P.2.2) ∧
      ((cutRow k x P).map (norm f)).Perm ((cutRow a l Q).map (norm id)) := by
  obtain ⟨s,w⟩ := norm_iff.mp h
  rcases s with ⟨u,v⟩ | ⟨u,v⟩
  · refine ⟨l,by omega,?_⟩
    have first : norm f (P.1,k,l) = norm id (Q.1,a,l) :=
      norm_iff.mpr ⟨.inl ⟨u,eq.symm⟩,rfl⟩
    have last : norm f (k,P.2.1,P.2.2-l) = norm id (a,Q.2.1,Q.2.2-l) :=
      norm_iff.mpr ⟨.inl ⟨eq.symm,v⟩,congrArg (·-l) w⟩
    simp only [cutRow,List.map_cons,List.map_nil,first,last]
    exact .refl _
  · refine ⟨Q.2.2-l,by omega,?_⟩
    have first : norm f (P.1,k,Q.2.2-l) = norm id (a,Q.2.1,Q.2.2-l) :=
      norm_iff.mpr ⟨.inr ⟨eq.symm,v⟩,rfl⟩
    have last : norm f (k,P.2.1,P.2.2-(Q.2.2-l)) = norm id (Q.1,a,l) :=
      norm_iff.mpr ⟨.inr ⟨u,eq.symm⟩,show l = P.2.2-(Q.2.2-l) by omega⟩
    simp only [cutRow,List.map_cons,List.map_nil,first,last]
    exact .swap ..

theorem orient_three (r : Relabel T U k) (hi : i < T.length)
    (p : Pair k a b) (ok : 0 < l ∧ l < d ∧ d < weightAt U (r.edge i)) :
    ∃ c z x y, Pair k c z ∧ (0 < x ∧ x < y ∧ y < weightAt T i) ∧
      ((tri k (k+1) x y (atR T i)).map (norm (ext r.vert k c z))).Perm
        ((tri a b l d (atR U (r.edge i))).map (norm id)) := by
  let P := atR T i
  let Q := atR U (r.edge i)
  have h : 0 < l ∧ l < d ∧ d < Q.2.2 := ok
  have w : Q.2.2 = P.2.2 := (r.same i hi).2
  have lo : P.1 < k := (r.numbered i hi).1
  have hi' : P.2.1 < k := (r.numbered i hi).2
  change ∃ c z x y, Pair k c z ∧ (0 < x ∧ x < y ∧ y < P.2.2) ∧ _
  rcases r.ends hi with ⟨u,v⟩ | ⟨u,v⟩
  · let F := ext r.vert k a b
    have t : Q.1 = F P.1 := u.trans (old _ _ _ lo).symm
    have s : Q.2.1 = F P.2.1 := v.trans (old _ _ _ hi').symm
    have g : F k = a := fresh ..
    have j : F (k+1) = b := fresh' ..
    refine ⟨a,b,l,d,p,by omega,?_⟩
    have first : norm F (P.1,k,l) = norm id (Q.1,a,l) :=
      norm_iff.mpr ⟨.inl ⟨t,g.symm⟩,rfl⟩
    have mid : norm F (k,k+1,d-l) = norm id (a,b,d-l) :=
      norm_iff.mpr ⟨.inl ⟨g.symm,j.symm⟩,rfl⟩
    have last : norm F (k+1,P.2.1,P.2.2-d) = norm id (b,Q.2.1,Q.2.2-d) :=
      norm_iff.mpr ⟨.inl ⟨j.symm,s⟩,congrArg (·-d) w⟩
    change ((tri k (k+1) l d P).map (norm F)).Perm ((tri a b l d Q).map (norm id))
    simp only [tri,List.map_cons,List.map_nil,first,mid,last]
    exact .refl _
  · let F := ext r.vert k b a
    have t : Q.1 = F P.2.1 := u.trans (old _ _ _ hi').symm
    have s : Q.2.1 = F P.1 := v.trans (old _ _ _ lo).symm
    have g : F k = b := fresh ..
    have j : F (k+1) = a := fresh' ..
    refine ⟨b,a,Q.2.2-d,Q.2.2-l,p.flip,by omega,?_⟩
    have first : norm F (P.1,k,Q.2.2-d) = norm id (b,Q.2.1,Q.2.2-d) :=
      norm_iff.mpr ⟨.inr ⟨g.symm,s⟩,rfl⟩
    have mid : norm F (k,k+1,Q.2.2-l-(Q.2.2-d)) = norm id (a,b,d-l) :=
      norm_iff.mpr ⟨.inr ⟨j.symm,g.symm⟩,show d-l = Q.2.2-l-(Q.2.2-d) by omega⟩
    have last : norm F (k+1,P.2.1,P.2.2-(Q.2.2-l)) = norm id (Q.1,a,l) :=
      norm_iff.mpr ⟨.inr ⟨t,j.symm⟩,show l = P.2.2-(Q.2.2-l) by omega⟩
    change ((tri k (k+1) (Q.2.2-d) (Q.2.2-l) P).map (norm F)).Perm ((tri a b l d Q).map (norm id))
    simp only [tri,List.map_cons,List.map_nil,first,mid,last]
    exact (List.Perm.swap ..).trans ((List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..))

end Hobbs.MiddleGraph.Reindex
