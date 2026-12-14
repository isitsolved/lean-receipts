import Series
namespace CS
open Tree
variable (f : Test)
theorem descent_arm (z : f 0=0) (t : Tree) (s : Nat) :
    lead true (read s t) = arm true (rot t) ∧
    rest true f (read s t) = off true f (rot t) := by
  induction t generalizing s with
  | E => exact ⟨rfl,rfl⟩
  | N a b l r =>
    obtain ⟨x,y⟩ := des_split f z (small_left (read_valid s a).1)
      (big_right (read_valid (s+size a+1) b).1)
    specialize l s; specialize r (s+size a+1)
    rw [read,x,y,l.1,l.2,runs,r.1,r.2,rot]
    cases rot a <;> simp [fuse,arm,off] <;> omega
theorem ascent_arm (z : f 0=0) (t : Tree) (s : Nat) :
    lead false (invFrom s (read s t)) = arm false (rot t) ∧
    rest false f (invFrom s (read s t)) = off false f (rot t) := by
  induction t generalizing s with
  | E => exact ⟨rfl,rfl⟩
  | N a b l r =>
    specialize l s; specialize r (s+size a+1)
    rw [rot]
    cases eq : rot a with
    | E =>
      have q : a = E := by
        have h := congrArg size eq; rw [size_rot] at h
        cases a <;> simp [size] at *
      subst a
      obtain ⟨u,v⟩ := inv_tail f (s+size E+1) E b
      rw [inv_split,show shift 1 (invFrom s (read s E)) = [] from rfl,
        List.nil_append,u,v,r.1,r.2]
      simp [fuse,arm,off,z]
    | N i j =>
      have p := congrArg size eq
      rw [size_rot,size] at p
      obtain ⟨u,v⟩ := inv_long f s a b (by omega)
      rw [u,v,l.1,l.2,r.1,r.2,eq]
      simp [fuse,arm,off]; omega

theorem lly (z : f 0=0) (t : Tree) :
    runs true f (read 1 t) = chains true f (rot t) ∧
    runs false f (inverse (read 1 t)) = chains false f (rot t) := by
  have a := descent_arm f z t 1
  have b := ascent_arm f z t 1
  simp only [inverse,runs,chains,a.1,a.2,b.1,b.2,true_and]

theorem profile_transport (z : f 0=0) (t : Tree) :
    runs false f (inverse (forward t)) = groups f t ∧
    runs true f (forward t) = groups f (flip t) := by
  have a := lly f z (unrot (toBin t))
  rw [rot_unrot] at a
  have u := right_profile f (toBin t)
  rw [plane_bin] at u
  rw [forward,flip,right_profile,chains_refl]
  exact ⟨a.2.trans u.symm,a.1⟩

theorem joint (t : Tree) :
    mnd (forward t) = mark t ∧ mna (inverse (forward t)) = st t := by
  have a := profile_transport half rfl t
  exact ⟨a.2.trans (swap_stats t).2.2.2,a.1⟩
theorem all_lengths (t : Tree) (k : Nat) :
    runs false (mult k) (inverse (forward t)) = groups (mult k) t ∧
    runs true (mult k) (forward t) = groups (mult k) (flip t) :=
  profile_transport _ (by simp [mult]) t

theorem swap_profiles (t : Tree) (f : Test) (z : f 0=0) :
    runs true f (forward (flip t)) = runs false f (inverse (forward t)) ∧
    runs false f (inverse (forward (flip t))) = runs true f (forward t) := by
  have h := profile_transport f z t
  have k := profile_transport f z (flip t)
  rw [(swap_stats t).1] at k
  exact ⟨k.2.trans h.1.symm,k.1.trans h.2.symm⟩
end CS
