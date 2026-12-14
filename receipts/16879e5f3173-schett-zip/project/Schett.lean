import Enumerate
namespace CS
variable {α β : Type}
def coeff (l : List α) (p : α → Nat × Nat) (i j : Nat) :=
  (l.filter (fun a => decide (p a = (i,j)))).length
theorem coeff_map (l : List α) (f : α → β) (p : β → Nat × Nat) (i j : Nat) :
    coeff (l.map f) p i j = coeff l (fun a => p (f a)) i j := by
  simp [coeff,List.filter_map,Function.comp_def]
theorem coeff_perm {l r : List α} (e : l.Perm r) (p : α → Nat × Nat) (i j : Nat) :
    coeff l p i j = coeff r p i j := (e.filter _).length_eq

theorem rearrange (f g : Tree → Tree) (a : ∀ t, g (f t) = t) (b : ∀ t, f (g t) = t)
    (s : ∀ t, size (f t) = size t) (n : Nat) : ((trees n).map f).Perm (trees n) := by
  have h := trees_ok n
  apply (List.perm_ext_iff_of_nodup (distinct_map h.1 ?_) h.1).mpr
  · intro t
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (h.2 _).mpr ((s _).trans ((h.2 _).mp hx))
    · intro u
      refine ⟨g t,(h.2 _).mpr ?_,b t⟩
      rw [← s (g t),b]; exact (h.2 _).mp u
  · intro x _ y _ e; rw [← a x,e,a]

theorem problem218 (n i j : Nat) :
    coeff (perms n) (fun w => (mnd w,mna (inverse w))) i j =
    coeff (trees n) (fun t => (mark t,st t)) i j := by
  simp only [perms,coeff_map,(joint _).1,(joint _).2]

theorem weighted (f g : Test) (u : f 0=0) (v : g 0=0) (n i j : Nat) :
    coeff (perms n) (fun w => (runs true f w,runs false g (inverse w))) i j =
    coeff (trees n) (fun t => (groups f (flip t),groups g t)) i j := by
  simp only [perms,coeff_map,(profile_transport f u _).2,(profile_transport g v _).1]

theorem symmetry (f g : Test) (n i j : Nat) :
    coeff (trees n) (fun t => (groups f (flip t),groups g t)) i j =
    coeff (trees n) (fun t => (groups g (flip t),groups f t)) j i := by
  have e := rearrange flip flip (fun t => (swap_stats t).1)
    (fun t => (swap_stats t).1) (fun t => (swap_stats t).2.1) n
  rw [← coeff_perm e _ i j,coeff_map]
  simp [coeff,(swap_stats _).1,and_comm]

def schett (n i j : Nat) :=
  coeff (trees n) (fun t => (chains true odds t,chains false odds t)) i j

theorem schett_plane (n i j : Nat) :
    schett n i j = coeff (trees n) (fun t => (groups odds (flip t),groups odds t)) i j := by
  have e := rearrange toPlane toBin bin_plane plane_bin size_plane n
  rw [← coeff_perm e,coeff_map]
  simp [flip,right_profile,chains_refl,schett]
theorem schett_perm (n i j : Nat) :
    schett n i j =
    coeff (perms n) (fun w => (runs true odds w,runs false odds (inverse w))) i j :=
  (schett_plane n i j).trans (weighted odds odds rfl rfl n i j).symm
theorem odd_pairs (t : Tree) :
    groups odds (flip t) + 2 * mark t = size t ∧
    groups odds t + 2 * st t = size t := by
  have a (x : Tree) : groups odds x + 2 * st x = size x := by
    simpa [st,← right_profile odds (toBin x),← right_profile half (toBin x)] using
      parity false (toBin x)
  exact ⟨by simpa only [(swap_stats t).2.2.2,(swap_stats t).2.1] using a (flip t),a t⟩
end CS
