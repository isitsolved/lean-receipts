import Finite
set_option autoImplicit false
namespace MW
abbrev Test := List Int → Prop

def Face (R : Test) (n i j : Nat) (p : Path) :=
  Good n p ∧ R (jumps p) ∧ mu p=i ∧ val p=j

def Facet (R : Test) (n i k : Nat) (q : Path) :=
  Good n q ∧ R (jumps q) ∧ Maximal 0 q ∧ val q=i ∧ suc q=i-k

noncomputable def F (R : Test) (n i j : Nat) :=
  Classical.choose (finite_paths (Face R n i j) n (fun _ x => x.1))
noncomputable def H (R : Test) (n i k : Nat) :=
  Classical.choose (finite_paths (Facet R n i k) n (fun _ x => x.1))

theorem face_count (R : Test) (n i j : Nat) : Counts (Face R n i j) (F R n i j) :=
  Classical.choose_spec (finite_paths (Face R n i j) n (fun _ x => x.1))
theorem facet_count (R : Test) (n i k : Nat) : Counts (Facet R n i k) (H R n i k) :=
  Classical.choose_spec (finite_paths (Facet R n i k) n (fun _ x => x.1))

def Slice (R : Test) (n i j k : Nat) :=
  PairImage glue (Facet R n i k) (Mask (i-k) (i-j))

variable {R : Test} {n i j k : Nat}
theorem recover {q s} (a : Facet R n i k q) (b : Mask (i-k) (i-j) s) :
    expand (glue q s)=q ∧ marks (glue q s)=s :=
  (bijection _ _ _).mpr ⟨(maximal_iff q 0).mp a.2.2.1,b.1.trans a.2.2.2.2.symm,rfl⟩

theorem slice_count (R : Test) (n i j k : Nat) :
    Counts (Slice R n i j k) (H R n i k * bin (i-k) (i-j)) := by
  apply (facet_count R n i k).prod (masks (i-k) (i-j)) glue
  intro q s r t a b c d e
  have x := recover a b
  rw [e] at x
  have y := recover c d
  exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩

theorem slice_key {p} (a : Slice R n i j k p) : suc (expand p)=i-k := by
  obtain ⟨q,s,x,y,rfl⟩ := a
  rw [(recover x y).1]
  exact x.2.2.2.2

theorem partition (R : Test) (n i j : Nat) (l : j ≤ i) (p : Path) :
    (∃ k ∈ List.range (j+1), Slice R n i j k p) ↔ Face R n i j p := by
  constructor
  · rintro ⟨k,_,q,s,a,b,rfl⟩
    obtain ⟨z,m⟩ := backward ((maximal_iff _ _).mp a.2.2.1) (b.1.trans a.2.2.2.2.symm)
    rw [m.back]
    have g := (m.good n).mpr a.1
    refine ⟨g,by rw [m.profile.2.1]; exact a.2.1,?_⟩
    have u := m.stats.2.2
    have v := a.2.2.2.1
    have w := b.2
    have := List.length_pos_iff.mpr g.1
    unfold mu val at *
    omega
  · rintro ⟨g,r,u,v⟩
    have m := forward p
    obtain ⟨t,d,a,b⟩ := m.stats
    have x := (bounds (expand p)).2.2
    have y := wt_le (marks p)
    have z := List.length_pos_iff.mpr g.1
    unfold val mu at *
    refine ⟨i-suc (expand p),List.mem_range.mpr (by omega),expand p,marks p,
      ⟨(m.good n).mp g,by rw [← m.profile.2.1]; exact r,(maximal_iff _ _).mpr t,
      by unfold val; omega,by omega⟩,⟨by omega,by omega⟩,m.back.symm⟩

theorem positive (R : Test) (n i j : Nat) (l : j ≤ i) :
    F R n i j = ((List.range (j+1)).map fun k => H R n i k * bin (i-k) (i-j)).sum := by
  apply (face_count R n i j).unique
  have c := count_sum (Slice R n i j) (fun k => H R n i k * bin (i-k) (i-j))
    (List.range (j+1)) List.nodup_range (fun k _ => slice_count R n i j k)
    (by
      intro a ha b hb p x y
      have := (slice_key x).symm.trans (slice_key y)
      simp only [List.mem_range] at ha hb
      omega)
  exact c.congr (partition R n i j l)
end MW
