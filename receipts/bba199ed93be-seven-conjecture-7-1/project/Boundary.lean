import GraphCore

/-!
A universal lower bound for the number of mixed edges in the two-degree
family. This works for every parameter in both ranges, not only the
eleven counterexamples. All counts are on finite lists of vertices or edges.
-/
namespace Prizmic

def volume (S : List Nat) (E : Edges) := (S.map (degree E)).sum

def boundary (S : List Nat) : Edges → Nat
  | [] => 0
  | (x,y)::rest => (if (x ∈ S ↔ y ∈ S) then 0 else 1) + boundary S rest

theorem degree_extension (x y v : Nat) (E : Edges) (h : x < y) :
    degree ((x,y)::E) v = (if x = v then 1 else 0) +
      (if y = v then 1 else 0) + degree E v := by
  simp [degree, List.filter_cons]
  by_cases hx : x=v <;> by_cases hy : y=v <;> simp [hx,hy] <;> omega

theorem volume_extension (x y : Nat) (E : Edges) (h : x < y)
    {S : List Nat} (hs : S.Nodup) :
    volume S ((x,y)::E) = (if x ∈ S then 1 else 0) +
      (if y ∈ S then 1 else 0) + volume S E := by
  induction S with
  | nil => simp [volume]
  | cons v S ih =>
    obtain ⟨hv,hs⟩ := List.nodup_cons.mp hs
    specialize ih hs
    simp only [volume,List.map_cons,List.sum_cons,List.mem_cons] at ih ⊢
    rw [degree_extension _ _ _ _ h, ih]
    by_cases h1 : x = v
    · subst x
      simp [hv, Nat.ne_of_gt h]
      omega
    by_cases h2 : y = v
    · subst y
      simp [hv,h1]
      omega
    simp [h1,h2]
    omega

theorem volume_empty (S : List Nat) : volume S [] = 0 := by
  induction S with
  | nil => rfl
  | cons v S ih =>
    simp only [volume,List.map_cons,List.sum_cons] at ih ⊢
    simp [ih, degree]

theorem handshake {n : Nat} {E : Edges}
    (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    volume (List.range n) E = 2 * E.length := by
  induction E with
  | nil => simp [volume_empty]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hxy,hy⟩ : x < y ∧ y < n := h (x,y) (by simp)
    specialize ih (fun e he => h e (by simp [he]))
    rw [volume_extension x y es hxy List.nodup_range, ih]
    simp [hy, Nat.lt_trans hxy hy]
    omega

theorem boundary_parity {n : Nat} {E : Edges} {S : List Nat} (hs : S.Nodup)
    (h : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    volume S E % 2 = boundary S E % 2 := by
  induction E with
  | nil => simp [volume_empty,boundary]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    have hxy : x < y := (h (x,y) (by simp)).1
    specialize ih (fun e he => h e (by simp [he]))
    rw [volume_extension x y es hxy hs, boundary]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy] <;> omega

theorem no_boundary_edges {E : Edges} {S : List Nat}
    (h : boundary S E = 0) (e : Edge) (he : e ∈ E) : e.1 ∈ S ↔ e.2 ∈ S := by
  induction E with
  | nil => simp at he
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    rw [boundary] at h
    split at h
    · next hxy =>
        rcases List.mem_cons.mp he with rfl | he
        · exact hxy
        · exact ih (by omega) he
    · omega

theorem no_boundary_walk {E : Edges} {S : List Nat}
    (h : boundary S E = 0) {x y : Nat} (w : Walk E x y) : x ∈ S ↔ y ∈ S := by
  induction w with
  | refl => exact Iff.rfl
  | edge he => exact no_boundary_edges h _ he
  | rev _ ih => exact ih.symm
  | join _ _ ih1 ih2 => exact ih1.trans ih2

def low (R : Nat) (E : Edges) (vs : List Nat) :=
  vs.filter (fun x => degree E x == R-1)

def TwoClass (n R : Nat) (E : Edges) : Prop :=
  ∀ x < n, degree E x = R-1 ∨ degree E x = R+1

theorem low_mem {v R n : Nat} {E : Edges} (hv : v < n) :
    v ∈ low R E (List.range n) ↔ degree E v = R-1 := by
  simp [low,hv]

theorem low_size {R n : Nat} {E : Edges} (hR : 1 ≤ R)
    (ht : TwoClass n R E) (vs : List Nat) (hb : ∀ x ∈ vs, x < n) :
    volume vs E + 2 * (low R E vs).length = (R+1) * vs.length := by
  induction vs with
  | nil => simp [volume,low]
  | cons v vs ih =>
    specialize ih (fun x hx => hb x (by simp [hx]))
    simp only [volume,List.map_cons,List.sum_cons,List.length_cons, Nat.mul_succ] at ih ⊢
    rcases ht v (hb v (by simp)) with h1 | h2
    · simp [low,h1] at ih ⊢
      omega
    · have hn : R+1 ≠ R-1 := by omega
      simp [low,h2,hn] at ih ⊢
      omega

theorem low_volume (R : Nat) (E : Edges) (vs : List Nat) :
    volume (low R E vs) E = (R-1) * (low R E vs).length := by
  induction vs with
  | nil => simp [volume,low]
  | cons v vs ih =>
    by_cases hv : degree E v = R-1
    · simp only [low,List.filter_cons,beq_iff_eq,if_pos hv,volume,List.map_cons,
        List.sum_cons,List.length_cons,Nat.mul_succ] at ih ⊢
      rw [ih,hv]
      omega
    · simpa [low,List.filter_cons,hv] using ih

theorem low_nontrivial_cut {n m R : Nat} {E : Edges}
    (hv : Valid n m E) (hlo : 0 < (low R E (List.range n)).length)
    (hhi : (low R E (List.range n)).length < n) :
    0 < boundary (low R E (List.range n)) E := by
  apply Nat.pos_of_ne_zero
  intro h
  have h0 : boundary (low R E (List.range n)) E = 0 := by omega
  have hn : 0 < n := by omega
  have hc : ∀ v < n, degree E v = R-1 ↔ degree E 0 = R-1 := by
    intro v hvl
    rw [← low_mem hvl, ← low_mem hn]
    exact no_boundary_walk h0 (hv.2.2.2 v hvl 0 hn)
  by_cases hzero : degree E 0 = R-1
  · have hfull : low R E (List.range n) = List.range n := by
      apply List.filter_eq_self.mpr
      intro v hvn
      exact beq_iff_eq.mpr ((hc v (List.mem_range.mp hvn)).mpr hzero)
    rw [hfull, List.length_range] at hhi
    omega
  · have he : low R E (List.range n) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hvn
      simp only [beq_iff_eq]
      exact fun h => hzero ((hc v (List.mem_range.mp hvn)).mp h)
    rw [he] at hlo
    simp at hlo

theorem low_parameters {n m r s R : Nat} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hv : Valid n m E) (ht : TwoClass n R E) :
    let k := (low R E (List.range n)).length
    0 < k ∧ k < n ∧ k % 2 = 0 := by
  have hR : 1 ≤ R := by
    unfold EvenRange OddRange at h
    omega
  have hsize := low_size hR ht (List.range n) (fun _ hx => List.mem_range.mp hx)
  rw [handshake hv.2.2.1, hv.1, List.length_range] at hsize
  dsimp only
  rcases h with ⟨he,rfl⟩ | ⟨ho,rfl⟩
  · unfold EvenRange at he
    rw [Nat.add_mul, Nat.one_mul] at hsize
    omega
  · unfold OddRange at ho
    have hpar : r*n%2 = n%2 := by
      rw [Nat.mul_mod, show r%2=1 by omega, Nat.one_mul, Nat.mod_mod]
    rw [Nat.add_mul, Nat.one_mul,Nat.add_mul,Nat.one_mul] at hsize
    omega

/-- In either range every connected graph on the two predicted degrees has
a positive even cut between its two classes, hence at least two mixed edges. -/
theorem two_class_boundary {n m r s R : Nat} {E : Edges}
    (h : (EvenRange n m r s ∧ R=r) ∨ (OddRange n m r s ∧ R=r+1))
    (hv : Valid n m E) (ht : TwoClass n R E) :
    2 ≤ boundary (low R E (List.range n)) E := by
  obtain ⟨hlo,hhi,hpar⟩ := low_parameters h hv ht
  have hp := boundary_parity (S := low R E (List.range n))
    (List.Pairwise.filter _ List.nodup_range) hv.2.2.1
  rw [low_volume,Nat.mul_mod,hpar, Nat.mul_zero] at hp
  have hb := low_nontrivial_cut hv hlo hhi
  omega

end Prizmic
