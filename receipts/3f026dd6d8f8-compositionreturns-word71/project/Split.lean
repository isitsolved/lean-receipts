import Code
namespace FL

def inside (c p : Seq) := p.filter (fun a => c.contains a)
def outside (c p : Seq) := p.filter (fun a => !c.contains a)
def glue (x o : Seq) := (x ++ o).mergeSort (fun a b => decide (a ≤ b))

theorem inside_iff {a : Nat} {c p : Seq} : a ∈ inside c p ↔ a ∈ p ∧ a ∈ c := by
  simp [inside]
theorem outside_iff {a : Nat} {c p : Seq} : a ∈ outside c p ↔ a ∈ p ∧ a ∉ c := by
  simp [outside]

theorem part (c p : Seq) : (inside c p ++ outside c p).Perm p :=
  List.filter_append_perm _ _

theorem lengths (c p : Seq) :
    (inside c p).length + (outside c p).length = p.length := by
  simpa using (part c p).length_eq

theorem ranks (c p : Seq) (h : Nat) :
    rank (inside c p) h + rank (outside c p) h = rank p h := by
  simpa [rank] using ((part c p).filter (fun a => decide (a < h))).length_eq

theorem select (c : Seq) {p : Seq} (hp : Strict p) : Selected c (inside c p) :=
  ⟨List.Pairwise.filter _ hp, fun _ m => (inside_iff.mp m).2⟩

theorem glue_perm (x o : Seq) : (glue x o).Perm (x++o) := List.mergeSort_perm _ _

theorem glue_weak (x o : Seq) : Weak (glue x o) := by
  unfold glue Weak
  exact List.Pairwise.imp (fun e => of_decide_eq_true e)
    (List.pairwise_mergeSort (le:=fun a b : Nat => decide (a ≤ b))
      (by intros; simp at *; omega) (by intros; simp; omega) _)

theorem ordered_eq {x y : Seq} (hx : Weak x) (hy : Weak y) (e : x.Perm y) :
    x = y := List.Perm.eq_of_pairwise (le:=(· ≤ ·))
      (fun _ _ _ _ a b => Nat.le_antisymm a b) hx hy e

theorem recover (c : Seq) {p : Seq} (hp : Strict p) :
    glue (inside c p) (outside c p) = p :=
  ordered_eq (glue_weak _ _) hp.weak ((glue_perm _ _).trans (part c p))

theorem nodup {p : Seq} (hp : Strict p) : p.Nodup :=
  List.Pairwise.imp (fun e => Nat.ne_of_lt e) hp

theorem split_glue {c x p : Seq} (hp : Strict p) (hx : Selected c x) :
    Strict (glue x (outside c p)) ∧ inside c (glue x (outside c p)) = x ∧
    outside c (glue x (outside c p)) = outside c p := by
  have ho : Strict (outside c p) := List.Pairwise.filter _ hp
  have io : ∀ a ∈ outside c p, a ∉ c := fun _ h => (outside_iff.mp h).2
  have nd : (x ++ outside c p).Nodup := by
    refine List.nodup_append.mpr ⟨nodup hx.inc,nodup ho,?_⟩
    rintro a ha _ hb rfl
    exact io _ hb (hx.sub _ ha)
  have st : Strict (glue x (outside c p)) := by
    have dn := (glue_perm x (outside c p)).nodup_iff.mpr nd
    exact List.Pairwise.imp (fun h => Nat.lt_of_le_of_ne h.1 h.2)
      (List.Pairwise.and (glue_weak _ _) dn)
  refine ⟨st,ordered_eq (select c st).inc.weak hx.inc.weak ?_,
    ordered_eq (Strict.weak (List.Pairwise.filter _ st)) ho.weak ?_⟩
  · have a : inside c x = x := List.filter_eq_self.mpr (by simpa using hx.sub)
    have b : inside c (outside c p) = [] :=
      List.filter_eq_nil_iff.mpr (by simpa using io)
    have h := (glue_perm x (outside c p)).filter (fun a => c.contains a)
    rw [List.filter_append,show x.filter _ = x from a,
      show (outside c p).filter _ = [] from b,List.append_nil] at h
    exact h
  · have a : outside c x = [] := List.filter_eq_nil_iff.mpr (by simpa using hx.sub)
    have b : outside c (outside c p) = outside c p :=
      List.filter_eq_self.mpr (by simpa using io)
    have h := (glue_perm x (outside c p)).filter (fun a => !c.contains a)
    rw [List.filter_append,show x.filter _ = [] from a,
      show (outside c p).filter _ = outside c p from b,List.nil_append] at h
    exact h
end FL
