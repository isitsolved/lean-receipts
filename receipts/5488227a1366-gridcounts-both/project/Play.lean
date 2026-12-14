import Card
set_option autoImplicit false
namespace Grid

/-- Dimensions are height then width, coordinates column then row. -/
def Arena (h w : Nat) : Cells := fun x y => x<w ∧ y<h

/-- Eight unordered witness pairs of Figure 2 of Mehiri and Nadji. -/
inductive Fires (P : Cells) : Nat → Nat → Prop where
  | diag {x y} : P x y → P (x+2) (y+2) → Fires P (x+1) (y+1)
  | anti {x y} : P x (y+2) → P (x+2) y → Fires P (x+1) (y+1)
  | vertical {x y} : P x y → P x (y+2) → Fires P x (y+1)
  | horizontal {x y} : P x y → P (x+2) y → Fires P (x+1) y
  | nw {x y} : P x (y+1) → P (x+1) y → Fires P (x+1) (y+1)
  | sw {x y} : P x y → P (x+1) (y+1) → Fires P (x+1) y
  | se {x y} : P (x+1) y → P x (y+1) → Fires P x y
  | ne {x y} : P (x+1) (y+1) → P x y → Fires P x (y+1)

/-- A finite sequence of legal single-cell additions inside R. -/
inductive Plays (R : Cells) : Cells → Cells → Prop where
  | done (P) : Plays R P P
  | add {P T i j} : R i j → ¬P i j → Fires P i j →
      Plays R (cup (pt i j) P) T → Plays R P T

theorem Fires.forced {P Q i j} (c : Closed Q) (p : Sub P Q) (f : Fires P i j) : Q i j := by
  cases f with
  | diag a b => exact c.pos (p a) (p b)
  | anti a b => exact c.neg (p a) (p b)
  | vertical a b => exact c.ver (p a) (p b)
  | horizontal a b => exact c.hor (p a) (p b)
  | nw a b => exact c.turn (.inr rfl) (.inr rfl) (p a) (p b)
  | sw a b => exact c.turn (.inr rfl) (.inl rfl) (p a) (p b)
  | se a b => exact c.turn (.inl rfl) (.inl rfl) (p a) (p b)
  | ne a b => exact c.turn (.inl rfl) (.inr rfl) (p a) (p b)

theorem no_move {P : Cells} (z : ∀ i j, Fires P i j → P i j) : Closed P := by
  refine ⟨fun a b => z _ _ (.horizontal a b),fun a b => z _ _ (.vertical a b),
    fun a b => z _ _ (.diag a b),fun a b => z _ _ (.anti a b),?_⟩
  rintro i j u v (rfl|rfl) (rfl|rfl) a b
  · exact z _ _ (.se a b)
  · exact z _ _ (.ne a b)
  · exact z _ _ (.sw a b)
  · exact z _ _ (.nw a b)

theorem arena_closed (h w : Nat) : Closed (Arena h w) := by
  constructor <;> unfold Arena <;> intros <;> omega

theorem Plays.spans {P Q R} (p : Plays R P Q) : Spans P Q := by
  induction p with
  | done => exact fun _ _ h => h
  | add _ _ f _ ih =>
    intro V c s
    apply ih V c
    rintro x y (⟨rfl,rfl⟩|q)
    · exact f.forced c s
    · exact s q

def points (h w : Nat) : Points :=
  (List.range w).flatMap (fun x => (List.range h).map (fun y => (x,y)))

theorem points_spec (h w : Nat) : cells (points h w) = Arena h w := by
  funext x y
  simp [cells,points,Arena,List.mem_flatMap]

theorem complete_play {R S : Cells} (c : Closed R) (b : Sub S R) (p : Spans S R)
    (L : Points) (bound : ∀ i j, R i j → ¬S i j → (i,j) ∈ L) :
    Plays R S R := by
  by_cases z : ∃ i j, Fires S i j ∧ ¬S i j
  · obtain ⟨i,j,f,t⟩ := z
    have e := f.forced c b
    have mem := bound i j e t
    have a := List.length_pos_of_mem mem
    have l := List.length_erase_of_mem mem
    refine .add e t f ?_
    apply complete_play c _ _ (L.erase (i,j))
    · intro x y g v
      have ne : (x,y) ≠ (i,j) := by
        intro q
        exact v (.inl (Prod.mk.inj q))
      exact (List.mem_erase_of_ne ne).mpr (bound x y g (fun h => v (.inr h)))
    · rintro x y (⟨rfl,rfl⟩|q)
      · exact e
      · exact b q
    · exact fun V d r => p V d (fun _ _ h => r (.inr h))
  · have cl := no_move (P:=S) (by
      intro i j f
      exact Classical.byContradiction fun t => z ⟨i,j,f,t⟩)
    have q := p S cl (fun _ _ h => h)
    have e : S=R := by funext i j; exact propext ⟨fun h => b h,fun h => q h⟩
    rw [e]
    exact .done _
termination_by L.length
decreasing_by omega

theorem plays_iff {h w : Nat} {S : Cells} (b : Sub S (Arena h w)) :
    Plays (Arena h w) S (Arena h w) ↔ Spans S (Arena h w) := by
  refine ⟨fun q => q.spans,fun p => complete_play (arena_closed h w) b p (points h w) ?_⟩
  intro i j d _
  change cells (points h w) i j
  rwa [points_spec]

/-- Every board subset has a duplicate-free list of its distinct seeds. -/
theorem finite_cells (L : Points) (S : Cells) (p : Sub S (cells L)) :
    ∃ V : Points, V.Nodup ∧ cells V=S := by
  induction L generalizing S with
  | nil =>
    refine ⟨[],by simp,?_⟩
    funext x y; exact propext ⟨by simp [cells],fun a => p a⟩
  | cons z L ih =>
    let T : Cells := fun i j => S i j ∧ (i,j) ≠ z
    have sub : Sub T (cells L) := by
      intro i j q
      exact (List.mem_cons.mp (p q.1)).resolve_left q.2
    obtain ⟨V,d,e⟩ := ih T sub
    by_cases g : S z.1 z.2
    · refine ⟨z::V,List.nodup_cons.mpr ⟨?_,d⟩,?_⟩
      · intro t
        have k : cells V z.1 z.2 := t
        rw [e] at k
        exact k.2 rfl
      · funext i j
        change ((i,j) ∈ z::V) = S i j
        rw [List.mem_cons]
        change ((i,j)=z ∨ cells V i j) = S i j
        rw [e]
        unfold T
        grind
    · refine ⟨V,d,?_⟩
      rw [e]
      funext i j
      unfold T
      grind

/-- The game definition uses only legal moves and distinct seeds. -/
def Wins (h w : Nat) (S : Cells) :=
  Sub S (Arena h w) ∧ Plays (Arena h w) S (Arena h w) ∧
  ∃ L : Points, L.Nodup ∧ cells L=S ∧
    ∀ M : Points, M.Nodup → Sub (cells M) (Arena h w) →
      Plays (Arena h w) (cells M) (Arena h w) → L.length ≤ M.length

theorem sub_list {A B : Points} (e : cells A=cells B) : A ⊆ B := by
  rintro ⟨i,j⟩ t
  change cells B i j
  rwa [← e]

theorem wins_iff (h w : Nat) (S : Cells) : Wins h w S ↔ Optimal (Arena h w) S := by
  constructor
  · rintro ⟨b,p,L,d,e,g⟩
    refine ⟨b,p.spans,L,e,?_⟩
    intro M a c
    obtain ⟨V,v,r⟩ := finite_cells M (cells M) (fun _ _ z => z)
    apply Nat.le_trans _ (v.length_le_of_subset (sub_list r))
    apply g V v
    · rwa [r]
    · rw [r]; exact (plays_iff a).mpr c
  · rintro ⟨b,p,L,e,g⟩
    obtain ⟨V,v,r⟩ := finite_cells L S (by rw [e]; exact fun _ _ z => z)
    refine ⟨b,(plays_iff b).mpr p,V,v,r,?_⟩
    intro M _ a c
    exact Nat.le_trans (v.length_le_of_subset (sub_list (r.trans e.symm))) (g M a c.spans)
end Grid

