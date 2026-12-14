import Square
set_option autoImplicit false
namespace Grid

def line (a n : Nat) := (List.range n).map (fun i => a+2*i)
theorem line_succ (a n : Nat) : line a (n+1) = a :: line (a+2) n := by
  unfold line
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.mul_zero,Nat.add_zero,List.cons.injEq,true_and,List.map_inj_left]
  intro i _
  simp only [Function.comp_def]
  omega

theorem line_spec (a n x : Nat) : x ∈ line a n ↔ ∃ i, i<n ∧ x=a+2*i := by
  simp [line,eq_comm]

theorem line_nd (a n : Nat) : (line a n).Nodup := by
  induction n generalizing a with
  | zero => simp [line]
  | succ n ih =>
    rw [line_succ,List.nodup_cons,line_spec]
    exact ⟨by rintro ⟨i,_,e⟩; omega, ih _⟩

def Chain (L : List Nat) (a m : Nat) :=
  a ∈ L ∧ a ≤ m ∧ ∀ x ∈ L, a ≤ x → x < m → ∃ z ∈ L, x < z ∧ z ≤ x+2 ∧ z ≤ m

theorem climb {L : List Nat} {a m : Nat} (h : Chain L a m) :
    m+2 ≤ a+2*L.length ∧ (m+2 = a+2*L.length → L.Perm (line a L.length)) := by
  obtain ⟨t,f,g⟩ := h
  have pos := List.length_pos_of_mem t
  have e := List.length_erase_of_mem t
  by_cases u : a=m
  · refine ⟨by omega,fun d => ?_⟩
    rw [show L.length=1 by omega,line_succ]
    have w := List.eq_nil_of_length_eq_zero (l:=L.erase a) (by omega)
    simpa [w,line] using List.perm_cons_erase t
  obtain ⟨z,r,s,l,q⟩ := g a t (by omega) (by omega)
  have st : Chain (L.erase a) z m := by
    refine ⟨(List.mem_erase_of_ne (by omega : z ≠ a)).mpr r,q,?_⟩
    intro x hx b c
    obtain ⟨v,j,k,p⟩ := g x (List.mem_of_mem_erase hx) (by omega) c
    exact ⟨v,(List.mem_erase_of_ne (by omega : v ≠ a)).mpr j,k,p⟩
  have lt : (L.erase a).length < L.length := by omega
  obtain ⟨w,j⟩ := climb st
  refine ⟨by omega,fun d => ?_⟩
  have y := j (by omega)
  rw [show z=a+2 by omega] at y
  have len : L.length=(L.erase a).length+1 := by omega
  rw [len,line_succ]
  exact (List.perm_cons_erase t).trans (.cons _ y)
termination_by L.length

abbrev Points := List (Nat × Nat)
def cells (L : Points) : Cells := fun x y => (x,y) ∈ L
def board (m n : Nat) : Cells := fun x y => x ≤ m ∧ y ≤ n

theorem axis {m n : Nat} {S : Cells} {L : List Nat}
    (bd : ∀ i ∈ L, i ≤ m) (proj : ∀ i, i ∈ L ↔ ∃ j, S i j) (win : Spans S (board m n)) :
    Chain L 0 m := by
  have cut {Q : Nat → Prop} (c : ∀ i, Q i → Q (i+2) → Q (i+1))
      (s : ∀ i ∈ L, Q i) (x : Nat) (b : x ≤ m) : Q x := by
    have d : Closed (fun i _ => Q i) :=
      ⟨fun p q => c _ p q,fun p _ => p,fun p q => c _ p q,fun p q => c _ p q,fun _ _ _ q => q⟩
    exact win _ d (fun i j a => s i ((proj i).mpr ⟨j,a⟩)) (x:=x) (y:=0) ⟨b,Nat.zero_le _⟩
  refine ⟨?_,by omega,?_⟩
  · by_cases r : 0 ∈ L
    · exact r
    have p := cut (Q:=fun i => i>0) (by intros; omega)
      (fun i t => Nat.pos_of_ne_zero (fun e => r (e ▸ t))) 0 (by omega)
    omega
  · intro x _ _ t
    by_cases h : x+1 ∈ L
    · exact ⟨x+1,h,by omega,by omega,by omega⟩
    by_cases d : x+2 ≤ m
    · by_cases v : x+2 ∈ L
      · exact ⟨x+2,v,by omega,by omega,d⟩
      have u := cut (Q:=fun i => i≤x ∨ i>x+2) (by intros; omega)
        (by
          intro i a
          have j : i ≠ x+1 := fun e => h (e ▸ a)
          have k : i ≠ x+2 := fun e => v (e ▸ a)
          omega) (x+1) t
      omega
    · have u := cut (Q:=fun i => i≤x) (by intros; omega)
        (by
          intro i a
          have j : i ≠ x+1 := fun e => h (e ▸ a)
          have := bd i a
          omega) (x+1) t
      omega

theorem unique {X : Type} {L : List X} {f : X → Nat} (d : (L.map f).Nodup)
    {p q : X} (a : p ∈ L) (b : q ∈ L) (e : f p = f q) : p = q := by
  induction L with
  | nil => simp at a
  | cons z L ih =>
    rw [List.map_cons,List.nodup_cons] at d
    rcases List.mem_cons.mp a with rfl|ap <;> rcases List.mem_cons.mp b with rfl|bq
    · rfl
    · exact (d.1 (List.mem_map.mpr ⟨_,bq,e.symm⟩)).elim
    · exact (d.1 (List.mem_map.mpr ⟨_,ap,e⟩)).elim
    · exact ih d.2 ap bq

theorem xproj (L : Points) (i : Nat) :
    i ∈ L.map Prod.fst ↔ ∃ j, cells L i j := by
  simp [cells,List.mem_map,Prod.exists]
theorem yproj (L : Points) (i : Nat) :
    i ∈ L.map Prod.snd ↔ ∃ j, cells L j i := by
  simp [cells,List.mem_map,Prod.exists]

theorem bounds {S : Cells} {m n : Nat} {L : List Nat}
    (proj : ∀ i, i ∈ L ↔ ∃ j, S i j)
    (bd : Sub S (board (2*m) n)) (win : Spans S (board (2*m) n)) :
    m+1 ≤ L.length ∧ (L.length ≤ m+1 → L.Perm (line 0 (m+1))) := by
  have b : ∀ i ∈ L, i ≤ 2*m := by
    intro i a
    obtain ⟨_,p⟩ := (proj i).mp a
    exact (bd p).1
  obtain ⟨u,v⟩ := climb (axis b proj win)
  refine ⟨by omega,fun t => ?_⟩
  have z := v (by omega)
  rwa [show L.length = m+1 by omega] at z

theorem project {m n : Nat} {L : Points}
    (bd : Sub (cells L) (board (2*m) n)) (win : Spans (cells L) (board (2*m) n)) :
    m+1 ≤ L.length ∧ (L.length ≤ m+1 → (L.map Prod.fst).Perm (line 0 (m+1))) := by
  simpa only [List.length_map] using bounds (xproj L) bd win

theorem even_mem {L : List Nat} {k x : Nat} (p : L.Perm (line 0 (k+1))) :
    x ∈ L ↔ ∃ i, i ≤ k ∧ x = 2*i := by
  rw [p.mem_iff,line_spec]
  simp [Nat.lt_succ_iff]

theorem permutation {k : Nat} {L : Points}
    (px : (L.map Prod.fst).Perm (line 0 (k+1)))
    (py : (L.map Prod.snd).Perm (line 0 (k+1))) :
    ∃ π, Plot k π ∧ cells L = Dots k π := by
  have dx := px.nodup_iff.mpr (line_nd _ _)
  have dy := py.nodup_iff.mpr (line_nd _ _)
  have ex (i : Nat) : ∃ j, j ≤ k ∧ (i ≤ k → cells L (2*i) (2*j)) := by
    by_cases h : i ≤ k
    · obtain ⟨y,a⟩ := (xproj L _).mp ((even_mem px).mpr ⟨i,h,rfl⟩)
      obtain ⟨j,g,rfl⟩ := (even_mem py).mp ((yproj L y).mpr ⟨_,a⟩)
      exact ⟨j,g,fun _ => a⟩
    · exact ⟨0,by omega,fun b => (h b).elim⟩
  let π := fun i => Classical.choose (ex i)
  have spec (i : Nat) : π i ≤ k ∧ (i ≤ k → cells L (2*i) (2*π i)) :=
    Classical.choose_spec (ex i)
  refine ⟨π,⟨fun i _ => (spec i).1,?_⟩,?_⟩
  · intro i j a b e
    have eq := unique dy ((spec i).2 a) ((spec j).2 b) (by simp [e])
    have u := congrArg Prod.fst eq
    simp only at u
    omega
  · funext x y
    apply propext
    constructor
    · intro p
      obtain ⟨i,d,rfl⟩ := (even_mem px).mp ((xproj L x).mpr ⟨_,p⟩)
      exact ⟨i,d,rfl,congrArg Prod.snd (unique dx p ((spec i).2 d) rfl)⟩
    · rintro ⟨i,d,rfl,rfl⟩
      exact (spec i).2 d

theorem frame_eq (k : Nat) : (frame k).mem = board (2*k) (2*k) := by
  funext x y
  simp [frame, Box.mem, Inside, board]

theorem square_min {k : Nat} {L : Points} (bd : Sub (cells L) (frame k).mem)
    (win : Spans (cells L) (frame k).mem) : k+1 ≤ L.length := by
  rw [frame_eq] at bd win
  exact (project bd win).1

theorem optimal_square {k : Nat} {L : Points} (bd : Sub (cells L) (frame k).mem)
    (sz : L.length ≤ k+1) :
    Spans (cells L) (frame k).mem ↔
      ∃ π, Plot k π ∧ cells L = Dots k π ∧ Tree (Dots k π) (frame k) := by
  constructor
  · intro w
    have win := w
    rw [frame_eq] at bd w
    have px := (project bd w).2 sz
    let V : Cells := fun i j => cells L j i
    have b : Sub V (board (2*k) (2*k)) := fun i j h => ⟨(bd h).2,(bd h).1⟩
    have a : Spans V (board (2*k) (2*k)) := by
      intro P c u i j r
      exact w _ c.flip (fun _ _ h => u h) (x:=j) (y:=i) ⟨r.2,r.1⟩
    have py := (bounds (yproj L) b a).2 (by simpa using sz)
    obtain ⟨π,p,e⟩ := permutation px py
    rw [e] at win
    exact ⟨π,p,e,(square_iff k π p).mp win⟩
  · rintro ⟨π,_,e,t⟩
    rw [e]
    exact t.fills
#print axioms optimal_square
end Grid

