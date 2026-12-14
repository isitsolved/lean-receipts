import Faces
set_option autoImplicit false
namespace MW
namespace Rows
/-- Each row is counted via its path representatives. -/
def Row (a b n i j : Nat) (p : Path) := Board a b n p ∧ mu p=i ∧ val p=j
def Top (a b n i k : Nat) (q : Path) :=
  Board a b n q ∧ Tight q ∧ val q=i ∧ suc q=i-k

theorem in_pool (m r : Nat) (p : Path) (l : p.length ≤ r)
    (u : up p ≤ m) (d : dn p ≤ m) : p ∈ pool m r := by
  induction r generalizing p with
  | zero => simp [show p=[] by simpa using l,pool]
  | succ r ih =>
    cases p with
    | nil => simp [pool]
    | cons x p =>
      obtain ⟨a,b⟩ := x
      rw [up] at u
      rw [dn] at d
      simp only [pool,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_map]
      exact .inr ⟨a,by omega,b,by omega,p,ih p (by simpa using l) (by omega) (by omega),rfl⟩

theorem finite {a b n} (P : Path → Prop) (h : ∀ p, P p → Board a b n p) :
    ∃ k, Counts P k := by
  apply bounded P (pool (a*n+b*n) (b*n))
  intro p t
  obtain ⟨_,u,d,_⟩ := h p t
  have := bounds p
  apply in_pool <;> omega

noncomputable def bots (a b n i j : Nat) :=
  Classical.choose (finite (Row a b n i j) (fun _ x => x.1))
noncomputable def tops (a b n i k : Nat) :=
  Classical.choose (finite (Top a b n i k) (fun _ x => x.1))

theorem bots_count (a b n i j : Nat) : Counts (Row a b n i j) (bots a b n i j) :=
  Classical.choose_spec (finite (Row a b n i j) (fun _ x => x.1))
theorem tops_count (a b n i k : Nat) : Counts (Top a b n i k) (tops a b n i k) :=
  Classical.choose_spec (finite (Top a b n i k) (fun _ x => x.1))

theorem cell_count (a b n i j : Nat) : Counts (Cell a b n i j) (bots a b n i j) := by
  apply ((bots_count a b n i j).image V (fun _ _ x y => vertex_inj x.1 y.1)).congr
  intro S
  constructor
  · rintro ⟨p,⟨d,rfl,rfl⟩,rfl⟩
    exact ⟨⟨p,d,rfl⟩,vertex_count p,degree_mu d⟩
  · rintro ⟨⟨p,d,rfl⟩,t,e⟩
    exact ⟨p,⟨d,(degree_mu d).unique e,(vertex_count p).unique t⟩,rfl⟩

theorem flip (a b n i j : Nat) : bots a b n i j = bots b a n i j := by
  have c := (bots_count a b n i j).image mirror (by
    intro x y _ _ e
    simpa using congrArg mirror e)
  symm
  apply (bots_count b a n i j).unique
  apply c.congr
  intro p
  constructor
  · rintro ⟨q,⟨d,rfl,rfl⟩,rfl⟩
    exact ⟨reflect d,by simp [mu],by simp [val]⟩
  · rintro ⟨d,rfl,rfl⟩
    exact ⟨mirror p,⟨reflect d,by simp [mu],by simp [val]⟩,(twice p).symm⟩

def Slice (A B : Nat) (n i j k : Nat) :=
  PairImage glue (Top A B n i k) (Mask (i-k) (i-j))

variable {A B : Nat} {n i j k : Nat}
theorem recover {q s} (a : Top A B n i k q) (b : Mask (i-k) (i-j) s) :
    expand (glue q s)=q ∧ marks (glue q s)=s :=
  (bijection _ _ _).mpr ⟨a.2.1,b.1.trans a.2.2.2.symm,rfl⟩

theorem slice_count (A B : Nat) (n i j k : Nat) :
    Counts (Slice A B n i j k) (tops A B n i k * bin (i-k) (i-j)) := by
  apply (tops_count A B n i k).prod (masks (i-k) (i-j)) glue
  intro q s r t a b c d e
  have x := recover a b
  rw [e] at x
  have y := recover c d
  exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩

theorem slice_key {p} (a : Slice A B n i j k p) : suc (expand p)=i-k := by
  obtain ⟨q,s,x,y,rfl⟩ := a
  rw [(recover x y).1]
  exact x.2.2.2

theorem partition (A B : Nat) (n i j : Nat) (slope : B≤A) (l : j ≤ i) (p : Path) :
    (∃ k ∈ List.range (j+1), Slice A B n i j k p) ↔ Row A B n i j p := by
  constructor
  · rintro ⟨k,_,q,s,a,b,rfl⟩
    obtain ⟨z,m⟩ := backward a.2.1 (b.1.trans a.2.2.2.symm)
    rw [m.back]
    have g := (m.board slope).mpr a.1
    refine ⟨g,?_⟩
    have u := m.stats.2.2
    have v := a.2.2.1
    have w := b.2
    have := List.length_pos_iff.mpr g.1
    unfold mu val at *
    omega
  · rintro ⟨g,u,v⟩
    have m := forward p
    obtain ⟨t,d,a,b⟩ := m.stats
    have x := (bounds (expand p)).2.2
    have y := wt_le (marks p)
    have z := List.length_pos_iff.mpr g.1
    unfold val mu at *
    refine ⟨i-suc (expand p),List.mem_range.mpr (by omega),expand p,marks p,
      ⟨(m.board slope).mp g,t,
      by unfold val; omega,by omega⟩,⟨by omega,by omega⟩,m.back.symm⟩

theorem positive (A B : Nat) (n i j : Nat) (slope : B≤A) (l : j ≤ i) :
    bots A B n i j = ((List.range (j+1)).map fun k => tops A B n i k * bin (i-k) (i-j)).sum := by
  apply (bots_count A B n i j).unique
  have c := count_sum (Slice A B n i j) (fun k => tops A B n i k * bin (i-k) (i-j))
    (List.range (j+1)) List.nodup_range (fun k _ => slice_count A B n i j k)
    (by
      intro a ha b hb p x y
      have := (slice_key x).symm.trans (slice_key y)
      simp only [List.mem_range] at ha hb
      omega)
  exact c.congr (partition A B n i j slope l)

end Rows

/-- Count actual faces by size and maximum containing size. -/
noncomputable def fTriangle (a b n i j : Nat) :=
  Classical.choose (show ∃ r, Counts (Cell a b n i j) r from ⟨_,Rows.cell_count a b n i j⟩)

theorem f_eq (a b n i j) : fTriangle a b n i j=Rows.bots a b n i j :=
  Counts.unique (Classical.choose_spec (show ∃ r, Counts (Cell a b n i j) r from
    ⟨_,Rows.cell_count a b n i j⟩)) (Rows.cell_count a b n i j)

/-- Signed row transformation on the actual face cardinalities. -/
noncomputable def hTriangle (a b n i j : Nat) : Int :=
  signed i j (fun k => (fTriangle a b n i k:Int))

noncomputable def oriented (a b n i j : Nat) :=
  if b≤a then Rows.tops a b n i j else Rows.tops b a n i j

theorem h_eq (a b n i j) (l : j≤i) : hTriangle a b n i j = (oriented a b n i j:Int) := by
  let g := fun k => (oriented a b n i k:Int)
  refine Eq.trans ?_ (inverse i j l g)
  unfold hTriangle signed
  apply extotal
  intro k t
  dsimp only
  rw [f_eq]
  by_cases z : b≤a
  · rw [Rows.positive a b n i k z (by omega),cast_sum]
    simp [translate,g,total,oriented,z]
  rw [Rows.flip a b n i k,Rows.positive b a n i k (by omega) (by omega),cast_sum]
  simp [translate,g,total,oriented,z]

def lights : Path → Nat
 | [] => 0
 | (x,y)::p => (if x=0 ∧ y=0 then 1 else 0)+lights p

theorem last_free (p : Path) (v) : suc (p++[v])=lights p := by
  induction p with
  | nil => simp [suc,lights]
  | cons z p ih =>
    obtain ⟨x,y⟩ := z
    simp [suc,lights,ih]

theorem lights_rev (p : Path) : lights (mirror p)=lights p := by
  have aux (q : Path) (a b) :
      lights (q++[(a,b)])=lights q+(if a=0 ∧ b=0 then 1 else 0) := by
    induction q <;> simp_all [lights,Nat.add_assoc]
  induction p with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨a,b⟩ := z
    rw [mirror,aux,ih,lights,Nat.add_comm]; simp [and_comm]

theorem from_right (p : Path) : suc (mirror p) = lights p.tail := by
  cases p with
  | nil => rfl
  | cons z p => simp [mirror,last_free,lights_rev]

/-- At b≤a count nonfinal UD peaks. At a<b count noninitial UD peaks. -/
def eligible (a b : Nat) (p : Path) :=
  if b≤a then suc p else lights p.tail

def MaxRow (a b n i j : Nat) (p : Path) :=
  Board a b n p ∧ Tight p ∧ val p=i ∧ eligible a b p=i-j

theorem max_count (a b n i j) : Counts (MaxRow a b n i j) (oriented a b n i j) := by
  unfold oriented
  split
  · rename_i h
    exact (Rows.tops_count a b n i j).congr (by intro p; simp [MaxRow,Rows.Top,eligible,h])
  rename_i h
  have c := (Rows.tops_count b a n i j).image mirror (by
    intro x y _ _ e; simpa using congrArg mirror e)
  apply c.congr
  intro p
  constructor
  · rintro ⟨q,⟨d,t,v,g⟩,rfl⟩
    refine ⟨reflect d,(mirror_tight _).mpr t,by simpa [val] using v,?_⟩
    rw [eligible,if_neg h,← from_right,twice,g]
  · rintro ⟨d,t,v,g⟩
    refine ⟨mirror p,⟨reflect d,(mirror_tight _).mpr t,by simpa [val] using v,?_⟩,(twice p).symm⟩
    rwa [eligible,if_neg h,← from_right] at g
end MW
