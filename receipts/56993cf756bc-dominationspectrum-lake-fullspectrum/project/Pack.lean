import Sparse

/-! The independence-number consequence of Brooks' theorem. For a k-clique
we delete the clique and, if necessary, join two exterior neighbours. -/
namespace DMatch.Graph
open Classical
noncomputable section
set_option autoImplicit false
variable {α : Type} (G : Graph α)

def Packed (U : S α) (k : Nat) := ∃ I, I ⊑ U ∧ G.Stable I ∧ G.c U ≤ G.c I * k

theorem highRestrict {U W : S α} {k : Nat} (high : G.High U k) (s : W ⊑ U) : G.High W k := by
  intro x wx
  exact Nat.le_trans (G.mono (A:=G.nb W x) (fun _ h => ⟨s h.1,h.2⟩)) (high (s wx))

theorem capRestrict {U W : S α} {k : Nat} (cap : G.CapClique U k) (s : W ⊑ U) :
    G.CapClique W k := fun C h => cap C (fun _ a => s (h a))

/-- A vertex in a saturated k-clique has at most one exterior neighbour. -/
theorem uniqueOut {U C : S α} {k : Nat} (high : G.High U k) (inc : C ⊑ U)
    (cl : G.Clique C) (ck : G.c C = k) {u x y : α} (cu : C u)
    (ox : (U ∖ₛ C) x) (oy : (U ∖ₛ C) y) (ex : G.E u x) (ey : G.E u y) : x = y := by
  apply Classical.byContradiction; intro ne
  have s : C ⊑ G.ball U u := by
    intro z cz; refine ⟨inc cz,?_⟩
    by_cases eq : z = u
    · exact Or.inl eq
    · exact Or.inr (cl cu cz (Ne.symm eq))
  have t : two x y ⊑ G.ball U u := by
    rintro z (rfl|rfl); exact ⟨ox.1,Or.inr ex⟩; exact ⟨oy.1,Or.inr ey⟩
  have lim := G.disle s t (by rintro z c (rfl|rfl); exact ox.2 c; exact oy.2 c)
  rw [G.ballCard (inc cu),G.twoc ne] at lim
  have := high (inc cu); omega

/-- The smaller-graph induction hypothesis allows changing the edge relation. -/
def Below (U : S α) (k : Nat) := ∀ (H : Graph α) (T : S α), H.c T < G.c U →
    H.High T k → H.CapClique T k → H.Packed T k

theorem noOverlap {U : S α} {k : Nat} (high : G.High U k) (cap : G.CapClique U k)
    (ih : G.Below U k) (bad : ¬ G.Packed U k) {x y : α} (ux : U x) (uy : U y)
    (xy : x ≠ y) (ne : ¬ G.E x y) : G.c (G.ball U x ∩ₛ G.ball U y) < 2 := by
  apply Classical.byContradiction; intro big
  let W := G.ball U x ∪ₛ G.ball U y
  have count : G.c W ≤ 2*k := by
    have h := G.add (G.ball U x) (G.ball U y)
    rw [G.ballCard ux,G.ballCard uy] at h
    have := high ux; have := high uy; unfold W; omega
  have sub : W ⊑ U := fun _ h => h.elim (fun a => a.1) (fun a => a.1)
  have wx : W x := Or.inl ⟨ux,Or.inl rfl⟩
  have wy : W y := Or.inr ⟨uy,Or.inl rfl⟩
  have pos := G.pos wx; have rem := G.sumdiff sub
  have s : (U ∖ₛ W) ⊑ U := fun _ h => h.1
  obtain ⟨I,i,si,b⟩ := ih G (U ∖ₛ W) (by omega) (G.highRestrict high s) (G.capRestrict cap s)
  have sx : G.Stable (I ∪ₛ one x) := G.stabIns si (fun z a e => (i a).2 (Or.inl ⟨(i a).1,Or.inr e⟩))
  have sy : G.Stable (I ∪ₛ one x ∪ₛ one y) := by
    apply G.stabIns sx
    rintro z (a|a) e
    · exact (i a).2 (Or.inr ⟨(i a).1,Or.inr e⟩)
    · rw [show z=x from a] at e; exact ne (G.sym e)
  apply bad
  refine ⟨_,?_,sy,?_⟩
  · rintro z ((a|a)|a)
    · exact (i a).1
    · rw [show z=x from a]; exact ux
    · rw [show z=y from a]; exact uy
  · have ix : ¬ I x := fun a => (i a).2 wx
    have iy : ¬ (I ∪ₛ one x) y := fun h => h.elim (fun a => (i a).2 wy) (fun e => xy (Eq.symm e))
    rw [G.grow iy,G.grow ix,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

def fill (x y : α) (xy : x ≠ y) : Graph α where
  vs := G.vs
  uniq := G.uniq
  full := G.full
  E := fun u v => G.E u v ∨ (u=x ∧ v=y) ∨ (u=y ∧ v=x)
  sym := by
    rintro u v (h|⟨a,b⟩|⟨a,b⟩)
    · exact Or.inl (G.sym h)
    · exact Or.inr (Or.inr ⟨b,a⟩)
    · exact Or.inr (Or.inl ⟨b,a⟩)
  irr := by
    rintro u (h|⟨a,b⟩|⟨a,b⟩)
    · exact G.irr u h
    · exact xy (a.symm.trans b)
    · exact xy (b.symm.trans a)

theorem fillHigh {U C : S α} {k : Nat} (high : G.High U k) (inc : C ⊑ U)
    {x y u v : α} (xy : x ≠ y) (cu : C u) (cv : C v) (ex : G.E u x) (ey : G.E v y) :
    (G.fill x y xy).High (U ∖ₛ C) k := by
  intro z a; let T := U ∖ₛ C
  let N := (G.fill x y xy).nb T z
  change G.c N ≤ k
  have s : G.nb T z ⊑ G.nb U z := fun _ h => ⟨h.1.1,h.2⟩
  have le : G.c (G.nb U z) ≤ k := high a.1
  by_cases b : z=x
  · have h : N ⊑ G.nb T z ∪ₛ one y := by
      rintro w ⟨t,e|⟨_,h⟩|⟨q,_⟩⟩
      · exact Or.inl ⟨t,e⟩
      · exact Or.inr h
      · exact False.elim (xy (b.symm.trans q))
    have d := G.up s (x:=u) (fun h => h.1.2 cu) ⟨inc cu,by rw [b]; exact G.sym ex⟩
    have := G.mono h; have := G.push (G.nb T z) y; omega
  by_cases c : z=y
  · have h : N ⊑ G.nb T z ∪ₛ one x := by
      rintro w ⟨t,e|⟨q,_⟩|⟨_,h⟩⟩
      · exact Or.inl ⟨t,e⟩
      · exact False.elim (b q)
      · exact Or.inr h
    have d := G.up s (x:=v) (fun h => h.1.2 cv) ⟨inc cv,by rw [c]; exact G.sym ey⟩
    have := G.mono h; have := G.push (G.nb T z) x; omega
  apply Nat.le_trans _ le; apply G.mono
  rintro w ⟨t,e|⟨q,_⟩|⟨q,_⟩⟩
  · exact ⟨t.1,e⟩
  · exact False.elim (b q)
  · exact False.elim (c q)

theorem fillCap {U C : S α} {k : Nat} (cap : G.CapClique U k) (hk : 3 ≤ k)
    {x y : α} (xy : x ≠ y) (few : G.c (G.ball U x ∩ₛ G.ball U y) < 2) :
    (G.fill x y xy).CapClique (U ∖ₛ C) k := by
  intro A s cl; change G.c A ≤ k
  by_cases b : A x ∧ A y
  · have t : (A ∖ₛ two x y) ⊑ (G.ball U x ∩ₛ G.ball U y) := by
      intro z hz
      have ux := (s hz.1).1
      have nz : z ≠ x := fun e => hz.2 (Or.inl e)
      have ny : z ≠ y := fun e => hz.2 (Or.inr e)
      have h : ∀ w, A w → z ≠ w → G.E w z := by
        intro w a ne
        rcases cl a hz.1 (Ne.symm ne) with e|e|e
        · exact e
        · exact False.elim (ny e.2)
        · exact False.elim (nz e.2)
      exact ⟨⟨ux,Or.inr (h x b.1 nz)⟩,⟨ux,Or.inr (h y b.2 ny)⟩⟩
    have := G.mono t; have := G.drop2 b.1 b.2 xy; omega
  apply cap A (fun _ a => (s a).1)
  intro u v au av ne
  rcases cl au av ne with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  · exact False.elim (b ⟨au,av⟩)
  · exact False.elim (b ⟨av,au⟩)

theorem blocked {U C : S α} {k : Nat} (inc : C ⊑ U) (ck : G.c C = k) (bad : ¬G.Packed U k)
    {I : S α} (i : I ⊑ (U ∖ₛ C)) (si : G.Stable I) (size : G.c (U ∖ₛ C) ≤ G.c I*k)
    {u : α} (cu : C u) : ∃ x, I x ∧ G.E u x := by
  apply Classical.byContradiction; intro miss; apply bad
  refine ⟨I ∪ₛ one u,?_,G.stabIns si (fun x a e => miss ⟨x,a,e⟩),?_⟩
  · rintro z (iz|eq); exact (i iz).1; rw [show z=u from eq]; exact inc cu
  · have ni : ¬I u := fun a => (i a).2 cu
    rw [G.grow ni,Nat.add_mul,Nat.one_mul]; have := G.sumdiff inc; omega

theorem reduceClique {U C : S α} {k : Nat} (hk : 3 ≤ k) (high : G.High U k)
    (cap : G.CapClique U k) (ih : G.Below U k) (inc : C ⊑ U) (cl : G.Clique C) (ck : G.c C = k) :
    G.Packed U k := by
  apply Classical.byContradiction; intro bad
  have less : G.c (U ∖ₛ C) < G.c U := by have := G.sumdiff inc; omega
  have r : (U ∖ₛ C) ⊑ U := fun _ h => h.1
  obtain ⟨I,i,si,b⟩ := ih G (U ∖ₛ C) less (G.highRestrict high r) (G.capRestrict cap r)
  obtain ⟨u,cu⟩ := G.somev (A:=C) (by omega)
  obtain ⟨x,ix,ex⟩ := G.blocked inc ck bad i si b cu
  have ox := i ix
  have vc : ∃ v, C v ∧ ¬G.E v x := by
    apply Classical.byContradiction; intro no
    have cl' := G.clqIns (x:=x) cl (fun z cz => G.sym (Classical.byContradiction (fun h => no ⟨z,cz,h⟩)))
    have z := cap _ (by rintro z (a|a); exact inc a; rw [show z=x from a]; exact ox.1) cl'
    rw [G.grow ox.2] at z; omega
  obtain ⟨v,cv,vx⟩ := vc
  obtain ⟨y,iy,ey⟩ := G.blocked inc ck bad i si b cv
  have oy := i iy
  have xy : x ≠ y := by intro e; rw [e] at vx; exact vx ey
  have few := G.noOverlap high cap ih bad ox.1 oy.1 xy (si ix iy)
  obtain ⟨J,j,sj,bj⟩ := ih (G.fill x y xy) (U ∖ₛ C) less
    (G.fillHigh high inc xy cu cv ex ey) (G.fillCap cap hk xy few)
  have plain : G.Stable J := fun _ _ a b e => sj a b (Or.inl e)
  obtain ⟨w,jw,ew⟩ := G.blocked inc ck bad j plain bj cu
  obtain ⟨z,jz,ez⟩ := G.blocked inc ck bad j plain bj cv
  have wx := G.uniqueOut high inc cl ck cu (j jw) ox ew ex
  have zy := G.uniqueOut high inc cl ck cv (j jz) oy ez ey
  exact sj jw jz (Or.inr (Or.inl ⟨wx,zy⟩))

/-- The required independent-set bound. Applies to any induced set. -/
theorem brooksPack (U : S α) {k : Nat} (hk : 3 ≤ k) (high : G.High U k)
    (cap : G.CapClique U k) : G.Packed U k := by
  suffices a : ∀ n, ∀ (H : Graph α) (W : S α), H.c W = n → H.High W k → H.CapClique W k → H.Packed W k
    from a _ G U rfl high cap
  intro n; induction n using Nat.strongRecOn with
  | ind n recH =>
    intro H W hn hi ca
    have ih : H.Below W k := by
      intro T J lt; exact recH _ (by omega : T.c J < n) T J rfl
    by_cases ex : ∃ C, C ⊑ W ∧ H.Clique C ∧ H.c C = k
    · obtain ⟨C,s,c,ck⟩ := ex; exact H.reduceClique hk hi ca ih s c ck
    · apply H.smallCliquePack W (by omega) hi
      intro C s c; have := ca C s c
      have : H.c C ≠ k := fun e => ex ⟨C,s,c,e⟩; omega
end
end DMatch.Graph
