import HeZhangSphere.Takeover330IntegerLowReduction

namespace HeZhang.FacialMap.Sphere.Branch330
open Site Fold Branch600
variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem first_suffix_length {d : PureIntegerRoute P r t A B}
    (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ra : r.val ∈ A)
    {s : Face G → Bool} (closed : p.path.Closed s) (root : s r = false)
    {i : Fin (d.top+1)} (first : i.val = 0)
    (L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i))
    {lo hi : List (Face G)} (split : L.faces = lo ++ hi)
    (neg : ∀ g ∈ lo, s g = false) (pos : ∀ g ∈ hi, s g = true)
    (width : ((Finset.univ : Finset (Face G)).filter (fun g => height P r (corner g) = 6)).card ≤ 6)
    (bKept : ∃ b : Face G, height P r (corner b) = 6*(i.val+1) ∧ b.val ∈ B ∧ s b = true) :
    3 ≤ hi.length ∧ hi.length ≤ 4 := by
  classical
  let b₀ := head d.orientation (p.path.removed i)
  have b₀B : b₀.val ∈ B := by dsimp [b₀]; rw [p.sameRemoved]; exact (d.route.port i).2.1
  have b₀m : b₀ ∈ L.faces := List.mem_of_mem_head? (by rw [L.first]; simp [b₀])
  have i₀ : i = ⟨0,p.path.positive⟩ := Fin.ext first
  have b₀F : s b₀ = false := by
    simpa only [b₀,i₀] using (p.root_tied s closed).1.symm.trans root
  obtain ⟨cLev,cC,cFalse⟩ := p.first_cut_omits_C part ra closed root
  have cm : p.startC ∈ L.faces := (L.complete _).mpr (by simpa [first] using cLev)
  have inLo (g) (gm : g ∈ L.faces) (gf : s g = false) : g ∈ lo := by
    rw [split,List.mem_append] at gm
    exact gm.resolve_right (fun hm => Bool.false_ne_true (gf.symm.trans (pos g hm)))
  have ne : b₀ ≠ p.startC := fun eq => (main_C_not_AB part cC).2 (eq ▸ b₀B)
  have two : 2 ≤ lo.length := by
    have sub : ({b₀,p.startC} : Finset (Face G)) ⊆ lo.toFinset := by
      intro g gm
      rcases Finset.mem_insert.mp gm with rfl|gm
      · exact List.mem_toFinset.mpr (inLo _ b₀m b₀F)
      · obtain rfl := Finset.mem_singleton.mp gm
        exact List.mem_toFinset.mpr (inLo _ cm cFalse)
    have nd : (lo ++ hi).Nodup := split ▸ L.nodup
    simpa [ne,List.toFinset_card_of_nodup (List.nodup_append.mp nd).1] using Finset.card_le_card sub
  have total : L.faces.length ≤ 6 := by
    have eq : L.faces.toFinset =
        (Finset.univ : Finset (Face G)).filter (fun g => height P r (corner g) = 6) := by
      ext g
      simp [L.complete,first]
    rwa [←eq,List.toFinset_card_of_nodup L.nodup] at width
  rw [split,List.length_append] at total
  refine ⟨?_,by omega⟩
  obtain ⟨b,bH,bB,bTrue⟩ := bKept
  have bm := (L.complete b).mpr bH
  rw [split,List.mem_append] at bm
  have bh : b ∈ hi := bm.resolve_left (fun lm => Bool.false_ne_true ((neg _ lm).symm.trans bTrue))
  let a := tail d.orientation (p.path.removed i)
  have aA : a.val ∈ A := by dsimp [a]; rw [p.sameRemoved]; exact (d.route.port i).1
  have last : hi.getLast? = some a := by
    have h := L.last
    rwa [split,List.getLast?_append_of_ne_nil lo (List.ne_nil_of_mem bh)] at h
  have chain := L.chain
  rw [split] at chain
  have hiChain := (List.chain'_append.mp chain).2.1
  cases hi with
  | nil => simp at bh
  | cons f rest =>
    cases rest with
    | nil =>
      have fa : f = a := by simpa using last
      have bf : b = f := by simpa using bh
      exact (main_A_not_B part aA ((bf.trans fa) ▸ bB)).elim
    | cons g rest =>
      cases rest with
      | nil =>
        have ga : g = a := by simpa using last
        obtain ⟨e,_,et,eh⟩ := List.chain'_pair.mp hiChain
        have col := d.cyclic e
        rw [et,eh,ga,main_class_A_iff.mpr aA] at col
        have fC := (main_class_C_iff part).mp
          ((by decide : ∀ x : ZMod 3, 0 = x+1 → x = 2) _ col)
        rcases (show b = f ∨ b = g by simpa using bh) with eq|eq
        · exact ((main_C_not_AB part fC).2 (eq ▸ bB)).elim
        · exact (main_A_not_B part aA ((eq.trans ga) ▸ bB)).elim
      | cons h rest => simp

/-- Geometry and the remaining charge constraints for an actual matched
cut strictly below the pure integer saddle. -/
structure PureIntegerLowCut {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (s : Face G → Bool) (i : Fin (d.top+1)) : Prop where
  lower : 6*(i.val+1) < height P r (corner t)
  below : ∀ g, height P r (corner g) < 6*(i.val+1) → s g = false
  keepsB : ∃ b : Face G, height P r (corner b) = 6*(i.val+1) ∧ b.val ∈ B ∧ s b = true
  upper :
    ((∀ g, 6*(i.val+1) < height P r (corner g) → s g = true) ∧
      ∃ b : Face G, b ≠ head d.orientation (p.path.removed i) ∧
        height P r (corner b) = 6*(i.val+1) ∧ s b = false) ∨
    (6*(i.val+2) = height P r (corner t) ∧ s d.peaks.aPeak = false ∧
      charge P (fun g => decide (6*(i.val+1) < height P r (corner g) ∧ s g = true)) true ≤ -2)
  opened :
    ∃ (L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i)) (lo hi : List (Face G)),
      L.faces = lo ++ hi ∧ (∀ g ∈ lo, s g = false) ∧ (∀ g ∈ hi, s g = true) ∧
      (i.val = 0 → 3 ≤ hi.length ∧ hi.length ≤ 4)

/-- Refines the existing saddle window by all the low-cut exclusions.
The equality case retains the same actual edge cut and matching. -/
theorem pure_integer_forcing_or_refined_low_window
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    (saddle : 2 ≤ arity P r t) (none : ∀ x, ¬Critical P r (center x)) :
    cfSize G (2*A.length+B.length) ∨
      ∃ (d : PureIntegerRoute P r t A B) (p : PureIntegerCapped d)
        (M : Perfect G) (s : Face G → Bool) (i : Fin (d.top+1)),
      p.path.Closed s ∧ (∀ b, ConnectedSide (fun a => s a = b)) ∧
      (∀ b, charge P s b = 0) ∧ (∀ b v, Strict s b v → Strict s b (M.mate v)) ∧
      s r = false ∧ s d.peaks.bPeak = true ∧
      s (tail d.orientation (p.path.removed i)) = true ∧
      s (head d.orientation (p.path.removed i)) = false ∧
      (0 < i.val ∨ (height P r (corner t) = 12 ∧ s d.peaks.aPeak = false)) ∧
      (6*(i.val+1) = height P r (corner t) ∨ PureIntegerLowCut p s i) := by
  obtain ok | ⟨d,p,M,s,i,closed,conn,zero,matching,root,peak,outT,outH,upper,first⟩ :=
    pure_integer_forcing_or_saddle_window P r part ac bc cc qa qb qc ra sq sep saddle none
  · exact .inl ok
  refine .inr ⟨d,p,M,s,i,closed,conn,zero,matching,root,peak,outT,outH,first,?_⟩
  rcases lt_or_eq_of_le upper with lower|eq
  · right
    obtain ⟨L,lo,hi,split,neg,pos⟩ :=
      p.lower_opened_suffix part ac bc cc qa qb qc ra sq saddle none closed lower
    have bKept := p.lower_keeps_B part ac bc cc qa qb qc ra sq sep saddle none
      closed (conn true) (conn false) (zero true) lower outT outH
    have cut :
        (∀ g, height P r (corner g) < 6*(i.val+1) → s g = false) ∧
        ((∀ g, 6*(i.val+1) < height P r (corner g) → s g = true) ∨
         (6*(i.val+2) = height P r (corner t) ∧ s d.peaks.aPeak = false ∧
           charge P (fun g => decide (6*(i.val+1) < height P r (corner g) ∧ s g = true)) true ≤ -2)) := by
      by_cases last : 6*(i.val+2) = height P r (corner t)
      · obtain ⟨_,_,_,low,_,_⟩ := p.last_lower_missed_shores part ac bc cc qa qb qc ra sq saddle none
          closed (conn true) (conn false) last outT outH
        cases ap : s d.peaks.aPeak
        · exact ⟨low,.inr ⟨last,rfl,p.last_lower_B_cap_charge part ac bc cc qa qb qc ra sq saddle
            none closed (conn true) (conn false) last outT outH ap⟩⟩
        · exact ⟨low,.inl (p.last_lower_all_high_of_A_peak part ac bc cc qa qb qc ra sq saddle
            none closed (conn true) (conn false) last outT outH ap)⟩
      · have mod := height_mod P r (corner t)
        simp [phase] at mod
        have gap : 6*(i.val+2) < height P r (corner t) := by omega
        obtain ⟨_,_,low,high⟩ := p.lower_missed_shores part ac bc cc qa qb qc ra sq none
          closed (conn true) (conn false) gap outT outH
        exact ⟨low,.inl high⟩
    refine ⟨lower,cut.1,bKept,?_,⟨L,lo,hi,split,neg,pos,?_⟩⟩
    · rcases cut.2 with high|cap
      · left
        refine ⟨high,?_⟩
        have later : 0 < i.val := by
          by_contra! first
          have strict := PureIntegerCapped.first_shore_charge_pos P r p part ac bc cc qa qb qc ra sq sep
            saddle none closed root (fun g gh => high g (by omega))
          have z := zero false
          omega
        let b := head d.orientation (p.path.removed i)
        have bCut : height P r (corner b) = 6*(i.val+1) := (L.complete b).mp
          (List.mem_of_mem_head? (by rw [L.first]; simp [b]))
        by_contra noSecond
        have shape (g : Face G) (gh : height P r (corner g) = 6*(i.val+1)) :
            s g = true ↔ g ≠ b := by
          constructor
          · intro yes eq
            exact Bool.false_ne_true (outH.symm.trans (show s b = true from eq ▸ yes))
          · intro ne
            exact Bool.eq_true_of_not_eq_false (fun no => noSecond ⟨g,ne,gh,no⟩)
        have bad := pure_integer_almost_full_lower_negative P r part ac bc cc qa qb qc ra sq
          sep saddle none (by omega : 2 ≤ i.val+1) lower bCut cut.1 high shape
        have z := zero true
        omega
      · exact .inr cap
    · intro i₀
      exact first_suffix_length p part ra closed root i₀ L split neg pos
        (pure_integer_first_layer_card_le_six part ac bc cc qa qb qc ra sq sep saddle none) bKept
  · exact .inl eq

end HeZhang.FacialMap.Sphere.Branch330
#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_forcing_or_refined_low_window
