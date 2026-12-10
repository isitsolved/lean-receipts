import HeZhangSphere.Takeover330CompleteLowCharge
import HeZhangSphere.Assembly330LowCharge

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600
open scoped Classical
open private old_layer_agrees from HeZhangSphere.Takeover330IntegerLowLayer
open private crosses_iff from HeZhangSphere.Split330IntegerHighPorts

variable {n : ℕ} {G : Map n} {P : Bipartition G} {r t : Face G}
variable {A B C : List (List (Fin n))}

private theorem cyclic_suffix_length {X : Type*} (color : X → ZMod 3) (l : List X)
    (chain : l.Chain' (fun a b => color b = color a+1))
    (first : ∀ x ∈ l.head?, color x = 2)
    (last : ∃ x ∈ l.getLast?, color x = 0) :
    l.length+1 = 3*l.countP (fun x => decide (color x = 2)) := by
  induction len : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp at last
    | cons a rest =>
      have ac : color a = 2 := first a (by simp)
      cases rest with
      | nil =>
        obtain ⟨z,hz,zc⟩ := last
        have eq : z = a := by simpa [eq_comm] using hz
        rw [eq,ac] at zc
        exact (by decide : (2 : ZMod 3) ≠ 0) zc |>.elim
      | cons b rest =>
        obtain ⟨ab,bc'⟩ := List.chain'_cons.mp chain
        have bc : color b = 0 := by rw [ab,ac]; decide
        cases rest with
        | nil =>
          rw [←len]
          have n02 : (0 : ZMod 3) ≠ 2 := by decide
          simp [List.countP_cons,ac,bc,n02]
        | cons c rest =>
          obtain ⟨bcStep,cd'⟩ := List.chain'_cons.mp bc'
          have cc : color c = 1 := by rw [bcStep,bc]; decide
          cases rest with
          | nil =>
            obtain ⟨z,hz,zc⟩ := last
            have eq : z = c := by simpa [eq_comm] using hz
            rw [eq,cc] at zc
            exact (by decide : (1 : ZMod 3) ≠ 0) zc |>.elim
          | cons d tail =>
            obtain ⟨cdStep,tailChain⟩ := List.chain'_cons.mp cd'
            have dc : color d = 2 := by rw [cdStep,cc]; decide
            have less : (d :: tail).length < k := by simp at len ⊢; omega
            have tailLast : ∃ x ∈ (d :: tail).getLast?, color x = 0 := by simpa using last
            have rec := ih _ less (d :: tail) tailChain (by simpa using dc) tailLast rfl
            simp only [List.length_cons,List.countP_cons]
            have n02 : (0 : ZMod 3) ≠ 2 := by decide
            have n12 : (1 : ZMod 3) ≠ 2 := by decide
            simp [ac,bc,cc,dc,n02,n12]
            simp at len
            simp [List.countP_cons,dc] at rec
            omega

/-- In a balanced low cutoff that keeps the full upper shore, the
actual retained suffix has exactly five or eight corners. -/
theorem PureIntegerCapped.lower_full_upper_suffix_length
    {d : PureIntegerRoute P r t A B} (p : PureIntegerCapped d)
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (saddle : 2 ≤ arity P r t)
    (none : ∀ v, ¬Critical P r (center v))
    {s : Face G → Bool} (closed : p.path.Closed s)
    {i : Fin (d.top+1)} (low : PureIntegerLowCut p s i)
    (outT : s (tail d.orientation (p.path.removed i)) = true)
    (outH : s (head d.orientation (p.path.removed i)) = false)
    (above : ∀ q, 6*(i.val+1) < height P r (corner q) → s q = true)
    (zero : charge P s true = 0) :
    ∃ (L : OrientedOpenedLayer P d.orientation r (i.val+1) (p.path.removed i)) (lo hi : List (Face G)),
      L.faces = lo ++ hi ∧ (∀ a ∈ lo, s a = false) ∧ (∀ a ∈ hi, s a = true) ∧
      (hi.length = 5 ∨ hi.length = 8) ∧
      ((Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
        height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card ≤ 2 → hi.length = 5) := by
  classical
  obtain ⟨g,_,gc,_,_,_,_,negative⟩ := p.terminal_C_charge_of_retained_B part ac bc cc qa qb qc ra sq
    saddle none closed low.lower outT outH low.below above low.keepsB
  obtain ⟨c,F,cC,cHeight,_,cs,_,_,_,_,_,ports⟩ := p.lower_positive_C_of_negative
    part ac bc cc qa qb qc ra sq none closed low.lower outT outH low.below above zero ⟨g.val,gc,by omega⟩
  obtain ⟨L,lo,hi,split,neg,pos,_⟩ := low.opened
  let a₀ := tail d.orientation (p.path.removed i)
  let b₀ := head d.orientation (p.path.removed i)
  have aA : a₀.val ∈ A := by dsimp [a₀]; rw [p.sameRemoved]; exact (d.route.port i).1
  have bMem : b₀ ∈ L.faces := List.mem_of_mem_head? (by rw [L.first]; simp [b₀])
  have aMem : a₀ ∈ L.faces := List.mem_of_getLast? L.last
  have cMem : c ∈ L.faces := (L.complete _).mpr cHeight
  have kept {g : Face G} (mem : g ∈ L.faces) (yes : s g = true) : g ∈ hi := by
    rw [split,List.mem_append] at mem
    exact mem.resolve_left (fun off => Bool.false_ne_true ((neg _ off).symm.trans yes))
  have aHi := kept aMem outT
  have bLo : b₀ ∈ lo := by
    rw [split,List.mem_append] at bMem
    exact bMem.resolve_right (fun m => Bool.false_ne_true (outH.symm.trans (pos _ m)))
  let x := lo.getLast (List.ne_nil_of_mem bLo)
  have xLast : lo.getLast? = some x := List.getLast?_eq_getLast _
  obtain ⟨y,yFirst⟩ := Option.isSome_iff_exists.mp (List.isSome_head?.mpr (List.ne_nil_of_mem aHi))
  have chain := L.chain
  rw [split] at chain
  obtain ⟨_,hiChain,join⟩ := List.chain'_append.mp chain
  obtain ⟨e,ep,et,eh⟩ := join x (by simp [xLast]) y (by simp [yFirst])
  have sx : s x = false := neg _ (List.mem_of_getLast? xLast)
  have sy : s y = true := pos _ (List.mem_of_mem_head? (by rw [yFirst]; simp))
  have hit : 0 < load P (integerSection d.f (i.val+1)) e := by
    rwa [old_layer_agrees (d := d) low.lower]
  have bond : BondEdge s e := (crosses_iff (Q := d.orientation) e).mpr (by simp [et,eh,sx,sy])
  have eEq := ((ports e).mp ⟨bond,integer_section_retains P d.binary hit⟩).resolve_left
    (fun eq => Bool.false_ne_true (sx.symm.trans (et.symm ▸ (eq ▸ outT))))
  have yEq : y = c := eh.symm.trans ((congrArg (head d.orientation) eEq).trans
    (F.oriented_ports part cC d.cyclic).1.2)
  have last : hi.getLast? = some a₀ := by
    have ls := L.last
    rwa [split,List.getLast?_append_of_ne_nil lo (List.ne_nil_of_mem aHi)] at ls
  have count3 : (Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card ≤ 3 := by
    apply le_of_not_gt
    intro many
    have neg := p.lower_four_kept_C_negative part ac bc cc qa qb qc ra sq none closed low.lower
      outT outH low.below above (by omega)
    exact (ne_of_lt neg) zero
  have col : hi.Chain' (fun a b => classColor A B b = classColor A B a+1) :=
    hiChain.imp (fun a b ⟨e,_,et,eh⟩ => by simpa only [et,eh] using d.cyclic e)
  have colorFirst : ∀ g ∈ hi.head?, classColor A B g = 2 := by
    intro g mem
    have eq : g = c := by simpa [yFirst,yEq,eq_comm] using mem
    exact eq.symm ▸ (main_class_C_iff part).mpr cC
  have colorLast : ∃ g ∈ hi.getLast?, classColor A B g = 0 :=
    ⟨a₀,by simp [last],main_class_A_iff.mpr aA⟩
  have lengthEq := cyclic_suffix_length (classColor A B) hi col colorFirst colorLast
  have nd : hi.Nodup := (List.nodup_append.mp (split ▸ L.nodup)).2.1
  let Cs := hi.filter (fun g => decide (classColor A B g = 2))
  have sub : Cs.toFinset ⊆ Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
      height P r (corner g) = 6*(i.val+1) ∧ s g = true) := by
    intro g mem
    have gm := List.mem_filter.mp (List.mem_toFinset.mp mem)
    have gl : g ∈ L.faces := by rw [split]; exact List.mem_append_right _ gm.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(main_class_C_iff part).mp
      (of_decide_eq_true gm.2),(L.complete g).mp gl,pos g gm.1⟩
  have width := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (nd.filter _)] at width
  have sumCount : hi.countP (fun g => decide (classColor A B g = 2)) ≤
      (Finset.univ.filter (fun g : Face G => g.val ∈ C ∧
        height P r (corner g) = 6*(i.val+1) ∧ s g = true)).card := by
    simpa [List.countP_eq_length_filter,Cs] using width
  obtain ⟨b,bH,bB,bS⟩ := low.keepsB
  have bHi := kept ((L.complete _).mpr bH) bS
  have ca : c ≠ a₀ := fun eq => (main_C_not_AB part cC).1 (eq ▸ aA)
  have cb : c ≠ b := fun eq => (main_C_not_AB part cC).2 (eq.symm ▸ bB)
  have ab : a₀ ≠ b := fun eq => main_A_not_B part aA (eq.symm ▸ bB)
  have size := packing_length [c,a₀,b] hi (by simp [ca,cb,ab])
    (by simp [kept cMem cs,aHi,bHi])
  simp at size
  exact ⟨L,lo,hi,split,neg,pos,by omega,fun bound => by omega⟩

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.PureIntegerCapped.lower_full_upper_suffix_length
