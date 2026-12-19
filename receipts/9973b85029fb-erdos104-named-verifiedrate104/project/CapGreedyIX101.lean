import CapExchangeIX101

/- Greedy quotient-dimensional anchor recovery. The height-zero
field enters only as the field of scalars in VSpan and Linear. -/
namespace CapWindowIX101
open Lean.Grind Classical CapAD101 CapVal101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω ι α : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {X Y : ι → F} {s : List F} {P : F → Prop}
  {A : α → ι → F} {V R : List α} {W D Z : List (ι → F)} {J p : Nat}


def Fills (d : Divisors v) (P : F → Prop) (X : ι → F) (W D : List (ι → F)) :=
  ∀ x, P x → VSpan d (D ++ W) (times x X)

theorem Basis.fills (b : Basis d P s) (X : ι → F) (W : List (ι → F)) :
    Fills d P X W (s.map (fun x => times x X)) := by
  intro x hx
  exact ((b.span _ hx).map_times X).mono (fun _ hm => List.mem_append_left _ hm)

theorem Basis.defect_min (b : Basis d P s) (X : ι → F) (W : List (ι → F)) :
    ∃ n, (∃ D : List (ι → F), D.length=n ∧ Fills d P X W D) ∧
    ∀ m, (∃ D : List (ι → F), D.length=m ∧ Fills d P X W D) → n ≤ m :=
  leastNat101 ⟨_,_,rfl,b.fills X W⟩

def defect (b : Basis d P s) (X : ι → F) (W : List (ι → F)) : Nat :=
  Classical.choose (b.defect_min X W)

theorem defect_attained (b : Basis d P s) (X : ι → F) (W : List (ι → F)) :
    ∃ D : List (ι → F), D.length=defect b X W ∧ Fills d P X W D :=
  (Classical.choose_spec (b.defect_min X W)).1

theorem defect_le (b : Basis d P s) (h : Fills d P X W D) :
    defect b X W ≤ D.length :=
  (Classical.choose_spec (b.defect_min X W)).2 _ ⟨_,rfl,h⟩

theorem defect_width (b : Basis d P s) (X : ι → F) (W : List (ι → F)) :
    defect b X W ≤ s.length := by
  simpa using defect_le b (b.fills X W)

theorem defect_mono (b : Basis d P s) (X : ι → F) (h : ∀ Y ∈ W, VSpan d Z Y) :
    defect b X Z ≤ defect b X W := by
  obtain ⟨D,len,fill⟩ := defect_attained b X W
  rw [←len]
  apply defect_le b
  intro x hx
  apply (fill _ hx).trans
  intro Y hy
  rcases List.mem_append.mp hy with hm|hm
  · exact VSpan.self d (List.mem_append_left _ hm)
  · exact (h _ hm).mono (fun _ he => List.mem_append_right _ he)

def blocks (s : List F) (A : α → ι → F) (R : List α) :=
  R.flatMap (fun i => s.map (fun x => times x (A i)))

theorem blocks_length (s : List F) (A : α → ι → F) (R : List α) :
    (blocks s A R).length=R.length*s.length := by
  induction R with
  | nil => simp [blocks]
  | cons i R ih =>
    rw [show blocks s A (i::R)=s.map (fun x => times x (A i))++blocks s A R from rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem half_cover (b : Basis d P s) (good : ∀ i ∈ R, 2*defect b (A i) W ≤ s.length) :
    ∃ D : List (ι → F), 2*D.length ≤ R.length*s.length ∧
    ∀ Y ∈ blocks s A R, VSpan d (D++W) Y := by
  induction R with
  | nil => exact ⟨[],by simp,by simp [blocks]⟩
  | cons i R ih =>
    obtain ⟨D,hd,hD⟩ := ih (fun x hx => good _ (List.mem_cons_of_mem _ hx))
    obtain ⟨Z,hz,hZ⟩ := defect_attained b (A i) W
    refine ⟨Z++D,?_,?_⟩
    · have := good i (by simp)
      rw [List.length_append,List.length_cons,Nat.succ_mul R.length s.length]
      omega
    intro Y hy
    rw [show blocks s A (i::R)=s.map (fun x => times x (A i))++blocks s A R from rfl] at hy
    rcases List.mem_append.mp hy with hmem|hmem
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
      apply (hZ x (b.mem x hx)).mono
      intro y h; simp only [List.mem_append] at h ⊢; grind
    · apply (hD Y hmem).mono
      intro y h; simp only [List.mem_append] at h ⊢; grind

theorem half_independent (b : Basis d P s) (len : 0<s.length)
    (hw : W.length ≤ p*s.length)
    (good : ∀ i ∈ R, 2*defect b (A i) W ≤ s.length)
    (ind : VIndep d (blocks s A R)) : R.length ≤ 2*p := by
  obtain ⟨D,hd,hD⟩ := half_cover b good
  have h := ind.le hD
  rw [blocks_length,List.length_append] at h
  apply Nat.le_of_mul_le_mul_right _ len
  rw [Nat.mul_assoc]
  omega


theorem greedy_blocks (b : Basis d P s) (hp : Linear d P) (len : 0<s.length)
    (hw : W.length ≤ p*s.length) (A : α → ι → F) (V : List α) :
    ∃ R : List α, R.length ≤ 2*p ∧
    ∀ i ∈ V, 2*defect b (A i) W ≤ s.length →
      ∃ x : F, x ≠ 0 ∧ P x ∧ VSpan d (blocks s A R) (times x (A i)) := by
  let eligible := fun R : List α =>
    (∀ i ∈ R, 2*defect b (A i) W ≤ s.length) ∧ VIndep d (blocks s A R)
  have hex : ∃ m, ∃ R : List α, eligible R ∧ 2*p-R.length=m :=
    ⟨_,[],⟨by simp,by trivial⟩,rfl⟩
  obtain ⟨m,⟨R,⟨go,ind⟩,hm⟩,min⟩ := leastNat101 hex
  refine ⟨R,half_independent b len hw go ind,?_⟩
  intro i _ hi
  apply Classical.byContradiction
  intro h
  have fresh : ∀ x, P x → x≠0 → ¬VSpan d (blocks s A R) (times x (A i)) :=
    fun x hx hn hspan => h ⟨x,hn,hx,hspan⟩
  have ok : eligible (i::R) := by
    refine ⟨?_,add_independent_block hp b.mem b.independent ind fresh⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hmem
    · exact hi
    · exact go j hmem
  have hmore := min _ ⟨i::R,ok,rfl⟩
  have hle := half_independent b len hw ok.1 ok.2
  rw [List.length_cons] at hmore hle
  omega

def VecRep (P : F → Prop) (C : List Nat) (ζ : Nat → ι → F) (Y : ι → F) :=
  ∃ p : Nat → F, (∀ j ∈ C, P (p j)) ∧
    ∀ f, Y f = fs C (fun j => ζ j f * p j)

theorem VecRep.linear (hp : Linear d P) (C : List Nat) (ζ : Nat → ι → F) :
    VLinear d (VecRep P C ζ) := by
  constructor
  · refine ⟨fun _ => 0,fun _ _ => hp.zero,?_⟩
    intro f
    exact (fs_vanish (fun _ _ => by grind)).symm
  intro X Y c hx hy hc
  obtain ⟨p,hp',hX⟩ := hx
  obtain ⟨q,hq',hY⟩ := hy
  refine ⟨fun j => p j-c*q j,fun j hj => hp.submul (hp' _ hj) (hq' _ hj) hc,?_⟩
  intro f
  dsimp only
  rw [hX,hY,←fs_mul,←fs_sub]
  exact fs_congr (fun _ _ => by grind)

def anchors (A : α → ι → F) (R : List α) (j : Nat) :=
  (R.map A)[j]?.getD (fun _ => 0)

theorem blocks_rep (hp : Linear d P) (b : Basis d P s)
    (h : VSpan d (blocks s A R) X) :
    VecRep P (List.range R.length) (anchors A R) X := by
  apply h _ (VecRep.linear hp _ _)
  intro Y hy
  obtain ⟨i,hi,hmem⟩ := List.mem_flatMap.mp hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
  obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp hi
  have ek : anchors A R k=A i := by
    unfold anchors
    rw [List.getElem?_eq_getElem (by simpa using hk),List.getElem_map,hke]
    rfl
  refine ⟨fun j => if j=k then x else 0,?_,?_⟩
  · intro j _
    dsimp only
    split
    · exact b.mem _ hx
    · exact hp.zero
  intro f
  dsimp only
  rw [fs_one List.nodup_range (List.mem_range.mpr hk) (by
    intro j _ hj
    rw [if_neg hj]
    grind),ek,if_pos rfl]
  unfold times
  grind


def totalDefect (b : Basis d P s) (A : α → ι → F) (V : List α) (W : List (ι → F)) :=
  mass V (fun i => defect b (A i) W)

theorem recover (b : Basis d P s) (hp : Linear d P) (len : 0<s.length)
    (hw : W.length ≤ p*s.length)
    (budget : 8*J*totalDefect b A V W ≤ V.length*s.length) :
    ∃ U : List α, ∃ C : List Nat, ∃ ζ : Nat → ι → F,
      4*J*U.length ≤ V.length ∧ C.length ≤ 2*p ∧
      ∀ i ∈ V, i ∉ U → Represented P A C ζ i := by
  let bad := fun i => s.length < 2*defect b (A i) W
  let U := V.filter (fun i => @decide (bad i) (Classical.propDecidable _))
  have cost : U.length*s.length ≤ 2*totalDefect b A V W := by
    unfold U totalDefect
    rw [←mass_const,mass_filter101 bad,←mass_mul]
    apply mass_mono
    intro i _
    unfold tick bad
    split <;> omega
  obtain ⟨R,hr,hcov⟩ := greedy_blocks b hp len hw A V
  refine ⟨U,List.range R.length,anchors A R,?_,by simpa using hr,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ len
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (4*J) cost)
      (by rwa [show 4*J*(2*totalDefect b A V W)=8*J*totalDefect b A V W by grind])
  intro i hi hn
  have good : 2*defect b (A i) W ≤ s.length := by
    apply Nat.le_of_not_gt
    intro h
    exact hn (List.mem_filter.mpr ⟨hi,@_root_.decide_eq_true (bad i) (Classical.propDecidable _) h⟩)
  obtain ⟨x,hx,hx',hs⟩ := hcov i hi good
  exact ⟨x,hx,hx',blocks_rep hp b hs⟩


/-- Maximal concentration quotient. Directions outside the original
finite span do not have to be removed: they cannot lower this cost. -/
def Saturated (b : Basis d P s) (A : α → ι → F) (V : List α) (W : List (ι → F)) (p : Nat) :=
  ∀ U : List (ι → F), p*totalDefect b A V W ≤
    p*totalDefect b A V (U ++ W) + V.length*U.length

theorem saturation (b : Basis d P s) (A : α → ι → F) (V : List α) (p : Nat) :
    ∃ W : List (ι → F), W.length ≤ p*s.length ∧ Saturated b A V W p := by
  by_cases empty : V.length=0
  · have hV : V=[] := List.length_eq_zero_iff.mp empty
    exact ⟨[],by simp,by simp [hV,Saturated,totalDefect,mass]⟩
  let cost := fun W : List (ι → F) => V.length*W.length+p*totalDefect b A V W
  have ex : ∃ m, ∃ W, cost W=m := ⟨_,[],rfl⟩
  obtain ⟨m,⟨W,hm⟩,hmin⟩ := leastNat101 ex
  refine ⟨W,?_,?_⟩
  · have ini : totalDefect b A V [] ≤ V.length*s.length := by
      rw [←mass_const]
      exact mass_mono (fun i _ => defect_width b (A i) [])
    have upper := hmin _ ⟨[],rfl⟩
    rw [←hm] at upper
    unfold cost at upper
    rw [List.length_nil,Nat.mul_zero,Nat.zero_add] at upper
    have h := Nat.le_trans upper (Nat.mul_le_mul_left p ini)
    rw [Nat.mul_left_comm p V.length] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) h)
      (Nat.pos_of_ne_zero empty)
  intro U
  have h := hmin _ ⟨U++W,rfl⟩
  rw [←hm] at h
  unfold cost at h
  rw [List.length_append,Nat.mul_add] at h
  omega

end
end CapWindowIX101
#print axioms CapWindowIX101.greedy_blocks
#print axioms CapWindowIX101.recover
#print axioms CapWindowIX101.saturation
