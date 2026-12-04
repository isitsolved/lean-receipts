import LeanWaves

namespace SplitSandpile

/-- Cumulative vertex counts and exclusive deficit cutoffs, with empty bins allowed. -/
structure Binning (n h k : ℕ) where
  edge : ℕ → ℕ
  cap : ℕ → ℕ
  edge_mono : Monotone edge
  cap_mono : Monotone cap
  edge_zero : edge 0 = 0
  edge_end : edge k = n
  cap_zero : cap 0 = 0
  valid_height : ∀ i < k, edge i < edge (i+1) → cap (i+1) ≤ h

abbrev Box (w m : ℕ) := {f : Fin m → Fin w // Antitone f}

namespace Binning
variable {n h k : ℕ} (B : Binning n h k)

abbrev size (i : Fin k) := B.edge (i.val+1)-B.edge i.val
abbrev width (i : Fin k) := B.cap (i.val+1)-B.cap i.val

def index (i : Fin k) (j : Fin (B.size i)) : Fin n :=
  ⟨B.edge i+j.val,by
    have h1 := j.isLt
    have h2 := B.edge_mono (show i.val+1 ≤ k from i.isLt)
    rw [B.edge_end] at h2
    dsimp [size] at h1
    omega⟩

theorem index_range (i : Fin k) (j : Fin (B.size i)) :
    B.edge i ≤ (B.index i j).val ∧ (B.index i j).val < B.edge (i.val+1) := by
  change B.edge i ≤ B.edge i + j.val ∧ B.edge i + j.val < B.edge (i.val+1)
  have h1 := j.isLt
  dsimp [size] at h1
  omega

theorem exists_bin (a : ℕ → ℕ) (a0 : a 0 = 0) (t j : ℕ) (hj : j < a t) :
    ∃ i < t, a i ≤ j ∧ j < a (i+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : j < a t
    · obtain ⟨i,hi,h⟩ := ih ht
      exact ⟨i,by omega,h⟩
    · exact ⟨t,by omega,by omega,hj⟩

noncomputable def indexEquiv :
    (Σ i : Fin k, Fin (B.size i)) ≃ Fin n :=
  Equiv.ofBijective (fun s => B.index s.1 s.2) <| by
    constructor
    · rintro ⟨i,j⟩ ⟨l,m⟩ he
      have heq : (B.index i j).val = (B.index l m).val := congrArg Fin.val he
      have hij := B.index_range i j
      have hlm := B.index_range l m
      have hil : i=l := by
        apply Fin.ext
        by_contra! hne
        rcases lt_or_gt_of_ne hne with hh | hh
        · have := B.edge_mono (show i.val+1 ≤ l.val from hh)
          omega
        · have := B.edge_mono (show l.val+1 ≤ i.val from hh)
          omega
      subst l
      have hm : j=m := by
        apply Fin.ext
        change B.edge i+j.val = B.edge i+m.val at heq
        omega
      cases hm
      rfl
    · intro j
      have hj : j.val < B.edge k := by rw [B.edge_end]; exact j.isLt
      obtain ⟨i,hi,hlo,hhi⟩ := exists_bin B.edge B.edge_zero k j.val hj
      refine ⟨⟨⟨i,hi⟩,⟨j.val-B.edge i,by dsimp [size]; omega⟩⟩,?_⟩
      apply Fin.ext
      dsimp [index]
      omega

abbrev Parts := ∀ i : Fin k, Box (B.width i) (B.size i)

def InBins (x : Fin n → Fin h) : Prop :=
  Monotone x ∧ ∀ (i : Fin k) (j : Fin (B.size i)),
    B.cap i ≤ (x (B.index i j)).val ∧ (x (B.index i j)).val < B.cap (i.val+1)

abbrev Data := {x : Fin n → Fin h // B.InBins x}

def encode (x : B.Data) : B.Parts := fun i =>
  ⟨fun j => ⟨B.cap (i.val+1)-1-(x.val (B.index i j)).val, by
    have hh := x.property.2 i j
    dsimp [width]
    omega⟩,by
    intro j l hjl
    apply Nat.sub_le_sub_left
    apply x.property.1
    change B.edge i + j.val ≤ B.edge i + l.val
    exact Nat.add_le_add_left hjl _⟩

def unweight (z : B.Parts) (i : Fin k) (j : Fin (B.size i)) : Fin h :=
  ⟨B.cap (i.val+1)-1-((z i).val j).val,by
    have h1 := ((z i).val j).isLt
    have h2 := (B.index_range i j).2
    have bound := B.valid_height i.val i.isLt
      (lt_of_le_of_lt (B.index_range i j).1 h2)
    dsimp [width] at h1
    omega⟩

theorem unweight_range (z : B.Parts) (i : Fin k) (j : Fin (B.size i)) :
    B.cap i ≤ (B.unweight z i j).val ∧ (B.unweight z i j).val < B.cap (i.val+1) := by
  have h1 := ((z i).val j).isLt
  dsimp [width] at h1
  dsimp [unweight]
  omega

noncomputable def decode (z : B.Parts) : B.Data := by
  let val (u : Fin n) : Fin h :=
    let s := B.indexEquiv.symm u
    B.unweight z s.1 s.2
  have get (i : Fin k) (j : Fin (B.size i)) : val (B.index i j) = B.unweight z i j := by
    change (let s := B.indexEquiv.symm (B.indexEquiv ⟨i,j⟩); B.unweight z s.1 s.2) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨val,?_,?_⟩
  · intro u v huv
    obtain ⟨⟨i,j⟩,rfl⟩ := B.indexEquiv.surjective u
    obtain ⟨⟨l,m⟩,rfl⟩ := B.indexEquiv.surjective v
    change val (B.index i j) ≤ val (B.index l m)
    rw [get,get]
    change (B.index i j).val ≤ (B.index l m).val at huv
    rcases lt_trichotomy i.val l.val with hil | he | hli
    · change (B.unweight z i j).val ≤ (B.unweight z l m).val
      exact le_of_lt (lt_of_lt_of_le (B.unweight_range z i j).2
        (le_trans (B.cap_mono (show i.val+1 ≤ l.val from hil)) (B.unweight_range z l m).1))
    · have e : i=l := Fin.ext he
      subst l
      have hjm : j ≤ m := by
        change B.edge i+j.val ≤ B.edge i+m.val at huv
        exact Nat.le_of_add_le_add_left huv
      exact Nat.sub_le_sub_left ((z i).property hjm) _
    · have hh := B.edge_mono (show l.val+1 ≤ i.val from hli)
      have r1 := B.index_range i j
      have r2 := B.index_range l m
      omega
  · intro i j
    rw [get]
    exact B.unweight_range z i j

theorem decode_index (z : B.Parts) (i : Fin k) (j : Fin (B.size i)) :
    (B.decode z).val (B.index i j) = B.unweight z i j := by
  change (let s := B.indexEquiv.symm (B.indexEquiv ⟨i,j⟩); B.unweight z s.1 s.2) = _
  rw [Equiv.symm_apply_apply]

noncomputable def boxEquiv : B.Data ≃ B.Parts where
  toFun := B.encode
  invFun := B.decode
  left_inv x := by
    apply Subtype.ext
    funext u
    obtain ⟨⟨i,j⟩,rfl⟩ := B.indexEquiv.surjective u
    change (B.decode (B.encode x)).val (B.index i j) = _
    rw [B.decode_index]
    apply Fin.ext
    have hh := x.property.2 i j
    change B.cap (i.val+1)-1-(B.cap (i.val+1)-1-(x.val (B.index i j)).val) =
      (x.val (B.index i j)).val
    omega
  right_inv z := by
    funext i
    apply Subtype.ext
    funext j
    apply Fin.ext
    change B.cap (i.val+1)-1-((B.decode z).val (B.index i j)).val = _
    rw [B.decode_index]
    have hh := ((z i).val j).isLt
    dsimp [width] at hh
    dsimp [unweight]
    omega

theorem below_cut (x : B.Data) (i : ℕ) (hi : i ≤ k) :
    below x.val (B.cap i) = B.edge i := by
  have he : (Finset.univ.filter fun j => (x.val j).val < B.cap i) =
      @indexPrefix n (B.edge i) := by
    ext u
    obtain ⟨⟨l,m⟩,rfl⟩ := B.indexEquiv.surjective u
    change B.index l m ∈ _ ↔ B.index l m ∈ _
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_prefix]
    have hr := B.index_range l m
    have hx := x.property.2 l m
    by_cases hh : l.val < i
    · have h1 := B.edge_mono (show l.val+1 ≤ i from hh)
      have h2 := B.cap_mono (show l.val+1 ≤ i from hh)
      omega
    · have h1 := B.edge_mono (Nat.le_of_not_gt hh)
      have h2 := B.cap_mono (Nat.le_of_not_gt hh)
      omega
  unfold below
  rw [he,card_prefix]
  simpa only [B.edge_end] using B.edge_mono hi

theorem loss_encode (x : B.Data) (i : Fin k) :
    sliceLoss x.val (B.edge i.val) (B.edge (i.val+1)) (B.cap (i.val+1)) =
      ∑ j : Fin (B.size i), ((B.encode x i).val j).val := by
  unfold sliceLoss
  symm
  apply Finset.sum_bij (fun j _ => B.index i j)
  · intro j _
    exact mem_slice.mpr (B.index_range i j)
  · intro j _ l _ he
    apply Fin.ext
    have hh := congrArg Fin.val he
    change B.edge i+j.val = B.edge i+l.val at hh
    omega
  · intro u hu
    obtain ⟨h1,h2⟩ := mem_slice.mp hu
    refine ⟨⟨u.val-B.edge i,by dsimp [size]; omega⟩,Finset.mem_univ _,?_⟩
    apply Fin.ext
    dsimp [index]
    omega
  · intro _ _
    rfl

end Binning

def shapeCap (o : Order) (a : ℕ → Counts) : ℕ → Counts
  | 0 => (0,0)
  | i+1 => profileCaps o (a i) (a (i+1))

theorem shapeCap_mono (o : Order) {a : ℕ → Counts} (ha : Monotone a) :
    Monotone (shapeCap o a) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ i =>
    obtain ⟨h1,h2⟩ := ha (show i ≤ i+1 by omega)
    obtain ⟨h3,h4⟩ := ha (show i+1 ≤ i+1+1 by omega)
    cases o <;> constructor <;> dsimp [shapeCap,profileCaps] <;> omega

def cliqueBins {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ)
    (ha : Monotone a) (h0 : a 0 = (0,0)) (hend : a k = (n,d)) : Binning n (n+d) k where
  edge i := (a i).1
  cap i := (shapeCap o a i).1
  edge_mono := fun _ _ h => (ha h).1
  cap_mono := fun _ _ h => (shapeCap_mono o ha h).1
  edge_zero := congrArg Prod.fst h0
  edge_end := congrArg Prod.fst hend
  cap_zero := rfl
  valid_height i hi hp := by
    have hi1 := ha (show i+1 ≤ k from hi)
    have hi0 := ha (show i ≤ k by omega)
    rw [hend] at hi1 hi0
    obtain ⟨hc,hb⟩ := hi1
    obtain ⟨_,hb0⟩ := hi0
    cases o <;> dsimp [shapeCap,profileCaps] <;> omega

def indepBins {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ)
    (ha : Monotone a) (h0 : a 0 = (0,0)) (hend : a k = (n,d)) : Binning d (n+1) k where
  edge i := (a i).2
  cap i := (shapeCap o a i).2
  edge_mono := fun _ _ h => (ha h).2
  cap_mono := fun _ _ h => (shapeCap_mono o ha h).2
  edge_zero := congrArg Prod.snd h0
  edge_end := congrArg Prod.snd hend
  cap_zero := rfl
  valid_height i hi _ := by
    have hi1 := ha (show i+1 ≤ k from hi)
    have hi0 := ha (show i ≤ k by omega)
    rw [hend] at hi1 hi0
    cases o with
    | cti => exact Nat.add_le_add_right hi1.1 1
    | itc => exact Nat.add_le_add_right hi0.1 1

def HasProfile {n d : ℕ} (o : Order) (g : Gaps n d) (a : ℕ → Counts) (k : ℕ) : Prop :=
  Sorted g ∧ ∀ i ≤ k, afterRound o g i = a i

theorem cap_of_profile {n d : ℕ} {o : Order} {g : Gaps n d} {a : ℕ → Counts} {k : ℕ}
    (hg : HasProfile o g a k) (i : ℕ) (hi : i ≤ k) : capAt o g i = shapeCap o a i := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [cap_succ_profile,hg.2 i (by omega),hg.2 (i+1) hi]
    rfl

theorem bins_iff_profile {n d : ℕ} (o : Order) (g : Gaps n d) (a : ℕ → Counts) (k : ℕ)
    (ha : Monotone a) (h0 : a 0 = (0,0)) (hend : a k = (n,d)) :
    HasProfile o g a k ↔
      (cliqueBins o a k ha h0 hend).InBins g.1 ∧ (indepBins o a k ha h0 hend).InBins g.2 := by
  constructor
  · intro hg
    constructor
    · refine ⟨hg.1.1,?_⟩
      intro i j
      let C := cliqueBins o a k ha h0 hend
      have hj := C.index_range i j
      change (a i).1 ≤ (C.index i j).val ∧ (C.index i j).val < (a (i.val+1)).1 at hj
      rw [← hg.2 i (Nat.le_of_lt i.isLt), ← hg.2 (i.val+1) i.isLt] at hj
      have hx := (clique_batch_iff hg.1 o i (C.index i j)).mp hj
      rw [cap_of_profile hg i (Nat.le_of_lt i.isLt),cap_of_profile hg (i.val+1) i.isLt] at hx
      exact hx
    · refine ⟨hg.1.2,?_⟩
      intro i j
      let C := indepBins o a k ha h0 hend
      have hj := C.index_range i j
      change (a i).2 ≤ (C.index i j).val ∧ (C.index i j).val < (a (i.val+1)).2 at hj
      rw [← hg.2 i (Nat.le_of_lt i.isLt), ← hg.2 (i.val+1) i.isLt] at hj
      have hx := (indep_batch_iff hg.1 o i (C.index i j)).mp hj
      rw [cap_of_profile hg i (Nat.le_of_lt i.isLt),cap_of_profile hg (i.val+1) i.isLt] at hx
      exact hx
  · rintro ⟨hc,hb⟩
    refine ⟨⟨hc.1,hb.1⟩,(profile_iff ..).mpr ⟨h0,?_⟩⟩
    intro i hi
    exact ⟨(cliqueBins o a k ha h0 hend).below_cut ⟨g.1,hc⟩ (i+1) hi,
      (indepBins o a k ha h0 hend).below_cut ⟨g.2,hb⟩ (i+1) hi⟩

noncomputable def profileEquiv {n d : ℕ} (o : Order) (a : ℕ → Counts) (k : ℕ)
    (ha : Monotone a) (h0 : a 0 = (0,0)) (hend : a k = (n,d)) :
    {g : Gaps n d // HasProfile o g a k} ≃
      (cliqueBins o a k ha h0 hend).Parts × (indepBins o a k ha h0 hend).Parts := by
  let C := cliqueBins o a k ha h0 hend
  let D := indepBins o a k ha h0 hend
  let split : {g : Gaps n d // HasProfile o g a k} ≃ C.Data × D.Data := {
    toFun := fun g =>
      let h := (bins_iff_profile o g.val a k ha h0 hend).mp g.property
      (⟨g.val.1,h.1⟩,⟨g.val.2,h.2⟩)
    invFun := fun s => ⟨(s.1.val,s.2.val),
      (bins_iff_profile o _ a k ha h0 hend).mpr ⟨s.1.property,s.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact split.trans (C.boxEquiv.prodCongr D.boxEquiv)

end SplitSandpile
