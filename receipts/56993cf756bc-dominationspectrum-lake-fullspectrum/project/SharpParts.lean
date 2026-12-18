import SharpBipartite

/-! Arithmetic and explicit consecutive labeling of the balanced parts. -/
namespace DMatch.Sharp
set_option autoImplicit false

variable {n d p q b a l w : Nat}

/-- The usual ceiling characterization, including the case d=0. -/
theorem ceil_le (hb : 1 ≤ b) : (d+b-1)/b ≤ a ↔ d ≤ b*a := by
  have e : (d+b-1)/b < a+1 ↔ d+b-1 < (a+1)*b := Nat.div_lt_iff_lt_mul hb
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm a b] at e
  omega

theorem ceil_anti (d : Nat) (hb : 1 ≤ b) (bp : b ≤ p) : (d+p-1)/p ≤ (d+b-1)/b := by
  apply (ceil_le (Nat.le_trans hb bp)).mpr
  exact Nat.le_trans ((ceil_le hb).mp (Nat.le_refl _)) (Nat.mul_le_mul_right _ bp)

/-- At b = floor(d/2), the extra part has size 2 for even d, 3 for odd d. -/
theorem half_ceiling (hd : 2 ≤ d) : d + (d + d/2 - 1) / (d/2) = 2 + 2*((d+1)/2) := by
  have hb : 1 ≤ d/2 := by omega
  by_cases even : d = 2*(d/2)
  · have hi := (ceil_le (d:=d) (a:=2) hb).mpr (by omega)
    have lo : ¬(d+d/2-1)/(d/2) ≤ 1 := by intro h; have := (ceil_le hb).mp h; omega
    omega
  · have hi := (ceil_le (d:=d) (a:=3) hb).mpr (by omega)
    have lo : ¬(d+d/2-1)/(d/2) ≤ 2 := by intro h; have := (ceil_le hb).mp h; omega
    omega

theorem shape (hd : 2 ≤ d) (hp : 1 ≤ p) :
    let b := min p (d/2)
    let a := (d+b-1)/b
    1 ≤ b ∧ b ≤ p ∧ 2 ≤ d/b ∧ d/b ≤ a ∧ a ≤ d ∧ d ≤ b*a ∧ H d p = d+a := by
  let b := min p (d/2)
  let a := (d+b-1)/b
  have hb : 1 ≤ b := by omega
  have bp : b ≤ p := by omega
  have hhalf : b ≤ d/2 := by omega
  have l : 2 ≤ d/b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have u : d/b ≤ a := by
    apply (Nat.le_div_iff_mul_le hb).mpr
    exact Nat.le_trans (Nat.div_mul_le_self d b) (by omega)
  have ad : a ≤ d := (ceil_le hb).mpr (by
    have h := Nat.mul_le_mul_right d hb; rw [Nat.one_mul] at h; exact h)
  have cover : d ≤ b*a := (ceil_le hb).mp (Nat.le_refl _)
  refine ⟨hb,bp,l,u,ad,cover,?_⟩
  change H d p = d+a
  unfold H; rw [← half_ceiling hd]
  have first : (d+p-1)/p ≤ a := ceil_anti d hb bp
  have second : (d+d/2-1)/(d/2) ≤ a := ceil_anti d hb hhalf
  by_cases e : p ≤ d/2
  · have z : b = p := by omega
    have za : a = (d+p-1)/p := by unfold a; rw [z]
    omega
  · have z : b = d/2 := by omega
    have za : a = (d+d/2-1)/(d/2) := by unfold a; rw [z]
    omega

/-- Take the largest allowable leading block after reserving l positions
for each remaining part. In the application l=floor(d/b), a=ceil(d/b). -/
def stripe (l a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b+1, d, i =>
    let k := min a (d - b*l)
    if i < k then b else stripe l a b (d-k) (i-k)

/-- A constructive proof: the actual label function is `stripe`, not a
hypothesis that a balanced graph or a matching exists. -/
theorem stripes (hlo : 2 ≤ l) (lu : l ≤ a) (lo : b*l ≤ d) (hi : d ≤ b*a) :
    Pieces d b a (stripe l a b d) := by
  induction b generalizing d with
  | zero =>
    rw [Nat.zero_mul] at hi
    refine ⟨?_,?_,?_⟩
    · intro i h; omega
    · intro i j h; omega
    · intro h; omega
  | succ b ih =>
    rw [Nat.succ_mul] at lo hi
    let k := min a (d - b*l)
    have kl : l ≤ k := by omega
    have ku : k ≤ a := by omega
    have kd : k ≤ d := by omega
    have lower : b*l ≤ d-k := by omega
    have upper : d-k ≤ b*a := by
      have := Nat.mul_le_mul_left b lu; omega
    have tail := ih lower upper
    let f := stripe l a (b+1) d
    let g := stripe l a b (d-k)
    have left : ∀ i, i < k → f i = b := by
      intro i h; change stripe l a (b+1) d i = b
      rw [stripe]; exact if_pos h
    have right : ∀ i, ¬ i < k → f i = g (i-k) := by
      intro i h; change stripe l a (b+1) d i = _
      rw [stripe]; exact if_neg h
    have distal : ∀ i, i < d → ¬i < k → f i < b := by
      intro i hi hk; rw [right i hk]; exact tail.below _ (by omega)
    change Pieces d (b+1) a f
    refine ⟨?_,?_,?_⟩
    · intro i hit; by_cases x : i < k
      · rw [left i x]; omega
      · have := distal i hit x; omega
    · intro i j li lj eq
      by_cases x : i < k
      · by_cases y : j < k
        · omega
        · have := distal j lj y; have := left i x; omega
      · by_cases y : j < k
        · omega
        · rw [right i x,right j y] at eq
          have := tail.span (i-k) (j-k) (by omega) (by omega) eq
          omega
    · intro _ i li; by_cases x : i < k
      · obtain ⟨j,hj,ne⟩ := partner x (by omega)
        exact ⟨j,by omega,ne,(left j hj).trans (left i x).symm⟩
      · have bp : 1 ≤ b := by
          by_cases z : b=0
          · rw [z,Nat.zero_mul] at upper; omega
          · omega
        have sz := Nat.mul_le_mul_right l bp
        rw [Nat.one_mul] at sz
        obtain ⟨j,hj,ne,eq⟩ := tail.twin (by omega) (i-k) (by omega)
        refine ⟨k+j,by omega,by omega,?_⟩
        rw [right (k+j) (by omega),right i x,show k+j-k=j by omega]; exact eq

theorem wider {g : Nat → Nat} (s : Pieces d b a g) (aw : a ≤ w) : Pieces d b w g := by
  refine ⟨s.below,?_,s.twin⟩
  intro i j u v e; have := s.span i j u v e; omega

end DMatch.Sharp
