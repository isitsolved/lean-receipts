import CapTest101

/-!
# Enforcing the two signs at corners before dyadic selection

Choose the center between the middle two port centers in the global
chart. One affine change works on all original carrier identities.
Limiting directions remain strictly signed throughout both intervals,
which is needed for the boundary part of position rigidity.
-/
namespace CapSigned101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m₀ : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}

def Signed (η : R) (z : Quad R) :=
  ∃ q : Quad Role, q.Distinct ∧
    slot q.a z < -(3*η) ∧ slot q.b z < -(3*η) ∧ 3*η < slot q.c z ∧ 3*η < slot q.d z

def move (b c x : R) := (x-(b+c)/2)/4

def ports (b c : R) (z : Quad R) : Quad R :=
  ⟨move b c z.a,move b c z.b,move b c z.c,move b c z.d⟩

def grid (Z : List R) :=
  Z.flatMap fun b => Z.flatMap fun c => Z.map (move b c)

variable {z : Quad R} {Z : List R} {q : Quad V} {x : V → R}

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem move_slot (i : Role) (b c : R) (z : Quad R) :
    slot i (ports b c z)=move b c (slot i z) := by
  cases i <;> rfl

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem in_grid (h : z.InList Z) {b c : R} (hb : b ∈ Z) (hc : c ∈ Z) :
    (ports b c z).InList (grid Z) := by
  have hv (a : R) (ha : a ∈ Z) : move b c a ∈ grid Z :=
    List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨a,ha,rfl⟩⟩⟩
  exact ⟨hv _ h.1,hv _ h.2.1,hv _ h.2.2.1,hv _ h.2.2.2⟩

theorem move_id (b c r : R) : 8*move b c r=2*r-b-c := by
  have := Field.div_mul_cancel (x := b+c) (by grind : (2:R) ≠ 0)
  have := Field.div_mul_cancel (x := r-(b+c)/2) (by grind : (4:R) ≠ 0)
  unfold move
  grind

theorem move_chart (s : List V) (x y : V → R) (b c : R) :
    Change s x y (fun v => move b c (x v)) y := by
  refine ⟨2,-b-c,0,8,8,by grind,by grind,?_⟩
  intro v _
  have := move_id b c (x v)
  grind

theorem shrink_apart (h : Apart η z) (b c : R) :
    Apart (η/4) (ports b c z) := by
  have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
  have := move_id b c z.a
  have := move_id b c z.b
  have := move_id b c z.c
  have := move_id b c z.d
  unfold Apart separated Box at h ⊢
  simp only [ports]
  grind

theorem shrink_around (h : Around η x z q) (b c : R) :
    Around (η/4) (fun v => move b c (x v)) (ports b c z) q := by
  have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
  have := move_id b c z.a
  have := move_id b c z.b
  have := move_id b c z.c
  have := move_id b c z.d
  have := move_id b c (x q.a)
  have := move_id b c (x q.b)
  have := move_id b c (x q.c)
  have := move_id b c (x q.d)
  unfold Around Box at h ⊢
  simp only [ports]
  grind

theorem shrink_separated (h : Separation (8*η) x q) {b c : R}
    (hb : Box 2 b) (hc : Box 2 c) :
    Separation (8*(η/4)) (fun v => move b c (x v)) q := by
  have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
  constructor
  · intro v hv
    have := move_id b c (x v)
    have hh := h.1 v hv
    unfold Box at hb hc hh ⊢
    grind
  · intro v w hv hw hn
    have := move_id b c (x v)
    have := move_id b c (x w)
    have hh := h.2 v w hv hw hn
    unfold Box at hh ⊢
    grind

theorem middle (hη : 0 < η) (hz : z.InList Z) (ha : Apart η z)
    (hd : q.Distinct) (h : Around η x z q) (hs : Separation (8*η) x q) :
    ∃ b ∈ Z, ∃ c ∈ Z, Box 2 b ∧ Box 2 c ∧ Signed (η/4) (ports b c z) := by
  let f := fun i => slot i z
  let U : Quad Role := ⟨.A,.B,.C,.D⟩
  have hsep (i j : Role) (hne : i ≠ j) : ¬Box (6*η) (f i-f j) := by
    unfold Apart separated Box at ha
    cases i <;> cases j <;> simp [f,slot,Box] at * <;> grind
  have hmem (i : Role) : f i ∈ Z := by
    cases i <;> simp [f,slot] <;> unfold Quad.InList at hz <;> grind
  have hbound (i : Role) : Box 2 (f i) := by
    have h₁ := hs.1 q.a (.inl rfl)
    have h₂ := hs.1 q.b (.inr (.inl rfl))
    have h₃ := hs.2 q.a q.b (.inl rfl) (.inr (.inl rfl)) hd.1
    have h₄ : η ≤ 1 := by unfold Box at h₁ h₂ h₃; grind
    have h₅ := hs.1 q.c (.inr (.inr (.inl rfl)))
    have h₆ := hs.1 q.d (.inr (.inr (.inr rfl)))
    unfold Around Box at h
    unfold Box at h₁ h₂ h₅ h₆ ⊢
    cases i <;> simp [f,slot] <;> grind
  have hi (i j : Role) (_ : U.Uses i) (_ : U.Uses j) (he : f i=f j) : i=j := by
    apply Classical.byContradiction
    intro hn
    exact hsep i j hn (by unfold Box; grind)
  obtain ⟨w,_,hw⟩ := sort_four U (by simp [U,Quad.Distinct]) hi
  unfold Sorted at hw
  have hd' : w.Distinct := by unfold Quad.Distinct; grind
  refine ⟨f w.b,hmem _,f w.c,hmem _,hbound _,hbound _,w,hd',?_⟩
  rw [move_slot,move_slot,move_slot,move_slot]
  have hg := hsep w.b w.c hd'.2.2.2.1
  unfold Box at hg
  have := move_id (f w.b) (f w.c) (f w.a)
  have := move_id (f w.b) (f w.c) (f w.b)
  have := move_id (f w.b) (f w.c) (f w.c)
  have := move_id (f w.b) (f w.c) (f w.d)
  have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
  grind

theorem from_signed (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length) :
    ∃ (η : R) (D : Nat) (Z : List R), 0 < η ∧ 0 < D ∧ ∀ A : R, 48 ≤ A →
      ∃ (d m₀ : Nat) (seq : Nat → Instance V I R η A D d m₀)
        (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
        0 < d ∧ 16 ≤ m₀ ∧
        (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z ∧
          Signed η (seq n).view.z) ∧ RealTail seq idx roots := by
  obtain ⟨N,ρ,η,Z,hN,hρ,hη,hh⟩ := parametric_chart (V := V) (I := I) hn ha hδ hδ'
  obtain ⟨D,hD,hrate⟩ := nrate ha hρ
  have hη' : 0 < η/4 := by
    have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
    grind
  refine ⟨η/4,D,grid Z,hη',hD,?_⟩
  intro A hA
  obtain ⟨d,m₀,hd,hm,rule⟩ := choose_rule V I ha hη' (by grind : 0 < 2*A) hD
  have models (n : Nat) : ∃ M : Instance V I R (η/4) A D d m₀,
      n ≤ M.view.input.s.length ∧ M.view.z.InList (grid Z) ∧ Signed (η/4) M.view.z := by
    obtain ⟨o,ho,ho'⟩ := large (N+n)
    obtain ⟨t,X,Y,l,q,z,hq,hC,hP,hl,hM,hdata,hz,hz',hY,hsep⟩ :=
      hh o.s o.lines o.L o.x o.y o.raw (by omega) ho'
    have hcnt : o.s.length*o.s.length ≤ D*l.length := hrate _ _ (by rw [cnt_mul]; exact hM)
    have hpos : 0 < o.s.length := by omega
    have hlpos : 0 < l.length := by
      have hp := Nat.mul_pos hpos hpos
      by_cases h : l.length=0
      · rw [h,Nat.mul_zero] at hcnt; omega
      · omega
    obtain ⟨e,he⟩ := List.exists_mem_of_length_pos hlpos
    obtain ⟨b,hb,c,hc,hb',hc',hsig⟩ := middle hη hz hz' (hdata.dist e he)
      (hsep e he).1 (hsep e he).2
    let U := fun i => move b c (X i)
    have hch := move_chart o.s X Y b c
    have hsub : Data o.s l q U Y := hdata.image hch
    have hgap (e : I) (he : e ∈ l) : Separation (8*(η/4)) U (q e) :=
      shrink_separated (hsep e he).2 hb' hc'
    obtain ⟨w,hw⟩ := physical_exists hsub (hP.image hch) hη' hY hgap
    have hf : Frame o.s l q U Y w (η/4) (ports b c z) :=
      ⟨hsub,hw,hη',shrink_apart hz' b c,
        fun e he => ⟨shrink_around (hsep e he).1 b c,hgap e he⟩⟩
    let v : View V I R (η/4) A D d m₀ :=
      ⟨o,l,q,U,Y,w,ports b c z,t,hpos,hq,hC.trans hch,hl,hcnt,hf,
        fun _ hml hm' => rich_pool hsub hw hgap hD hcnt rule hm hml hm'⟩
    obtain ⟨p⟩ := prepare v ha hA
    exact ⟨⟨v,p⟩,show n ≤ o.s.length by omega,in_grid hz hb hc,hsig⟩
  let realizations := fun n => Classical.choose (models n)
  have hseq (n : Nat) := Classical.choose_spec (models n)
  obtain ⟨idx,roots,hr⟩ := real_sequence realizations ha hA hD hd (fun n => (hseq n).1)
  exact ⟨d,m₀,realizations,idx,roots,hd,hm,hseq,hr⟩

def InwardAnalytic (V I : Type) (η A : R) (D d m₀ : Nat) :=
  ∀ τ : R, 0 < τ →
    ∃ C κ b : R, 0 ≤ C ∧ 0 < κ ∧ 0 < b ∧
      ∀ {v : View V I R η A D d m₀} (p : Prepared v) (m : Nat) (e : Entry V I R),
        Signed η v.z → p.Admissible m e → 0 < p.H e.2 → Full p (2*τ) e.2 →
        ∀ L G, Futures (counts p) p.E (tileScore p) L G → Local p e.2 L G τ C κ b


theorem signed_to_pixels (ha : Accumulates R) (hD : 0 < D) (hd : 0 < d)
    {seq : Nat → Instance V I R η A D d m₀} {idx : Nat → Nat} {roots : Nat → Root (Entry V I R)}
    (hsigned : ∀ n, Signed η (seq n).view.z)
    (hr : RealTail seq idx roots) (han : InwardAnalytic V I η A D d m₀) :
    UI seq idx roots := by
  obtain ⟨τ,hτ,ht⟩ := root_fraction R hD hd
  obtain ⟨C,κ,b,hc,hκ,hb,hlocal⟩ := han _ hτ
  obtain ⟨W,hw,htw,hbw⟩ := scale_choice hτ hb
  obtain ⟨f,_,hex⟩ := expose_uniform ha hb
  have hp : Params τ C κ b W f := ⟨hτ,hc,hκ,hb,hw,htw,hbw,hex⟩
  intro q
  obtain ⟨q',hq⟩ := exists_upper ha ((2*cnt R q+1)*W)
  obtain ⟨k,hk⟩ := hr.tail q'
  obtain ⟨j,K,hj,hsiz,hle,hbig,hcut⟩ := pick_threshold ha hp q k
  refine ⟨K,?_⟩
  intro r n hn
  let p := (seq (idx r)).prep
  let e := (roots r).tag
  have he : p.Admissible (stage D d m₀ r) e := (hr.exactRoot r).1
  have hocc : (roots r).occ=p.H e.2 := congrArg Root.occ (hr.exactRoot r).2
  have hh : 0 < p.H e.2 := by rw [← hocc]; have := hr.grows r; omega
  have hfull := full_root he hh ht
  obtain ⟨L,G,hs⟩ := actual_futures p ha
  have hl := hlocal p _ e (hsigned (idx r)) he hh hfull L G hs
  have hhigh : (2*cnt R q+1)*W*high p k e.2 ≤ counts p e.2 := by
    have h₁ : cnt R q'*high p k e.2 ≤ cnt R (roots r).occ := hk r k (Nat.le_refl k)
    rw [hocc] at h₁
    exact Std.IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right hq (high_positive p k e.2)) h₁
  have hend : counts p e.2 ≤ 4*cnt R (4^n) := by
    have h₁ := cnt_mono (R := R) hn
    have h₄ : cnt R 4=4 := by rw [cnt_succ,cnt_succ,cnt_succ,cnt_succ,cnt_zero];grind
    rw [hocc,cnt_mul,h₄] at h₁
    exact h₁
  have hv := finite_tail hp hs hl hfull hle hbig hj hsiz hcut hhigh hend
  apply nat_le (R := R)
  rw [hocc,cnt_mul,count_event]
  exact hv

/-- Remaining uniformity in the analytic statement: choose A after η
and before the packet parameters. -/
def SignedRigidity (V I R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] :=
  ∀ (η : R) (D : Nat), 0 < η → 0 < D →
    ∃ A : R, 48 ≤ A ∧ ∀ d m₀ : Nat, 0 < d → 16 ≤ m₀ → InwardAnalytic V I η A D d m₀

theorem signed_pixels (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length)
    (hrig : SignedRigidity V I R) :
    ∃ (η A : R) (D d m₀ : Nat) (Z : List R) (seq : Nat → Instance V I R η A D d m₀)
      (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
      0 < η ∧ 48 ≤ A ∧ 0 < D ∧ 0 < d ∧ 16 ≤ m₀ ∧
      (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z ∧ Signed η (seq n).view.z) ∧
      RealTail seq idx roots ∧ UI seq idx roots := by
  obtain ⟨η,D,Z,hη,hD,h⟩ := from_signed hn ha hδ hδ' large
  obtain ⟨A,hA,hunif⟩ := hrig _ _ hη hD
  obtain ⟨d,m₀,seq,idx,roots,hd,hm,hsize,ht⟩ := h _ hA
  exact ⟨η,A,D,d,m₀,Z,seq,idx,roots,hη,hA,hD,hd,hm,hsize,ht,
    signed_to_pixels ha hD hd (fun n => (hsize n).2.2) ht (hunif _ _ hd hm)⟩


end CapSigned101

#print axioms CapSigned101.move_chart
#print axioms CapSigned101.middle
#print axioms CapSigned101.from_signed
#print axioms CapSigned101.signed_to_pixels
#print axioms CapSigned101.signed_pixels
