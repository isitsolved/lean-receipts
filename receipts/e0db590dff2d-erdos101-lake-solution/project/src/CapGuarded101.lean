import CapCanvas101
/-!
# Diagonal thinning of physically marked inputs

We keep arbitrary hereditary assertions on each finite *input*, and the exact
map into each canonical integer-pixel array. This is needed because the directions
and the projective ordering of the external labels need not match the new chart.
-/
namespace CapGuarded101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapProduct101
  CapSquare101 CapSite101 CapInteger101
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v} {e : Entry V I R}
  {a b root : Tag} {T U : Tile R} {x : V} {z : Site} {i j : Role}

open CapLoad101 CapGeometry101 CapOwners101 CapOrder101

open CapSigned101 CapCanvas101 CapPlane101

variable (guard : Nat → Original V I R → Prop)
   (down : ∀ n m, n≤m → ∀o, guard m o → guard n o)
include down
theorem selected (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length ∧ guard n o) :
    ∃ (η : R) (D : Nat) (Z : List R), 0 < η ∧ 0 < D ∧ ∀ A : R, 48 ≤ A →
      ∃ (d m₀ : Nat) (seq : Nat → Instance V I R η A D d m₀)
        (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
        0 < d ∧ 16 ≤ m₀ ∧
        (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z ∧
          Signed η (seq n).view.z ∧ guard n (seq n).view.input) ∧ RealTail seq idx roots := by
  obtain ⟨N,ρ,η,Z,hN,hρ,hη,hh⟩ := parametric_chart (V := V) (I := I) hn ha hδ hδ'
  obtain ⟨D,hD,hrate⟩ := nrate ha hρ
  have hη' : 0 < η/4 := by
    have := Field.div_mul_cancel (x := η) (by grind : (4:R) ≠ 0)
    grind
  refine ⟨η/4,D,grid Z,hη',hD,?_⟩
  intro A hA
  obtain ⟨d,m₀,hd,hm,rule⟩ := choose_rule V I ha hη' (by grind : 0 < 2*A) hD
  have models (n : Nat) : ∃ M : Instance V I R (η/4) A D d m₀,
      n ≤ M.view.input.s.length ∧ M.view.z.InList (grid Z) ∧ Signed (η/4) M.view.z ∧ guard n M.view.input := by
    obtain ⟨o,ho,ho',hg⟩ := large (N+n)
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
    exact ⟨⟨v,p⟩,show n ≤ o.s.length by omega,in_grid hz hb hc,hsig,down n (N+n) (by omega) o hg⟩
  let realizations := fun n => Classical.choose (models n)
  have hseq (n : Nat) := Classical.choose_spec (models n)
  obtain ⟨idx,roots,hr⟩ := real_sequence realizations ha hA hD hd (fun n => (hseq n).1)
  exact ⟨d,m₀,realizations,idx,roots,hd,hm,hseq,hr⟩


def Retained (o:Original V I R) (B:Board V I) : Prop :=
  (∀x∈B.lines,x∈o.s) ∧ (∀h∈B.marks,h∈o.lines) ∧
   ∀h∈B.marks, ∀x, (B.quad h).Uses x ↔ x∈lineHits o.s o.x o.y (o.L h)

omit down in
theorem retained (he:p.Admissible m e) (k:Nat) :
    Retained v.input (board p e k) := by
  refine ⟨fun _ hx => he.ready.carriers.subset (active hx).1,
    fun _ hh => v.sub.subset (mark_mem he hh),?_⟩
  intro h hh u
  rw [v.assign h (v.sub.subset (mark_mem he hh))]
  change (v.q h).Uses u ↔ _
  simp [CapRoles101.Quad.Uses]

variable {seq : Nat → Instance V I R η A D d m₀}
  {idx : Nat → Nat} {roots : Nat → Root (Entry V I R)}

theorem kept (ha : Accumulates R) (hη : 0<η)
    (ht : RealTail seq idx roots) (hu : UI seq idx roots)
    (keep:∀ n,guard n (seq n).view.input) :
    ∃F:Series V I R,∀n,∃o,guard n o ∧ Retained o (F.B n) := by
  have hd (r:Nat) : ∃ k,4^k≤(roots r).occ ∧ (roots r).occ≤4*4^k :=
    depth (by have := ht.grows r;omega)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice hd
  let z := fun n => seq (idx (row n))
  let r := fun n => roots (row n)
  let l := fun n => j (row n)
  let p := fun n => (z n).prep
  let E := fun n => (r n).tag
  have he (n:Nat) : (p n).Admissible (stage D d m₀ (row n)) (E n) :=
    (ht.exactRoot (row n)).1
  have hx (n:Nat) : (r n).occ=(p n).H (E n).2 :=
    congrArg Root.occ (ht.exactRoot (row n)).2
  have h₁ (n:Nat) : 4^(l n)≤(p n).H (E n).2 := by
    rw [←hx n];exact (hj (row n)).1
  have h₂ (n:Nat) : (p n).H (E n).2≤4*4^(l n) := by
    rw [←hx n];exact (hj (row n)).2
  refine ⟨⟨(fun n => board (p n) (E n) (l n)),(fun n => 2^(l n)),K D d,η,
    (fun n => (z n).view.X),
    (fun n => ordinate (tile (p n).J 0 (E n).2) (l n) (z n).view.X (z n).view.Y),
    (fun n i => amplify (tile (p n).J 0 (E n).2) (l n) ((z n).view.w i)),
    hη,kpos D d,fun n => row_grows (Nat.le_trans (ht.grows (row n)) (hj (row n)).2),
    (fun n => bounds ha (he n) (h₁ n) (h₂ n)),?_,(fun n => faithful (he n) (l n))⟩,?_⟩
  case refine_2 =>
    intro n
    have hz (k:Nat) : k ≤ idx k := by
      induction k with
      | zero => omega
      | succ k ih => have := ht.increasing k;omega
    have hr : n ≤ idx (row n) := by
      refine Nat.le_trans ?_ (hz _);unfold row;grind
    exact ⟨(z n).view.input,down _ _ hr _ (keep _),retained (he n) (l n)⟩
  intro q
  obtain ⟨b,hb⟩ := hu (4*q)
  refine ⟨b,fun n s hs => ?_⟩
  have hq := receipt ha (he n) (l n) b s hs
  have h₃ : 4*q*overload (p n) b (l n) (E n).2 ≤ (r n).occ :=
    hb (row n) (l n) (hj (row n)).2
  have h₄ := Nat.le_trans (Nat.mul_le_mul_left (4*q) hq) (Nat.le_trans h₃ (hj (row n)).2)
  rw [side_id,Nat.mul_assoc] at h₄
  exact Nat.le_of_mul_le_mul_left h₄ (by decide : 0<4)


theorem guarded (hn : PositiveRoots R) (ha : Accumulates R) (hc : Complete R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length ∧ guard n o) :
    ∃ F:Series V I R, ∀n,∃o, guard n o ∧ Retained o (F.B n) := by
  obtain ⟨η,D,Z,hη,hD,h⟩ := selected guard down hn ha hδ hδ' large
  obtain ⟨A,hA,hunif⟩ := CapWhole101.rigidity (V:=V) (I:=I) ha hc hn _ _ hη hD
  obtain ⟨d,m₀,seq,idx,roots,hd,hm,hsize,ht⟩ := h _ hA
  exact kept guard down ha hη ht
    (signed_to_pixels ha hD hd (fun n => (hsize n).2.2.1) ht (hunif _ _ hd hm))
    (fun n => (hsize n).2.2.2)

end
end CapGuarded101

