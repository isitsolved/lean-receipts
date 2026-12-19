import CapSplit101
import CapRound101

/-!
# A genuine supply of three-grid roots and the angular tail estimate

The finite geometric configurations in this file start with the Raw
parametric no-five hypothesis. All grids, counts, packets and tests
come from that one realisation, with no assumed energy bound, chamber
supply, angular limit or external incidence theorem.
-/

namespace CapSupply101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapRoot101 CapRound101 CapPlane101

variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
  {η A : R} {D d m₀ m : Nat}

/-- The raw record witness remains available at every later stage. -/
structure Original (V I R : Type) [Field R] where
  s : List V
  lines : List I
  L : I → ParamLine R
  x : V → R
  y : V → R
  raw : Raw s lines L x y

structure View (V I R : Type) [Field R] [LE R] [LT R] (η A : R)
    (D d m₀ : Nat) where
  input : Original V I R
  l : List I
  q : I → Quad V
  X : V → R
  Y : V → R
  w : I → R×R
  z : Quad R
  t : R
  nonempty : 0 < input.s.length
  assign : ArrayOf input.s input.lines input.L input.x input.y q
  chart : Change input.s (shear input.x input.y t) input.y X Y
  sub : l.Sublist input.lines
  dense : input.s.length*input.s.length ≤ D*l.length
  frame : Frame input.s l q X Y w η z
  pools : ∀ m, m₀ ≤ m → m ≤ input.s.length → ∃ pool, Pool input.s l X Y w (2*A) D d m pool

variable (v : View V I R η A D d m₀)

noncomputable def View.all (v : View V I R η A D d m₀) := atoms v.input.s η v.z v.X
def View.pt (v : View V I R η A D d m₀) := point v.X v.Y

structure Prepared (v : View V I R η A D d m₀) where
  J : R
  arcs : List (Arc R)
  gauge : Gauge A J v.l v.w v.all v.pt
  mesh : Mesh v.input.s v.X arcs
  n : Nat
  outside : ∀ a : Tag, a ∉ forestTags n → cost (angular mesh η v.z) J v.all v.pt a=0
  scale : Nat
  scalePos : 0 < scale
  rounded : Tag → Nat
  paid : ∀ a ∈ forestTags n,
    cnt R scale*cost (angular mesh η v.z) J v.all v.pt a ≤ cnt R (rounded a)
  budget : ((forestTags n).map rounded).sum ≤ 163*(scale*(v.input.s.length*v.input.s.length))

theorem prepare (ha : Accumulates R) (hA : 48 ≤ A) : Nonempty (Prepared v) := by
  obtain ⟨J,hJ⟩ := choose_gauge hA v.l v.w v.all v.pt
  obtain ⟨B,hB⟩ := mesh v.input.s v.X
  let S := angular hB η v.z
  obtain ⟨n,hn⟩ := cost_support S v.all v.pt hJ.pos ha
  have h₀ := forest_budget S v.all v.pt hJ.pos n
  have h₁ : cnt R v.all.length ≤ cnt R v.input.s.length*cnt R v.input.s.length := by
    rw [← cnt_mul]
    exact cnt_mono (atom_bound _ _ _ _)
  have h₂ : mass (forestTags n) (cost S J v.all v.pt) ≤
      162*cnt R v.input.s.length*cnt R v.input.s.length := by grind
  obtain ⟨scale,hs,c,hc,hbudget⟩ :=
    round_cost ha _ _ (fun a _ => cost_nonneg S v.all v.pt J a) v.nonempty h₂
  exact ⟨⟨J,B,hJ,hB,n,hn,scale,hs,c,hc,hbudget⟩⟩

variable {v} (p : Prepared v)

namespace Prepared

noncomputable def H (a : Tag) := (atTag p.J v.all v.pt a).length
noncomputable def E (a : Tag) := cost (angular p.mesh η v.z) p.J v.all v.pt a
noncomputable def cell (a : Tag) : Cell := ⟨p.H a,p.rounded a⟩
noncomputable def descendants (a : Tag) := choose (forestTags p.n) (Nest a)
noncomputable def root (e : Entry V I R) : Root (Entry V I R) :=
  ⟨e,p.H e.2,p.scale*p.H e.2,(p.descendants e.2).map p.cell⟩

structure Admissible (p : Prepared v) (m : Nat) (e : Entry V I R) : Prop where
  ready : Ready v.input.s v.l v.X v.Y v.w (2*A) D d m e.1
  placement : Placed v.w A p.J e.1 e.2
  bounds : Bounds v.input.s η v.z v.X v.Y (Half (tile p.J 0 e.2)) D d m e.1

def Good (m : Nat) (r : Root (Entry V I R)) := Admissible p m r.tag ∧ r=p.root r.tag

theorem admissible {e : Entry V I R}
    (hr : Ready v.input.s v.l v.X v.Y v.w (2*A) D d m e.1)
    (hp : Placed v.w A p.J e.1 e.2) : p.Admissible m e := by
  have h₀ := tile_pos p.gauge.pos 0 e.2
  have hh : Captures v.w (Half (tile p.J 0 e.2)) e.1 := by
    exact ⟨fun a ha => (hp.inner a ha).half h₀,fun b hb => (hp.outer b hb).half h₀,
      fun u hu => hp.room u hu.closed⟩
  exact ⟨hr,hp,v.frame.bounds hr hh⟩

theorem tag_list (ha : Accumulates R) (hA : 48 ≤ A)
    (hm : m₀ ≤ m) (hpos : 0 < m) (hmax : m ≤ v.input.s.length) :
    ∃ r : List (Entry V I R), Tagged v.input.s v.l v.X v.Y v.w A p.J (2*A) D d m r ∧
      ∀ e ∈ r, p.Admissible m e := by
  obtain ⟨pool,hpool⟩ := v.pools m hm hmax
  obtain ⟨r,_,hr⟩ := tag_pool ha hA (by grind : 2*A ≤ 2*A) p.gauge hpos hpool
  exact ⟨r,hr,fun e he => p.admissible (hr.ready e he) (hr.placed e he)⟩

theorem nested (e : Entry V I R) : ∀ c ∈ (p.root e).cells, c.occ ≤ (p.root e).occ := by
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact atTag_mono p.J v.all v.pt ((mem_choose _ _).mp ha).2

theorem unscale {r : Root (Entry V I R)} (hr : p.Good m r)
    {q k : Nat} (ht : q*r.tail k ≤ r.mass) :
    cnt R q*mass (choose (p.descendants r.tag.2) (fun a => k ≤ p.H a)) p.E ≤ cnt R r.occ := by
  have hsub := (sub_choose (forestTags p.n) (Nest r.tag.2)).subset
  have h₁ : q*(p.root r.tag).tail k ≤ (p.root r.tag).mass := by rw [← hr.2]; exact ht
  have h₂ := real_tail p.paid hsub p.scalePos p.H (k := k) (q := q)
    (occ := p.H r.tag.2) h₁
  have h₃ : r.occ=p.H r.tag.2 := congrArg Root.occ hr.2
  rw [h₃]
  exact h₂

theorem summed (r : List (Entry V I R)) (h : ∀ e ∈ r, p.Admissible m e) :
    p.scale*total (r.map Prod.fst) (fun P => P.slice.length) ≤
      d*((r.map p.root).map Root.mass).sum := by
  induction r with
  | nil => simp [CapRich101.total]
  | cons e r ih =>
    obtain ⟨he,hr⟩ := List.forall_mem_cons.mp h
    have h₁ := ih hr
    have h₂ : e.1.slice.length ≤ d*p.H e.2 := he.bounds.pay
    have h₃ := Nat.mul_le_mul_left p.scale h₂
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,total_cons]
    have h₄ : (p.root e).mass=p.scale*p.H e.2 := rfl
    rw [h₄]
    grind

theorem enough {r : List (Entry V I R)}
    (hr : Tagged v.input.s v.l v.X v.Y v.w A p.J (2*A) D d m r)
    (h : ∀ e ∈ r, p.Admissible m e) :
    p.scale*(v.input.s.length*v.input.s.length) ≤
      4*D*d*((r.map p.root).map Root.mass).sum := by
  have h₁ := Nat.mul_le_mul_left p.scale hr.valid.enough
  have h₂ := Nat.mul_le_mul_left (4*D) (p.summed r h)
  grind

end Prepared

def stage (D d m₀ L : Nat) := m₀+12*D*d+L+1
def cutoffH (D d m₀ L : Nat) := 256*stage D d m₀ L*stage D d m₀ L+1

theorem stage_bounds {L n : Nat} (hD : 0 < D) (hd : 0 < d)
    (h : stage D d m₀ L*stage D d m₀ L ≤ 12*D*d*n) : L+1 ≤ n := by
  have h₁ : 12*D*d ≤ stage D d m₀ L := by unfold stage; omega
  have h₂ : L+1 ≤ stage D d m₀ L := by unfold stage; omega
  have h₃ := Nat.le_trans (Nat.mul_le_mul h₁ h₂) h
  exact Nat.le_of_mul_le_mul_left h₃ (Nat.mul_pos (by omega) hd)

structure Instance (V I R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (η A : R) (D d m₀ : Nat) where
  view : View V I R η A D d m₀
  prep : Prepared view

variable (seq : Nat → Instance V I R η A D d m₀)

noncomputable def forest : Forest where
  den n := (seq n).prep.scale*((seq n).view.input.s.length*(seq n).view.input.s.length)
  bound := 163
  cells n := (forestTags (seq n).prep.n).map (seq n).prep.cell
  pos n := Nat.mul_pos (seq n).prep.scalePos
    (Nat.mul_pos (seq n).view.nonempty (seq n).view.nonempty)
  budget n := by
    rw [List.map_map]
    exact (seq n).prep.budget

def good (L n : Nat) := (seq n).prep.Good (stage D d m₀ L)

theorem supply (ha : Accumulates R) (hA : 48 ≤ A) (hD : 0 < D) (hd : 0 < d)
    (L n : Nat) (hsize : stage D d m₀ L ≤ (seq n).view.input.s.length) :
    ∃ pool, Supply (forest seq) (4*D*d) (cutoffH D d m₀) (good seq) L n pool := by
  let p := (seq n).prep
  let M := stage D d m₀ L
  have h₁ : m₀ ≤ M := by unfold M stage; omega
  have h₂ : 0 < M := by unfold M stage; omega
  obtain ⟨r,hr,h⟩ := p.tag_list ha hA h₁ h₂ hsize
  have hg (e : Entry V I R) (he : e ∈ r) : L+1 ≤ p.H e.2 :=
    stage_bounds (m₀ := m₀) hD hd (h e he).bounds.lower
  refine ⟨r.map p.root,⟨?_,?_,?_,?_,?_,p.enough hr h,?_⟩⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact ⟨h e he,rfl⟩
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact Nat.mul_pos p.scalePos (Nat.lt_of_lt_of_le (Nat.succ_pos L) (hg e he))
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact hg e he
  · intro t ht
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
    exact Nat.lt_succ_of_le (h e he).bounds.upper
  · intro t ht
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
    exact p.nested e
  · rw [List.flatMap_map]
    exact CapPlaced101.disjoint hr.disjoint (forestTags p.n) p.cell

structure RealTail (seq : Nat → Instance V I R η A D d m₀)
    (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)) : Prop where
  increasing : ∀ L, idx L < idx (L+1)
  exactRoot : ∀ L, good seq L (idx L) (roots L)
  grows : ∀ L, L+1 ≤ (roots L).occ
  upper : ∀ L, (roots L).occ < cutoffH D d m₀ L
  tail : ∀ q : Nat, ∃ k : Nat, ∀ L t : Nat, k ≤ t →
    let p := (seq (idx L)).prep
    let r := roots L
    cnt R q * mass (choose (p.descendants r.tag.2) (fun a => t ≤ p.H a)) p.E ≤ cnt R r.occ

theorem real_sequence (ha : Accumulates R) (hA : 48 ≤ A) (hD : 0 < D) (hd : 0 < d)
    (hg : ∀ n, n ≤ (seq n).view.input.s.length) :
    ∃ idx roots, RealTail seq idx roots := by
  have hs (L : Nat) : ∃ N, ∀ n ≥ N,
      ∃ pool, Supply (forest seq) (4*D*d) (cutoffH D d m₀) (good seq) L n pool :=
    ⟨stage D d m₀ L,fun n hn => supply seq ha hA hD hd L n (Nat.le_trans hn (hg n))⟩
  obtain ⟨idx,roots,_,hincr,_,hchosen,htail⟩ := root_sequence
    (forest seq) (4*D*d) (cutoffH D d m₀) (good seq) hs
  refine ⟨idx,roots,⟨hincr,fun L => (hchosen L).valid,fun L => (hchosen L).grows,
    fun L => (hchosen L).upper,?_⟩⟩
  intro q
  obtain ⟨k,hk⟩ := htail q
  exact ⟨k,fun L t ht => (seq (idx L)).prep.unscale (hchosen L).valid (hk L t ht)⟩

/-- Uniform angular mesh and disjoint tags are derived, not hypotheses.
Even the root family at every integer scale is constructed from one
global chart of the original points. -/
theorem from_raw (hn : PositiveRoots R) (ha : Accumulates R)
    {δ : R} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (large : ∀ n : Nat, ∃ o : Original V I R, n ≤ o.s.length ∧
      δ*(cnt R o.s.length*cnt R o.s.length) ≤ cnt R o.lines.length) :
    ∃ (η : R) (D : Nat) (Z : List R), 0 < η ∧ 0 < D ∧ ∀ A : R, 48 ≤ A →
      ∃ (d m₀ : Nat) (seq : Nat → Instance V I R η A D d m₀)
        (idx : Nat → Nat) (roots : Nat → Root (Entry V I R)),
        0 < d ∧ 16 ≤ m₀ ∧
        (∀ n, n ≤ (seq n).view.input.s.length ∧ (seq n).view.z.InList Z) ∧
        RealTail seq idx roots := by
  obtain ⟨N,D,η,Z,hN,hD,hη,hh⟩ := parametric_pools (V := V) (I := I) hn ha hδ hδ'
  refine ⟨η,D,Z,hη,hD,?_⟩
  intro A hA
  obtain ⟨d,m₀,hd,hm,hu⟩ := hh (2*A) (by grind)
  have models (n : Nat) : ∃ M : Instance V I R η A D d m₀,
      n ≤ M.view.input.s.length ∧ M.view.z.InList Z := by
    obtain ⟨o,ho,ho'⟩ := large (N+n)
    obtain ⟨t,X,Y,l,q,z,w,hq,hC,hw,hl,hl',hdata,hz,hz',_,hsep,pools⟩ :=
      hu o.s o.lines o.L o.x o.y o.raw (by omega) ho'
    let v : View V I R η A D d m₀ :=
      ⟨o,l,q,X,Y,w,z,t,by omega,hq,hC,hl,hl',⟨hdata,hw,hη,hz',hsep⟩,pools⟩
    obtain ⟨p⟩ := prepare v ha hA
    exact ⟨⟨v,p⟩,show n ≤ o.s.length by omega,hz⟩
  let realizations := fun n => Classical.choose (models n)
  have hseq (n : Nat) := Classical.choose_spec (models n)
  obtain ⟨idx,roots,hr⟩ := real_sequence realizations ha hA hD hd (fun n => (hseq n).1)
  exact ⟨d,m₀,realizations,idx,roots,hd,hm,hseq,hr⟩

theorem Prepared.any_descendants (b : Tag) (k : Nat) (t : List Tag) (ht : t.Nodup)
    (hd : ∀ a ∈ t, Nest b a ∧ k ≤ p.H a) :
    mass t p.E ≤ mass (choose (p.descendants b) (fun a => k ≤ p.H a)) p.E := by
  let keep := fun a => a ∈ forestTags p.n
  have he : mass (choose t keep) p.E = mass t p.E := by
    rw [mass_choose]
    apply mass_congr
    intro a _
    by_cases h : keep a
    · exact mask_true h _
    · rw [mask_false h]
      exact (p.outside _ h).symm
  rw [← he]
  apply mass_inj _ _ id p.E (fun a => cost_nonneg _ _ _ _ a)
    (ht.sublist (sub_choose _ _)) _ (fun _ _ _ _ h => h)
  intro a ha
  obtain ⟨ha',hkeep⟩ := (mem_choose t keep).mp ha
  obtain ⟨hn,hk⟩ := hd a ha'
  exact (mem_choose _ _).mpr ⟨(mem_choose _ _).mpr ⟨hkeep,hn⟩,hk⟩

/-- All finite selections of distinct descendants, even if the selection
is made after seeing the realisation, obey this same occupancy cutoff. -/
theorem RealTail.uniform {seq : Nat → Instance V I R η A D d m₀}
    {idx : Nat → Nat} {roots : Nat → Root (Entry V I R)}
    (h : RealTail seq idx roots) (q : Nat) :
    ∃ k, ∀ (L : Nat) (t : List Tag), t.Nodup →
      let p := (seq (idx L)).prep
      let b := (roots L).tag.2
      (∀ a ∈ t, Nest b a ∧ k ≤ p.H a) → cnt R q*mass t p.E ≤ cnt R (p.H b) := by
  obtain ⟨k,hk⟩ := h.tail q
  refine ⟨k,?_⟩
  intro L t ht p b hd
  have h₁ := p.any_descendants b k t ht hd
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (cnt_nonneg (R := R) q)
  have he : (roots L).occ=p.H b := congrArg Root.occ (h.exactRoot L).2
  rw [← he]
  exact Std.IsPreorder.le_trans _ _ _ h₂ (hk L k (Nat.le_refl k))

end CapSupply101

#print axioms CapSupply101.prepare
#print axioms CapSupply101.Prepared.admissible
#print axioms CapSupply101.Prepared.tag_list
#print axioms CapSupply101.Prepared.nested
#print axioms CapSupply101.Prepared.unscale
#print axioms CapSupply101.Prepared.enough
#print axioms CapSupply101.stage_bounds
#print axioms CapSupply101.supply
#print axioms CapSupply101.real_sequence
#print axioms CapSupply101.from_raw
#print axioms CapSupply101.Prepared.any_descendants
#print axioms CapSupply101.RealTail.uniform
