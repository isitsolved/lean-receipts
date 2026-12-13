import CapCut101
/-!
# Finite half-open child identities and dyadic collar counting

All boundary rows are charged, including touching closed squares.
-/
namespace CapCollar101
open Lean.Grind CapChart101 CapRoles101 CapRank101 CapBinary101 CapWide101
  CapAnchors101 CapProjection101 CapGaps101 CapRecords101 CapTrace101
  CapShell101 CapRich101 CapPairs101 CapCDF101 CapShift101 CapPlaced101
  CapSupport101 CapSplit101 CapSupply101 CapBarrier101 CapFuture101
  CapRoot101 CapRound101 CapUI101 CapTest101 CapProduct101 CapSlice101
  CapSlide101 CapJet101 CapHats101 CapPhysical101 CapApproach101
  CapAverage101 CapStrip101 CapRows101
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V I R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R] {η A δ : R} {D d m m₀ k : Nat}
  {v : View V I R η A D d m₀} {p : Prepared v}
  {a b root : Tag} {C E B J r : R} {f g : Fn R} {μ Z : State R}

open CapBoxArea101 CapCellMean101 CapDiscrepancy101 CapCut101
variable {i j : Digit} {h x y : R} {z : R×R}
def Mark (root : Tag) (i : Digit) (a : Tag) := Nest (extend root i) a

theorem marked (ha : a ∈ rows (k+1) root) : ∃ j, Mark root j a := by
  rw [rows] at ha
  obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨j,(nest hb').1⟩

theorem only_mark (hi : Mark root i a) (hj : Mark root j a) : i=j := by
  obtain ⟨s,hs⟩ := hi.2
  obtain ⟨t,ht⟩ := hj.2
  have he := hs.trans ht.symm
  simp only [extend,List.append_assoc,List.cons_append,List.nil_append] at he
  exact (List.cons.inj (List.append_cancel_left he)).1

def zmark (R : Type) [Field R] (root : Tag) (i : Digit) (a : Tag) :=
  mask (Mark root i a) (1:R)

theorem constant_mark (R : Type) [Field R] (hj : Mark root j a) (i : Digit) :
    zmark R root i a=mask (i=j) 1 := by
  have he : Mark root i a ↔ i=j := ⟨fun hi => only_mark hi hj,by intro e;rw [e];exact hj⟩
  unfold zmark
  rw [he]

theorem mark_follow (R : Type) [Field R] (hj : Mark root j a) (i : Digit) :
    follow (zmark R root i) a=4*zmark R root i a := by
  have hc (b : Tag) (hb : b∈children a) :
      zmark R root i b=mask (i=j) 1 :=
    constant_mark R (show Mark root j b from Nest.trans hj (children_nest hb)) i
  unfold follow
  rw [mass_congr _ hc,mass_four,constant_mark R hj i]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem mark_sum (k : Nat) (root : Tag) (i : Digit) :
    4*mass (rows (k+1) root) (zmark R root i) = cnt R (4^(k+1)) := by
  have hs (j : Digit) : mass (rows k (extend root j)) (zmark R root i)=
      cnt R (4^k)*mask (i=j) 1 := by
    rw [exact_sum k (extend root j) (fun _ hn => mark_follow R (show Mark root j _ from hn) i),
      constant_mark R (show Mark root j (extend root j) from Nest.refl _) i]
  rw [rows,flat_mass,four_succ]
  simp only [children,digits,List.map_cons,List.map_nil,mass_cons,mass_nil,hs]
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;> simp [mask] <;> grind

def flag (p : Prepared v) (root : Tag) (i : Digit) (e : V×V) :=
  mask (Half (tile p.J 0 (extend root i)) (v.pt e)) (1:R)

theorem flag_mark (p : Prepared v) (hj : Mark root j a) (i : Digit)
    {e : V×V} (he : e ∈ tileAtoms p a) : flag p root i e=zmark R root i a := by
  have hh := Nest.half hj (mem_atTag.mp he).2
  rw [constant_mark R hj i]
  have hw : Half (tile p.J 0 (extend root i)) (v.pt e) ↔ i=j := by
    refine ⟨?_,fun heq => by rw [heq];exact hh⟩
    intro hi
    rw [tile_extend] at hi hh
    exact single_child hi hh
  unfold flag
  rw [hw]

theorem flag_sum (p : Prepared v) (root : Tag) (i : Digit) :
    mass (tileAtoms p root) (flag p root i) = counts p (extend root i) := by
  have he := mass_choose (tileAtoms p root)
    (fun e => Half (tile p.J 0 (extend root i)) (v.pt e)) (fun _ => (1:R))
  rw [mass_const] at he
  change cnt R (atTag p.J (tileAtoms p root) v.pt (extend root i)).length*1=
    mass (tileAtoms p root) (flag p root i) at he
  unfold tileAtoms at he
  rw [atTag_of_nest p.J v.all v.pt (nest_extend root i)] at he
  unfold tileAtoms
  rw [←he]
  change counts p (extend root i)*1=_
  grind

theorem norm_closed {T : Tile R} (ht : 0<T.side) (hz : Closed T z) :
    CapApproach101.unit (norm T z).1 (norm T z).2 := by
  obtain ⟨hx,hy⟩ := norm_id ht z
  unfold Closed at hz
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_mul_cancel ht <;> grind

theorem norm_embed {T : Tile R} (ht : 0<T.side) (x y : R) :
    norm T (embed T x y)=(x,y) := by
  exact Prod.ext
    (congrFun (congrFun (pixel_self ht (fun m _ => m)) x) y)
    (congrFun (congrFun (pixel_self ht (fun _ b => b)) x) y)

theorem child_district {T : Tile R} (ht : 0<T.side) (hz : Closed (T.child j) z) :
    District j (norm T z).1 (norm T z).2 := by
  have hc : 0 < (T.child j).side := by
    change 0 < T.side/2
    have := halve T.side
    grind
  obtain ⟨hx,hy⟩ := norm_id hc z
  have he : embed (T.child j) (norm (T.child j) z).1 (norm (T.child j) z).2=z := by
    unfold embed
    exact Prod.ext (by dsimp;grind) (by dsimp;grind)
  have hh := district j (norm_closed hc hz)
  rw [child_embed] at he
  have hu := norm_embed ht (edge R j.1+(norm (T.child j) z).1/2) (edge R j.2+(norm (T.child j) z).2/2)
  rw [he] at hu
  rw [hu]
  exact hh

theorem at_district (hJ : 0<J) (hj : Mark root j a) (hz : Closed (tile J 0 a) z) :
    District j (norm (tile J 0 root) z).1 (norm (tile J 0 root) z).2 := by
  have hc := Nest.closed hj hJ hz
  rw [tile_extend] at hc
  exact child_district (tile_pos hJ _ _) hc

theorem choose_union (l : List I) (P Q U : I → Prop)
    (h : ∀ e, U e → P e ∨ Q e) :
    (CapBinary101.choose l U).length ≤ (CapBinary101.choose l P).length+
      (CapBinary101.choose l Q).length := by
  induction l with
  | nil => simp [CapBinary101.choose]
  | cons e l ih =>
    have hh := h e
    unfold CapBinary101.choose at *
    by_cases hu : U e <;> by_cases hp : P e <;> by_cases hq : Q e <;>
      simp [hu,hp,hq] at * <;> omega

def Rim (J : R) (root : Tag) (i : Digit) (k : Nat) (a : Tag) :=
  ∃ z, Closed (tile J 0 a) z ∧ Border i (width 1 k)
    (norm (tile J 0 root) z).1 (norm (tile J 0 root) z).2

theorem rim_count (hJ : 0<J) (root : Tag) (i : Digit) (k : Nat) :
    (CapBinary101.choose (rows k root) (Rim J root i k)).length ≤ 28*2^k := by
  let A (sw : Bool) (s : R) (a : Tag) :=
    Hits sw 0 s 2 (tile J 0 root) (tile J 0 a) k
  let L := rows k root
  have hh (sw : Bool) (s : R) :
      (CapBinary101.choose L (A sw s)).length ≤ 7*2^k := by
    have hn : 2*(2:R)+2<cnt R 7 := by
      simp only [cnt_succ,cnt_zero]
      grind
    exact strip_count hJ sw (by unfold Box;grind : Box 1 (0:R)) (by decide : 0<7) hn
      (s:=s) _ (fun _ _ h => h)
  let P := A true (edge R i.1)
  let Q := A true (edge R i.1+1/2)
  let S := A false (edge R i.2)
  let T := A false (edge R i.2+1/2)
  let U (a : Tag) := P a ∨ Q a
  let W (a : Tag) := S a ∨ T a
  have hu := choose_union L P Q U (fun _ h => h)
  have hw := choose_union L S T W (fun _ h => h)
  have hm := choose_union L U W (Rim J root i k) (by
    rintro a ⟨z,hz,hb⟩
    rcases hb with h|h|h|h
    · exact Or.inl (Or.inl ⟨z,hz,by unfold linear CapRows101.flip;simp only [if_true];unfold Box at *;grind⟩)
    · exact Or.inl (Or.inr ⟨z,hz,by unfold linear CapRows101.flip;simp only [if_true];unfold Box at *;grind⟩)
    · exact Or.inr (Or.inl ⟨z,hz,by unfold linear CapRows101.flip;simp only [Bool.false_eq_true,if_false];unfold Box at *;grind⟩)
    · exact Or.inr (Or.inr ⟨z,hz,by unfold linear CapRows101.flip;simp only [Bool.false_eq_true,if_false];unfold Box at *;grind⟩))
  have hp : (CapBinary101.choose L P).length ≤ 7*2^k := hh _ _
  have hq : (CapBinary101.choose L Q).length ≤ 7*2^k := hh _ _
  have hs : (CapBinary101.choose L S).length ≤ 7*2^k := hh _ _
  have ht : (CapBinary101.choose L T).length ≤ 7*2^k := hh _ _
  change (CapBinary101.choose L _).length ≤ _
  omega

end
end CapCollar101

#print axioms CapCollar101.mark_sum
#print axioms CapCollar101.at_district
#print axioms CapCollar101.rim_count
