import Masks
namespace Orbit
set_option linter.unusedVariables false
variable {s t : Board} {x y : Nat} {m : Mask s} {n : Mask t}
def bit (b : Bool) : Int := if b then 1 else 0
def splice (m : Mask s) (b : Bool) (x y : Nat) (d : Int) :=
  if m.onSite x then (if m.onSite y then d else bit b)
  else if m.onSite y then 1-bit b else 0
theorem cleanCost {p : Perm s} (cl : Clean p) (b : Bool) (h : x ∈ s) :
    p.cost b x = p.cost false x := by
  have := opp (cl x h)
  cases b <;> simp [Perm.cost] <;> omega
theorem cleanWt {p : Perm s} (cl : Clean p) (b : Bool) : p.wt b = p.wt false :=
  congrArg List.sum (List.map_congr_left (fun _ h => cleanCost cl b h))
theorem cleanDex {p : Perm s} (cl : Clean p) (b : Bool) (h : Edge s x y) :
    p.dex b x y=p.dex false x y := by
  unfold Perm.dex; rw [cleanCost cl b h.1,cleanCost cl b h.2.1]

theorem subEdge (ed : Edge s x y) (u : x ∈ m.dom) (v : y ∈ m.dom) : Edge m.dom x y :=
  ⟨u,v,fun k h => ed.2.2 k (m.inside h)⟩
theorem putP_dex (b : Bool) (p : Der m.dom) (ed : Edge s x y) :
    (putP m p).dex b x y=splice m b x y (p.val.dex false x y) := by
  change p.val.dex b x y = _
  unfold splice
  by_cases a : x ∈ m.dom <;> by_cases c : y ∈ m.dom
  · rw [if_pos (m.mem.mp a),if_pos (m.mem.mp c)]
    exact cleanDex p.property b (subEdge ed a c)
  · rw [if_pos (m.mem.mp a),if_neg (mt m.mem.mpr c)]
    have u := ed.2.2 _ (m.inside (p.val.mem a))
    have v := opp (show x ≠ y from fun e => c (e ▸ a))
    have w := opp (show p.val.f x ≠ y from fun e => c (e ▸ p.val.mem a))
    unfold Perm.dex; rw [cleanCost p.property b a]
    cases b <;> simp [Perm.cost,p.val.off _ c,bit] <;> omega
  · rw [if_neg (mt m.mem.mpr a),if_pos (m.mem.mp c)]
    have u := ed.2.2 _ (m.inside (p.val.mem c))
    have v := opp (show x ≠ y from fun e => a (e.symm ▸ c))
    have w := opp (show p.val.f y ≠ x from fun e => a (e ▸ p.val.mem c))
    have := opp (p.property _ c)
    unfold Perm.dex; rw [cleanCost p.property b c]
    cases b <;> simp [Perm.cost,p.val.off _ a,bit] <;> omega
  · rw [if_neg (mt m.mem.mpr a),if_neg (mt m.mem.mpr c)]
    cases b <;> simp [Perm.dex,Perm.cost,p.val.off _ a,p.val.off _ c] <;> omega

theorem putP_wt (b : Bool) (p : Der m.dom) :
    (putP m p).wt b = p.val.wt false + if b then (m.gaps:Int) else 0 := by
  rw [← cleanWt p.property b]
  change (s.l.map (p.val.cost b)).sum =
    ((s.l.filter m.onSite).map (p.val.cost b)).sum +
      if b then ((s.l.filter (fun i => !(m.onSite i))).length:Int) else 0
  induction s.l with
  | nil => simp
  | cons i l ih =>
    cases h : m.onSite i
    · have a : i ∉ m.dom := by simp [h]
      have eq : p.val.cost b i = bit b := by simp [Perm.cost,p.val.off _ a,bit]
      cases b <;> simp [h,eq,bit] at ih ⊢ <;> omega
    · simp [h]; omega

theorem putP_links {r : Spin s t} (a : Aligned r m n) {p : Der m.dom} {q : Der n.dom} :
    Links r (putP m p) (putP n q) ↔ Links a.spin p.val q.val := by
  constructor
  · exact fun h i hi => h i (m.inside hi)
  · intro h i hi
    by_cases b : i ∈ m.dom
    · exact h _ b
    · have c : r.f i ∉ n.dom := by rw [n.mem,a _ hi]; exact mt m.mem.mpr b
      change q.val.f (r.f i)=r.f (p.val.f i)
      rw [p.val.off _ b,q.val.off _ c]
end Orbit
