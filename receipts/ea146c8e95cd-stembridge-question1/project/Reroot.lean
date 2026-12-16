import Paint
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
variable {s t : Board} {i j k : Nat} {m : Mask s} {n : Mask t}
def cap (k i : Nat) := if i=0 then k else i-1
def unc (k i : Nat) := if i=k then 0 else i+1
theorem cap_unc (h : i ≤ k) : cap k (unc k i)=i := by unfold cap unc; grind
theorem unc_cap (h : i ≤ k) : unc k (cap k i)=i := by unfold cap unc; grind
def clip (s : Board) (w : Word) (i : Nat) := if i ∈ s then w i else 0
theorem freq_map (s : Board) (w : Word) (f : Nat → Nat) (i j : Nat)
    (h : ∀ a ∈ s, f (w a)=i ↔ w a=j) :
    freq s (clip s (f ∘ w)) i = freq s w j := by
  have aux (l : List Nat) (sub : ∀ a ∈ l, a ∈ s) :
      (l.map (clip s (f ∘ w))).count i = (l.map w).count j := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := sub x (by simp)
      rw [List.map_cons,List.map_cons,List.count_cons,List.count_cons,ih
        (fun a ha => sub _ (by simp [ha]))]
      simp [clip,hx,h _ hx]
  exact aux _ (fun _ a => a)
def capW (p : Paint s) := clip s (cap p.f.length ∘ p.w)
theorem capBound (p : Paint s) (i : Nat) (h : i ∈ s) : capW p i ≤ p.f.length := by
  have := p.bound i h; simp [capW,clip,h,cap]; grind
theorem capCount (p : Paint s) (j : Nat) (h : j ≤ p.f.length) :
    freq s (capW p) j = freq s p.w (unc p.f.length j) := by
  apply freq_map
  intro i hi; have := p.bound _ hi
  unfold cap unc; grind
def lower (p : Paint s) : Paint s where
  w := down s p.f.length (capW p)
  f := p.f
  off := by intro i hi; rw [downOff hi]; simp [capW,clip,hi]
  bound := (rollBound _ _ _ (capBound p)).1
  good := by
    intro i hi; rw [downFreq,if_neg (by omega),if_pos (by omega),capCount _ _ (by omega)]
    simpa [unc,show i ≠ p.f.length by omega] using p.good i hi
def raise (p : Paint s) : Paint s where
  w := clip s (unc p.f.length ∘ up s p.f.length p.w)
  f := p.f
  off := by intro i hi; simp [clip,hi]
  bound := by
    intro i hi
    have := (rollBound s _ _ p.bound).2 _ hi
    simp [clip,hi,unc]; grind
  good := by
    intro i hi
    rw [freq_map _ _ _ _ i,upFreq,if_neg (by omega),if_pos hi]
    · exact p.good i hi
    · intro a ha; have := (rollBound s _ _ p.bound).2 _ ha; unfold unc; grind
theorem lower_raise (p : Paint s) : lower (raise p)=p := by
  have h : capW (raise p)=up s p.f.length p.w := by
    funext i
    by_cases a : i ∈ s
    · simp [capW,raise,clip,a,cap_unc ((rollBound s _ _ p.bound).2 _ a)]
    · simp [capW,clip,a,upOff a,p.off _ a]
  refine Paint.ext ?_ rfl
  intro i hi
  change down s p.f.length (capW (raise p)) i = _
  rw [h,du]
theorem raise_lower (p : Paint s) : raise (lower p)=p := by
  refine Paint.ext ?_ rfl
  intro i hi
  simp [raise,lower,ud,clip,hi,capW,unc_cap (p.bound _ hi)]
theorem lower_zeros (p : Paint s) : (colored (lower p)).gaps=(colored p).gaps := by
  rw [gapsFreq,gapsFreq]; simp [lower,downFreq,capCount,unc]
theorem lower_echo {r : Spin s t} {p : Paint s} {q : Paint t} (h : Echo r p q) :
    Echo r (lower p) (lower q) := by
  refine ⟨h.1,?_⟩
  change Same r (down s p.f.length (capW p)) (down t q.f.length (capW q))
  rw [h.1]; apply downSame; intro i hi
  simp [capW,clip,hi,r.mem hi,h.2 _ hi,h.1]
def select (b : Bool) : Cho.Iso (Paint s) (Paint s) :=
  if b then .same _ else ⟨lower,raise,raise_lower,lower_raise⟩
theorem select_wt (p : Paint s) (b : Bool) : ((select b).f p).wt=p.wt := by
  cases b <;> rfl
theorem select_gaps (p : Paint s) (b : Bool) : (colored ((select b).f p)).gaps=(colored p).gaps := by
  cases b; exact lower_zeros p; rfl
theorem select_echo {r : Spin s t} {p : Paint s} {q : Paint t} (h : Echo r p q) (b : Bool) :
    Echo r ((select b).f p) ((select b).f q) := by
  cases b; exact lower_echo h; exact h
theorem select_des (p : Core m.dom) (b : Bool) (ed : Edge s i j) :
    ((select b).f (putC m p)).des i j=splice m b i j (p.val.des i j) := by
  have d : (lower (putC m p)).des i j =
      e (cap p.val.f.length (p.val.w j)) (cap p.val.f.length (p.val.w i)) := by
    simp only [Paint.des,lower,e,downDes ed,capW,clip,if_pos ed.1,if_pos ed.2.1,Function.comp_apply,putC]
  have u := (putC m p).bound i ed.1
  have v := (putC m p).bound j ed.2.1
  have he (k : Nat) : m.onSite k=true ↔ p.val.w k ≠ 0 :=
    ⟨fun a => p.property _ (m.mem.mpr a),fun a => m.mem.mp (by
      by_cases h : k ∈ m.dom; exact h; exact False.elim (a (p.val.off _ h)))⟩
  simp only [putC] at u v
  cases b
  · change (lower (putC m p)).des i j = _
    rw [d]; simp only [Paint.des,e,splice,he,bit,cap]; grind
  · change (putC m p).des i j = _
    simp only [Paint.des,e,splice,he,bit,putC]; grind
end
end Orbit
