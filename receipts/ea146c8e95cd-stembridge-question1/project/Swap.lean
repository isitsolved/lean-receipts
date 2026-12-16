import Switch
namespace Orbit
noncomputable section
set_option linter.unusedVariables false
open Classical
variable {s t : Board} {w v : Word} {x y z a : Nat}
def sw (a x : Nat) := if x=a then a+1 else if x=a+1 then a else x
@[simp] theorem sw2 (a x : Nat) : sw a (sw a x) = x := by unfold sw; grind
def partner (s : Board) (w : Word) (a i : Nat) :=
  if lock s w a i (forth s i) then forth s i
  else if lock s w a (back s i) i then back s i
  else mirror (free s w a) i
theorem lockPair (h : lock s w a x y) :
    partner s w a x=y ∧ partner s w a y=x := by
  have u := (forth_ok h.1.1).out h.1
  have v := (back_ok h.1.2.1).inp h.1
  have f : ¬lock s w a y (forth s y) := fun b => by have := b.2.1; have := h.2.2; omega
  simp only [partner,u,v,h,f,if_true,if_false,and_self]
theorem livePartner (h : live s w a x) :
    partner s w a x=mirror (free s w a) x := by
  simp [partner,h.2.2.1,h.2.2.2]
theorem partnerSpec (hx : x ∈ s) (w : Word) (a : Nat) :
    partner s w a x ∈ s ∧ partner s w a (partner s w a x) = x ∧
    bk s a w x = sw a (w (partner s w a x)) := by
  by_cases b : live s w a x
  · rw [livePartner b,livePartner (flip_live b),twice (lin s w a)]
    refine ⟨(flip_live b).1,rfl,?_⟩
    rw [bk,if_pos b]
    have := (flip_live b).2.1; unfold pair at this; unfold sw; grind
  rw [bk,if_neg b]
  by_cases c : ∃ y, lock s w a x y
  · obtain ⟨y,h⟩ := c
    rw [(lockPair h).1,(lockPair h).2,h.2.1,h.2.2]
    exact ⟨h.1.2.1,rfl,by simp [sw]⟩
  by_cases d : ∃ y, lock s w a y x
  · obtain ⟨y,h⟩ := d
    rw [(lockPair h).2,(lockPair h).1,h.2.2,h.2.1]
    exact ⟨h.1.1,rfl,by simp [sw]⟩
  have nx : ¬pair a (w x) := fun t =>
    b ⟨hx,t,fun j l => c ⟨_,l⟩,fun i l => d ⟨_,l⟩⟩
  have m : mirror (free s w a) x=x := by
    rcases mirCases (free s w a) x with p|⟨eq,_⟩
    · obtain ⟨l,r,k,j,f,g,c,d,e,u⟩ := p
      cases c.flip with
      | cons h => exact False.elim (b h.2.2)
      | nil =>
        cases d with
        | cons h => exact False.elim (b h.2.1)
        | nil => exact e.unique (lin s w a) (.nil _)
    · exact eq
  have eq : partner s w a x=x := by
    rw [partner,if_neg (fun l => c ⟨_,l⟩),if_neg (fun l => d ⟨_,l⟩),m]
  rw [eq,eq]; exact ⟨hx,rfl,by unfold pair at nx; unfold sw; grind⟩

def freq (s : Board) (w : Word) (a : Nat) := (s.l.map w).count a
theorem bkFreq (s : Board) (a : Nat) (w : Word) (k : Nat) :
    freq s (bk s a w) k = freq s w (sw a k) := by
  have perm : (s.l.map (partner s w a)).Perm s.l := by
    refine bijPerm (fun _ h => (partnerSpec h w a).1) ?_
      (fun i h => ⟨_,(partnerSpec h w a).1,(partnerSpec h w a).2.1⟩)
    intro i hi j hj eq
    rw [← (partnerSpec hi w a).2.1,eq,(partnerSpec hj w a).2.1]
  have hw (i : Nat) (hi : i ∈ s.l) : bk s a w i = ((sw a ∘ w) ∘ partner s w a) i :=
    (partnerSpec hi w a).2.2
  unfold freq
  rw [List.map_congr_left hw,← List.map_map,(perm.map _).count_eq,← List.map_map]
  induction s.l.map w with
  | nil => simp
  | cons i l ih =>
    have : sw a i = k ↔ i = sw a k := ⟨fun h => by rw [← h,sw2],fun h => by rw [h,sw2]⟩
    simp [List.count_cons,ih,this]

def Same (r : Spin s t) (w v : Word) := ∀ i ∈ s, v (r.f i)=w i
theorem bkSame {r : Spin s t} (h : Same r w v) (a : Nat) : Same r (bk s a w) (bk t a v) := by
  have l (i : Nat) (hi : i ∈ s) (j : Nat) (hj : j ∈ s) :
      lock t v a (r.f i) (r.f j) ↔ lock s w a i j := by
    simp only [lock,r.edge_iff hi hj,h _ hi,h _ hj]
  have k (i : Nat) (hi : i ∈ s) : live t v a (r.f i) ↔ live s w a i := by
    constructor
    · rintro ⟨_,p,c,d⟩
      exact ⟨hi,by rwa [← h _ hi],fun j b => c _ ((l _ hi _ b.1.2.1).mpr b),
        fun j b => d _ ((l _ b.1.1 _ hi).mpr b)⟩
    · rintro ⟨_,p,c,d⟩
      refine ⟨r.mem hi,by rwa [h _ hi],?_,?_⟩
      · intro j b
        obtain ⟨z,hz,rfl⟩ := r.pre b.1.2.1
        exact c _ ((l _ hi _ hz).mp b)
      · intro j b
        obtain ⟨z,hz,rfl⟩ := r.pre b.1.1
        exact d _ ((l _ hz _ hi).mp b)
  have f : Carries r (free s w a) (free t v a) :=
    ⟨lin _ _ _,lin _ _ _,by intro i hi j hj; simp only [free,r.edge_iff hi hj,k i hi,k j hj]⟩
  intro i hi
  simp only [bk,k i hi,f.natural hi,h _ (mirMem f.src hi),h _ hi]
end
end Orbit
