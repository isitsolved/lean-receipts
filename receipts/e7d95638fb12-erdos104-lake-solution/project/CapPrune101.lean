import CapAnchorRank101

/- Static pruning of dense marked configurations: isolate overloaded labels
in one cut, control both mark loss and surviving degree, and construct the
actual nondegenerate old lines needed for reinsertion. -/

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α β : Type} [Field F]
  {V S W : List α} {a b c : α} {X : α → XYZ → F}
  {E G Z : List (Quad α)} {e f : Quad α} {m k r n u : Nat}

/-- Different original marks must belong to different projective lines.
It suffices that some vertex of each first mark be off the second. -/
def ApartRows (X : α → XYZ → F) (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ a, attends e a ∧ orient3 (X a) (X f.a) (X f.b) ≠ 0

structure FrameGraph (V : List α) (E : List (Quad α)) (X : α → XYZ → F) : Prop where
  g : GeometryGraph V E X
  col : CollinearRows X E
  nv : V.Nodup
  nd : E.Nodup
  uq : UniquePairs E
  apart : ApartRows X E

def minDeg (V : List α) (E : List (Quad α)) (r : Nat) :=
  ∀ a ∈ V, r ≤ pop E (fun e => attends e a)

theorem FrameGraph.restrict (h : FrameGraph V E X) (hs : S.Sublist V)
    (hg : G.Sublist E) (hv : ∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S) :
    FrameGraph S G X := by
  have u : DistinctPoints S X :=
    ⟨fun i hi => h.g.points.nz i (hs.subset hi),
     fun i hi j hj => h.g.points.distinct i (hs.subset hi) j (hs.subset hj)⟩
  exact ⟨⟨u,fun _ he => h.g.properE _ (hg.subset he),hv⟩,
    fun _ he => h.col _ (hg.subset he),h.nv.sublist hs,h.nd.sublist hg,
    fun _ he _ hf => h.uq _ (hg.subset he) _ (hg.subset hf),
    fun _ he _ hf => h.apart _ (hg.subset he) _ (hg.subset hf)⟩

theorem incident_mem (h : FrameGraph V E X) (he : e ∈ E) (ha : attends e a) : a ∈ V := by
  have hv := h.g.vertices _ he
  rcases ha with rfl|rfl|rfl|rfl <;> simp [hv]

theorem heavy_trim (h : FrameGraph V E X) (r : Nat) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ minDeg S G r ∧ E.length ≤ G.length + r * V.length := by
  induction hv : V.length using Nat.strongRecOn generalizing V E with
  | ind n ih =>
    by_cases hdeg : minDeg V E r
    · exact ⟨V,E,List.Sublist.refl _,List.Sublist.refl _,h,hdeg,by omega⟩
    have hex : ∃ a ∈ V, pop E (fun e => attends e a) < r := by
      apply Classical.byContradiction; intro hx
      exact hdeg (fun a ha => Nat.le_of_not_gt fun hl => hx ⟨a,ha,hl⟩)
    obtain ⟨a,ha,hl⟩ := hex
    let S := V.erase a
    let G := E.filter (fun e => decide (¬ attends e a))
    have hs : S.Sublist V := List.erase_sublist
    have hg : G.Sublist E := List.filter_sublist
    have hr : FrameGraph S G X := by
      apply h.restrict hs hg
      intro e he
      obtain ⟨he',hh⟩ := List.mem_filter.mp he
      have hne : ¬ attends e a := of_decide_eq_true hh
      have := h.g.vertices _ he'
      simp only [S,h.nv.mem_erase_iff]
      unfold attends at hne
      grind
    have len : S.length+1=n := by
      have := List.length_pos_of_mem ha
      rw [show S=V.erase a from rfl,List.length_erase_of_mem ha]
      omega
    obtain ⟨U,H,hU,hH,hh,hd,hbound⟩ := ih S.length (by omega) hr rfl
    refine ⟨U,H,hU.trans hs,hH.trans hg,hh,hd,?_⟩
    have hcost : pop E (fun e => attends e a)+G.length=E.length :=
      pop_complement E (fun e => attends e a)
    rw [←len,Nat.mul_succ]
    omega


theorem tick_le (P : Prop) : tick P ≤ 1 := by unfold tick; split <;> omega

theorem incident_upper (h : FrameGraph V E X) (a : α) :
    pop E (fun e => attends e a) ≤ V.length := by
  have low := mass_mono (s:=E) (fun e he => inner_pair_lower h.g he a)
  have up := mass_mono (s:=V) (fun b _ => Nat.le_trans (inner_pop h.nd h.uq h.g h.col a b)
    (Nat.mul_le_mul_left 2 (tick_le _)))
  unfold pop at *
  rw [mass_mul,mass_comm] at low
  rw [mass_const] at up
  dsimp only at *
  omega

theorem count_marks (h : FrameGraph V E X) : E.length ≤ V.length*V.length := by
  have hi := mass_mono (s:=V) (fun a _ => incident_upper h a)
  have lo : mass E (fun _ => 1) ≤ mass E (fun e => pop V (attends e)) := by
    apply mass_mono
    intro e he
    have h₁ : attends e e.a := Or.inl rfl
    rw [←tick_true h₁]
    exact mass_elem (h.g.vertices e he).1 (fun b => tick (attends e b))
  unfold pop at *
  rw [mass_comm,mass_const] at hi
  rw [mass_const,Nat.mul_one] at lo
  exact Nat.le_trans lo hi

theorem incident_four (nv : W.Nodup) (e : Quad α) : pop W (attends e) ≤ 4 := by
  rw [pop_filter]
  apply length_sub (t:=[e.a,e.b,e.c,e.d]) (nv.filter _)
  intro a ha
  have h : attends e a := of_decide_eq_true (List.mem_filter.mp ha).2
  simpa [attends] using h

theorem overloaded_few (nv : W.Nodup) (h : ∀ a ∈ W, u ≤ pop Z (fun e => attends e a)) :
    W.length*u ≤ 4*Z.length := by
  have low := mass_mono (s:=W) h
  have up := mass_mono (s:=Z) (fun e _ => incident_four nv e)
  unfold pop at *
  rw [mass_const,mass_comm] at low
  rw [mass_const,Nat.mul_comm] at up
  exact Nat.le_trans low up

theorem bad_neighbors (h : FrameGraph V E X) (W : List α) (a : α) :
    pop E (fun e => ∃ b ∈ W, inner e a b) ≤ 2*W.length := by
  have lo : pop E (fun e => ∃ b ∈ W, inner e a b) ≤ mass E (fun e => pop W (inner e a)) := by
    apply mass_mono
    intro e _
    by_cases hp : ∃ b ∈ W, inner e a b
    · rw [tick_true hp]
      obtain ⟨b,hb,hin⟩ := hp
      rw [←tick_true hin]
      exact mass_elem hb (fun c => tick (inner e a c))
    · rw [tick_false hp]; omega
  have up := mass_mono (s:=W) (fun b _ => Nat.le_trans (inner_pop h.nd h.uq h.g h.col a b)
    (Nat.mul_le_mul_left 2 (tick_le _)))
  unfold pop at *
  rw [mass_comm E W] at lo
  rw [mass_const] at up
  dsimp only at *
  omega

theorem two_witnesses {l : List β} {P : β → Prop} (nd : l.Nodup)
    (hp : 2 ≤ pop l P) : ∃ e ∈ l, ∃ f ∈ l, e ≠ f ∧ P e ∧ P f := by
  rw [pop_filter] at hp
  let t := l.filter (fun e => decide (P e))
  have hh : ∀ e ∈ t, e ∈ l ∧ P e := by
    intro e he
    obtain ⟨he',hu⟩ := List.mem_filter.mp he
    exact ⟨he',of_decide_eq_true hu⟩
  have hn : t.Nodup := nd.filter _
  have hl : 2 ≤ t.length := hp
  clear hp
  generalize t = t' at hh hn hl
  match t' with
  | [] | [_] => simp at hl
  | e::f::_ =>
    have h₁ := hh e (by simp)
    have h₂ := hh f (by simp)
    exact ⟨e,h₁.1,f,h₂.1,fun he => (List.nodup_cons.mp hn).1 (by simp [he]),h₁.2,h₂.2⟩


/-- For every removed vertex, find genuinely different old lines with
all their other labels retained. They need not be uncut rows. -/
theorem two_good_lines (h : FrameGraph V E X) (W : List α) (a : α)
    (hm : 2*W.length+2 ≤ pop E (fun e => attends e a)) :
    ∃ e ∈ E, ∃ f ∈ E, e ≠ f ∧
      (attends e a ∧ ¬ ∃ b ∈ W, inner e a b) ∧
      (attends f a ∧ ¬ ∃ b ∈ W, inner f a b) := by
  let P := fun e : Quad α => ∃ b ∈ W, inner e a b
  let Good := fun e : Quad α => attends e a ∧ ¬ P e
  have hl : pop E (fun e => attends e a) ≤ pop E Good + pop E P := by
    unfold pop
    rw [←mass_add]
    apply mass_mono
    intro e _
    by_cases he : attends e a
    · by_cases hp : P e
      · rw [tick_true he,tick_true hp]; omega
      · rw [tick_true he,tick_true (show Good e from ⟨he,hp⟩)]; omega
    · rw [tick_false he]; omega
  have hup : pop E P ≤ 2*W.length := bad_neighbors h W a
  exact two_witnesses (P:=Good) h.nd (by omega)

theorem span_orient_zero {A B C : XYZ → F} {r t : F}
    (hr : ∀ i, A i = r*B i + t*C i) : orient3 A B C = 0 := by
  unfold orient3 wedge
  simp only [hr]
  grind

theorem orient_change_right {A B C D Y : XYZ → F} {r t p q : F}
    (h₁ : ∀ i, D i = r*B i+t*C i) (h₂ : ∀ i, Y i = p*B i+q*C i) :
    orient3 A D Y = (r*q-t*p)*orient3 A B C := by
  unfold orient3 wedge
  simp only [h₁,h₂]
  grind

theorem off_survivor (h : FrameGraph V E X) (he : e ∈ E) (hf : f ∈ E)
    (hne : e ≠ f) (ha : attends f a) {i j : α} (hij : inner f i j) :
    ∃ b, attends e b ∧ a ≠ b ∧ orient3 (X b) (X i) (X j) ≠ 0 := by
  obtain ⟨b,hb,hn⟩ := h.apart _ he _ hf hne
  have h₁ : a ≠ b := by
    intro hab
    obtain ⟨_,_,hzero⟩ := h.col _ hf _ ha
    subst b
    exact hn (span_orient_zero hzero)
  obtain ⟨r,t,hD⟩ := collinear_span h.g h.col hf hij (Or.inl rfl)
  obtain ⟨p,q,hY⟩ := collinear_span h.g h.col hf hij (Or.inr (Or.inl rfl))
  refine ⟨b,hb,h₁,?_⟩
  intro hz
  rw [orient_change_right hD hY,hz] at hn
  grind

theorem pick_third (hp : proper e) (a b : α) :
    ∃ c, attends e c ∧ a ≠ c ∧ b ≠ c := by
  by_cases h₁ : a ≠ e.a ∧ b ≠ e.a
  · exact ⟨_,Or.inl rfl,h₁⟩
  by_cases h₂ : a ≠ e.b ∧ b ≠ e.b
  · exact ⟨_,Or.inr (Or.inl rfl),h₂⟩
  exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by simp [proper] at hp; grind⟩

theorem back_from_rows (h : FrameGraph V E X)
    (hpart : ∀ x ∈ V, x ∉ W → x ∈ S)
    (hdeg : minDeg V E r) (hl : 2*W.length+2 ≤ r) :
    Backed V S E X := by
  intro x hx _
  obtain ⟨e,he,f,hf,hne,⟨hex,hegood⟩,⟨hfx,hfgood⟩⟩ :=
    two_good_lines h W x (Nat.le_trans hl (hdeg x hx))
  obtain ⟨i,hi,hxi,_⟩ := pick_third (h.g.properE _ hf) x x
  obtain ⟨j,hj,hxj,hij⟩ := pick_third (h.g.properE _ hf) x i
  have hij' := inner_of_attends hi hj hij
  obtain ⟨a,ha,hxa,hoff⟩ := off_survivor h he hf hne hfx hij'
  obtain ⟨b,hb,hxb,hab⟩ := pick_third (h.g.properE _ he) x a
  have hab' := inner_of_attends ha hb hab
  have mem (g : Quad α) (hg : g ∈ E) (hxa' : attends g x)
      (good : ¬∃ y ∈ W, inner g x y) (z : α) (hz : attends g z) (hn : x ≠ z) : z ∈ S :=
    hpart _ (incident_mem h hg hz) (fun hw => good ⟨z,hw,inner_of_attends hxa' hz hn⟩)
  obtain ⟨r,t,hrel⟩ := collinear_span h.g h.col he hab' hex
  have ht : t≠0 := by
    obtain ⟨p,q,hpq⟩ := h.g.points.distinct x hx a (incident_mem h he ha) hxa
    unfold wedge at hpq
    rw [hrel,hrel] at hpq
    grind
  exact ⟨a,mem _ he hex hegood _ ha hxa,b,mem _ he hex hegood _ hb hxb,
    i,mem _ hf hfx hfgood _ hi hxi,j,mem _ hf hfx hfgood _ hj hxj,
    ⟨e,he,hab',inner_of_attends hex hb hxb,r,t,ht,hrel⟩,
    ⟨f,hf,hij',inner_of_attends hfx hj hxj,collinear_span h.g h.col hf hij' hfx⟩,hoff⟩


def keepMark (W : List α) (Z : List (Quad α)) (e : Quad α) :=
  e ∉ Z ∧ ∀ a ∈ W, ¬ attends e a

def prune (E : List (Quad α)) (W : List α) (Z : List (Quad α)) :=
  E.filter (fun e => decide (keepMark W Z e))

theorem mem_prune {W : List α} : e ∈ prune E W Z ↔ e ∈ E ∧ keepMark W Z e := by
  simp [prune]

theorem mass_filter101 {s : List β} (P : β → Prop) (f : β → Nat) :
    mass (s.filter (fun x => decide (P x))) f =
      mass s (fun x => tick (P x) * f x) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : P a <;> simp [h,ih]

theorem count_in101 {s z : List β} (nd : s.Nodup) (f : β → Nat) :
    mass s (fun x => tick (x ∈ z)*f x) ≤ mass z f := by
  rw [←mass_filter101]
  apply mass_subset (nd.filter _)
  intro a ha
  simpa using (List.mem_filter.mp ha).2

theorem prune_local (h : FrameGraph V E X) (Z : List (Quad α)) (ha : a ∉ W) :
    pop E (fun e => attends e a) ≤ pop (prune E W Z) (fun e => attends e a) +
      pop Z (fun e => attends e a) + 2*W.length := by
  have hx := bad_neighbors h W a
  unfold pop at *
  apply Nat.le_trans _ (Nat.add_le_add
    (Nat.add_le_add (Nat.le_refl _) (count_in101 h.nd _)) hx)
  unfold prune
  rw [mass_filter101,←mass_add,←mass_add]
  apply mass_mono
  intro e _
  by_cases hm : attends e a
  · rw [tick_true hm]
    by_cases hk : keepMark W Z e
    · rw [tick_true hk]; omega
    by_cases he : e ∈ Z
    · rw [tick_true he]; omega
    have hh : ∃ b ∈ W, inner e a b := by
      apply Classical.byContradiction; intro hn
      exact hk ⟨he,fun b hb hu => hn ⟨b,hb,inner_of_attends hm hu (fun e => ha (e ▸ hb))⟩⟩
    rw [tick_true hh]; omega
  · rw [tick_false hm]; omega

theorem prune_total (h : FrameGraph V E X) (Z : List (Quad α)) (W : List α) :
    E.length ≤ (prune E W Z).length + Z.length + W.length*V.length := by
  have hx : mass E (fun e => pop W (attends e)) ≤ W.length*V.length := by
    unfold pop
    rw [mass_comm,←mass_const]
    exact mass_mono fun a _ => incident_upper h a
  have hz := count_in101 (z:=Z) h.nd (fun _ => 1)
  rw [mass_const,Nat.mul_one] at hz
  apply Nat.le_trans _ (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hz) hx)
  unfold prune
  rw [← Nat.mul_one E.length,←mass_const,← pop_filter]
  unfold pop
  rw [←mass_add,←mass_add]
  apply mass_mono
  intro e _
  by_cases hk : keepMark W Z e
  · rw [tick_true hk]; omega
  by_cases he : e ∈ Z
  · rw [tick_true he]; omega
  have hex : ∃ b ∈ W, attends e b := by
    apply Classical.byContradiction; intro hn
    exact hk ⟨he,fun b hb hu => hn ⟨b,hb,hu⟩⟩
  obtain ⟨b,hb,hu⟩ := hex
  have hpos := mass_elem hb (fun x => tick (attends e x))
  rw [tick_true hu] at hpos
  omega


/-- Remove the overloaded vertices in one simultaneous cut. No iterative
cascade is needed. Every survivor loses at most 2u incident old marks,
and every omitted vertex has two old independent witnesses. -/
theorem static_pruning (h : FrameGraph V E X) (hv : V.length ≤ n)
    (hu : 0<u) (hun : u≤n) (deg : minDeg V E (r+2*u)) (hr : 2≤r)
    (hz : 16*Z.length ≤ u*u) :
    ∃ S : List α, ∃ G : List (Quad α), S.Sublist V ∧ G.Sublist E ∧
      FrameGraph S G X ∧ minDeg S G r ∧ Backed V S E X ∧
      (∀ e ∈ G, e ∉ Z) ∧ E.length ≤ G.length+n*u := by
  let Heavy := fun a => u ≤ pop Z (fun e => attends e a)
  let W := V.filter (fun a => decide (Heavy a))
  let S := V.filter (fun a => decide (¬ Heavy a))
  let G := prune E W Z
  have hw (i : α) : i ∈ W ↔ i ∈ V ∧ Heavy i := by simp [W]
  have hs (i : α) : i ∈ S ↔ i ∈ V ∧ ¬Heavy i := by simp [S]
  have hmg : G.Sublist E := List.filter_sublist
  have hms : S.Sublist V := List.filter_sublist
  have part (i : α) (hi : i ∈ V) (hn : i ∉ W) : i ∈ S :=
    (hs i).mpr ⟨hi,fun hh => hn ((hw i).mpr ⟨hi,hh⟩)⟩
  have hu₁ : W.length*u ≤ 4*Z.length :=
    overloaded_few (h.nv.filter _) (fun _ ha => ((hw _).mp ha).2)
  have hwu : 4*W.length ≤ u := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [Nat.mul_assoc]
    omega
  have mem (e : Quad α) (he : e ∈ G) (a : α) (ha : attends e a) : a ∈ S := by
    obtain ⟨he',_,hkeep⟩ := mem_prune.mp he
    exact part a (incident_mem h he' ha) (fun hmem => hkeep _ hmem ha)
  have hg : FrameGraph S G X :=
    h.restrict hms hmg (fun e he =>
      ⟨mem _ he _ (Or.inl rfl),mem _ he _ (Or.inr (Or.inl rfl)),
       mem _ he _ (Or.inr (Or.inr (Or.inl rfl))),mem _ he _ (Or.inr (Or.inr (Or.inr rfl)))⟩)
  refine ⟨S,G,hms,hmg,hg,?_,back_from_rows h part deg (by omega),
    fun _ he => (mem_prune.mp he).2.1,?_⟩
  · intro a ha
    obtain ⟨hav,hnt⟩ := (hs _).mp ha
    have han : a ∉ W := fun h' => hnt ((hw a).mp h').2
    have h₀ := prune_local h Z han
    have h₁ := deg _ hav
    unfold Heavy at hnt
    unfold G
    omega
  · have hz' := Nat.mul_le_mul_left u hun
    have hwt := Nat.mul_le_mul_right n hwu
    rw [Nat.mul_assoc] at hwt
    have hw' := Nat.mul_le_mul_left W.length hv
    have ht := prune_total h Z W
    rw [Nat.mul_comm n u]
    unfold G
    omega

end
end CapVal101
#print axioms CapVal101.heavy_trim
#print axioms CapVal101.back_from_rows
#print axioms CapVal101.static_pruning
