import CapMeet101

namespace CapVal101
open Lean.Grind Classical CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F α ω : Type} [Field F]
  {v : ω → Place F} {V S : List α} {a b c : α} {X : α → XYZ → F}
  {E G : List (Quad α)} {e : Quad α} {x y z r t : F} {s u : List (Quad α)}
  {k j J T H : Nat}

theorem Walk.extend (g : Walk X E a b x s) (h : Walk X E b c y u) :
    Walk X E a c (x*y) (s++u) := by
  induction g with
  | nil =>
    rw [show (1:F)*y=y by grind]
    exact h
  | @cons a b c' d r t z e s he hac hbc hrel _ ih =>
    rw [show (r*z)*y=r*(z*y) by grind]
    exact .cons he hac hbc hrel (ih h)

theorem Walk.monotone (sub : ∀ e ∈ G, e ∈ E) (g : Walk X G a b z s) : Walk X E a b z s := by
  induction g with
  | nil => exact .nil _
  | cons he hac hbc rel _ ih => exact .cons (sub _ he) hac hbc rel ih

theorem one_walk (he : e ∈ E) (hac : inner e a c) (hbc : inner e b c)
    (rel : ∀ i, X b i = r*X a i + t*X c i) : Walk X E a b r [e] := by
  have h := Walk.cons he hac hbc rel (Walk.nil b)
  rw [show r*1=r by grind] at h
  exact h

structure GeometryGraph (V : List α) (E : List (Quad α)) (X : α → XYZ → F) : Prop where
  points : DistinctPoints V X
  properE : ∀ e ∈ E, proper e
  vertices : ∀ e ∈ E, e.a ∈ V ∧ e.b ∈ V ∧ e.c ∈ V ∧ e.d ∈ V

theorem GeometryGraph.gain (g : GeometryGraph V E X) (he : e ∈ E) (hbc : inner e b c)
    (rel : ∀ i, X b i=r*X a i+t*X c i) : r ≠ 0 := by
  obtain ⟨hb,hc,hn⟩ := inner_data (g.properE _ he) (g.vertices _ he) hbc
  obtain ⟨i,j,h⟩ := g.points.distinct _ hb _ hc hn
  rw [gain_minor rel] at h
  grind

theorem GeometryGraph.reverse (g : GeometryGraph V E X) (walk : Walk X E a b z s) :
    z ≠ 0 ∧ Walk X E b a (1/z) s.reverse := by
  induction walk with
  | nil =>
    rw [show (1:F)/1=1 by grind]
    exact ⟨by grind,.nil _⟩
  | @cons a b c f r t z e s he hac hbc hrel _ ih =>
    obtain ⟨hz,hw⟩ := ih
    have hr := g.gain he hbc hrel
    have h' : ∀ i, X a i=(1/r)*X b i+(-t/r)*X c i := by
      intro i
      rw [hrel]
      grind
    refine ⟨by grind,?_⟩
    rw [List.reverse_cons,show 1/(r*z)=1/z*(1/r) by grind]
    exact hw.extend (one_walk he hbc hac h')

def Adjacent (X : α → XYZ → F) (E : List (Quad α)) (a b : α) :=
  ∃ e ∈ E, ∃ c, inner e a c ∧ inner e b c ∧ ∃ r t, ∀ i, X b i=r*X a i+t*X c i

def Reach (X : α → XYZ → F) (E : List (Quad α)) (a b : α) :=
  ∃ z s, Walk X E a b z s

theorem Adjacent.to_walk (h : Adjacent X E a b) : ∃ z e, Walk X E a b z [e] := by
  obtain ⟨e,he,c,hac,hbc,r,t,hr⟩ := h
  exact ⟨r,e,one_walk he hac hbc hr⟩

theorem Reach.refl (X : α → XYZ → F) (E : List (Quad α)) (a : α) : Reach X E a a :=
  ⟨1,[],.nil a⟩

theorem Reach.trans (h : Reach X E a b) (g : Reach X E b c) : Reach X E a c := by
  obtain ⟨_,_,hw⟩ := h
  obtain ⟨_,_,gw⟩ := g
  exact ⟨_,_,hw.extend gw⟩

theorem GeometryGraph.flip (g : GeometryGraph V E X) (h : Reach X E a b) : Reach X E b a := by
  obtain ⟨_,_,hw⟩ := h
  exact ⟨_,_,(g.reverse hw).2⟩

def geodesic (X : α → XYZ → F) (E : List (Quad α)) (a b : α) (k : Nat) :=
  (∃ z s, Walk X E a b z s ∧ s.length=k) ∧ ∀ z s, Walk X E a b z s → k ≤ s.length

theorem geodesic_exists (h : Reach X E a b) : ∃ k, geodesic X E a b k := by
  let p := fun k => ∃ z s, Walk X E a b z s ∧ s.length=k
  obtain ⟨z,s,hs⟩ := h
  obtain ⟨k,hk,hm⟩ := leastNat101 (p:=p) ⟨s.length,z,s,hs,rfl⟩
  exact ⟨k,hk,fun z' s' hw => hm _ ⟨z',s',hw,rfl⟩⟩

def steps (X : α → XYZ → F) (E : List (Quad α)) (a b : α) :=
  if h : Reach X E a b then Classical.choose (geodesic_exists h) else 0

theorem geodesic_steps (h : Reach X E a b) : geodesic X E a b (steps X E a b) := by
  rw [steps,dif_pos h]
  exact Classical.choose_spec (geodesic_exists h)

theorem geodesic_eq (h : geodesic X E a b k) : steps X E a b=k := by
  obtain ⟨z,s,hs,he⟩ := h.1
  have hg := geodesic_steps (X:=X) (E:=E) (a:=a) (b:=b) ⟨z,s,hs⟩
  obtain ⟨y,t,ht,he'⟩ := hg.1
  have := h.2 y t ht
  have := hg.2 z s hs
  omega

theorem geodesic_suffix (g : GeometryGraph V E X) (h : geodesic X E a b k)
    (hj : j<k) : ∃ c ∈ V, geodesic X E c b (j+1) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    obtain ⟨z,s,hw,he⟩ := h.1
    cases hw with
    | nil => simp at he
    | @cons a c u b r t z e s hm hac hcc rel walk =>
      have ha := (inner_data (g.properE _ hm) (g.vertices _ hm) hac).1
      by_cases hd : j=k
      · exact ⟨_,ha,hd.symm ▸ h⟩
      apply ih (a:=c) _ (by omega)
      refine ⟨⟨z,s,walk,by simpa using he⟩,?_⟩
      intro x t' wt
      have hh := h.2 _ _ (Walk.cons hm hac hcc rel wt)
      simpa using hh


theorem neighbor_steps (g : GeometryGraph V E X) (h : geodesic X E a b (k+1))
    (adj : Adjacent X E a c) :
    k ≤ steps X E c b ∧ steps X E c b ≤ k+2 := by
  obtain ⟨z,e,hw⟩ := adj.to_walk
  obtain ⟨y,s,hs,he⟩ := h.1
  have hc := (g.reverse hw).2.extend hs
  have hg := geodesic_steps (X:=X) (E:=E) (a:=c) (b:=b) ⟨_,_,hc⟩
  obtain ⟨w,t,ht,he'⟩ := hg.1
  have lo := h.2 _ _ (hw.extend ht)
  have hi := hg.2 _ _ hc
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil] at lo hi
  omega

theorem pop_filter {β : Type} (s : List β) (P : β → Prop) :
    pop s P = (s.filter fun a => decide (P a)).length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold pop at *
    by_cases hp : P a
    · simp [hp,ih,Nat.add_comm]
    · simp [hp,ih]

theorem three_levels (n k : Nat) :
    mass (List.range n) (fun j => tick (j ≤ k ∧ k ≤ j+2)) ≤ 3 := by
  change pop _ _ ≤ _
  rw [pop_filter]
  have h : ([k,k-1,k-2] : List Nat).length = 3 := rfl
  rw [←h]
  apply length_sub (List.nodup_range.filter _)
  intro j hj
  have hh : j ≤ k ∧ k ≤ j+2 := by simpa using (List.mem_filter.mp hj).2
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem geodesic_bound (g : GeometryGraph V E X)
    (degree : ∀ a ∈ V, V.length ≤ J*pop V (Adjacent X E a))
    (h : geodesic X E a b k) : k ≤ 3*J := by
  by_cases hk : k=0
  · omega
  have hv : 0<V.length := by
    obtain ⟨_,hm,_⟩ := geodesic_suffix g h (j:=0) (by omega)
    exact List.length_pos_of_mem hm
  let f := fun (j : Nat) (x : α) => tick (j ≤ steps X E x b ∧ steps X E x b ≤ j+2)
  have low : mass (List.range k) (fun _ => V.length) ≤
      mass (List.range k) (fun j => J*mass V (f j)) := by
    apply mass_mono
    intro j hj
    obtain ⟨c,hc,hd⟩ := geodesic_suffix g h (List.mem_range.mp hj)
    apply Nat.le_trans (degree c hc)
    apply Nat.mul_le_mul_left
    apply mass_mono
    intro x _
    by_cases hx : Adjacent X E c x
    · rw [tick_true hx]
      unfold f
      rw [tick_true (neighbor_steps g hd hx)]
      omega
    · rw [tick_false hx]
      omega
  have up : mass V (fun x => mass (List.range k) (fun j => f j x)) ≤ mass V (fun _ => 3) :=
    mass_mono fun x _ => three_levels k (steps X E x b)
  rw [mass_const,List.length_range,mass_mul,mass_comm] at low
  rw [mass_const] at up
  apply Nat.le_of_mul_le_mul_right _ hv
  exact Nat.le_trans low (Nat.le_trans (Nat.mul_le_mul_left J up) (by grind))


def origin (X : α → XYZ → F) (E : List (Quad α)) (a : α) :=
  Classical.choose (show ∃ b, Reach X E a b from ⟨a,Reach.refl X E a⟩)

theorem origin_reach (X : α → XYZ → F) (E : List (Quad α)) (a : α) :
    Reach X E a (origin X E a) :=
  Classical.choose_spec (show ∃ b, Reach X E a b from ⟨a,Reach.refl X E a⟩)

theorem origin_same (g : GeometryGraph V E X) (h : Reach X E a b) :
    origin X E a=origin X E b := by
  have heq : Reach X E a = Reach X E b :=
    funext fun _ => propext ⟨fun h' => (g.flip h).trans h',fun h' => h.trans h'⟩
  have choose_eq (P Q : α → Prop) (hp : ∃ x, P x) (hq : ∃ x, Q x) (he : P=Q) :
      Classical.choose hp = Classical.choose hq := by
    subst Q; rfl
  exact choose_eq _ _ _ _ heq

theorem gauge_walks (g : GeometryGraph V E X)
    (degree : ∀ a ∈ V, V.length ≤ J*pop V (Adjacent X E a)) :
    ∃ σ : α → F, (∀ a, σ a ≠ 0) ∧
      ∀ a, ∃ s, Walk X E (origin X E a) a (σ a) s ∧ s.length ≤ 3*J := by
  have h : ∀ a, ∃ z, ∃ s, Walk X E (origin X E a) a z s ∧ s.length ≤ 3*J := by
    intro a
    have ge := geodesic_steps (g.flip (origin_reach X E a))
    obtain ⟨z,s,hw,hs⟩ := ge.1
    exact ⟨z,s,hw,hs.symm ▸ geodesic_bound g degree ge⟩
  refine ⟨fun a => Classical.choose (h a),?_,fun a => Classical.choose_spec (h a)⟩
  intro a
  obtain ⟨s,hw,_⟩ := Classical.choose_spec (h a)
  exact (g.reverse hw).1

def SmallGains (d : Divisors v) (X : α → XYZ → F) (E : List (Quad α)) (σ : α → F)
    (H : Nat) :=
  ∀ e ∈ E, ∀ a b c, inner e a c → inner e b c →
    ∀ r t : F, (∀ j, X b j = r*X a j + t*X c j) → scalarHeight d (r*σ a/σ b) ≤ H

/-- Starting just with survivor degree and upper bounds on the full-model
edge ranges, obtain one simultaneous gauge. Arcs may repeat. No condition
on the divisor of an individual representative is used. -/
theorem bounded_gauge (d : Divisors v) (g : GeometryGraph V E X)
    (sub : ∀ e ∈ G, e ∈ E)
    (g' : GeometryGraph S G X)
    (degree : ∀ a ∈ S, S.length ≤ J*pop S (Adjacent X G a))
    (ht : ∀ e ∈ G, rangeCost (chosen d V X) (distance X v) e ≤ T) :
    ∃ σ : α → F, (∀ a, σ a ≠ 0) ∧ SmallGains d X G σ ((6*J+1)*T) := by
  obtain ⟨σ,hn,hw⟩ := gauge_walks g' degree
  refine ⟨σ,hn,?_⟩
  intro e he a b c hac hbc r t hrel
  have hstep := one_walk he hac hbc hrel
  have ho := origin_same g' (a:=a) (b:=b) ⟨_,_,hstep⟩
  obtain ⟨s,hs,ls⟩ := hw a
  obtain ⟨u,hu,lu⟩ := hw b
  rw [←ho] at hu
  have cy := (hs.extend hstep).extend (g'.reverse hu).2
  have heq : σ a*r*(1/σ b) = r*σ a/σ b := by have := hn b; grind
  rw [heq] at cy
  have hh := full_walk_bound d g.points
    (H:=mass V (pointHeight d V X)) (fun _ hm => mass_elem hm _) g.properE g.vertices
      (cy.monotone sub) T (fun e' he' => ht e' (walk_subset cy e' he'))
  apply Nat.le_trans hh
  apply Nat.mul_le_mul_right
  simp only [List.length_append,List.length_reverse,List.length_cons,List.length_nil]
  omega


def attends (e : Quad α) (a : α) := a=e.a ∨ a=e.b ∨ a=e.c ∨ a=e.d

def CollinearRows (X : α → XYZ → F) (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ z, attends e z → ∃ r t : F, ∀ i, X z i=r*X e.a i+t*X e.b i

theorem inner_attends (h : inner e a b) : attends e a ∧ attends e b := by
  simp [inner,edges] at h
  unfold attends
  grind

theorem inner_of_attends (ha : attends e a) (hb : attends e b) (hn : a ≠ b) :
    inner e a b := by
  unfold attends at ha hb
  simp [inner,edges]
  grind

theorem collinear_span (g : GeometryGraph V E X) (h : CollinearRows X E)
    (he : e ∈ E) (hac : inner e a c) (hb : attends e b) :
    ∃ r t, ∀ i, X b i = r*X a i+t*X c i := by
  obtain ⟨ha,hc,hne⟩ := inner_data (g.properE _ he) (g.vertices _ he) hac
  obtain ⟨p,q,hpq⟩ := g.points.distinct _ ha _ hc hne
  obtain ⟨u,w,ha'⟩ := h _ he a (inner_attends hac).1
  obtain ⟨x,y,hc'⟩ := h _ he c (inner_attends hac).2
  obtain ⟨k,l,hb'⟩ := h _ he b hb
  have hd : u*y-w*x ≠ 0 := by
    have hw : wedge (X a) (X c) p q=(u*y-w*x)*wedge (X e.a) (X e.b) p q := by
      unfold wedge
      rw [ha',ha',hc',hc']
      grind
    rw [hw] at hpq
    grind
  refine ⟨(k*y-l*x)/(u*y-w*x),(u*l-w*k)/(u*y-w*x),?_⟩
  intro i
  rw [hb',ha',hc']
  grind

theorem inner_adjacent (g : GeometryGraph V E X) (h : CollinearRows X E)
    (he : e ∈ E) (hab : inner e a b) : Adjacent X E a b := by
  obtain ⟨ha,hb⟩ := inner_attends hab
  have hp := g.properE _ he
  have hex : ∃ c, attends e c ∧ a ≠ c ∧ b ≠ c := by
    by_cases h₁ : a ≠ e.a ∧ b ≠ e.a
    · exact ⟨_,Or.inl rfl,h₁⟩
    by_cases h₂ : a ≠ e.b ∧ b ≠ e.b
    · exact ⟨_,Or.inr (Or.inl rfl),h₂⟩
    exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),by simp [proper] at hp; grind⟩
  obtain ⟨c,hc,hn,hn'⟩ := hex
  have hac := inner_of_attends ha hc hn
  exact ⟨e,he,c,hac,inner_of_attends hb hc hn',collinear_span g h he hac hb⟩

def UniquePairs (E : List (Quad α)) :=
  ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f

theorem directed_pop (nd : E.Nodup) (h : UniquePairs E) (a b : α) :
    pop E (fun e => (a,b) ∈ edges e) ≤ 1 := by
  rw [pop_filter]
  by_cases hex : ∃ e ∈ E, (a,b) ∈ edges e
  · obtain ⟨e,he,hp⟩ := hex
    apply length_sub (t:=[e]) (nd.filter _)
    intro f hf
    have hm := List.mem_filter.mp hf
    have hp' : (a,b) ∈ edges f := by simpa using hm.2
    exact List.mem_singleton.mpr (h f hm.1 e he _ hp' hp)
  · apply Nat.le_trans (m:=0) _ (by decide)
    apply length_sub (t:=[]) (nd.filter _)
    intro e he
    have hm := List.mem_filter.mp he
    exact False.elim (hex ⟨e,hm.1,by simpa using hm.2⟩)

theorem inner_pop (nd : E.Nodup) (h : UniquePairs E)
    (g : GeometryGraph V E X) (hc : CollinearRows X E) (a b : α) :
    pop E (fun e => inner e a b) ≤ 2*tick (Adjacent X E a b) := by
  by_cases hx : Adjacent X E a b
  · rw [tick_true hx]
    have hp := Nat.add_le_add (directed_pop nd h a b) (directed_pop nd h b a)
    unfold pop at *
    rw [←mass_add] at hp
    apply Nat.le_trans _ hp
    apply mass_mono
    intro e _
    by_cases hm : inner e a b
    · rw [tick_true hm]
      rcases hm with hm|hm
      · rw [tick_true hm]; omega
      · rw [tick_true hm]; omega
    · rw [tick_false hm]; omega
  · unfold pop
    have hz : ∀ e ∈ E, tick (inner e a b) = 0 :=
      fun e he => tick_false (fun hm => hx (inner_adjacent g hc he hm))
    rw [mass_zero hz]; omega

theorem inner_pair_lower (g : GeometryGraph V E X) (he : e ∈ E) (a : α) :
    2*tick (attends e a) ≤ pop V (inner e a) := by
  by_cases hx : attends e a
  · rw [tick_true hx]
    have hp := g.properE _ he
    have hv := g.vertices _ he
    simp [proper] at hp
    have hh : ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ inner e a x ∧ inner e a y := by
      rcases hx with rfl|rfl|rfl|rfl
      · exact ⟨e.b,hv.2.1,e.c,hv.2.2.1,by simp [inner,edges]; grind⟩
      · exact ⟨e.a,hv.1,e.c,hv.2.2.1,by simp [inner,edges]; grind⟩
      · exact ⟨e.a,hv.1,e.b,hv.2.1,by simp [inner,edges]; grind⟩
      · exact ⟨e.a,hv.1,e.b,hv.2.1,by simp [inner,edges]; grind⟩
    obtain ⟨x,hx,y,hy,hn,h₁,h₂⟩ := hh
    have hd : [x,y].Nodup := by simp [hn]
    have hm := mass_subset (t:=V) hd (fun z h => by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl|rfl <;> assumption) (fun z => tick (inner e a z))
    simp only [mass_cons,mass_nil,tick_true h₁,tick_true h₂] at hm
    exact hm
  · rw [tick_false hx]; omega

def Degree (V : List α) (E : List (Quad α)) (J : Nat) :=
  ∀ a ∈ V, V.length ≤ J*pop E (fun e => attends e a)

theorem marked_degree (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nd : E.Nodup) (h : UniquePairs E) (degree : Degree V E J) :
    ∀ a ∈ V, V.length ≤ J*pop V (Adjacent X E a) := by
  intro a ha
  apply Nat.le_trans (degree _ ha)
  apply Nat.mul_le_mul_left
  have low := mass_mono (s:=E) (fun e he => inner_pair_lower g he a)
  have up := mass_mono (s:=V) (fun b _ => inner_pop nd h g hc a b)
  unfold pop at *
  rw [mass_mul,mass_comm] at low
  rw [mass_mul] at up
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans low up) (by decide : 0<2)


def aggregate (d : Divisors v) (V : List α) (X : α → XYZ → F) (E : List (Quad α)) :=
  totalCost .six (chosen d V X) (distance X v) E

theorem count_cut {β : Type} (l : List β) (nd : l.Nodup)
    (hl : 0<l.length) (f : β → Nat) (K : Nat) :
    ∃ T : Nat, ∃ B : List β, B.Sublist l ∧ K*B.length ≤ l.length ∧ l.length*T ≤ K*mass l f ∧
      ∀ e ∈ l, e ∉ B → f e ≤ T := by
  let T := K*mass l f / l.length
  let B := l.filter (fun e => decide (T < f e))
  have sub : B.Sublist l := List.filter_sublist
  have h₁ : B.length*(T+1) ≤ mass l f := by
    rw [←mass_const]
    apply Nat.le_trans _ (mass_subset (nd.sublist sub) (fun _ hm => sub.subset hm) f)
    apply mass_mono
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  refine ⟨T,B,sub,?_,Nat.mul_div_le _ _,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos T)
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left K h₁) (Nat.le_of_lt (Nat.lt_mul_div_succ _ hl))
  · intro e he hn
    exact Nat.le_of_not_gt fun h => hn (List.mem_filter.mpr ⟨he,decide_eq_true h⟩)

theorem marked_cut (d : Divisors v) (V : List α) (X : α → XYZ → F) (nd : E.Nodup)
    (hl : 0<E.length) (K : Nat) :
    ∃ T : Nat, ∃ B : List (Quad α), B.Sublist E ∧ K*B.length ≤ E.length ∧ E.length*T ≤ K*aggregate d V X E ∧
      ∀ e ∈ E, e ∉ B → rangeCost (chosen d V X) (distance X v) e ≤ T := by
  unfold aggregate totalCost
  rw [mass_comm]
  exact count_cut E nd hl _ K

/-- Form the actual correction gauge on a list G remaining after a
permitted deletion and pruning, with no distance or paths supplied. -/
theorem marked_gauge (d : Divisors v) (g : GeometryGraph V E X) (hc : CollinearRows X E)
    (nd : E.Nodup) (uq : UniquePairs E) (sub : G.Sublist E) (hs : ∀ i ∈ S, i ∈ V)
    (hv : ∀ e ∈ G, e.a ∈ S ∧ e.b ∈ S ∧ e.c ∈ S ∧ e.d ∈ S)
    (degree : Degree S G J)
    (ht : ∀ e ∈ G, rangeCost (chosen d V X) (distance X v) e ≤ T) :
    ∃ σ : α → F, (∀ a, σ a ≠ 0) ∧ SmallGains d X G σ ((6*J+1)*T) := by
  have u : DistinctPoints S X :=
    ⟨fun i hi => g.points.nz i (hs i hi),
     fun i hi j hj => g.points.distinct i (hs i hi) j (hs j hj)⟩
  have g' : GeometryGraph S G X := ⟨u,fun _ he => g.properE _ (sub.subset he),hv⟩
  have col : CollinearRows X G := fun _ he => hc _ (sub.subset he)
  have uq' : UniquePairs G := fun _ he _ hf => uq _ (sub.subset he) _ (sub.subset hf)
  exact bounded_gauge d g (fun _ he => sub.subset he) g'
    (marked_degree g' col (nd.sublist sub) uq' degree) ht


end
end CapVal101
#print axioms CapVal101.geodesic_bound
#print axioms CapVal101.bounded_gauge
#print axioms CapVal101.marked_cut
#print axioms CapVal101.marked_gauge
