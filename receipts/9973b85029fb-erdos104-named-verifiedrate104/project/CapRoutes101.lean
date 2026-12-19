import CapCrossLimit101
/-!
# Two crossing hazards defined before choosing a component

Only globally *connected* pairs can be charged to a missing local route.
This makes the bad-event estimate valid for every chosen component at
once, without selecting a component measurably or averaging over them.
-/
namespace CapRoutes101
open CapSquare101 CapBits101 CapRef101 CapCrossLimit101
noncomputable section
open Classical
variable {ν ω:Code} {M N:Ref→Prop}
  {a b c r p:Ref} {m n K:ℕ} {z t:Site}

inductive Route (ν:Code) (M:Ref→Prop) : Ref→Ref→Prop where
  | stay {a b:Ref} : same ν a b → Route ν M a b
  | step {a b p:Ref} : M p → owns ν a p → owns ν b p → Route ν M a b
  | join {a b c:Ref} : Route ν M a b → Route ν M b c → Route ν M a c

def localMarks (M:Ref→Prop) (z:Site) (m:ℕ) (p:Ref) := M p ∧ p.1∈square z m

def gap (ν:Code) (M:Ref→Prop) (m:ℕ) (r:Ref) :=
  hasPair ν r ∧ ∃a b,crosses ν a r ∧ crosses ν b r ∧ Route ν M a b ∧
    ¬Route ν (localMarks M r.1 m) a b

def busy (ν:Code) (m K:ℕ) (r:Ref) :=
  hasPair ν r ∧ ∃H:Finset Ref,K<H.card ∧ ∀u∈H,hasPair ν u ∧ u.1∈square r.1 (2*m)

theorem Route.flip (h:Route ν M a b) (hν:Limit ν) : Route ν M b a := by
  induction h with
  | stay he => exact .stay (hν.same_two he).2.2
  | step hm ha hb => exact .step hm hb ha
  | join _ _ ih ih' => exact ih'.join ih

theorem Route.push (h:Route ν M a b) (f:Ref→Ref)
    (hs:∀a b,same ν a b → same ω (f a) (f b))
    (ho:∀a b,owns ν a b → owns ω (f a) (f b))
    (hm:∀p,M p → N (f p)) : Route ω N (f a) (f b) := by
  induction h with
  | stay he => exact .stay (hs _ _ he)
  | step h ha hb => exact .step (hm _ h) (ho _ _ ha) (ho _ _ hb)
  | join _ _ ih ih' => exact ih.join ih'

theorem Route.mono (h:Route ν M a b) (hm:∀p,M p → N p) : Route ν N a b :=
  h.push id (fun _ _ he => he) (fun _ _ he => he) hm

theorem local_mono (h:m≤n) (p:Ref) (hp:localMarks M z m p) :
    localMarks M z n p := by
  obtain ⟨hm,hp⟩ := hp
  exact ⟨hm,by rw [mem_square] at hp ⊢;omega⟩

theorem gap_mono (h:m≤n) (hg:gap ν M n r) : gap ν M m r := by
  obtain ⟨hp,a,b,ha,hb,ht,hn⟩ := hg
  exact ⟨hp,a,b,ha,hb,ht,fun he => hn (he.mono (local_mono h))⟩

theorem busy_mono (h:m≤n) (hb:busy ν K n r) : busy ν K m r := by
  obtain ⟨hp,H,ht,hu⟩ := hb
  exact ⟨hp,H,by omega,hu⟩

theorem Route.bounded (h:Route ν M a b) (z:Site) :
    ∃ m:ℕ,Route ν (localMarks M z m) a b := by
  induction h with
  | stay he => exact ⟨0,.stay he⟩
  | @step a b p hm ha hb =>
    exact ⟨(p.1.1-z.1).natAbs+(p.1.2-z.2).natAbs,
      .step ⟨hm,by rw [mem_square];omega⟩ ha hb⟩
  | join _ _ ih ih' =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ih'
    exact ⟨i+j,(hi.mono (local_mono (by omega))).join (hj.mono (local_mono (by omega)))⟩

theorem gap_ends (hν:Limit ν) (M:Ref→Prop) (r:Ref) : ∃ m:ℕ,¬gap ν M m r := by
  by_cases h:gap ν M 0 r
  · obtain ⟨_,a,b,ha,hb,ht,hn⟩ := h
    have hne : ¬same ν a b := fun hh => hn (.stay hh)
    obtain ⟨m,hm⟩ := ht.bounded r.1
    have reach (u:Ref) (hu:crosses ν u r) : Route ν (localMarks M r.1 m) a u := by
      rcases twin hν hne ha hb hu with h|h
      · exact .stay h
      exact hm.join (.stay h)
    refine ⟨m,?_⟩
    rintro ⟨_,x,y,hx,hy,_,hh⟩
    exact hh (((reach x hx).flip hν).join (reach y hy))
  exact ⟨0,h⟩

theorem busy_ends (hν:Limit ν) (m:ℕ) (r:Ref) : ∃K:ℕ,¬busy ν m K r := by
  let U := refs ν 2 (square r.1 (2*m)).toFinset
  refine ⟨U.card,?_⟩
  rintro ⟨_,H,hH,hx⟩
  have hs : H ⊆ U := by
    intro u hu
    obtain ⟨ha,hb⟩ := hx u hu
    exact mem_refs.mpr ⟨List.mem_toFinset.mpr hb,(hν.length_iff (by decide:2<3) u.1 u.2).mp ha⟩
  exact (Nat.not_lt_of_le (Finset.card_le_card hs)) hH

def link (ν:Code) (M:Ref→Prop) (a b:Ref) :=
  same ν a b ∨ ∃ p:Ref,M p ∧ owns ν a p ∧ owns ν b p

def via (ν:Code) (M:Ref→Prop) (a b:Ref) : List Ref → Prop
  | [] => link ν M a b
  | c::l => link ν M a c ∧ via ν M c b l

theorem linked (h:link ν M a b) : Route ν M a b := by
  rcases h with h|⟨p,hp,ha,hb⟩
  · exact .stay h
  exact .step hp ha hb

theorem combine {l k:List Ref} (h:via ν M a b l) (h':via ν M b c k) :
    via ν M a c (l++b::k) := by
  induction l generalizing a with
  | nil => exact ⟨h,h'⟩
  | cons x l ih =>
    rw [via] at h
    exact ⟨h.1,ih h.2⟩

theorem route_iff : Route ν M a b ↔ ∃l:List Ref,via ν M a b l := by
  constructor
  · intro h
    induction h with
    | stay h => exact ⟨[],.inl h⟩
    | step hm ha hb => exact ⟨[],.inr ⟨_,hm,ha,hb⟩⟩
    | join _ _ ih ih' =>
      obtain ⟨l,hl⟩ := ih
      obtain ⟨k,hk⟩ := ih'
      exact ⟨_,combine hl hk⟩
  rintro ⟨l,hl⟩
  induction l generalizing a with
  | nil => exact linked hl
  | cons x l ih =>
    rw [via] at hl
    exact (linked hl.1).join (ih hl.2)

theorem query_meas (q:Query) : Measurable (fun ν => yes ν q) :=
  measurableSet_setOfPred.mp (((continuous_apply q).comp (continuous_apply zero) :
    Continuous (fun ν:Code => ν zero q)).measurable (measurableSet_singleton true))

variable {P:Code→Ref→Prop}

theorem link_meas (h:∀p,Measurable (fun ν => P ν p)) (a b:Ref) :
    Measurable (fun ν => link ν (P ν) a b) := by
  unfold link
  apply Measurable.or (query_meas (3,[a,b]))
  exact Measurable.exists (fun p => (h p).and
    ((query_meas (4,[a,p])).and (query_meas (4,[b,p]))))

theorem route_meas (h:∀p,Measurable (fun ν => P ν p)) (a b:Ref) :
    Measurable (fun ν => Route ν (P ν) a b) := by
  simp only [route_iff]
  apply Measurable.exists
  intro l
  induction l generalizing a with
  | nil => exact link_meas h _ _
  | cons c l ih =>
    simp only [via]
    exact (link_meas h _ _).and (ih c)

theorem gap_meas (h:∀p,Measurable (fun ν => P ν p)) (m:ℕ) (r:Ref) :
    Measurable (fun ν => gap ν (P ν) m r) := by
  unfold gap
  apply Measurable.and (query_meas (2,[r]))
  apply Measurable.exists
  intro a
  apply Measurable.exists
  intro b
  apply Measurable.and (query_meas (5,[a,r]))
  apply Measurable.and (query_meas (5,[b,r]))
  apply Measurable.and (route_meas h a b)
  apply Measurable.not
  exact route_meas (P:=fun ν => localMarks (P ν) r.1 m)
    (fun p => (h p).and measurable_const) a b

theorem busy_meas (m K:ℕ) (r:Ref) : Measurable (fun ν => busy ν m K r) := by
  unfold busy
  apply Measurable.and (query_meas (2,[r]))
  apply Measurable.exists
  intro H
  apply Measurable.and measurable_const
  apply Measurable.forall
  intro u
  exact Measurable.forall (fun _ : u∈H => (query_meas (2,[u])).and measurable_const)

theorem back (s:Site) (a:Ref) : moveRef (-s) (moveRef s a)=a := by
  simp [moveRef,plus]

theorem undo (s:Site) (a:Ref) : moveRef s (moveRef (-s) a)=a := by
  simp [moveRef,plus]

theorem move_inj (s:Site) : Function.Injective (moveRef s) := by
  intro a b h
  rw [←back s a,←back s b,h]

theorem box_move {s:Site} :
    a.1∈square b.1 m ↔ (moveRef s a).1∈square (moveRef s b).1 m := by
  rw [mem_square,mem_square]
  dsimp only [moveRef,plus]
  omega

theorem same_move (hν:Coherent ν) (s:Site) (a b:Ref) :
    same (shift s ν) a b ↔ same ν (moveRef s a) (moveRef s b) :=
  hν s (3,[a,b])

theorem owns_move (hν:Coherent ν) (s:Site) (a b:Ref) :
    owns (shift s ν) a b ↔ owns ν (moveRef s a) (moveRef s b) :=
  hν s (4,[a,b])

theorem pair_move (hν:Coherent ν) (s:Site) (r:Ref) :
    hasPair (shift s ν) r ↔ hasPair ν (moveRef s r) := hν s (2,[r])

theorem cross_move (hν:Coherent ν) (s:Site) (a r:Ref) :
    crosses (shift s ν) a r ↔ crosses ν (moveRef s a) (moveRef s r) :=
  hν s (5,[a,r])

theorem route_move (hν:Coherent ν) (s:Site) (hm:∀p,N p↔M (moveRef s p)) (a b:Ref) :
    Route (shift s ν) N a b ↔ Route ν M (moveRef s a) (moveRef s b) := by
  constructor
  · intro h
    exact h.push _ (fun x y => (same_move hν s x y).mp)
      (fun x y => (owns_move hν s x y).mp) (fun p => (hm p).mp)
  intro h
  have h₁ : ∀x y,same ν x y→same (shift s ν) (moveRef (-s) x) (moveRef (-s) y) := by
    intro x y; rw [same_move hν,undo,undo];exact id
  have h₂ : ∀x y,owns ν x y→ owns (shift s ν) (moveRef (-s) x) (moveRef (-s) y) := by
    intro x y; rw [owns_move hν,undo,undo];exact id
  have h₃ : ∀p,M p→N (moveRef (-s) p) := by
    intro p;rw [hm,undo];exact id
  simpa only [back] using h.push _ h₁ h₂ h₃

theorem gap_move (hν:Coherent ν) (s:Site) (hm:∀p,N p↔M (moveRef s p)) (m:ℕ) (r:Ref) :
    gap (shift s ν) N m r ↔ gap ν M m (moveRef s r) := by
  have ht : ∀p,localMarks N r.1 m p ↔ localMarks M (moveRef s r).1 m (moveRef s p) :=
    fun p => and_congr (hm p) box_move
  have hi (a b:Ref) :
      (crosses (shift s ν) a r ∧ crosses (shift s ν) b r ∧ Route (shift s ν) N a b ∧
        ¬Route (shift s ν) (localMarks N r.1 m) a b) ↔
      (crosses ν (moveRef s a) (moveRef s r) ∧ crosses ν (moveRef s b) (moveRef s r) ∧
        Route ν M (moveRef s a) (moveRef s b) ∧
          ¬Route ν (localMarks M (moveRef s r).1 m) (moveRef s a) (moveRef s b)) :=
    and_congr (cross_move hν _ _ _) (and_congr (cross_move hν _ _ _)
      (and_congr (route_move hν s hm a b) (not_congr (route_move hν s ht a b))))
  unfold gap
  rw [pair_move hν]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨_,_,(hi a b).mp h⟩
  rintro ⟨a,b,h⟩
  refine ⟨moveRef (-s) a,moveRef (-s) b,(hi _ _).mpr ?_⟩
  simpa only [undo]

theorem busy_move (hν:Coherent ν) (s:Site) (m K:ℕ) (r:Ref) :
    busy (shift s ν) m K r ↔ busy ν m K (moveRef s r) := by
  unfold busy
  rw [pair_move hν]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨H,hH,hu⟩
    refine ⟨H.image (moveRef s),by rwa [Finset.card_image_of_injective _ (move_inj s)],?_⟩
    intro u hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(pair_move hν s x).mp (hu x hx).1,box_move.mp (hu x hx).2⟩
  rintro ⟨H,hH,hu⟩
  refine ⟨H.image (moveRef (-s)),by rwa [Finset.card_image_of_injective _ (move_inj (-s))],?_⟩
  intro u hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  rw [pair_move hν,box_move (s:=s),undo]
  exact hu x hx

end
end CapRoutes101

