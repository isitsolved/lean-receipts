import CapProject101

/-!
# Single-place extraction of a common equidistant triple ball

Use two quadratic row pivots.  First many triples share a center.  Of the
three inner vertices at least two have exactly the same depth about this
center, so their incidence rows give the second pivot.  No rooted-tree
packing theorem or truncation by the number of scales is needed.
-/

namespace CapTriple101
open CapAD101 CapBall101 CapProject101
noncomputable section
open Classical
set_option maxHeartbeats 1400000
variable {V I : Type} {s : List V} {L : List I} {g : V → V → Nat}
  {q : I → Four V} {e : Quad V} {x y z a b c d : V} {p : Four V} {k : Nat}


def Equi (g : V → V → Nat) (p : Four V) :=
  g p.a p.b=g p.a p.c ∧ g p.a p.b=g p.b p.c ∧
  g p.a p.d<g p.a p.b ∧ g p.b p.d<g p.a p.b ∧ g p.c p.d<g p.a p.b

theorem triple (hc : Close s g) (ha : a∈s) (hb : b∈s) (hc' : c∈s)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    (g a b = g a c ∧ g a b ≤ g b c) ∨
    (g a b = g b c ∧ g a b ≤ g a c) ∨
    (g a c = g b c ∧ g a c ≤ g a b) := by
  have h₁ := hc.ultra a ha b hb c hc' hac (min (g a b) (g b c))
    (by rw [hc.sym _ hb _ ha];omega) (by omega)
  have h₂ := hc.ultra b hb a ha c hc' hbc (min (g a b) (g a c)) (by omega) (by omega)
  have h₃ := hc.ultra a ha c hc' b hb hab (min (g a c) (g b c))
    (by rw [hc.sym _ hc' _ ha];omega) (by rw [hc.sym _ hc' _ hb];omega)
  omega

theorem classify {a b c d : V} (hc : Close s g) (ha : a∈s) (hb : b∈s)
    (hc' : c∈s) (hd : d∈s) (hab : a≠b) (hac : a≠c) (had : a≠d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (hQ : g a b + g c d = g a c + g b d ∧ g a b + g c d = g a d + g b c)
    (hR : ¬(g a b=g a c ∧ g a b=g a d ∧ g a b=g b c ∧ g a b=g b d ∧ g a b=g c d)) :
    Equi g ⟨a,b,c,d⟩ ∨ Equi g ⟨a,b,d,c⟩ ∨ Equi g ⟨a,c,d,b⟩ ∨ Equi g ⟨b,c,d,a⟩ := by
  have cases : (g a b=g a c ∧ g a b=g b c) ∨
      (g a b>g a c ∧ g a c=g b c) ∨ (g a c>g a b ∧ g a b=g b c) ∨
      (g b c>g a b ∧ g a b=g a c) := by
    have := triple hc ha hb hc' hab hac hbc
    omega
  rcases cases with h|h|h|h
  · left
    have := triple hc ha hb hd hab had hbd
    simp only [Equi]
    omega
  · right; left
    have := triple hc ha hc' hd hac had hcd
    simp only [Equi,hc.sym _ hd _ hc']
    omega
  · right; right; left
    have := triple hc ha hb hd hab had hbd
    simp only [Equi,hc.sym _ hd _ hb,hc.sym _ hc' _ hb]
    omega
  · right; right; right
    have := triple hc ha hb hd hab had hbd
    simp only [Equi,hc.sym _ hd _ ha,hc.sym _ hc' _ ha,hc.sym _ hb _ ha]
    omega

theorem split (hc : Close s g) (hm : (convert e).InList s) (hp : (convert e).Distinct)
    (hQ : Q g e=0) (hR : 0<R g e) :
    ∃ p : Four V, Reorder (convert e) p ∧ Equi g p := by
  obtain ⟨ha,hb,hc',hd⟩ := hm
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hp
  let u := g e.a e.b + g e.c e.d
  let w := g e.a e.c + g e.b e.d
  let t := g e.a e.d + g e.b e.c
  have he : u=w ∧ u=t := by
    change max u (max w t)-min u (min w t)=0 at hQ
    omega
  have hn : ¬(g e.a e.b=g e.a e.c ∧ g e.a e.b=g e.a e.d ∧ g e.a e.b=g e.b e.c ∧
      g e.a e.b=g e.b e.d ∧ g e.a e.b=g e.c e.d) := by
    rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    simp [R,←h₁,←h₂,←h₃,←h₄,←h₅] at hR
  have h := classify (a:=e.a) (b:=e.b) (c:=e.c) (d:=e.d)
    hc ha hb hc' hd hab hac had hbc hbd hcd he hn
  simp only [convert] at *
  rcases h with h|h|h|h
  · exact ⟨_,⟨by unfold CapRoles101.Quad.Distinct;grind,fun _ hu => hu⟩,h⟩
  · exact ⟨_,by simp only [Reorder,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses];grind,h⟩
  · exact ⟨_,by simp only [Reorder,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses];grind,h⟩
  · exact ⟨_,by simp only [Reorder,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses];grind,h⟩

def Cluster (g : V → V → Nat) (z : V) (k : Nat) (p : Four V) :=
  Inside g z k p.a ∧ Inside g z k p.b ∧ Inside g z k p.c ∧ ¬ Inside g z k p.d ∧
    g p.a p.b=k ∧ g p.a p.c=k ∧ g p.b p.c=k

theorem reach (hc : Close s g) (hz : z∈s) (ha : a∈s) (hb : b∈s) (he : k≤g a z)
    (ho : k ≤ g a b) : Inside g z k b := by
  by_cases h : z=b
  · exact .inl h
  · exact .inr (hc.ultra z hz a ha b hb h k he ho)

theorem unreachable (hc : Close s g) (hz : z∈s) (ha : a∈s) (hd : d∈s)
    (hne : a≠d) (he : k≤g a z) (hl : g a d < k) : ¬Inside g z k d := by
  intro h
  rcases h with rfl|ht
  · omega
  · have hu := hc.ultra a ha z hz d hd hne k (by rw [hc.sym _ hz _ ha];exact he) ht
    omega

theorem cluster (hc : Close s g) (hz : z∈s) (hm : p.InList s) (hd : p.Distinct)
    (ht : Equi g p) (he : g p.a p.b≤g p.a z) : Cluster g z (g p.a p.b) p := by
  obtain ⟨ha,hb,hc',hd'⟩ := hm
  obtain ⟨hac,hbc,hle,_⟩ := ht
  exact ⟨.inr (by rw [hc.sym _ hz _ ha];exact he),reach hc hz ha hb he (Nat.le_refl _),
    reach hc hz ha hc' he (by omega),unreachable hc hz ha hd' hd.2.2.1 he hle,
    rfl,hac.symm,hbc.symm⟩

theorem rim (hc : Close s g) (hz : z∈s) (ha : a∈s) (hb : b∈s)
    (hab : a≠b) (he : g a b=k) (hi : Inside g z k a) (hi' : Inside g z k b) :
    g z a=k ∨ g z b=k := by
  rcases hi with rfl|hi
  · exact .inr he
  rcases hi' with rfl|hi'
  · exact .inl ((hc.sym _ hz _ ha).trans he)
  by_cases h : g z a=k ∨ g z b=k
  · exact h
  have := hc.ultra a ha z hz b hb hab (k+1) (by omega) (by omega)
  omega

def PairAt (g : V → V → Nat) (z : V) (p : Four V) (a b : V) :=
  a≠b ∧ p.Uses a ∧ p.Uses b ∧ g z a=g p.a p.b ∧ g z b=g p.a p.b

theorem two_rim (hc : Close s g) (hz : z∈s) (hm : p.InList s) (hd : p.Distinct)
    (he : Cluster g z (g p.a p.b) p) : ∃ a b, PairAt g z p a b := by
  obtain ⟨ha,hb,hc',_⟩ := hm
  obtain ⟨hab,hac,_,hbc,_⟩ := hd
  obtain ⟨ia,ib,ic,_,hab',hac',hbc'⟩ := he
  have h₁ := rim hc hz ha hb hab hab' ia ib
  have h₂ := rim hc hz ha hc' hac hac' ia ic
  have h₃ := rim hc hz hb hc' hbc hbc' ib ic
  by_cases h : g z p.a=g p.a p.b
  · rcases h₃ with h'|h'
    · exact ⟨p.a,p.b,hab,.inl rfl,.inr (.inl rfl),h,h'⟩
    · exact ⟨p.a,p.c,hac,.inl rfl,.inr (.inr (.inl rfl)),h,h'⟩
  · exact ⟨p.b,p.c,hbc,.inr (.inl rfl),.inr (.inr (.inl rfl)),
      h₁.resolve_left h,h₂.resolve_left h⟩

theorem cluster_pivot (hc : Close s g) (hs : s.Nodup) (hn : 0<s.length)
    (h : Family s L q) (h₁ : ∀ i∈L, Equi g (q i)) :
    ∃ z ∈ s, ∃ k : Nat, ∃ r : List I, r.Sublist L ∧
      L.length^4 ≤ 8*s.length^6*r.length ∧ ∀ i∈r, Cluster g z k (q i) := by
  have hl := CapRank101.linear_of_pair_unique h.unique h.ids h.member h.distinct
  obtain ⟨z,hz,t,ht,hsz,hw⟩ := rank_pivot (fun e => (q e).a) (fun e => (q e).b)
    (fun e z => g (q e).a (q e).b ≤ g (q e).a z)
    hs hn h.ids (fun e he => (h.member e he).1) (fun e he => (h.member e he).2.1)
    (fun e he f hf ha hb => hl.ab e he f hf (Prod.ext ha hb))
    (fun e _ f _ he => by rw [he]; omega)
  have h' := h.sub ht
  have hh (i : I) (hi : i∈t) : Cluster g z (g (q i).a (q i).b) (q i) :=
    cluster hc hz (h'.member i hi) (h'.distinct i hi) (h₁ _ (ht.subset hi)) (hw i hi)
  have each (i : I) : ∃ P : V × V, i∈t → PairAt g z (q i) P.1 P.2 := by
    by_cases hi : i∈t
    · obtain ⟨a,b,he⟩ := two_rim hc hz (h'.member i hi) (h'.distinct i hi) (hh i hi)
      exact ⟨(a,b),fun _ => he⟩
    · exact ⟨(z,z),fun h => False.elim (hi h)⟩
  let A := fun i => (Classical.choose (each i)).1
  let B := fun i => (Classical.choose (each i)).2
  have hedge (i : I) (hi : i∈t) : PairAt g z (q i) (A i) (B i) :=
    Classical.choose_spec (each i) hi
  have hmem (i : I) (hi : i∈t) : A i∈s ∧ B i∈s := by
    have h₂ := h'.member i hi
    obtain ⟨_,h₃,h₄,_⟩ := hedge i hi
    unfold CapRoles101.Quad.InList at h₂
    unfold CapRoles101.Quad.Uses at h₃ h₄
    grind
  have inj (i : I) (hi : i ∈ t) (j : I) (hj : j∈t) (ha : A i=A j) (hb : B i=B j) :
      i=j := by
    obtain ⟨hne,hx,hy,_⟩ := hedge i hi
    obtain ⟨_,hx',hy',_⟩ := hedge j hj
    exact h'.unique i hi j hj _ _ hne hx hy (by rw [ha];exact hx') (by rw [hb];exact hy')
  have equal (i : I) (hi : i∈t) (j : I) (hj : j∈t) (ha : A i=A j) :
      g z (B j)=g (q i).a (q i).b := by
    rw [(hedge j hj).2.2.2.2,←(hedge j hj).2.2.2.1,←ha,(hedge i hi).2.2.2.1]
  obtain ⟨y,_,r,hr,hsz',hy⟩ := rank_pivot A B
    (fun i y => g z y=g (q i).a (q i).b) hs hn h'.ids
    (fun i hi => (hmem i hi).1) (fun i hi => (hmem i hi).2) inj
    (fun i hi j hj he => .inl (equal i hi j hj he))
  refine ⟨z,hz,g z y,r,hr.trans ht,?_,fun i hi => by rw [hy i hi];exact hh i (hr.subset hi)⟩
  have h₃ := Nat.mul_le_mul hsz hsz
  have h₄ := Nat.mul_le_mul_left (4*s.length^4) hsz'
  grind

variable {E : List (Quad V)}

def tail (g : V → V → Nat) (e : Quad V) := Q g e=0 ∧ 0<R g e

theorem support_cluster (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ z ∈ s, ∃ k : Nat, ∃ r : List (Quad V), r.Sublist E ∧
      (pop E (tail g))^4 ≤ (256^4*8)*s.length^6*r.length ∧
      ∃ f : Quad V → Four V, Family s r f ∧
      ∀ e ∈ r, tail g e ∧ Reorder (convert e) (f e) ∧ Cluster g z k (f e) := by
  have ht := CapBinary101.sub_choose E (tail g)
  obtain ⟨l,hl,hsize,hfam⟩ := directed_family (s := s) (he.sublist ht)
    (fun _ h => hp _ (ht.subset h)) (fun _ h => hm _ (ht.subset h))
    (fun _ h _ h' => hu _ (ht.subset h) _ (ht.subset h'))
  have htail (e : Quad V) (he : e∈l) : tail g e :=
    ((CapBinary101.mem_choose _ _).mp (hl.subset he)).2
  have each (e : Quad V) : ∃ p, e ∈ l → Reorder (convert e) p ∧ Equi g p := by
    by_cases he : e ∈ l
    · obtain ⟨p,hr,hi⟩ := split hc (hfam.member e he) (hfam.distinct e he)
        (htail e he).1 (htail e he).2
      exact ⟨p,fun _ => ⟨hr,hi⟩⟩
    · exact ⟨convert e,fun hh => False.elim (he hh)⟩
  let f := fun e => Classical.choose (each e)
  have hf (e : Quad V) (he : e ∈ l) : Reorder (convert e) (f e) ∧ Equi g (f e) :=
    Classical.choose_spec (each e) he
  have hf' : Family s l f := hfam.relabel (fun e he => (hf e he).1.1)
    (fun e he => (hf e he).1.2)
  obtain ⟨z,hz,k,r,hr,hbound,hball⟩ :=
    cluster_pivot hc hs hn hf' (fun e he => (hf e he).2)
  refine ⟨z,hz,k,r,(hr.trans hl).trans ht,?_,f,hf'.sub hr,?_⟩
  · rw [← select_length]
    apply Nat.le_trans (Nat.pow_le_pow_left hsize _)
    rw [Nat.mul_pow]
    have := Nat.mul_le_mul_left (256^4) hbound
    grind
  · exact fun e h => ⟨htail e (hr.subset h),(hf e (hr.subset h)).1,hball e h⟩

def Match (g : V → V → Nat) (k : Nat) (a b : V) := a=b ∨ k<g a b

theorem match_sym (hc : Close s g) (ha : a∈s) (hb : b∈s) (h : Match g k a b) :
    Match g k b a := by
  unfold Match at *
  rw [hc.sym b hb a ha]
  grind

theorem match_trans (hc : Close s g) (ha : a∈s) (hb : b∈s) (hc' : c∈s)
    (h : Match g k a b) (h' : Match g k b c) : Match g k a c := by
  rcases h with rfl|h
  · exact h'
  rcases h' with rfl|h'
  · exact .inr h
  by_cases hne : a=c
  · exact .inl hne
  exact .inr (hc.ultra a ha b hb c hc' hne (k+1)
    (by rw [hc.sym _ hb _ ha];omega) (by omega))

theorem choose_reps (hc : Close s g) (k : Nat) :
    ∃ f : V → V, (∀ a∈s, f a∈s) ∧
      ∀ a∈s, ∀ b∈s, f a=f b ↔ Match g k a b := by
  let cl := fun a => CapBinary101.choose s (fun b => Match g k a b)
  let f := fun a => (cl a).headD a
  have representative (a : V) (ha : a∈s) : f a∈s ∧ Match g k a (f a) := by
    have h : a ∈ cl a := (CapBinary101.mem_choose _ _).mpr ⟨ha,.inl rfl⟩
    have h' : f a∈cl a := by
      unfold f
      cases e : cl a with
      | nil => simp [e] at h
      | cons x t => simp
    exact (CapBinary101.mem_choose _ _).mp h'
  refine ⟨f,fun a ha => (representative a ha).1,?_⟩
  intro a ha b hb
  constructor
  · intro he
    obtain ⟨hf,hm⟩ := representative a ha
    have h' := (representative b hb).2
    rw [←he] at h'
    exact match_trans hc ha hf hb hm (match_sym hc hb hf h')
  · intro he
    have eq : cl a=cl b := by
      unfold cl CapBinary101.choose
      apply List.filter_congr
      intro z hz
      have hiff : Match g k a z ↔ Match g k b z :=
        ⟨match_trans hc hb ha hz (match_sym hc ha hb he),match_trans hc ha hb hz he⟩
      simp [hiff]
    have h : b ∈ cl b := (CapBinary101.mem_choose _ _).mpr ⟨hb,.inl rfl⟩
    unfold f
    rw [eq]
    cases e : cl b with
    | nil => simp [e] at h
    | cons x t => rfl

open CapChart101

def Coherent (s : List V) (g : V → V → Nat) (k : Nat) (r : V → Role) :=
  ∀ a∈s, ∀ b∈s, Match g k a b → r a=r b

theorem distinct_roles (hc : Close s g) (hz : z∈s) (hm : p.InList s) (hd : p.Distinct)
    (he : Cluster g z k p) {f : V → V}
    (hf : ∀ a∈s, ∀ b∈s, f a=f b ↔ Match g k a b) :
    (CapRoles101.Quad.mk (f p.a) (f p.b) (f p.c) (f p.d)).Distinct := by
  obtain ⟨ha,hb,hc',hd'⟩ := hm
  obtain ⟨ia,ib,ic,id,hab,hac,hbc⟩ := he
  have neq {a b : V} (ha : a∈s) (hb : b∈s) (hn : a≠b) (he : g a b=k) : f a≠f b := by
    intro h
    have := ((hf a ha b hb).mp h).resolve_left hn
    omega
  have out {a : V} (ha : a∈s) (hi : Inside g z k a) : f a≠f p.d := by
    intro h
    have hm' := (hf a ha p.d hd').mp h
    rcases hm' with h'|h'
    · rw [h'] at hi
      exact id hi
    rcases hi with h'₁|h'₁
    · subst a
      exact id (.inr (by omega))
    exact id (reach hc hz ha hd' (by rw [hc.sym _ ha _ hz];exact h'₁) (by omega))
  obtain ⟨h₁,h₂,_,h₃,_⟩ := hd
  exact ⟨neq ha hb h₁ hab,neq ha hc' h₂ hac,out ha ia,neq hb hc' h₃ hbc,
    out hb ib,out hc' ic⟩

theorem residue_roles (hc : Close s g) (hz : z∈s) (h : Family s L q)
    (ht : ∀ i∈L, Cluster g z k (q i)) :
    ∃ (role : V → Role) (r : List I), r.Sublist L ∧ L.length ≤ 256*r.length ∧
      Coherent s g k role ∧ ∀ i∈r, (q i).Aligned role := by
  obtain ⟨f,hf,hc'⟩ := choose_reps hc k
  let w := fun i => CapRoles101.Quad.mk (f (q i).a) (f (q i).b) (f (q i).c) (f (q i).d)
  have hw (i : I) (hi : i∈L) : (w i).InList s := by
    obtain ⟨a,b,c,d⟩ := h.member i hi
    exact ⟨hf _ a,hf _ b,hf _ c,hf _ d⟩
  obtain ⟨role,r,hr,hsize,hrole⟩ := CapRoles101.coherent_roles s L w hw
    (fun i hi => distinct_roles hc hz (h.member i hi) (h.distinct i hi) (ht i hi) hc')
  refine ⟨fun a => role (f a),r,hr,hsize,?_,hrole⟩
  exact fun a ha b hb he => congrArg role ((hc' a ha b hb).mpr he)

structure Selected (s : List V) (E : List (Quad V)) (g : V → V → Nat)
    (z : V) (k : Nat) (r : List (Quad V)) (q : Quad V → Four V)
    (role : V → Role) : Prop where
  center : z∈s
  sub : r.Sublist E
  fam : Family s r q
  coherent : Coherent s g k role
  aligned : ∀ i∈r, (q i).Aligned role
  reorder : ∀ i∈r, Reorder (convert i) (q i)
  cluster : ∀ i∈r, Cluster g z k (q i)

theorem select_tail (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ (z : V) (k : Nat) (r : List (Quad V)) (q : Quad V → Four V)
      (role : V → Role), Selected s E g z k r q role ∧
      (pop E (tail g))^4 ≤ (256^5*8)*s.length^6*r.length := by
  obtain ⟨z,hz,k,L,hL,h₁,q,hf,hw⟩ := support_cluster hc hs hn he hp hm hu
  obtain ⟨role,r,hr,h₂,hrole,ha⟩ := residue_roles hc hz hf (fun i h => (hw i h).2.2)
  refine ⟨z,k,r,q,role,⟨hz,hr.trans hL,hf.sub hr,hrole,ha,fun i h =>
      (hw i (hr.subset h)).2.1,fun i h => (hw i (hr.subset h)).2.2⟩,?_⟩
  have h₃ := Nat.mul_le_mul_left ((256^4*8)*s.length^6) h₂
  exact Nat.le_trans h₁ (by simpa only [←Nat.mul_assoc,
    show ∀ n : Nat,(256^4*8)*n*256=256^5*8*n by intro n;grind] using h₃)

end
end CapTriple101

#print axioms CapTriple101.split
#print axioms CapTriple101.cluster_pivot
#print axioms CapTriple101.residue_roles
#print axioms CapTriple101.select_tail

