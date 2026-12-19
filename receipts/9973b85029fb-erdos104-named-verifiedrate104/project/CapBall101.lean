import CapADScale101
import CapWide101

/-!
# Quadratic row counting extracts one actual 2+2 ball

No maximal-chain cutoffs or approximation losses.  First obtain many
eligible edges at a single center, then at one integer depth at this center.
The selected list is a sublist of the original marks, not copied split types.
-/

namespace CapBall101
open CapAD101 CapBinary101
open Classical
noncomputable section
variable {V I : Type} {s : List V} {l : List I} {A B : I → V}
  {g : V → V → Nat}


theorem select_mass (s : List V) (P : V → Prop) (f : V → Nat) :
    mass (choose s P) f=mass s (fun x => tick (P x)*f x) := by
  induction s with
  | nil => simp [CapBinary101.choose]
  | cons x s ih =>
    by_cases hx : P x
    · have he : choose (x::s) P=x::choose s P := by simp [CapBinary101.choose,hx]
      rw [he,mass_cons,ih,mass_cons,tick_true hx,Nat.one_mul]
    · have he : choose (x::s) P=choose s P := by simp [CapBinary101.choose,hx]
      rw [he,ih,mass_cons,tick_false hx,Nat.zero_mul,Nat.zero_add]

theorem select_length (s : List V) (P : V → Prop) : (choose s P).length=pop s P := by
  have h := select_mass s P (fun _ => 1)
  simpa only [mass_const,Nat.mul_one,pop] using h

theorem maximize (s : List V) (hs : 0 < s.length) (f : V → Nat) :
    ∃ x ∈ s, ∀ y ∈ s, f y ≤ f x := by
  induction s with
  | nil => simp at hs
  | cons x s ih =>
    by_cases hp : 0 < s.length
    · obtain ⟨y,hy,h⟩ := ih hp
      by_cases he : f x ≤ f y
      · exact ⟨y,List.mem_cons_of_mem _ hy,List.forall_mem_cons.mpr ⟨he,h⟩⟩
      · exact ⟨x,List.mem_cons_self,List.forall_mem_cons.mpr
          ⟨Nat.le_refl _,fun z hz => Nat.le_trans (h z hz) (by omega)⟩⟩
    · have he : s=[] := List.length_eq_zero_iff.mp (by omega)
      simp [he]

theorem row_identity (hs : s.Nodup) (hin : ∀ e ∈ l, A e ∈ s) (f : I → Nat) :
    mass s (fun x => mass (choose l (fun e => A e=x)) f)=mass l f := by
  simp only [select_mass]
  rw [mass_comm]
  apply mass_congr
  intro e he
  rw [mass_mulR]
  have hu := unique_count hs (A e)
  have hpo := mass_elem (hin e he) (fun x => tick (x=A e))
  rw [tick_true rfl] at hpo
  have hi : mass s (fun x => tick (A e=x))=1 := by
    rw [mass_congr (g := fun x => tick (x=A e)) (fun x _ => congrArg tick (propext eq_comm))]
    omega
  rw [hi,Nat.one_mul]

theorem arith (x y : Nat) : 2*x*y ≤ x*x+y*y := by
  by_cases h : x ≤ y
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    grind
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (by omega : y ≤ x)
    grind

theorem cauchy (s : List V) (f : V → Nat) :
    mass s f * mass s f ≤ s.length * mass s (fun x => f x * f x) := by
  have h : mass s (fun x => mass s (fun y => 2*f x*f y)) ≤
      mass s (fun x => mass s (fun y => f x*f x+f y*f y)) := by
    apply mass_mono; intro x _
    apply mass_mono; intro y _
    exact arith _ _
  have hl : mass s (fun x => mass s (fun y => 2*f x*f y))=2*mass s f*mass s f := by
    simp only [mass_mul,mass_mulR]
  have hr : mass s (fun x => mass s (fun y => f x*f x+f y*f y)) =
      2*(s.length*mass s (fun x => f x*f x)) := by
    simp only [mass_add,mass_const,mass_mul]
    grind
  rw [hl,hr, Nat.mul_assoc] at h
  omega

theorem tournament (l : List I) (p : I → I → Prop)
    (hc : ∀ e ∈ l, ∀ f ∈ l, p e f ∨ p f e) :
    l.length*l.length ≤ 2 * mass l (fun e => pop l (p e)) := by
  have h : mass l (fun e => mass l (fun _ => 1)) ≤
      mass l (fun e => mass l (fun f => tick (p e f)+tick (p f e))) := by
    apply mass_mono; intro e he
    apply mass_mono; intro f hf
    rcases hc e he f hf with h|h
    · rw [tick_true h]; omega
    · rw [tick_true h]; omega
  simp only [mass_const,mass_add,Nat.mul_one] at h
  rw [mass_comm l l (fun e f => tick (p f e))] at h
  unfold pop
  omega

theorem row_rank (A B : I → V) (p : I → V → Prop)
    (hl : l.Nodup) (hb : ∀ e ∈ l, B e ∈ s)
    (inj : ∀ e ∈ l, ∀ f ∈ l, A e=A f → B e=B f → e=f)
    (h : ∀ e ∈ l, ∀ f ∈ l, A e=A f → p e (B f) ∨ p f (B e)) (x : V) :
    let row := choose l (fun e => A e=x)
    row.length*row.length ≤ 2 * mass row (fun e => pop s (p e)) := by
  let row := choose l (fun e => A e=x)
  have hh (e : I) (he : e ∈ row) := (mem_choose l (fun e => A e=x)).mp he
  have nd : (row.map B).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have nr : row.Nodup := hl.sublist (sub_choose _ _)
    apply nr.imp_of_mem
    intro e f he hf hne heq
    exact hne (inj e (hh e he).1 f (hh f hf).1 ((hh e he).2.trans (hh f hf).2.symm) heq)
  have incl : ∀ x ∈ row.map B, x ∈ s := by
    intro b hmem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hmem
    exact hb e (hh e he).1
  have ht := tournament row (fun e f => p e (B f))
    (fun e he f hf => h e (hh e he).1 f (hh f hf).1 ((hh e he).2.trans (hh f hf).2.symm))
  apply Nat.le_trans ht
  apply Nat.mul_le_mul_left
  apply mass_mono
  intro e _
  have hm := mass_subset nd incl (fun y => tick (p e y))
  rw [mass_map] at hm
  exact hm

theorem rank_pivot (A B : I → V) (p : I → V → Prop) (hs : s.Nodup) (hn : 0 < s.length)
    (hl : l.Nodup) (ha : ∀ e ∈ l, A e ∈ s) (hb : ∀ e ∈ l, B e ∈ s)
    (inj : ∀ e ∈ l, ∀ f ∈ l, A e=A f → B e=B f → e=f)
    (h : ∀ e ∈ l, ∀ f ∈ l, A e=A f → p e (B f) ∨ p f (B e)) :
    ∃ y ∈ s, ∃ t : List I, t.Sublist l ∧
      l.length*l.length ≤ 2*s.length*s.length*t.length ∧ ∀ e ∈ t, p e y := by
  let row := fun x => choose l (fun e => A e=x)
  let f := fun x => (row x).length
  have ht : mass s f=l.length := by
    have hm := row_identity hs ha (fun _ => 1)
    simpa only [mass_const,Nat.mul_one,row,f] using hm
  have he := cauchy s f
  rw [ht] at he
  have hm : mass s (fun x => f x*f x) ≤
      mass s (fun x => 2 * mass (row x) (fun e => pop s (p e))) :=
    mass_mono (fun x _ => row_rank A B p hl hb inj h x)
  rw [mass_mul] at hm
  unfold row at hm
  rw [row_identity hs ha] at hm
  unfold pop at hm
  rw [mass_comm] at hm
  obtain ⟨y,hy,hmax⟩ := maximize s hn (fun y => pop l (fun e => p e y))
  have htop := mass_mono (g := fun _ => pop l (fun e => p e y)) hmax
  rw [mass_const] at htop
  unfold pop at htop
  have h₁ := Nat.le_trans hm (Nat.mul_le_mul_left _ htop)
  have h₂ := Nat.le_trans he (Nat.mul_le_mul_left _ h₁)
  refine ⟨y,hy,_,sub_choose l (fun e => p e y),?_,fun _ hq => ((mem_choose _ _).mp hq).2⟩
  rw [select_length]
  unfold pop
  grind

abbrev Four := CapRoles101.Quad

structure Family (s : List V) (l : List I) (q : I → Four V) : Prop where
  ids : l.Nodup
  member : ∀ e ∈ l, (q e).InList s
  distinct : ∀ e ∈ l, (q e).Distinct
  unique : CapRoles101.PairUnique l q

variable {q q' : I → Four V} {r : List I} {z : V} {p : Four V}

theorem Family.sub (h : Family s l q) (hs : r.Sublist l) : Family s r q :=
  ⟨h.ids.sublist hs,fun e he => h.member e (hs.subset he),
   fun e he => h.distinct e (hs.subset he),
   fun e he f hf => h.unique e (hs.subset he) f (hs.subset hf)⟩

theorem Family.relabel (h : Family s l q)
    (hd : ∀ e ∈ l, (q' e).Distinct)
    (hu : ∀ e ∈ l, ∀ a, (q' e).Uses a → (q e).Uses a) : Family s l q' := by
  refine ⟨h.ids,?_,hd,?_⟩
  · intro e he
    have hm (a : V) (ha : (q' e).Uses a) : a ∈ s := by
      have hs := h.member e he
      have := hu e he a ha
      unfold CapRoles101.Quad.Uses at this
      unfold CapRoles101.Quad.InList at hs
      grind
    exact ⟨hm _ (.inl rfl),hm _ (.inr (.inl rfl)),hm _ (.inr (.inr (.inl rfl))),
      hm _ (.inr (.inr (.inr rfl)))⟩
  · intro e he f hf a b hn h₁ h₂ h₃ h₄
    exact h.unique e he f hf a b hn (hu e he _ h₁) (hu e he _ h₂)
      (hu f hf _ h₃) (hu f hf _ h₄)

def Isolated (g : V → V → Nat) (p : Four V) : Prop :=
  g p.a p.c < g p.a p.b ∧ g p.a p.d < g p.a p.b

def Inside (g : V → V → Nat) (z : V) (k : Nat) (x : V) : Prop := z=x ∨ k ≤ g z x

def Two (g : V → V → Nat) (z : V) (k : Nat) (p : Four V) : Prop :=
  Inside g z k p.a ∧ Inside g z k p.b ∧ ¬Inside g z k p.c ∧ ¬Inside g z k p.d

def outer (g : V → V → Nat) (z : V) (p : Four V) :=
  if g z p.c ≤ g z p.d then p.d else p.c

def inner (g : V → V → Nat) (z : V) (p : Four V) :=
  if z=p.b ∨ g z p.a ≤ g z p.b then p.a else p.b

theorem outer_part (g : V → V → Nat) (z : V) (p : Four V) :
    outer g z p=p.c ∨ outer g z p=p.d := by unfold outer; split <;> simp

theorem inner_part (g : V → V → Nat) (z : V) (p : Four V) :
    inner g z p=p.a ∨ inner g z p=p.b := by unfold inner; split <;> simp

theorem endpoints (g : V → V → Nat) (z : V) (hd : p.Distinct) :
    outer g z p ≠ inner g z p ∧ p.Uses (outer g z p) ∧ p.Uses (inner g z p) := by
  have := outer_part g z p
  have := inner_part g z p
  unfold CapRoles101.Quad.Distinct at hd
  unfold CapRoles101.Quad.Uses
  grind

theorem away (hc : Close s g) {a b : V} {t : Nat}
    (ha : a ∈ s) (hz : z ∈ s) (hb : b ∈ s) (hd : a ≠ b)
    (hh : t ≤ g a z) (h : g a b < t) : z ≠ b ∧ g z b < t := by
  have hs := hc.sym a ha z hz
  have ht := hc.ultra a ha z hz b hb hd t
  constructor
  · intro he; subst b; omega
  · omega

structure Window (g : V → V → Nat) (z : V) (p : Four V) : Prop where
  gap : g z (outer g z p) < g z (inner g z p)
  take : ∀ k, g z (outer g z p) < k → k ≤ g z (inner g z p) → Two g z k p

theorem make_window (hc : Close s g) (hz : z ∈ s)
    (h : Isolated g p) (hm : p.InList s) (hd : p.Distinct)
    (hh : g p.a p.b ≤ g p.a z) : Window g z p := by
  have h₀ : z ≠ p.a := by
    intro he; subst z
    have := hc.diag _ hm.1
    have := h.1
    omega
  have h₁ := hc.sym _ hm.1 z hz
  have h₂ : z=p.b ∨ g p.a p.b ≤ g z p.b := by
    by_cases he : z=p.b
    · exact .inl he
    · exact .inr (hc.ultra _ hz _ hm.1 _ hm.2.1 he _ hh (Nat.le_refl _))
  have h₃ := away hc hm.1 hz hm.2.2.1 hd.2.1 hh h.1
  have h₄ := away hc hm.1 hz hm.2.2.2 hd.2.2.1 hh h.2
  have ho : g z p.c ≤ g z (outer g z p) ∧ g z p.d ≤ g z (outer g z p) ∧
      g z (outer g z p) < g p.a p.b := by
    unfold outer
    split <;> omega
  have hi : g p.a p.b ≤ g z (inner g z p) ∧ g z (inner g z p) ≤ g z p.a ∧
      (z=p.b ∨ g z (inner g z p) ≤ g z p.b) := by
    unfold inner
    split <;> grind
  refine ⟨by omega,?_⟩
  intro k hk ht
  unfold Two Inside
  grind

theorem center (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (h : Family s l q) (hiso : ∀ e ∈ l, Isolated g (q e)) :
    ∃ z ∈ s, ∃ r : List I, r.Sublist l ∧
      l.length*l.length ≤ 2*s.length*s.length*r.length ∧
      ∀ e ∈ r, Window g z (q e) := by
  have hl := CapRank101.linear_of_pair_unique h.unique h.ids h.member h.distinct
  obtain ⟨z,hz,r,hr,hsz,hw⟩ := rank_pivot (fun e => (q e).a) (fun e => (q e).b)
    (fun e z => g (q e).a (q e).b ≤ g (q e).a z)
    hs hn h.ids (fun e he => (h.member e he).1) (fun e he => (h.member e he).2.1)
    (fun e he f hf ha hb => hl.ab e he f hf (Prod.ext ha hb))
    (fun e _ f _ he => by rw [he]; omega)
  exact ⟨z,hz,r,hr,hsz,fun e he => make_window hc hz (hiso _ (hr.subset he))
    (h.member _ (hr.subset he)) (h.distinct _ (hr.subset he)) (hw e he)⟩

theorem depth (hs : s.Nodup) (hn : 0 < s.length)
    (h : Family s l q) (hw : ∀ e ∈ l, Window g z (q e)) :
    ∃ k : Nat, 0 < k ∧ ∃ r : List I, r.Sublist l ∧
      l.length*l.length ≤ 2*s.length*s.length*r.length ∧
      ∀ e ∈ r, Two g z k (q e) := by
  let A := fun e => outer g z (q e)
  let B := fun e => inner g z (q e)
  have ha (e : I) (he : e ∈ l) : A e ∈ s := by
    have hm := h.member e he
    have := outer_part g z (q e)
    unfold CapRoles101.Quad.InList at hm
    unfold A
    grind
  have hb (e : I) (he : e ∈ l) : B e ∈ s := by
    have hm := h.member e he
    have := inner_part g z (q e)
    unfold CapRoles101.Quad.InList at hm
    unfold B
    grind
  have hpair (e : I) (he : e ∈ l) (f : I) (hf : f ∈ l) (h₁ : A e=A f)
      (h₂ : B e=B f) : e=f := by
    obtain ⟨he',hx,hy⟩ := endpoints g z (h.distinct e he)
    obtain ⟨_,hx',hy'⟩ := endpoints g z (h.distinct f hf)
    apply h.unique e he f hf (A e) (B e) he' hx hy
    · rw [h₁]; exact hx'
    · rw [h₂]; exact hy'
  let P := fun e t => 0 < g z t ∧ Two g z (g z t) (q e)
  have test (e : I) (he : e ∈ l) (f : I) (hf : f ∈ l) (heq : A e=A f)
      (hle : g z (B f) ≤ g z (B e)) : P e (B f) := by
    have hg : g z (A f) < g z (B f) := (hw f hf).gap
    rw [← heq] at hg
    exact ⟨by omega,(hw e he).take _ hg hle⟩
  have hline (e : I) (he : e ∈ l) (f : I) (hf : f ∈ l) (heq : A e=A f) :
      P e (B f) ∨ P f (B e) := by
    by_cases hl : g z (B f) ≤ g z (B e)
    · exact .inl (test e he f hf heq hl)
    · exact .inr (test f hf e he heq.symm (by omega))
  obtain ⟨t,_,r,hr,hsz,hp⟩ := rank_pivot A B P hs hn h.ids ha hb hpair hline
  by_cases hh : 0 < g z t
  · exact ⟨g z t,hh,r,hr,hsz,fun e he => (hp e he).2⟩
  · exact ⟨1,by omega,r,hr,hsz,fun e he => False.elim (hh (hp e he).1)⟩

theorem common_ball (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (h : Family s l q) (hiso : ∀ e ∈ l, Isolated g (q e)) :
    ∃ z ∈ s, ∃ k : Nat, 0 < k ∧ ∃ r : List I, r.Sublist l ∧
      l.length^4 ≤ 8*s.length^6*r.length ∧ ∀ e ∈ r, Two g z k (q e) := by
  obtain ⟨z,hz,t,ht,h₁,hw⟩ := center hc hs hn h hiso
  obtain ⟨k,hk,r,hr,h₂,hd⟩ := depth hs hn (h.sub ht) hw
  refine ⟨z,hz,k,hk,r,hr.trans ht,?_,hd⟩
  have h₃ := Nat.mul_le_mul h₁ h₁
  have h₄ := Nat.mul_le_mul_left (4*s.length^4) h₂
  grind

theorem bridge (hc : Close s g) {a b c d : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc' : c ∈ s) (hd : d ∈ s)
    (had : a ≠ d) (hbd : b ≠ d) :
    min (g a b) (min (g b c) (g c d)) ≤ g a d := by
  have hb' : min (g a b) (min (g b c) (g c d)) ≤ g b d := by
    apply hc.ultra b hb c hc' d hd hbd
    · rw [hc.sym _ hc' _ hb]
      omega
    · omega
  exact hc.ultra a ha b hb d hd had _ (by rw [hc.sym _ hb _ ha]; omega) hb'

theorem fully_inside (hc : Close s g) {a b x : V}
    (ha : a ∈ s) (hb : b ∈ s) (hx : x ∈ s) (hne : b ≠ x)
    (h : g b x < g a b) : g a x < g a b := by
  by_cases h' : g a x < g a b
  · exact h'
  · have := hc.ultra b hb a ha x hx hne _ (Nat.le_refl (g a b)) (by omega)
    omega

theorem improve (hc : Close s g) (hm : p.InList s) (hd : p.Distinct)
    (h : g p.a p.c+g p.b p.d < g p.a p.b+g p.c p.d) :
    Isolated g p ∨ Isolated g ⟨p.c,p.d,p.a,p.b⟩ := by
  obtain ⟨ha,hb,hc',hd'⟩ := hm
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hd
  have h₁ := bridge hc ha hb hd' hc' hac hbc
  have h₂ := bridge hc hb ha hc' hd' hbd had
  rw [hc.sym _ hd' _ hc'] at h₁
  rw [hc.sym _ hb _ ha] at h₂
  have h₃ : (g p.a p.c < g p.a p.b ∧ g p.b p.d < g p.a p.b) ∨
      (g p.a p.c < g p.c p.d ∧ g p.b p.d < g p.c p.d) := by omega
  rcases h₃ with hh|hh
  · exact .inl ⟨hh.1,fully_inside hc ha hb hd' hbd hh.2⟩
  · refine .inr ⟨?_,fully_inside hc hc' hd' hb (Ne.symm hbd) ?_⟩
    · change g p.c p.a < g p.c p.d
      rw [hc.sym _ hc' _ ha]
      exact hh.1
    · rw [hc.sym _ hd' _ hb]
      exact hh.2

def convert (e : Quad V) : Four V := ⟨e.a,e.b,e.c,e.d⟩

theorem convert_distinct {e : Quad V} (h : proper e) : (convert e).Distinct := by
  simp [proper] at h
  unfold CapRoles101.Quad.Distinct convert
  grind

def Reorder (p q : Four V) : Prop :=
  q.Distinct ∧ ∀ a, q.Uses a → p.Uses a

theorem improve_pick {p₀ : Four V} (hc : Close s g) (hm : p₀.InList s)
    (he : Reorder p₀ p) (h : g p.a p.c+g p.b p.d < g p.a p.b+g p.c p.d) :
    ∃ r, Reorder p₀ r ∧ Isolated g r := by
  have hmem (a : V) (h : p.Uses a) : a ∈ s := by
    have := he.2 a h
    unfold CapRoles101.Quad.InList at hm
    unfold CapRoles101.Quad.Uses at this
    grind
  have hp : p.InList s := ⟨hmem _ (.inl rfl),hmem _ (.inr (.inl rfl)),
    hmem _ (.inr (.inr (.inl rfl))),hmem _ (.inr (.inr (.inr rfl)))⟩
  rcases improve hc hp he.1 h with h₁|h₁
  · exact ⟨p,he,h₁⟩
  · refine ⟨_,⟨?_,?_⟩,h₁⟩
    · have hx := he.1
      simp only [CapRoles101.Quad.Distinct] at *
      grind
    · intro a ha
      apply he.2
      simp only [CapRoles101.Quad.Uses] at ha ⊢
      grind

theorem isolate_Q (hc : Close s g) {e : Quad V} (hm : (convert e).InList s)
    (hd : (convert e).Distinct) (hQ : 0 < Q g e) :
    ∃ p, Reorder (convert e) p ∧ Isolated g p := by
  let a := e.a
  let b := e.b
  let c := e.c
  let d := e.d
  let u := g a b+g c d
  let t := g a c+g b d
  let v := g a d+g b c
  have hd' : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := hd
  have hm' : a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s := hm
  have h : t<u ∨ u<t ∨ v<u ∨ u<v ∨ v<t ∨ t<v := by
    change 0 < max u (max t v)-min u (min t v) at hQ
    omega
  have hbc := hc.sym _ hm'.2.1 _ hm'.2.2.1
  have hcd := hc.sym _ hm'.2.2.1 _ hm'.2.2.2
  have hbd := hc.sym _ hm'.2.1 _ hm'.2.2.2
  rcases h with he|he|he|he|he|he
  · exact improve_pick (p := ⟨a,b,c,d⟩) hc hm ⟨hd,fun _ h => h⟩ he
  · apply improve_pick (p := ⟨a,c,b,d⟩) hc hm _ he
    simp only [Reorder,convert,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses,a,b,c,d] at *
    grind
  · apply improve_pick (p := ⟨a,b,d,c⟩) hc hm
    · simp only [Reorder,convert,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses,a,b,c,d] at *
      grind
    · change g a d+g b c < g a b+g d c
      rw [← hcd]; exact he
  · apply improve_pick (p := ⟨a,d,b,c⟩) hc hm
    · simp only [Reorder,convert,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses,a,b,c,d] at *
      grind
    · change g a b+g d c < g a d+g b c
      rw [← hcd]; exact he
  · apply improve_pick (p := ⟨a,c,d,b⟩) hc hm
    · simp only [Reorder,convert,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses,a,b,c,d] at *
      grind
    · change g a d+g c b < g a c+g d b
      rw [← hbc,← hbd]; exact he
  · apply improve_pick (p := ⟨a,d,c,b⟩) hc hm
    · simp only [Reorder,convert,CapRoles101.Quad.Distinct,CapRoles101.Quad.Uses,a,b,c,d] at *
      grind
    · change g a c+g d b < g a d+g c b
      rw [← hbd,← hbc]; exact he

variable {E : List (Quad V)}

theorem Q_ball (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (h : Family s E convert) (hp : ∀ e ∈ E, 0 < Q g e) :
    ∃ z ∈ s, ∃ k : Nat, 0 < k ∧ ∃ r : List (Quad V), r.Sublist E ∧
      E.length^4 ≤ 8*s.length^6*r.length ∧
      ∃ f : Quad V → Four V, Family s r f ∧
      ∀ e ∈ r, Reorder (convert e) (f e) ∧ Two g z k (f e) := by
  have each (e : Quad V) : ∃ p, e ∈ E → Reorder (convert e) p ∧ Isolated g p := by
    by_cases he : e ∈ E
    · obtain ⟨p,hr,hi⟩ := isolate_Q hc (h.member e he) (h.distinct e he) (hp e he)
      exact ⟨p,fun _ => ⟨hr,hi⟩⟩
    · exact ⟨convert e,fun hh => False.elim (he hh)⟩
  let f := fun e => Classical.choose (each e)
  have hf (e : Quad V) (he : e ∈ E) : Reorder (convert e) (f e) ∧ Isolated g (f e) :=
    Classical.choose_spec (each e) he
  have hf' : Family s E f := h.relabel (fun e he => (hf e he).1.1)
    (fun e he => (hf e he).1.2)
  obtain ⟨z,hz,k,hk,r,hr,hbound,hball⟩ :=
    common_ball hc hs hn hf' (fun e he => (hf e he).2)
  exact ⟨z,hz,k,hk,r,hr,hbound,f,hf'.sub hr,
    fun e he => ⟨(hf e (hr.subset he)).1,hball e he⟩⟩

def order : CapChart101.Role → Nat
  | .A => 0
  | .B => 1
  | .C => 2
  | .D => 3

theorem pair_order {role : V → CapChart101.Role} {e : Quad V}
    (hr : (convert e).Aligned role) {a b : V}
    (h : (a,b) ∈ edges e) : order (role a) < order (role b) := by
  obtain ⟨hA,hB,hC,hD⟩ := hr
  simp only [convert] at hA hB hC hD
  simp [edges] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [hA,hB,hC,hD,order]

theorem unoriented {a b : V} {e : Quad V} (hne : a ≠ b)
    (ha : (convert e).Uses a) (hb : (convert e).Uses b) :
    (a,b) ∈ edges e ∨ (b,a) ∈ edges e := by
  simp [convert,CapRoles101.Quad.Uses] at ha hb
  simp [edges]
  grind

theorem directed_family (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ r : List (Quad V), r.Sublist E ∧ E.length ≤ 256*r.length ∧ Family s r convert := by
  obtain ⟨role,r,hr,hb,hrole⟩ := CapRoles101.coherent_roles s E convert hm
    (fun e h => convert_distinct (hp e h))
  refine ⟨r,hr,hb,he.sublist hr,fun e h => hm _ (hr.subset h),
    fun e h => convert_distinct (hp _ (hr.subset h)),?_⟩
  intro e he' f hf a b hn hae hbe haf hbf
  have h := hu e (hr.subset he') f (hr.subset hf)
  rcases unoriented hn hae hbe with h₁|h₁ <;> rcases unoriented hn haf hbf with h₂|h₂
  · exact h _ h₁ h₂
  · have := pair_order (hrole e he') h₁
    have := pair_order (hrole f hf) h₂
    omega
  · have := pair_order (hrole e he') h₁
    have := pair_order (hrole f hf) h₂
    omega
  · exact h _ h₁ h₂

theorem support_ball (hc : Close s g) (hs : s.Nodup) (hn : 0 < s.length)
    (he : E.Nodup) (hp : ∀ e ∈ E, proper e)
    (hm : ∀ e ∈ E, e.a ∈ s ∧ e.b ∈ s ∧ e.c ∈ s ∧ e.d ∈ s)
    (hu : ∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ edges e, p ∈ edges f → e=f) :
    ∃ z ∈ s, ∃ k : Nat, 0 < k ∧ ∃ r : List (Quad V), r.Sublist E ∧
      (pop E (fun e => 0 < Q g e))^4 ≤ (256^4*8)*s.length^6*r.length ∧
      ∃ f : Quad V → Four V, Family s r f ∧
      ∀ e ∈ r, 0 < Q g e ∧ Reorder (convert e) (f e) ∧ Two g z k (f e) := by
  let P := fun e => 0 < Q g e
  have ht := sub_choose E P
  obtain ⟨l,hl,hsize,hfam⟩ := directed_family (s := s) (he.sublist ht)
    (fun _ h => hp _ (ht.subset h)) (fun _ h => hm _ (ht.subset h))
    (fun _ h _ h' => hu _ (ht.subset h) _ (ht.subset h'))
  obtain ⟨z,hz,k,hk,r,hr,hbound,f,hf,hdata⟩ :=
    Q_ball hc hs hn hfam (fun e h => ((mem_choose E P).mp (hl.subset h)).2)
  refine ⟨z,hz,k,hk,r,(hr.trans hl).trans ht,?_,f,hf,?_⟩
  · rw [← select_length]
    apply Nat.le_trans (Nat.pow_le_pow_left hsize _)
    rw [Nat.mul_pow]
    have := Nat.mul_le_mul_left (256^4) hbound
    grind
  · exact fun e h => ⟨((mem_choose E P).mp (hl.subset (hr.subset h))).2,hdata e h⟩

end
end CapBall101

#print axioms CapBall101.rank_pivot
#print axioms CapBall101.isolate_Q
#print axioms CapBall101.common_ball
#print axioms CapBall101.Q_ball
#print axioms CapBall101.support_ball

