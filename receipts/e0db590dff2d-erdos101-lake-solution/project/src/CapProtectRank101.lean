import CapInjectiveCycles101

/- Univariate specialization and rank transfer with no degree bound
on the number of individual tests. The only polynomial input is a
Horner representation. -/
namespace CapProtect101
open Lean.Grind Classical CapVal101 CapAD101
noncomputable section
set_option maxHeartbeats 1400000
variable {F K V I ω : Type} [Field F] [Field K] {n m : Nat}
    {f g : F → F} {s : List I} {C : List Nat} {j : Nat}
    {A : V → Nat → F} {S T : List V}


def Deg : Nat → (F → F) → Prop
  | 0,f => ∀ x, f x=f 0
  | n+1,f => ∃ g, Deg n g ∧ ∀ x, f x=f 0+x*g x

theorem Deg.lit (c : F) (n : Nat) : Deg n (fun _ => c) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    refine ⟨fun _ => 0,?_,fun _ => by grind⟩
    clear ih c
    induction n with
    | zero => intro x; rfl
    | succ n ih => exact ⟨_,ih,fun _ => by grind⟩

theorem Deg.up (h : Deg n f) : Deg (n+1) f := by
  induction n generalizing f with
  | zero =>
    exact ⟨_,lit 0 0,fun x => by have he : f x=f 0 := h x; grind⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := h
    exact ⟨g,ih hg,he⟩

theorem Deg.raise (h : Deg n f) (le : n≤m) : Deg m f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.up

theorem Deg.scale (h : Deg n f) (a : F) : Deg n (fun x => a*f x) := by
  induction n generalizing f with
  | zero => intro x; simp only; rw [show f x=f 0 from h x]
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := h
    exact ⟨_,ih hg,fun x => by have := he x; grind⟩

theorem Deg.add (h : Deg n f) (h' : Deg n g) : Deg n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; simp only; rw [show f x=f 0 from h x,show g x=g 0 from h' x]
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := h
    obtain ⟨q,hq,he'⟩ := h'
    exact ⟨_,ih hp hq,fun x => by have := he x; have := he' x; grind⟩

theorem Deg.mul (h : Deg n f) (h' : Deg m g) : Deg (n+m) (fun x => f x*g x) := by
  induction n generalizing f with
  | zero =>
    rw [Nat.zero_add,show (fun x => f x*g x)=(fun x => f 0*g x) by
      funext x; rw [show f x=f 0 from h x]]
    exact h'.scale _
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := h
    cases m with
    | zero =>
      rw [Nat.add_zero,show (fun x => f x*g x)=(fun x => g 0*f x) by
        funext x; have hx : g x=g 0 := h' x; grind]
      exact (show Deg (n+1) f from ⟨_,hp,he⟩).scale _
    | succ m =>
      obtain ⟨q,hq,he'⟩ := h'
      rw [show n+1+(m+1)=n+(m+1)+1 by omega]
      have h₁ := (hq.scale (f 0)).raise (show m≤n+(m+1) by omega)
      have h₂ := ih hp
      exact ⟨_,h₁.add h₂,fun x => by have := he x; have := he' x; grind⟩


theorem Deg.factor (h : Deg (n+1) f) (a : F) :
    ∃ p, Deg n p ∧ ∀ x, f x-f a=(x-a)*p x := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g,hg,he⟩ := h
    refine ⟨_,hg,?_⟩
    intro x
    have h₁ : g x=g 0 := hg x
    have h₂ : g a=g 0 := hg a
    have := he x
    have := he a
    grind
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := h
    obtain ⟨p,hp,he'⟩ := ih hg
    refine ⟨_,hg.add (hp.up.scale a),?_⟩
    intro x
    have := he x
    have := he a
    have := he' x
    grind

theorem Deg.stable [IsCharP F 0] (h : Deg n f) {a : F} (ha : f a≠0) :
    ∃ N : Nat, ∀ k≥N, f (cn F k)≠0 := by
  induction n generalizing f with
  | zero =>
    refine ⟨0,?_⟩
    intro k _
    rw [show f (cn F k)=f 0 from h _,←(show f a=f 0 from h a)]
    exact ha
  | succ n ih =>
    by_cases hz : ∃ k, f (cn F k)=0
    · obtain ⟨k,hk⟩ := hz
      obtain ⟨p,hp,he⟩ := h.factor (cn F k)
      have hne : p a≠0 := by
        intro hh; have h₁ := he a; rw [hh,hk] at h₁; grind
      obtain ⟨N,hN⟩ := ih hp hne
      refine ⟨N+k+1,?_⟩
      intro j hj h₀
      have hd : cn F j≠cn F k := by
        intro heq
        rw [cn,cn,IsCharP.ofNat_ext_iff 0] at heq
        simp at heq
        omega
      have hn := hN j (by omega)
      have hx := he (cn F j)
      rw [h₀,hk] at hx
      grind
    exact ⟨0,fun i _ he => hz ⟨i,he⟩⟩

def Poly (f : F → F) := ∃ n, Deg n f

theorem Poly.lit (a : F) : Poly (fun _ => a) := ⟨_,Deg.lit _ 0⟩

theorem Poly.pencil (h : Pencil f) : Poly f := ⟨1,_,Deg.lit _ 0,h⟩

theorem Poly.mul (h : Poly f) (h' : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨_,hg⟩ := h'
  exact ⟨_,hf.mul hg⟩

theorem Poly.add (h : Poly f) (h' : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨n,hf⟩ := h
  obtain ⟨m,hg⟩ := h'
  exact ⟨n+m,(hf.raise (by omega)).add (hg.raise (by omega))⟩

theorem Poly.sub (h : Poly f) (h' : Poly g) : Poly (fun x => f x-g x) := by
  rw [show (fun x => f x-g x)=(fun x => f x+(-1)*g x) by funext; grind]
  exact h.add ((lit (-1)).mul h')


def line (C : List Nat) (A : V → Nat → F) (c : Nat → F) (i : V) :=
  fs C (fun j => A i j*c j)

def Full (C : List Nat) (A : V → Nat → F) (S : List V) :=
  ∀ c, (∀ i∈S, line C A c i=0) → ∀ j∈C, c j=0

def elim (A : V → Nat → F) (u : V) (j : Nat) (i : V) (k : Nat) :=
  A u j*A i k-A i j*A u k

theorem line_elim (A : V → Nat → F) (u : V) (j : Nat) (C : List Nat)
    (c : Nat → F) (i : V) :
    line C (elim A u j) c i=A u j*line C A c i-A i j*line C A c u := by
  unfold line
  rw [←fs_mul,←fs_mul,←fs_sub]
  apply fs_congr
  intro k _
  unfold elim
  grind

theorem line_cons (A : V → Nat → F) (C : List Nat) (j : Nat)
    (c : Nat → F) (i : V) :
    line (j::C) A c i=A i j*c j+line C A c i := fs_cons _ _ _

theorem Full.pivot (h : Full (j::C) A S) : ∃ i∈S, A i j≠0 := by
  apply Classical.byContradiction; intro hn
  let c : Nat → F := fun k => if k=j then 1 else 0
  have hz (i) (hi : i∈S) : line (j::C) A c i=0 := by
    apply fs_vanish
    intro k _
    have h₁ : A i j=0 := Classical.byContradiction (fun he => hn ⟨i,hi,he⟩)
    unfold c
    split <;> grind
  have := h c hz j List.mem_cons_self
  simp [c] at this
  grind

theorem Full.reduce (h : Full (j::C) A S) (nj : j∉C) {u : V} (hu : A u j≠0) :
    Full C (elim A u j) S := by
  intro c hz
  let f : Nat → F := fun k => if k=j then -line C A c u/A u j else c k
  have hf (i : V) : line C A f i=line C A c i := by
    apply fs_congr
    intro k hk
    simp [f,show k≠j by intro he; exact nj (he ▸ hk)]
  have hh (i) (hi : i∈S) : line (j::C) A f i=0 := by
    have he := hz i hi
    rw [line_elim] at he
    rw [line_cons,hf]
    have h₁ : f j= -line C A c u/A u j := by simp [f]
    rw [h₁]
    grind
  intro k hk
  have h₀ := h f hh k (List.mem_cons_of_mem _ hk)
  simpa [f,show k≠j by intro he; exact nj (he ▸ hk)] using h₀

theorem Full.lift {u : V} (h : Full C (elim A u j) S) (hip : u∈S) (hu : A u j≠0) :
    Full (j::C) A S := by
  intro c hz k hk
  have he (i) (hi : i∈S) : line C A c i= -(A i j*c j) := by
    have h₁ := hz i hi
    rw [line_cons] at h₁
    grind
  have hh (i) (hi : i∈S) : line C (elim A u j) c i=0 := by
    rw [line_elim,he i hi,he u hip]
    grind
  have h₀ := h c hh
  rcases List.mem_cons.mp hk with rfl|hm
  · have hs : line C A c u=0 := by
      apply fs_vanish
      intro l hl
      rw [h₀ l hl]; grind
    rw [he u hip] at hs
    grind
  exact h₀ k hm


def ForBig (p : Nat → Prop) := ∃ N, ∀ n≥N, p n

theorem ForBig.all {P : I → Nat → Prop} (s : List I) (h : ∀ i∈s, ForBig (P i)) :
    ForBig (fun n => ∀ i∈s, P i n) := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a t ih =>
    obtain ⟨m,hm⟩ := h a List.mem_cons_self
    obtain ⟨k,hk⟩ := ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    refine ⟨m+k,?_⟩
    intro n hn i hi
    rcases List.mem_cons.mp hi with rfl|he
    · exact hm _ (by omega)
    exact hk n (by omega) _ he

theorem ForBig.subs (s : List V) (P : List V → Nat → Prop)
    (h : ∀ r, r.Sublist s → ForBig (P r)) :
    ForBig (fun n => ∀ r, r.Sublist s → P r n) := by
  induction s generalizing P with
  | nil =>
    obtain ⟨m,hm⟩ := h [] (List.Sublist.refl _)
    refine ⟨m,?_⟩
    intro n hn r hr
    rw [List.sublist_nil.mp hr]
    exact hm n hn
  | cons a t ih =>
    obtain ⟨m,hm⟩ := ih P (fun r hr => h _ (hr.cons _))
    obtain ⟨k,hk⟩ := ih (fun r => P (a::r)) (fun r hr => h _ (hr.cons_cons _))
    refine ⟨m+k,?_⟩
    intro n hn r hr
    rcases List.sublist_cons_iff.mp hr with he | ⟨ts,rfl,hsub⟩
    · exact hm n (by omega) _ he
    exact hk n (by omega) _ hsub

theorem Full.stable [IsCharP F 0] {B : F → V → Nat → F} {a : F}
    (nd : C.Nodup) (h : Full C (B a) S)
    (poly : ∀ i k, Poly (fun x => B x i k)) :
    ForBig (fun n => Full C (B (cn F n)) S) := by
  induction C generalizing B with
  | nil => exact ⟨0,fun _ _ _ _ _ hm => False.elim (List.not_mem_nil hm)⟩
  | cons j C ih =>
    obtain ⟨nj,nc⟩ := List.nodup_cons.mp nd
    obtain ⟨u,hu,hp⟩ := h.pivot
    obtain ⟨_,deg⟩ := poly u j
    obtain ⟨m,hm⟩ := deg.stable hp
    let T := fun x => elim (B x) u j
    have ht (i) (k) : Poly (fun x => T x i k) :=
      ((poly u j).mul (poly i k)).sub ((poly i j).mul (poly u k))
    obtain ⟨n,hn⟩ := ih (B:=T) nc (h.reduce nj hp) ht
    exact ⟨m+n,fun k hk => (hn k (by omega)).lift hu (hm k (by omega))⟩

/-- A partial correspondence is enough. It may be the graph of a
field embedding on just the finitely generated coefficient field. -/
structure CopyRel (F K : Type) [Field F] [Field K] where
  rel : F → K → Prop
  one : rel 1 1
  nz : ∀ {x y}, rel x y → x≠0 → y≠0
  sub : ∀ {a b x y}, rel a x → rel b y → rel (a-b) (x-y)
  mul : ∀ {a b x y}, rel a x → rel b y → rel (a*b) (x*y)

theorem Full.copy (ρ : CopyRel F K) {B : V → Nat → K} (nd : C.Nodup)
    (h : Full C A S) (pair : ∀ i∈S, ∀ j∈C, ρ.rel (A i j) (B i j)) :
    Full C B S := by
  induction C generalizing A B with
  | nil => exact fun _ _ _ hm => False.elim (List.not_mem_nil hm)
  | cons j C ih =>
    obtain ⟨nj,nc⟩ := List.nodup_cons.mp nd
    obtain ⟨u,hu,hp⟩ := h.pivot
    apply Full.lift (u:=u) _ hu (ρ.nz (pair _ hu j List.mem_cons_self) hp)
    apply ih nc (h.reduce nj hp)
    intro i hi k hk
    have hk' := List.mem_cons_of_mem j hk
    exact ρ.sub (ρ.mul (pair u hu _ List.mem_cons_self) (pair i hi k hk'))
      (ρ.mul (pair i hi _ List.mem_cons_self) (pair u hu k hk'))

end
end CapProtect101
#print axioms CapProtect101.Deg.stable
#print axioms CapProtect101.Full.reduce
#print axioms CapProtect101.Full.lift
#print axioms CapProtect101.ForBig.subs
#print axioms CapProtect101.Full.stable
#print axioms CapProtect101.Full.copy
