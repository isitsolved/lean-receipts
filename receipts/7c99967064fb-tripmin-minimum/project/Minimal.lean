import Series
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace GF
def divisible (x : Int) := ∃ k : Int, x = 17*k
theorem divAdd {x y : Int} (a : Int) (h : divisible x) (g : divisible y) :
    divisible (a*x + y) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := g
  exact ⟨a*s+t,by grind⟩
theorem divAct (p : P) (f : S) (n : Nat)
    (h : ∀ i, i ≤ n → n < i+p.length → divisible (f i)) : divisible (act p f n) := by
  induction p generalizing n with
  | nil => exact ⟨0,rfl⟩
  | cons a p ih =>
    simp only [List.length_cons] at h
    cases n with
    | zero =>
      rw [hd]
      simpa using divAdd a (h 0 (Nat.le_refl _) (by omega)) (show divisible 0 from ⟨0,rfl⟩)
    | succ n =>
      rw [tl]; apply divAdd _ (h _ (Nat.le_refl _) (by omega))
      exact ih n fun i e d => h i (by omega) (by omega)
theorem lastEq (p : P) (a : Int) (f : S) (n : Nat) :
    act (p++[a]) f (n+p.length) = act p f (n+p.length) + a*f n := by
  induction p with
  | nil => cases n <;> simp [act,sm,add,z,zero]
  | cons b p ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc,tl,tl,ih,Int.add_assoc]
theorem reverseDiv (p : P) (a : Int) (u : a=1 ∨ a= -1 ∨ a=2 ∨ a= -2) (f : S)
    (hf : ∃ k, Ends f k)
    (h : ∀ i, divisible (act (p++[a]) f (i+p.length))) : ∀ i, divisible (f i) := by
  obtain ⟨k,hk⟩ := hf
  suffices ∀ b i, k ≤ i+b → divisible (f i) from fun i => this k i (by omega)
  intro b
  induction b with
  | zero =>
    intro i hi
    rw [hk i (by omega)]
    exact ⟨0,rfl⟩
  | succ b ih =>
    intro i hi
    have d := divAct p f (i+p.length) fun j _ e => ih j (by omega)
    have t := h i
    rw [lastEq] at t
    obtain ⟨v,hv⟩ := t
    obtain ⟨w,hw⟩ := d
    rcases u with rfl|rfl|rfl|rfl
    · exact ⟨v-w,by omega⟩
    · exact ⟨w-v,by omega⟩
    · exact ⟨9*(v-w) - f i,by omega⟩
    · exact ⟨9*(w-v) - f i,by omega⟩
def Bez (p q a b c : P) : Prop :=
  add (act a (cf p)) (act b (cf q)) = add one (sm 17 (cf c))
def Rel (f : S) (r : P) := ∃ k, Ends (act r f) k
def Minimal (f : S) (d : Nat) := ∀ r : P, r.length ≤ d → Rel f r → cf r = zero
theorem divAll (p q a b c : P) (u : Int) (hu : u=1 ∨ u= -1 ∨ u=2 ∨ u= -2)
    (h : Bez p (q++[u]) a b c) (f : S) (hf : act (q++[u]) f = cf p)
    (r : P) (hr : r.length ≤ q.length) (e : Rel f r) : ∀ i, divisible (cf r i) := by
  let s := add (act a (act r f)) (act b (cf r))
  have hs : ∃ k, Ends s k := by
    obtain ⟨k,g⟩ := e
    refine ⟨a.length+k+b.length+r.length,?_⟩
    intro n hn
    unfold s add
    rw [finiteAct a g n (by omega),finiteAct b (ends r) n (by omega)]
    rfl
  have eq : act (q++[u]) s = add (cf r) (sm 17 (act r (cf c))) := by
    unfold s
    rw [actAdd,actComm _ a,actComm (q++[u]) r,hf,actComm (q++[u]) b,
        comm (q++[u]) r,actComm a r,actComm b r,← actAdd,h,actAdd,actOne,actSm]
  have divs : ∀ i, divisible (s i) := by
    apply reverseDiv q u hu s hs
    intro i
    rw [eq]
    unfold add sm
    rw [ends r _ (by omega),Int.zero_add]
    exact ⟨_,rfl⟩
  intro i
  have d := divAct (q++[u]) s i (fun j _ _ => divs j)
  rw [eq] at d
  obtain ⟨w,hw⟩ := d
  unfold add sm at hw
  exact ⟨w-act r (cf c) i,by omega⟩
theorem actScale (r : P) (a : Int) (f : S) :
    act (r.map (a*·)) f = sm a (act r f) := by
  induction r with
  | nil => funext n; simp [act,sm,zero]
  | cons b r ih => funext n; cases n <;> simp only [List.map,hd,tl,ih,sm] <;> grind
theorem divide (r : P) (h : ∀ i, divisible (cf r i)) :
    ∃ t : P, r = t.map (17*·) := by
  induction r with
  | nil => exact ⟨[],rfl⟩
  | cons a r ih =>
    obtain ⟨v,hv⟩ := h 0
    change a=17*v at hv
    obtain ⟨t,ht⟩ := ih (fun i => h (i+1))
    exact ⟨v::t, by rw [hv,ht,List.map]⟩
theorem minimal (p q a b c : P) (u : Int) (hu : u=1 ∨ u= -1 ∨ u=2 ∨ u= -2)
    (h : Bez p (q++[u]) a b c) (f : S) (hf : act (q++[u]) f = cf p) :
    Minimal f q.length := by
  intro r hr e
  funext i
  suffices ∀ k (t : P), t.length ≤ q.length → Rel f t → (cf t i).natAbs ≤ k → cf t i = 0 from
    this _ r hr e (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro t _ _ hi;omega
  | succ k ih =>
    intro t ht et hi
    obtain ⟨s,rfl⟩ := divide t (divAll p q a b c u hu h f hf t ht et)
    rw [cfScale] at hi ⊢
    unfold sm at hi ⊢
    have es : Rel f s := by
      obtain ⟨j,hj⟩ := et
      refine ⟨j,fun n hn => ?_⟩
      have e := hj n hn
      rw [actScale] at e
      unfold sm at e
      omega
    rw [ih s (by simpa using ht) es (by omega)]
    rfl
theorem byCert (p q a b c init : P) (u : Int) (hu : u=1 ∨ u= -1 ∨ u=2 ∨ u= -2)
    (hq : q=init++[u]) (h : Bez p q a b c) (f : S) (hf : act q f = cf p) :
    Minimal f (q.length-1) := by
  subst q; simpa using minimal p init a b c u hu h f hf
#print axioms minimal
end GF
