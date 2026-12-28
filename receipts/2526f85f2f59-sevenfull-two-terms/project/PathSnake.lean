import PathLower

/-!
# Alternating paths through successive strips
We parameterize a vertex by a strip q and a local time r. Times
0,...,2B-1 traverse a strip. Time 2B is the bridge to the next strip.
-/

namespace ASMPath
set_option maxHeartbeats 4000000
variable {N A B S i j q r t u : ℕ} {w : ℕ → Bool}

def stripX (B q r : ℕ) : ℤ := 3*(q:ℤ) + if r = 2*B then 2 else (r%2:ℕ)
def stripY (B q r : ℕ) : ℤ := if q%2=0 then r else 2*(B:ℤ)-1-r
def closePair (x y x' y' : ℤ) :=
  x-1 ≤ x' ∧ x' ≤ x+1 ∧ y-1 ≤ y' ∧ y' ≤ y+1

theorem strip_close (hB : 1 ≤ B) (hr : r ≤ 2*B) (hu : u ≤ 2*B)
    (hqt : q ≤ t) (h : q=t → r<u) :
    closePair (stripX B q r) (stripY B q r) (stripX B t u) (stripY B t u) ↔
      (q=t ∧ r+1=u) ∨ (q+1=t ∧ r=2*B ∧ u=0) := by
  unfold closePair stripX stripY
  by_cases e : q=t
  · subst t
    have := h rfl
    split_ifs <;> omega
  by_cases f : q+1=t
  · subst t
    split_ifs <;> omega
  split_ifs <;> omega

def block (B i : ℕ) := i / (2*B+1)
def tick (B i : ℕ) := i % (2*B+1)
def xx (B i : ℕ) := stripX B (block B i) (tick B i)
def yy (B i : ℕ) := stripY B (block B i) (tick B i)

theorem tick_bound (B i : ℕ) : tick B i ≤ 2*B :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))

theorem split_index (B i : ℕ) : tick B i + (2*B+1) * block B i = i :=
  Nat.mod_add_div _ _

theorem close_index (hB : 1 ≤ B) (hij : i<j) :
    closePair (xx B i) (yy B i) (xx B j) (yy B j) ↔ i+1=j := by
  have he := split_index B i
  have hf := split_index B j
  have h₁ := tick_bound B i
  have h₂ := tick_bound B j
  have hl : block B i ≤ block B j := Nat.div_le_div_right hij.le
  have same (h : block B i = block B j) : tick B i < tick B j := by
    rw [h] at he
    omega
  rw [xx,yy,xx,yy,strip_close hB h₁ h₂ hl same]
  by_cases e : block B i = block B j
  · rw [e] at he ⊢
    omega
  by_cases e' : block B i+1 = block B j
  · rw [← e',Nat.mul_add,Nat.mul_one] at hf
    omega
  have h := Nat.mul_le_mul_left (2*B+1) (show block B i+2 ≤ block B j by omega)
  rw [Nat.mul_add] at h
  omega

theorem strip_range (_hB : 1 ≤ B) (hr : r ≤ 2*B)
    (hq : q < S) (hbr : q+1 = S → r < 2*B) (hs : 3*S ≤ 2*A+2) :
    0 ≤ stripX B q r ∧ stripX B q r ≤ 2*(A:ℤ) ∧
    -1 ≤ stripY B q r ∧ stripY B q r ≤ 2*(B:ℤ)+1 ∧
    stripX B q r % 2 = (q+r:ℕ)%2 ∧ stripY B q r % 2 = (q+r:ℕ)%2 := by
  unfold stripX stripY
  split_ifs <;> omega

theorem index_range (hB : 1 ≤ B) (hs : 3*S ≤ 2*A+2) (h : i+1 < (2*B+1)*S) :
    0 ≤ xx B i ∧ xx B i ≤ 2*(A:ℤ) ∧
    -1 ≤ yy B i ∧ yy B i ≤ 2*(B:ℤ)+1 ∧
    xx B i % 2 = (i:ℤ)%2 ∧ yy B i % 2 = (i:ℤ)%2 := by
  have he := split_index B i
  have hq : block B i < S :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*B+1)).mpr (by rw [Nat.mul_comm]; omega)
  have hbr : block B i+1 = S → tick B i < 2*B := by
    intro eq
    rw [←eq,Nat.mul_add,Nat.mul_one] at h
    omega
  have hr := strip_range hB (tick_bound B i) hq hbr hs
  have eq : (2*B+1) * block B i = 2*(B*block B i) + block B i := by ring
  rw [eq] at he
  unfold xx yy
  omega

def decode (A B : ℕ) (x y : ℤ) : V :=
  ⟨x/2,(y+1)/2,B+x%2-(y+1)/2,A-x%2-x/2⟩

def snake (A B i : ℕ) : V := decode A B (xx B i) (yy B i)

theorem snake_valid (hB : 1 ≤ B) (hs : 3*S ≤ 2*A+2) (h : i+1 < (2*B+1)*S) :
    Valid ((A:ℤ)+B) (snake A B i) := by
  have := index_range hB hs h
  simp only [Valid,mass,snake,decode]
  omega

theorem decode_goes (A B : ℕ) (x y x' y' : ℤ) (s : Bool) (h : x%2=y%2) (h' : x'%2=y'%2) :
    Goes s (decode A B x y) (decode A B x' y') →
    closePair x y x' y' := by
  cases s <;> simp only [Goes,LEp,decode,closePair,if_true,Bool.false_eq_true,if_false] <;> omega

theorem decode_step (A B : ℕ) (x y x' y' : ℤ) (s : Bool) (h : x%2=y%2)
    (h' : x'%2=y'%2) (hd : x%2 ≠ x'%2) (hc : closePair x y x' y') :
    Goes s (decode A B x y) (decode A B x' y') ↔ s = decide (x%2 = 0) := by
  unfold closePair at hc
  cases s <;> simp [Goes,LEp,decode] <;> omega

def upWord (i : ℕ) := decide (i%2=0)

theorem up_alternating (N : ℕ) : Alternating N upWord := by
  intro i _
  unfold upWord
  by_cases hi : i%2=0
  · simp [hi,show (i+1)%2 ≠ 0 by omega]
  · simp [hi,show (i+1)%2 = 0 by omega]

theorem snake_comparison (hB : 1 ≤ B) (hs : 3*S ≤ 2*A+2)
    (hj : j+1 < (2*B+1)*S) (hij : i < j) (s : Bool) :
    Goes s (snake A B i) (snake A B j) ↔ i+1=j ∧ upWord i = s := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := index_range hB hs (show i+1 < (2*B+1)*S by omega)
  obtain ⟨_,_,_,_,h₃,h₄⟩ := index_range hB hs hj
  have h := h₁.trans h₂.symm
  have h' := h₃.trans h₄.symm
  by_cases e : i+1=j
  · have hh := decode_step A B _ _ _ _ s h h' (by omega) ((close_index hB hij).mpr e)
    rw [snake,snake,hh,h₁]
    have he : (i:ℤ)%2=0 ↔ i%2=0 := by omega
    simp [upWord,e,he,eq_comm]
  · exact ⟨fun g => False.elim
      (e ((close_index hB hij).mp (decode_goes A B _ _ _ _ s h h' g))),
      fun g => False.elim (e g.1)⟩

theorem equal_rank {x y : V} {s : Bool} (hm : mass x = mass y)
    (h : Goes s x y) (hr : rank x = rank y) : x = y := by
  cases s <;> simp [Goes,LEp,mass,rank] at hm h hr <;> apply ASMPath.ext <;> omega

theorem no_middle {x y z : V} {s : Bool} (hm : mass x = mass z) (hm' : mass z = mass y)
    (h : Between s x y z) (h₁ : rank x ≤ rank y + 1) (h₂ : rank y ≤ rank x + 1) :
    z=x ∨ z=y := by
  have he : rank x = rank z ∨ rank z = rank y := by
    cases s <;> simp [Between,Goes,LEp,rank] at h h₁ h₂ ⊢ <;> omega
  rcases he with e|e
  · exact Or.inl (equal_rank hm h.1 e).symm
  · exact Or.inr (equal_rank hm' h.2 e)

theorem snake_embedding (hB : 1 ≤ B) (hs : 3*S ≤ 2*A+2) (hn : N+2 ≤ (2*B+1)*S) :
    Embedded N ((A:ℤ)+B) upWord (snake A B) := by
  have hv (i : ℕ) (hi : i ≤ N) := snake_valid hB hs (i:=i) (by omega)
  constructor
  · exact hv
  · intro i j hij hj s
    rw [snake_comparison hB hs (by omega) hij]
    constructor
    · rintro ⟨e,h⟩ k hk hk'
      rw [show k=i by omega,h]
    · intro h
      exact ⟨alternating_short (up_alternating N) h hij hj,h _ (by omega) hij⟩
  · intro i j hij hj s z hz hb
    have h₁ := (hv i (by omega)).1.trans hz.1.symm
    have h₂ := hz.1.trans (hv j hj).1.symm
    have hr (i : ℕ) :
        (B:ℤ) ≤ rank (snake A B i) ∧ rank (snake A B i) ≤ (B:ℤ)+1 := by
      simp only [rank,snake,decode]
      omega
    have := hr i
    have := hr j
    rcases no_middle h₁ h₂ hb (by omega) (by omega) with rfl|rfl
    · exact ⟨i,by omega,by omega,rfl⟩
    · exact ⟨j,by omega,by omega,rfl⟩

def mirror (x : V) : V := ⟨x.b,x.a,x.d,x.c⟩

theorem twice_mirror (x : V) : mirror (mirror x) = x := rfl

theorem mirror_valid {m : ℤ} {x : V} (h : Valid m x) : Valid m (mirror x) := by
  simp only [Valid,mass,mirror] at h ⊢
  omega

theorem mirror_goes (x y : V) (s : Bool) :
    Goes s (mirror x) (mirror y) ↔ Goes (!s) x y := by
  cases s <;> simp [Goes,mirror,LEp] <;> omega

theorem mirror_embedding {p : ℕ → V} {m : ℤ} (hp : Embedded N m w p) :
    Embedded N m (fun i => !(w i)) (fun i => mirror (p i)) := by
  constructor
  · exact fun i hi => mirror_valid (hp.valid _ hi)
  · intro i j hij hj s
    rw [mirror_goes,hp.induced _ _ hij hj]
    simp [Flat,Bool.not_eq_eq_eq_not]
  · intro i j hij hj s z hz hb
    obtain ⟨l,hl,hl',he⟩ := hp.convex i j hij hj (!s) _ (mirror_valid hz)
      ⟨(mirror_goes _ (mirror z) _).mp hb.1,(mirror_goes (mirror z) _ _).mp hb.2⟩
    exact ⟨l,hl,hl',by rw [he,twice_mirror]⟩

theorem change_signs {p : ℕ → V} {m : ℤ} {v : ℕ → Bool} (hp : Embedded N m v p)
    (hw : Alternating N w) (hv : Alternating N v) (h : w 0 = v 0) : Embedded N m w p := by
  have he (i : ℕ) (hi : i<N) : w i = v i := by
    induction i with
    | zero => exact h
    | succ i ih => rw [hw i hi,hv i hi,ih (by omega)]
  refine ⟨hp.valid,?_,hp.convex⟩
  intro i j hij hj s
  rw [hp.induced _ _ hij hj]
  constructor
  · intro hf k hk hk'
    rw [he k (by omega),hf k hk hk']
  · intro hf k hk hk'
    rw [←he k (by omega),hf k hk hk']

theorem alternating_snake (hw : Alternating N w) (hB : 1 ≤ B) (hs : 3*S ≤ 2*A+2)
    (hn : N+2 ≤ (2*B+1)*S) : ∃ p, Embedded N ((A:ℤ)+B) w p := by
  have hp := snake_embedding hB hs hn
  by_cases e : w 0 = upWord 0
  · exact ⟨_,change_signs hp hw (up_alternating _) e⟩
  · have he : w 0 = !(upWord 0) := by
      cases h : w 0 <;> cases h' : upWord 0 <;> simp [h,h'] at e ⊢
    exact ⟨_,change_signs (mirror_embedding hp) hw
      (fun i hi => congrArg Bool.not (up_alternating N i hi)) he⟩

#print axioms snake_embedding
#print axioms alternating_snake
end ASMPath

