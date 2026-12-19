import CapAuxEmbed101
namespace CapAuxTest101
open Filter Classical
noncomputable section

open CapScaleVal101 CapAuxGerm101 CapAuxEmbed101 CapAuxSmall101 CapAuxTrace101 CapAuxBudget101
set_option maxHeartbeats 1600000
variable {β:Type} {K:IntermediateField RF AC} [FiniteDimensional RF K] {M:ℕ→ℕ}
  {P:G→Prop} {H:Map K M P}

def matchG (H:Map K M P) (x y:G) := ∃z:H.T,(z:G)=x ∧ (H.φ z:G)=y
theorem matchG.eq (h:matchG H x y) (h':matchG H u v) : x=u ↔ y=v := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  exact ⟨fun e=>by rw [show a=b from Subtype.ext e],fun e=>by rw [H.φ.injective (Subtype.ext e)]⟩

inductive Step where
  | keep | add | sub | mul | div
  deriving DecidableEq
instance : Fintype Step where
  elems := {.keep,.add,.sub,.mul,.div}
  complete x := by cases x <;> decide

def Step.calc {F:Type} [Field F] (s:Step) (a b:F) : F :=
  match s with
  | .keep => a
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a/b

theorem matchG.step (s:Step) (h:matchG H x y) (h':matchG H u v) :
    matchG H (s.calc x u) (s.calc y v) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := h'
  refine ⟨s.calc a b,?_,?_⟩
  · cases s <;> rfl
  · cases s <;> simp [Step.calc]

theorem calc_coe (s:Step) (x y:ℕ→AC) :
    s.calc (x:G) (y:G)=((fun j=>s.calc (x j) (y j)):G) := by
  cases s <;> rfl

def stage (S:Finset AC) (u w:β→AC) : ℕ→AC→AC→Prop
  | 0,x,y => (x∈S ∧ x=y) ∨ ∃i,u i=x ∧ w i=y
  | n+1,x,y => ∃s:Step,∃a b c d:AC,
      stage S u w n a b ∧ stage S u w n c d ∧ s.calc a c=x ∧ s.calc b d=y

theorem ev_witness {T:Type} [Nonempty T] {P:ℕ→T→Prop}
    (h:∀ᶠ j in U,∃z:T,P j z) : ∃f:ℕ→T,∀ᶠ j in U,P j (f j) := by
  have aux (j:ℕ) : ∃z:T,(∃a,P j a) → P j z := by
    by_cases hz:∃a,P j a
    · exact ⟨hz.choose,fun _=>hz.choose_spec⟩
    exact ⟨Classical.arbitrary T,fun h=>(hz h).elim⟩
  choose f hf using aux
  exact ⟨f,h.mono hf⟩

theorem transfer [Finite β] {S:ℕ→Finset AC} {u w:ℕ→β→AC}
    (hs:∀x:ℕ→AC,(∀ᶠj in U,x j∈S j)→P (x:G))
    (hu:∀i,matchG H ((fun j=>u j i):G) ((fun j=>w j i):G))
    (n:ℕ) (x y:ℕ→AC) (h:∀ᶠj in U, stage (S j) (u j) (w j) n (x j) (y j)) :
    matchG H x y := by
  induction n generalizing x y with
  | zero =>
    simp only [stage] at h
    rcases Ultrafilter.eventually_or.mp h with h|h
    · have hp := hs x (h.mono (fun _ h=>h.1))
      exact ⟨⟨x,H.contains _ hp⟩,rfl,(H.fixes _ hp).trans (Germ.coe_eq.mpr (h.mono (fun _ h=>h.2)))⟩
    obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
    have a : ((fun j=>u j i):G)=x := Germ.coe_eq.mpr (hi.mono (fun _ h=>h.1))
    have b : ((fun j=>w j i):G)=y := Germ.coe_eq.mpr (hi.mono (fun _ h=>h.2))
    rw [← a,← b]
    exact hu i
  | succ n ih =>
    simp only [stage] at h
    obtain ⟨s,hs'⟩ := Ultrafilter.eventually_exists_iff.mp h
    obtain ⟨a,ha⟩ := ev_witness hs'
    obtain ⟨b,hb⟩ := ev_witness ha
    obtain ⟨c,hc⟩ := ev_witness hb
    obtain ⟨d,hd⟩ := ev_witness hc
    have ex : s.calc (a:G) (c:G)=x :=
      (calc_coe s a c).trans (Germ.coe_eq.mpr (hd.mono (fun _ h=>h.2.2.1)))
    have ey : s.calc (b:G) (d:G)=y :=
      (calc_coe s b d).trans (Germ.coe_eq.mpr (hd.mono (fun _ h=>h.2.2.2)))
    rw [← ex,← ey]
    exact matchG.step s (ih a b (hd.mono (fun _ h=>h.1))) (ih c d (hd.mono (fun _ h=>h.2.1)))

def Faithful (S:Finset AC) (u w:β→AC) (n:ℕ) :=
  ∀x y a b:AC,stage S u w n x y → stage S u w n a b → (x=a ↔ y=b)

theorem eventually_faithful [Finite β] {S:ℕ→Finset AC} {u w:ℕ→β→AC}
    (hs:∀x:ℕ→AC,(∀ᶠj in U,x j∈S j)→P (x:G))
    (hu:∀i,matchG H ((fun j=>u j i):G) ((fun j=>w j i):G))
    (n:ℕ) : ∀ᶠj in U,Faithful (S j) (u j) (w j) n := by
  by_contra h
  have hn := Ultrafilter.eventually_not.mpr h
  unfold Faithful at hn
  simp only [not_forall] at hn
  obtain ⟨x,hx⟩ := ev_witness hn
  obtain ⟨y,hy⟩ := ev_witness hx
  obtain ⟨a,ha⟩ := ev_witness hy
  obtain ⟨b,hb⟩ := ev_witness ha
  have he := (transfer hs hu n x y (hb.mono (fun _ h=>h.1))).eq
    (transfer hs hu n a b (hb.mono (fun _ h=>h.2.1)))
  rw [Germ.coe_eq,Germ.coe_eq] at he
  by_cases ht : ∀ᶠj in U,x j=a j
  · obtain ⟨j,h₁,h₂,h₃⟩ := (hb.and (ht.and (he.mp ht))).exists
    exact h₁.2.2 (iff_of_true h₂ h₃)
  · have hv : ¬∀ᶠ j in U,y j=b j := mt he.mpr ht
    obtain ⟨j,h₁,h₂,h₃⟩ :=
      (hb.and ((Ultrafilter.eventually_not.mpr ht).and (Ultrafilter.eventually_not.mpr hv))).exists
    exact h₁.2.2 (iff_of_false h₂ h₃)


end
end CapAuxTest101
#print axioms CapAuxTest101.transfer
#print axioms CapAuxTest101.eventually_faithful
