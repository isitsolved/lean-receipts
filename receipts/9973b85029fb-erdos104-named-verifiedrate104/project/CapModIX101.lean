import CapCapacityIX101

/- Exchange and exact savings in a quotient by an arbitrary finite span. -/
namespace CapWindowIX101
open Lean.Grind Classical CapVal101 CapAD101
noncomputable section
set_option maxHeartbeats 1800000
variable {F ω ι α : Type} [Field F] {v : ω → Place F} {d : Divisors v}
  {P : F → Prop} {s : List F} {b : Basis d P s}
  {X Y : ι → F} {W U B C D S : List (ι → F)}
  {A : α → ι → F} {V : List α} {p : Nat}


def Free (d : Divisors v) (W : List (ι → F)) : List (ι → F) → Prop
  | [] => True
  | X::U => ¬ VSpan d (U++W) X ∧ Free d W U

theorem Free.nodup (h : Free d W U) : U.Nodup := by
  induction U with
  | nil => simp
  | cons X U ih =>
    obtain ⟨hn,hu⟩ := h
    exact List.nodup_cons.mpr
      ⟨fun hx => hn (VSpan.self _ (List.mem_append_left _ hx)),ih hu⟩

theorem Free.replace (h : Free d W U) (sp : ∀ X∈U, VSpan d (D++W) X) :
    ∃ S : List (ι → F), S.length+U.length=D.length ∧
      ∀ Y∈D++W, VSpan d (S++U++W) Y := by
  induction U with
  | nil => exact ⟨D,by simp,fun _ hm => VSpan.self d (by simpa using hm)⟩
  | cons X U ih =>
    obtain ⟨hn,hi⟩ := h
    obtain ⟨S,hS,all⟩ := ih hi (fun _ hm => sp _ (List.mem_cons_of_mem _ hm))
    have hx := (sp X (by simp)).trans all
    rw [List.append_assoc] at hx
    obtain ⟨C,hC,hc⟩ := VSpan.swap_into hx hn
    rw [←List.append_assoc] at hc
    refine ⟨C,by rw [List.length_cons]; omega,?_⟩
    intro Y hy
    rw [List.append_assoc,List.cons_append]
    exact (all Y hy).trans hc

theorem Free.le (h : Free d W U) (sp : ∀ X∈U, VSpan d (D++W) X) :
    U.length ≤ D.length := by
  obtain ⟨_,hh,_⟩ := h.replace sp
  omega

theorem free_sublist (d : Divisors v) (W S : List (ι → F)) :
    ∃ U : List (ι → F), U.Sublist S ∧ Free d W U ∧ ∀ X∈S, VSpan d (U++W) X := by
  induction S with
  | nil => exact ⟨[],List.Sublist.refl _,by trivial,by simp⟩
  | cons X S ih =>
    obtain ⟨U,hu,hi,all⟩ := ih
    by_cases hv : VSpan d (U++W) X
    · refine ⟨U,hu.cons X,hi,?_⟩
      intro Y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact hv
      · exact all _ hm
    refine ⟨X::U,hu.cons_cons X,⟨hv,hi⟩,?_⟩
    intro Y hy
    rcases List.mem_cons.mp hy with rfl|hm
    · exact VSpan.self d (by simp)
    exact (all _ hm).mono (fun _ hmem => List.mem_cons_of_mem _ hmem)

def packet (s : List F) (X : ι → F) := s.map (fun x => times x X)

theorem fills_iff (b : Basis d P s) :
    Fills d P X W D ↔ ∀ Y∈packet s X, VSpan d (D++W) Y := by
  constructor
  · intro h Y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h _ (b.mem _ hx)
  intro h x hx
  exact ((b.span _ hx).map_times X).trans h

theorem packet_basis (b : Basis d P s) (X : ι → F) (W : List (ι → F)) :
    ∃ U : List (ι → F), U.Sublist (packet s X) ∧ Free d W U ∧
      Fills d P X W U ∧ U.length=defect b X W := by
  obtain ⟨U,hu,hi,hcov⟩ := free_sublist d W (packet s X)
  have fill := (fills_iff b).mpr hcov
  obtain ⟨D,len,hD⟩ := defect_attained b X W
  have hlo := hi.le (D:=D) (fun _ hm => (fills_iff b).mp hD _ (hu.subset hm))
  exact ⟨U,hu,hi,fill,Nat.le_antisymm (by omega) (defect_le b fill)⟩

theorem defect_save (b : Basis d P s) (hi : Free d W U)
    (hu : ∀ Y∈U, VSpan d (packet s X++W) Y)
    (hc : ∀ Y∈U, VSpan d (C++W) Y) :
    U.length + defect b X (C++W) ≤ defect b X W := by
  obtain ⟨D,len,hD⟩ := defect_attained b X W
  have cover : ∀ Y∈packet s X++W, VSpan d (D++W) Y := by
    intro Y hy
    rcases List.mem_append.mp hy with hm|hm
    · exact (fills_iff b).mp hD _ hm
    · exact VSpan.self _ (List.mem_append_right _ hm)
  obtain ⟨S,hs,all⟩ := hi.replace (D:=D) (fun Y hy => (hu _ hy).trans cover)
  have fill : Fills d P X (C++W) S := by
    intro x hx
    apply ((hD x hx).trans all).trans
    intro Y hy
    rw [List.append_assoc] at hy
    rcases List.mem_append.mp hy with hm|hm
    · exact VSpan.self _ (List.mem_append_left _ hm)
    rcases List.mem_append.mp hm with hm'|hm'
    · exact (hc _ hm').mono (fun _ hmem => List.mem_append_right _ hmem)
    exact VSpan.self _ (List.mem_append_right _ (List.mem_append_right _ hm'))
  have := defect_le b fill
  omega

theorem saturated_save (hs : Saturated b A V W p) {L : α → List (ι → F)}
    (free : ∀ i∈V, Free d W (L i))
    (own : ∀ i∈V, ∀ Y∈L i, VSpan d (packet s (A i)++W) Y)
    (share : ∀ i∈V, ∀ Y∈L i, VSpan d (C++W) Y) :
    p*mass V (fun i => (L i).length) ≤ V.length*C.length := by
  have hl := mass_mono (s:=V)
    (f:=fun i => (L i).length + defect b (A i) (C++W))
    (g:=fun i => defect b (A i) W)
    (fun i hi => defect_save b (free i hi) (own i hi) (share i hi))
  rw [mass_add] at hl
  have gain := Nat.mul_le_mul_left p hl
  rw [Nat.mul_add] at gain
  have bound := hs C
  unfold totalDefect at bound
  omega

end
end CapWindowIX101
#print axioms CapWindowIX101.Free.replace
#print axioms CapWindowIX101.packet_basis
#print axioms CapWindowIX101.saturated_save
