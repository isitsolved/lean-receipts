import Std
namespace Orbit7
set_option maxHeartbeats 1500000
abbrev I := Fin 7
def carry (i j k : I) := ((i.val*k.val%7)+(j.val*k.val%7))/7
theorem associative : ∀ i j k l : I,
    carry i j l + carry (i+j) k l =
    carry j k l + carry i (j+k) l := by decide +kernel

theorem descent : ∀ i j k m : I, m ≠ 0 →
    carry (m*i) (m*j) k = carry i j (m*k) := by decide +kernel

theorem degrees : ∀ i : I, i ≠ 0 →
    ((List.range 7).map (fun j => (i.val*j)%7)).sum=21 := by decide +kernel

variable {R : Type} [Lean.Grind.CommRing R]
def others (x : I → R) (j : I) : R :=
  ((List.finRange 7).map fun i => if i=j then 1 else x i).prod

theorem vanish (x : I → R) (i j : I) (h : x i=0) (hne : i ≠ j) :
    others x j=0 := by
  have aux : ∀ v : List I, i ∈ v →
      (v.map fun k => if k=j then (1:R) else x k).prod=0 := by
    intro v hv
    induction v with
    | nil => simp at hv
    | cons k ks ih =>
      rcases List.mem_cons.mp hv with he|hm
      · subst k
        simp [hne,h]
        grind
      · simp [ih hm]
        grind
  exact aux _ (by simp)

theorem weighted (x h : I → R) (i : I) (hi : x i=0) (v : List I) :
    (v.map fun j => others x j*h j).sum =
      (v.map fun j => others x j).sum*h i := by
  induction v with
  | nil => simp; grind
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    by_cases e : i=j
    · subst j
      grind
    · rw [vanish x i j hi e]
      grind

theorem kernel (x h : I → R) (i : I) (hi : x i=0)
    (inv : R) (hu : ((List.finRange 7).map fun j => others x j).sum*inv=1) :
    ((List.finRange 7).map fun j => others x j*h j).sum=0 ↔ h i=0 := by
  rw [weighted x h i hi]
  constructor
  · intro hm
    have e : h i=(((List.finRange 7).map fun j => others x j).sum*inv)*h i := by rw [hu];grind
    rw [e]
    grind
  · intro h0
    rw [h0]
    grind

theorem dimensions :
    9+6*6=45 ∧ 5+6*2=17 ∧ 28≥2*12+1 ∧ 42-12+1>3*(12-3+1) := by decide

#print axioms associative
#print axioms descent
#print axioms degrees
#print axioms vanish
#print axioms weighted
#print axioms kernel
#print axioms dimensions
end Orbit7
