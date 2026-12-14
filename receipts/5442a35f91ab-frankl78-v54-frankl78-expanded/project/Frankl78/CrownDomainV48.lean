import Frankl78.MasterScalar

/-! An exact, duplicate-free enumeration of the pre-pruning CrownScalar
domain. Use n,j,h,k,g,w,r as the iteration order. The three population
coordinates are uniquely determined, including on the boundary. -/
namespace Frankl78.CrownDomain48
private def extend {α : Type} (base n : Nat) (f : Nat → List α) : List (Nat × α) :=
  (List.range n).flatMap fun i => (f (base+i)).map (fun x => (base+i,x))

private theorem mem_extend {α : Type} {base n a : Nat} {x : α} {f : Nat → List α} :
    (a,x) ∈ extend base n f ↔ base≤a ∧ a<base+n ∧ x ∈ f a := by
  simp only [extend, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,y,hy,ha,hx⟩
    subst a
    subst x
    exact ⟨by omega,by omega,hy⟩
  · rintro ⟨ha,hN,hx⟩
    have he : base + (a-base) = a := by omega
    exact ⟨a-base,by omega,x,by rwa [he],he,rfl⟩

private theorem extend_nodup {α : Type} (base n : Nat) (f : Nat → List α)
    (hf : ∀ i, (f i).Nodup) : (extend base n f).Nodup := by
  unfold extend List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    exact List.Pairwise.map _ (fun a b h he => h (congrArg Prod.snd he)) (hf _)
  · apply List.Pairwise.imp _ (List.nodup_range (n:=n))
    intro a b hab x hx y hy he
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact hab (Nat.add_left_cancel (congrArg Prod.fst he))


abbrev Key := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def keys : List Key :=
  extend 13 5 fun n =>
    extend 0 2 fun j =>
      let lo := 2*(n-1-j)+8
      extend lo (39-lo) fun h =>
        extend h (39-h) fun k =>
          extend (if j=0 then 0 else 5) (if j=0 then 1 else k+1-h-5) fun _g =>
            extend h (k+1-h) fun w =>
              List.range (w+1-((2*k+2-h)/2+(n-1-j)))

theorem nodup : keys.Nodup := by
  unfold keys
  repeat' (apply extend_nodup; intro)
  exact List.nodup_range

set_option maxHeartbeats 2000000 in
theorem exact_domain (n j h k g w r a b B : Nat) :
    CrownScalar k j n r h g w a b B ↔
      (n,j,h,k,g,w,r) ∈ keys ∧
      a = h+j-n-r ∧ b = w-n-r ∧ B = 2*k-n-a-b-r := by
  simp only [keys,mem_extend,List.mem_range]
  unfold CrownScalar
  by_cases hj : j=0
  · simp only [hj,if_pos] <;> omega
  · simp only [if_neg hj] <;> omega

def joint (x : Key) : Nat := x.2.2.2.2.2.2

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem count_all : keys.length = 767 := by decide +kernel
theorem count_zero : (keys.filter (fun x => joint x == 0)).length = 230 := by decide +kernel
theorem count_positive : (keys.filter (fun x => 0 < joint x)).length = 537 := by decide +kernel

theorem new_row : CrownScalar 38 0 13 3 32 0 38 16 22 22 := by
  unfold CrownScalar
  decide

#print axioms exact_domain
#print axioms nodup
#print axioms count_all
#print axioms count_zero
#print axioms count_positive
end Frankl78.CrownDomain48
