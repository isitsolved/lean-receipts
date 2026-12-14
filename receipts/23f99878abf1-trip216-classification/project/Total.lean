import Extremal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
namespace Trip
def extra : List (Rule × Family) := [
  ((.e, .e), .Nar),
  ((.e, .p12), .Nar),
  ((.e, .p13), .Fib),
  ((.e, .p23), .Nar),
  ((.e, .p123), .Nar),
  ((.e, .p132), .Nar),
  ((.p12, .e), .Fib),
  ((.p12, .p12), .Fib),
  ((.p12, .p13), .Fib),
  ((.p12, .p23), .Fib),
  ((.p12, .p123), .Fib),
  ((.p12, .p132), .Fib),
  ((.p13, .p13), .Fib),
  ((.p13, .p123), .Nar),
  ((.p23, .p13), .Fib),
  ((.p23, .p123), .Nar),
  ((.p123, .p13), .Fib),
  ((.p123, .p123), .Nar),
  ((.p132, .p13), .Fib),
  ((.p132, .p123), .Nar)]
def allPairs := table ++ extra
def allCases : List (Triple × Family) :=
  allPairs.flatMap fun r => perms.map fun p => (translate p r.1,r.2)
theorem more (F : Rule) (g : Family) (h : (F,g) ∈ extra) : M F = M (representative g) := by
  simp only [extra,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact narExact .e (by decide)
  · exact narExact .p12 (by decide)
  · exact fibExact (.e,.p13) (by decide)
  · exact narExact .p23 (by decide)
  · exact narExact .p123 (by decide)
  · exact narExact .p132 (by decide)
  · exact fibExact (.p12,.e) (by decide)
  · exact fibExact (.p12,.p12) (by decide)
  · exact fibExact (.p12,.p13) (by decide)
  · exact fibExact (.p12,.p23) (by decide)
  · exact fibExact (.p12,.p123) (by decide)
  · exact fibExact (.p12,.p132) (by decide)
  · exact fibExact (.p13,.p13) (by decide)
  · refine (flip_eq (G := (.e,.p12)) ?_).trans (narExact _ (by decide))
    intro b x
    cases b <;> simp [turn,step,go,perm,Nat.add_comm]
  · exact fibExact (.p23,.p13) (by decide)
  · refine (flip_eq (G := (.e,.p23)) ?_).trans (narExact _ (by decide))
    intro b x
    cases b <;> simp [turn,step,go,perm,Nat.add_comm]
  · exact fibExact (.p123,.p13) (by decide)
  · refine (flip_eq (G := (.e,.e)) ?_).trans (narExact _ (by decide))
    intro b x
    cases b <;> simp [turn,step,go,perm,Nat.add_comm]
  · exact fibExact (.p132,.p13) (by decide)
  · refine (flip_eq (G := (.e,.p132)) ?_).trans (narExact _ (by decide))
    intro b x
    cases b <;> simp [turn,step,go,perm,Nat.add_comm]
theorem allSame (F : Rule) (g : Family) (h : (F,g) ∈ allPairs) : M F = M (representative g) :=
  (List.mem_append.mp h).elim (same F g) (more F g)
theorem count216 : allCases.length = 216 ∧ (allCases.map Prod.fst).Nodup := by decide +kernel
theorem sizes :
    ([Family.Nar,.Fib,.Pad,.A485,.A486,.A487,.A488,.A489].map fun g =>
      (allCases.filter fun x => decide (x.2 = g)).length) = [60,72,24,12,12,12,12,12] := by decide +kernel
theorem every (t : Triple) : ∃ g, (t,g) ∈ allCases := by
  rcases t with ⟨p,q,r⟩
  let F : Rule := (compose q p, compose r p)
  have e : translate p F = (p,q,r) := by
    have aux (u v : Perm) : compose (compose u v) (inv v) = u := by cases u <;> cases v <;> rfl
    simp [F,translate,aux]
  have mem : ∀ a b : Perm, (a,b) ∈ allPairs.map Prod.fst := by
    intro a b; cases a <;> cases b <;> decide +kernel
  obtain ⟨⟨x,g⟩,hx,he⟩ := List.mem_map.mp (mem F.1 F.2)
  change x = F at he
  subst x
  exact ⟨g,List.mem_flatMap.mpr ⟨(F,g),hx,List.mem_map.mpr ⟨p,by cases p <;> decide,by simp [e]⟩⟩⟩
theorem representative_law (g : Family) : law g (M (representative g)) :=
  table_law _ _ (by cases g <;> decide +kernel)
theorem all216 (t : Triple) (g : Family) (h : (t,g) ∈ allCases) :
    rowProperty t (M (representative g)) ∧ law g (M (representative g)) := by
  obtain ⟨⟨F,z⟩,hf,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨p,_,e⟩ := List.mem_map.mp ht
  change (translate p F,z) = (t,g) at e
  cases e
  refine ⟨?_,representative_law g⟩
  rw [← allSame F g hf]
  exact fun n u => by rw [matchesFull]; exact full_max p F n u
#print axioms all216
#print axioms every
#print axioms count216
end Trip
