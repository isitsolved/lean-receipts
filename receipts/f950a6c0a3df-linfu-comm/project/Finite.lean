import Parts
namespace LF
variable {α β : Type}

def total (xs : List α) (f : α → Rat) := (xs.map f).sum
@[simp] theorem total_nil (f : α → Rat) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Rat) :
    total (x::xs) f = f x + total xs f := rfl
theorem total_add (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs <;> simp only [total_nil,total_cons, *] <;> grind
theorem total_mul (xs : List α) (a : Rat) (f : α → Rat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs <;> simp only [total_nil,total_cons, *] <;> grind
theorem total_mul' (xs : List α) (a : Rat) (f : α → Rat) :
    total xs (fun x => f x * a) = total xs f * a := by
  induction xs <;> simp only [total_nil,total_cons, *] <;> grind
@[simp] theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [Rat.add_zero]
theorem total_congr {xs : List α} {f g : α → Rat}
    (h : ∀ a ∈ xs, f a = g a) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total_cons,h _ List.mem_cons_self,
      ih (fun x m => h _ (List.mem_cons_of_mem _ m))]
theorem total_app (xs ys : List α) (f : α → Rat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs <;> simp only [List.nil_append,List.cons_append,total_cons,total_nil, *] <;> grind
theorem total_map (xs : List α) (f : α → β) (g : β → Rat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total,Function.comp_def]
theorem total_flat (xs : List α) (f : α → List β) (g : β → Rat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs <;> simp_all [total_app]
theorem unique_map {xs : List α} {f : α → β} (h : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a=b) : (xs.map f).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ h
  exact fun {a b} ha hb ne e => ne (inj a ha b hb e)
theorem unique_flat {xs : List α} {f : α → List β} (h : xs.Nodup)
    (each : ∀ a ∈ xs, (f a).Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y ∈ f a, y ∈ f b → a=b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨nm,w⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨each _ List.mem_cons_self,ih w
      (fun x m => each _ (by simp [m])) (fun x m y n => inj x (by simp [m]) y (by simp [n])),?_⟩
    rintro y hy _ hz rfl
    obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp hz
    exact nm ((inj a List.mem_cons_self b (by simp [hb]) y hy h').symm ▸ hb)

abbrev Parts := W × W
def cuts : W → List Parts
  | [] => [([],[])]
  | a::s => (cuts s).map (fun p => (a::p.1,p.2)) ++
             (cuts s).map (fun p => (p.1,a::p.2))

theorem mem_cuts {s x y : W} : (x,y) ∈ cuts s ↔ Cut s x y := by
  induction s generalizing x y with
  | nil => simp [cuts]; constructor
           · rintro ⟨rfl,rfl⟩; exact .nil
           · intro h; cases h; simp
  | cons a s ih =>
    rw [cuts,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨⟨u,v⟩,h,e⟩|⟨⟨u,v⟩,h,e⟩) <;> cases e
      · exact .l a (ih.mp h)
      · exact .r a (ih.mp h)
    · intro h; cases h with
      | l _ h => exact Or.inl ⟨_,ih.mpr h,rfl⟩
      | r _ h => exact Or.inr ⟨_,ih.mpr h,rfl⟩

theorem total_part (s : W) (f : W → W → Rat) :
    total (cuts s) (fun p => f p.1 p.2) = part s f := by
  induction s generalizing f with
  | nil => simp [cuts,part,Rat.add_zero]
  | cons a s ih =>
    rw [cuts,total_app,total_map,total_map,part]
    rw [ih (fun x y => f (a::x) y),ih (fun x y => f x (a::y))]

variable {s x y : W}
theorem unique_cuts (hs : good s) : (cuts s).Nodup := by
  induction s with
  | nil => simp [cuts]
  | cons a s ih =>
    obtain ⟨hm,h⟩ := List.pairwise_cons.mp hs
    rw [cuts,List.nodup_append]
    refine ⟨unique_map (ih h) ?_,unique_map (ih h) ?_,?_⟩
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e; cases e; rfl
    · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e; cases e; rfl
    · intro x l y r e
      obtain ⟨⟨b,c⟩,_,rfl⟩ := List.mem_map.mp l
      obtain ⟨⟨u,v⟩,w,rfl⟩ := List.mem_map.mp r
      have eq : a::b = u := congrArg Prod.fst e
      have q := (mem_cuts.mp w).sub.1
      rw [← eq] at q
      exact Nat.lt_irrefl a (hm _ (q.subset List.mem_cons_self))

theorem Cut.perm (w : Cut s x y) : (x++y).Perm s := by
  induction w with
  | nil => exact .nil
  | l a _ ih => exact .cons a ih
  | r a _ ih => exact List.perm_middle.trans (.cons a ih)

theorem good.nd (h : good s) : s.Nodup := List.Pairwise.imp (fun e => Nat.ne_of_lt e) h

theorem find_cut (e : (x++y).Perm s) (h : good s) :
    ∃ a b, Cut s a b ∧ x.Perm a ∧ y.Perm b := by
  have nd := List.nodup_append.mp (e.nodup_iff.mpr h.nd)
  let p := fun i => x.contains i
  have go (l : W) : Cut l (l.filter p) (l.filter (fun i => !p i)) := by
    induction l with
    | nil => exact .nil
    | cons b l ih =>
      cases eq : p b
      · simpa [List.filter_cons,eq] using Cut.r b ih
      · simpa [List.filter_cons,eq] using Cut.l b ih
  refine ⟨_,_,go s,?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup nd.1 (h.nd.sublist List.filter_sublist)).mpr
    intro i; simp [p,← e.mem_iff]; grind
  · apply (List.perm_ext_iff_of_nodup nd.2.1 (h.nd.sublist List.filter_sublist)).mpr
    intro i
    simp [p,← e.mem_iff]
    have w : i ∈ y → i ∉ x := fun a b => nd.2.2 i b i a rfl
    grind
end LF
