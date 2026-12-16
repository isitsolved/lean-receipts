import Marks
namespace Orbit
noncomputable section
open Cho Classical
set_option linter.unusedVariables false
variable {s t : Board} {b : Bool} {z : Int} {r : Spin s t} {i j : Nat}

theorem pack_sur (ne : s.l ≠ []) (p : Slot s b z) : ∃ q, pack q=p := by
  obtain ⟨p,h⟩ := p
  by_cases a : Dense p
  · have u : p.f ≠ [] := by
      intro e
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
      have k := p.bound i hi; rw [e,List.length_nil] at k
      exact a i hi (by omega)
    obtain ⟨k,f,v⟩ := List.exists_cons_of_ne_nil u
    obtain ⟨x,y⟩ := peelGood a v
    let d : Head s b z := ⟨peel p a f v,k,by omega,.inl ⟨x,y⟩,by
      unfold level at h; rw [colored_dense.mpr a] at h
      rw [← addWt (u:=x) (v:=y),rebuild]; simpa [bonus] using h⟩
    refine ⟨d,Subtype.ext ?_⟩
    rw [pack,dif_pos (show 0<d.k ∧ d.k<(colored d.base).gaps from ⟨x,y⟩)]
    exact rebuild a v
  · have u : (colored p).gaps ≠ 0 := mt colored_dense.mp a
    let d : Head s b z := ⟨p,if b then (colored p).gaps else 0,by omega,.inr rfl,by
      cases b <;> simpa [level,bonus] using h⟩
    refine ⟨d,Subtype.ext ?_⟩
    have e : ¬(0<d.k ∧ d.k<(colored d.base).gaps) := by simp [d]; grind
    rw [pack,dif_neg e]
def packing (ne : s.l ≠ []) (b : Bool) (z : Int) : Iso (Head s b z) (Slot s b z) :=
  ⟨pack,fun x => (pack_sur ne x).choose,fun x => pack_inj (pack_sur ne _).choose_spec,
    fun x => (pack_sur ne x).choose_spec⟩

theorem pack_echo {p : Head s b z} {q : Head t b z} :
    Echo r (pack p).val (pack q).val ↔ Echo r p.base q.base ∧ p.k=q.k := by
  unfold pack
  split <;> split
  · simp only [Echo,addMark,List.cons.injEq,Same,riseW,clip]
    have eq (i : Nat) (hi : i ∈ s) := r.mem hi
    constructor
    · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨b,fun i hi => by simpa [hi,eq _ hi] using c i hi⟩,a⟩
    · rintro ⟨⟨a,u⟩,c⟩; exact ⟨⟨c,a⟩,fun i hi => by simp [hi,eq _ hi,u _ hi]⟩
  · rename_i u v
    constructor
    · intro h
      have a := (colored_align h).gaps
      change (colored q.base).gaps = (colored (addMark p.base p.k u.1 u.2)).gaps at a
      rw [colored_dense.mpr addDense] at a
      have := q.pos; omega
    · rintro ⟨a,c⟩; have := (colored_align a).gaps; omega
  · rename_i u v
    constructor
    · intro h
      have a := (colored_align h).gaps
      change (colored (addMark q.base q.k v.1 v.2)).gaps = (colored p.base).gaps at a
      rw [colored_dense.mpr addDense] at a
      have := p.pos; omega
    · rintro ⟨a,c⟩; have := (colored_align a).gaps; omega
  · change Echo r p.base q.base ↔ _
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    have u := p.wt; have v := q.wt; unfold Paint.wt at u v; rw [h.1] at u; omega

def stepMark (s : Board) (z : Int) : Iso (Head s false z) (Head s true (z+1)) where
  f p := ⟨p.base,p.k+1,p.pos,by
    have h := p.valid; have := p.pos; simp only [Bool.false_eq_true,if_false] at h
    simp only [if_true]; omega,by have := p.wt; omega⟩
  g p := ⟨p.base,p.k-1,p.pos,by
    have h := p.valid; have := p.pos; simp only [if_true] at h
    simp only [Bool.false_eq_true,if_false]; omega,by
      have h := p.valid; have := p.pos; have := p.wt
      simp only [if_true] at h; omega⟩
  gf p := Head.ext rfl (by simp)
  fg p := by
    refine Head.ext rfl ?_
    change p.k-1+1=p.k
    have h := p.valid; have := p.pos; simp only [if_true] at h; omega

def tick (ne : s.l ≠ []) (z : Int) : Iso (Slot s false z) (Slot s true (z+1)) :=
  ((packing ne false z).rev.thenI (stepMark s z)).thenI (packing ne true (z+1))
theorem tick_des (ne : s.l ≠ []) (p : Slot s false z) (h : Edge s i j) :
    ((tick ne z).f p).val.des i j=p.val.des i j := by
  obtain ⟨p,rfl⟩ := pack_sur ne p
  change (pack ((stepMark s z).f ((packing ne false z).g ((packing ne false z).f p)))).val.des i j = _
  rw [Iso.gf,pack_des _ h,pack_des _ h]; rfl
theorem tick_echo (ne : s.l ≠ []) (ne' : t.l ≠ []) {p : Slot s false z} {q : Slot t false z}
    (h : Echo r p.val q.val) : Echo r ((tick ne z).f p).val ((tick ne' z).f q).val := by
  obtain ⟨p,rfl⟩ := pack_sur ne p
  obtain ⟨q,rfl⟩ := pack_sur ne' q
  change Echo r (pack ((stepMark s z).f ((packing ne false z).g ((packing ne false z).f p)))).val
    (pack ((stepMark t z).f ((packing ne' false z).g ((packing ne' false z).f q)))).val
  rw [Iso.gf,Iso.gf,pack_echo]
  exact ⟨(pack_echo.mp h).1,congrArg Nat.succ (pack_echo.mp h).2⟩
end
end Orbit
