import CapTriStable101
namespace CapTriBasis101
open Classical Lean.Grind CapAD101 CapVal101 CapTriRows101 CapTriRestore101 CapTriStable101
noncomputable section

set_option maxHeartbeats 1500000
variable {F R α ω:Type} [Field F] [Field R] {v:ω→Place F} {d:Divisors v}
  {E G:List (Quad α)} {V S:List α} {Y:α→XYZ→R}
  {ρ:Quad α→F} {i:α} {e:Quad α} {f:α→F} {T H n J:Nat}


variable {W:List α} {f':Quad α} {a b:α} {u r:Nat} {Z:List (Quad α)}

variable {j B K M L:Nat} {z:F} {a₀:Nat}

variable {A D:α→Bool→F} {s:List Nat} {U:α→Nat→F} {k:Nat}
structure Sources (E:List (Quad α)) (ρ:Quad α→F) (A D:α→Bool→F) : Prop where
  sol : ∀j,Sol ρ E (fun i=>A i j)
  directions : ∀e∈E,∃k:F,k≠0 ∧ ∀ j,A e.b j-A e.a j=k*D e.d j
  nonzero : ∀e∈E,∃j,D e.d j≠0
  distinct : ∀e∈E,∀f∈E,e.d≠f.d → ∃p q,wedge (D e.d) (D f.d) p q≠0

theorem Sources.mono (w:Sources E ρ A D) (sub:G⊆E) : Sources G ρ A D :=
  ⟨fun j=>sol_mono sub (w.sol j),fun _ he=>w.directions _ (sub he),
   fun _ he=>w.nonzero _ (sub he),fun _ he _ hf=>w.distinct _ (sub he) _ (sub hf)⟩

theorem omitted (h:FrameGraph V E Y) (he:Adj E S i e) (hn:i≠e.d) :
    ∃a∈S,∃b∈S,omitAt e i a b := by
  have hp := h.g.properE _ he.1
  simp [proper] at hp
  obtain ⟨_,hi,old⟩ := he
  rcases hi with rfl|rfl|rfl|rfl
  · exact ⟨e.b,old _ (.inr (.inl rfl)) (by grind),e.c,old _ (.inr (.inr (.inl rfl)))
      (by grind),.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨e.a,old _ (.inl rfl) (by grind),e.c,old _ (.inr (.inr (.inl rfl)))
      (by grind),.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
  · exact ⟨e.a,old _ (.inl rfl) (by grind),e.b,old _ (.inr (.inl rfl))
      (by grind),.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
  · contradiction

theorem restored (h:FrameGraph V E Y) (hr:Restored V S E) :
    affineRestored V (S ++ E.map Quad.d) E := by
  intro i hi hn
  have none : ¬ ∃e∈E,e.d=i := fun h'=>hn (List.mem_append_right _ (List.mem_map.mpr h'))
  obtain ⟨e,f,he,hf,ne⟩ := hr _ hi (fun h'=>hn (List.mem_append_left _ h'))
  have h₁ : i≠e.d := fun eq=>none ⟨_,he.1,eq.symm⟩
  have h₂ : i≠f.d := fun eq=>none ⟨_,hf.1,eq.symm⟩
  obtain ⟨a,ha,b,hb,hab⟩ := omitted h he h₁
  obtain ⟨x,hx,y,hy,hxy⟩ := omitted h hf h₂
  refine ⟨e,he.1,f,hf.1,?_,⟨a,List.mem_append_left _ ha,b,List.mem_append_left _ hb,hab⟩,
    x,List.mem_append_left _ hx,y,List.mem_append_left _ hy,hxy⟩
  intro eq
  exact h₁ (CapTriRestore101.distinct h he.1 hf.1 ne he.2.1 hf.2.1
    (.inr (.inr (.inr rfl))) (.inr (.inr (.inr eq))))

theorem full (h:FrameGraph V E Y) (w:Sources E ρ A D) (cheap:Cheap d ρ E T)
    (hr:Restored V S E) (sol:∀k∈s,Sol ρ E (fun i=>U i k))
    (sp:Span ρ V E s U) (low:EntryBound d S s U L) :
    ∃W:α→Nat→F,∃π:Bool→Nat→F,(∀i∈V,∀j,A i j=projectRows s π (W i) j) ∧
      (∀i∈V,∀k,sizeH d (W i k) ≤ 19*L) ∧ (∀e∈E,sizeH d (ρ e) ≤ 76*L) := by
  let W (i:α) (k:Nat) := if k∈s then U i k else 0
  let π (j:Bool) := Classical.choose (sp _ (w.sol j))
  have hp (i:α) (hi:i∈V) (j:Bool) : A i j=projectRows s π (W i) j := by
    rw [(Classical.choose_spec (sp _ (w.sol j))) _ hi]
    exact fs_congr fun k hk=>by simp [W,π,hk]
  have sl (k:Nat) : Sol ρ E (fun i=>W i k) := by
    by_cases hm:k∈s
    · simp only [W,if_pos hm];exact sol _ hm
    · simp only [W,if_neg hm];exact (kernel _ _).zero
  have ell : FullAffine V E W ρ s π D := by
    refine ⟨fun _ he=>⟨(h.g.vertices _ he).1,(h.g.vertices _ he).2.1,(h.g.vertices _ he).2.2.1⟩,
      fun _ he=>⟨(cheap _ he).1,(cheap _ he).2.1⟩,?_,?_,w.nonzero,w.distinct⟩
    · intro e he k
      have := (sl k _ he).1
      grind
    · intro e he
      obtain ⟨k,hk,hj⟩ := w.directions e he
      refine ⟨k,hk,?_⟩
      intro j
      rw [←hp _ (h.g.vertices _ he).2.1,←hp _ (h.g.vertices _ he).1]
      exact hj j
  have hl (i:α) (hi:i∈S ++ E.map Quad.d) (k:Nat) : sizeH d (W i k)≤L := by
    rcases List.mem_append.mp hi with hi|hi
    · by_cases hm:k∈s
      · simp only [W,if_pos hm];exact low _ hi _ hm
      simp [W,hm]
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    rw [show W e.d k=0 from (sl k _ he).2]
    simp
  obtain ⟨hw,hh⟩ := affine_reinsert d ell (restored h hr) hl
  refine ⟨W,π,hp,hw,?_⟩
  intro e he
  rw [sizeH_nz d (cheap _ he).1]
  exact hh _ he

def cost (K J h:Nat) := 76 * CapTriKill101.anchor J h * (1+K)
def minimal (d:Divisors v) (ρ:Quad α→F) (E:List (Quad α)) (V:List α)
    (A:α→Bool→F) (B C:Nat) :=
  ∃L:Nat,∃s:List Nat,∃W:α→Nat→F,∃π:Bool→Nat→F,
    E.length*L≤C*mass E (fun e=>sizeH d (ρ e)) ∧ s.length≤B ∧
    (∀i∈V,∀j,A i j=projectRows s π (W i) j) ∧
    (∀i∈V,∀k,sizeH d (W i k)≤L) ∧ (∀e∈E,sizeH d (ρ e)≤L)

theorem budget {m t p:Nat} (hm:n≤m) (ht:n*t≤K*m) :
    n*(76*(p*(1+t))) ≤ (76*p*(1+K))*m := by
  rw [show n*(76*(p*(1+t))) = 76*p*(n+n*t) by grind,Nat.mul_assoc (76*p),
    Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hm ht)

theorem compress (th:Theory d α z) (cheap:Cheap d ρ E a₀)
    (h:FrameGraph V E Y) (ne:0<E.length) (st:Core V E Y ρ K J)
    (w:Sources E ρ A D) (hp:∀e∈E,0<sizeH d (ρ e)) :
    minimal d ρ E V A (width J) (cost K J (sizeH d z)) := by
  obtain ⟨T,S,s,U,lo,_,hr,hs,sol,sp,low⟩ := cut th cheap h ne st
  obtain ⟨W,π,eq,rows,rat⟩ := full h w cheap hr sol sp low
  have bound : E.length ≤ mass E (fun e=>sizeH d (ρ e)) := by
    rw [←Nat.mul_one E.length,←mass_const]
    exact mass_mono hp
  refine ⟨_,s,W,π,budget bound lo,hs,eq,?_,rat⟩
  intro i hi k
  exact Nat.le_trans (rows i hi k) (Nat.mul_le_mul_right _ (by decide))


end
end CapTriBasis101
#print axioms CapTriBasis101.restored
#print axioms CapTriBasis101.full
#print axioms CapTriBasis101.compress
