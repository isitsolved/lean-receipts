import DecayProducts
import DecayCopies
import DecayConverse

namespace DecayClassification

structure PaletteGraph (n r k : ℕ) where
  color : Fin n → Fin n → Fin r
  symm : ∀ x y, color x y = color y x
  cliques : DecayProducts.BoundedCliques color k

namespace PaletteGraph

def labels {n r k} (G : PaletteGraph n r k) (e : Fin n × Fin n) : ℕ := (G.color e.1 e.2).val

theorem no_clique {n r k} (G : PaletteGraph n r k) (hk : 1 ≤ k) : ¬MonoClique (k+1) G.labels := by
  rintro ⟨s,hcard,i,hmono⟩
  have two : 1 < s.card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp two
  have ord : ∃ x ∈ s, ∃ y ∈ s, x < y := by
    rcases ne.lt_or_gt with h | h
    · exact ⟨x,hx,y,hy,h⟩
    · exact ⟨y,hy,x,hx,h⟩
  obtain ⟨x,hx,y,hy,lt⟩ := ord
  have hi : i < r := by rw [← hmono x hx y hy lt]; exact (G.color x y).isLt
  have hm : DecayProducts.OneColor G.color ⟨i,hi⟩ s := by
    intro u hu v hv hne
    apply Fin.ext
    rcases hne.lt_or_gt with h | h
    · exact hmono u hu v hv h
    · rw [G.symm]; exact hmono v hv u hu h
  have := G.cliques _ _ hm
  omega

theorem transport {V U L H : Type*} [DecidableEq U] (e : V ≃ U) (f : L ≃ H)
    {c : U → U → L} {k : ℕ} (bound : DecayProducts.BoundedCliques c k) :
    DecayProducts.BoundedCliques (fun x y => f (c (e x) (e y))) k := by
  classical
  intro col s h
  have image_bound : (s.image e).card ≤ k := by
    apply bound (f.symm col)
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact (f.eq_symm_apply).mpr (h u hu v hv (fun eq => ne (congrArg e eq)))
  rwa [Finset.card_image_of_injective _ e.injective] at image_bound

def same {n m r p q} (G : PaletteGraph n r p) (H : PaletteGraph m r q) :
    PaletteGraph (n*m) r (p*q) where
  color x y := DecayProducts.lexSame G.color H.color (finProdFinEquiv.symm x) (finProdFinEquiv.symm y)
  symm x y := by
    dsimp [DecayProducts.lexSame]
    split_ifs with h h' h'
    all_goals first | exact G.symm .. | exact H.symm .. | grind
  cliques := transport finProdFinEquiv.symm (Equiv.refl _) (DecayProducts.lex_same_clique _ _ G.cliques H.cliques)

def apart {n m r s p q} (G : PaletteGraph n r p) (H : PaletteGraph m s q) :
    PaletteGraph (n*m) (r+s) (max p q) where
  color x y := finSumFinEquiv (DecayProducts.lexApart G.color H.color (finProdFinEquiv.symm x) (finProdFinEquiv.symm y))
  symm x y := by
    apply congrArg finSumFinEquiv
    dsimp [DecayProducts.lexApart]
    split_ifs with h h' h'
    all_goals first | rw [G.symm] | rw [H.symm] | grind
  cliques := transport finProdFinEquiv.symm finSumFinEquiv (DecayProducts.lex_apart_clique _ _ G.cliques H.cliques)

def power {n r p} (G : PaletteGraph n r p) : (t : ℕ) → PaletteGraph (n^(t+1)) r (p^(t+1))
  | 0 => by simpa using G
  | t+1 => by simpa only [pow_succ n (t+1),pow_succ p (t+1)] using (power G t).same G

theorem apart_labels {n m r s p q} (G : PaletteGraph n r p) (H : PaletteGraph m s q)
    (e : Fin (n*m) × Fin (n*m)) :
    (G.apart H).labels e = if origin e.1 = origin e.2 then
      r + H.labels (part e.1,part e.2) else G.labels (origin e.1,origin e.2) := by
  change ((finSumFinEquiv (if origin e.1 = origin e.2 then
    Sum.inr (H.color (part e.1) (part e.2)) else Sum.inl (G.color (origin e.1) (origin e.2)))).val : ℕ) = _
  split <;> rfl

theorem old_count {n m r s p q} (G : PaletteGraph n r p) (H : PaletteGraph m s q)
    (i : ℕ) (hi : i < r) :
    ((edges (n*m)).filter (fun e => (G.apart H).labels e = i)).card ≤
      ((edges n).filter (fun e => G.labels e = i)).card * (m*m) := by
  classical
  let S := ((edges n).filter fun e => G.labels e = i) ×ˢ (Finset.univ : Finset (Fin m × Fin m))
  let f (e : Fin (n*m) × Fin (n*m)) := ((origin e.1,origin e.2),(part e.1,part e.2))
  have hle : ((edges (n*m)).filter (fun e => (G.apart H).labels e = i)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro e he
      obtain ⟨hedge,hcol⟩ := Finset.mem_filter.mp he
      have lt := (Finset.mem_filter.mp hedge).2
      have ne : origin e.1 ≠ origin e.2 := by
        intro eq
        rw [apart_labels,if_pos eq] at hcol
        omega
      have earlier : origin e.1 < origin e.2 := lt_of_not_ge (by
        intro rev
        have hrev := replica_lt (part e.2) (part e.1) (lt_of_le_of_ne rev ne.symm)
        simp only [replica_origin_part] at hrev
        exact (not_lt_of_ge hrev.le) lt)
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,earlier⟩,by simpa only [apart_labels,if_neg ne] using hcol⟩, Finset.mem_univ _⟩
    · intro e _ z _ eq
      have inv := congrArg (fun v : (Fin n × Fin n) × (Fin m × Fin m) =>
        (replica v.1.1 v.2.1,replica v.1.2 v.2.2)) eq
      simpa [f] using inv
  simpa [S] using hle

theorem new_count {n m r s p q} (G : PaletteGraph n r p) (H : PaletteGraph m s q)
    (i : ℕ) (hi : r ≤ i) :
    ((edges (n*m)).filter (fun e => (G.apart H).labels e = i)).card ≤ n*(edges m).card := by
  classical
  let S := (Finset.univ : Finset (Fin n)) ×ˢ edges m
  let f (e : Fin (n*m) × Fin (n*m)) := (origin e.1,(part e.1,part e.2))
  have hle : ((edges (n*m)).filter (fun e => (G.apart H).labels e = i)).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro e he
      obtain ⟨hedge,hcol⟩ := Finset.mem_filter.mp he
      have lt := (Finset.mem_filter.mp hedge).2
      have eq : origin e.1 = origin e.2 := by
        by_contra ne
        rw [apart_labels,if_neg ne] at hcol
        have : G.labels (origin e.1,origin e.2) < r := (G.color ..).isLt
        omega
      have ee : ∀ w : Fin (n*m), w.val = (part w).val + m*(origin w).val := by
        intro w
        exact congrArg Fin.val (replica_origin_part w).symm
      have partlt : part e.1 < part e.2 := by
        change e.1.val < e.2.val at lt
        rw [ee e.1,ee e.2,eq] at lt
        exact Nat.lt_of_add_lt_add_right lt
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,partlt⟩⟩
    · intro e he z hz eq
      have same {v} (hv : v ∈ (edges (n*m)).filter (fun e => (G.apart H).labels e = i)) :
          origin v.1 = origin v.2 := by
        by_contra ne
        have c := (Finset.mem_filter.mp hv).2
        rw [apart_labels,if_neg ne] at c
        have : G.labels (origin v.1,origin v.2) < r := (G.color ..).isLt
        omega
      have inv := congrArg (fun v : Fin n × (Fin m × Fin m) =>
        (replica v.1 v.2.1,replica v.1 v.2.2)) eq
      have repair {v} (hv : v ∈ (edges (n*m)).filter (fun e => (G.apart H).labels e = i)) :
          replica (origin v.1) (part v.2) = v.2 := by rw [same hv,replica_origin_part]
      simpa only [f,replica_origin_part,repair he,repair hz] using inv
  simpa [S] using hle

end PaletteGraph
end DecayClassification
