import M2Core104

/-!
# Pulling physical witnesses through a fixed ordered pattern

The physical point type is arbitrary. The four-place relation may
conjoin unit incidences, reality, finite polynomial tests, and any
other row-wise requirement that is to be inherited simultaneously.
No infinitary realization or model replacement is asserted.
-/
namespace Erdos104.M2
set_option autoImplicit false

variable {Y V : Type}

structure Backing (q : Key) (T : Y→Y→Y→Y→Prop) (X : Nat→Y)
    (C : Row Nat→Y) : Prop where
  vertices : ∀ i j, i<q.1 → j<q.1 → X i=X j → i=j
  centers : ∀ e∈q.2, ∀ t∈q.2, C e=C t → e=t
  rows : ∀ e∈q.2, T (X e.1) (X e.2.1) (X e.2.2) (C e)

def Realized (q : Key) (T : Y→Y→Y→Y→Prop) :=
  ∃ (X : Nat→Y) (C : Row Nat→Y), Backing q T X C

theorem Witness.pull {q : Key} {g : Nat→V} {U : List V} {es : List (Row V)}
    (w : Witness q g U es) (h : Proper q) (T : Y→Y→Y→Y→Prop)
    (X : V→Y) (C : Row V→Y) (inj : ∀ i j, X i=X j → i=j)
    (uniq : ∀ e∈es, ∀ t∈es, C e=C t → e=t)
    (ok : ∀ e∈es, T (X e.1) (X e.2.1) (X e.2.2) (C e)) :
    Backing q T (X ∘ g) (C ∘ liftRow g) where
  vertices := fun i j hi hj e => w.inj i j hi hj (inj _ _ e)
  centers := by
    intro s hs t ht eq
    have l := uniq _ (w.transfer hs) _ (w.transfer ht) eq
    have a := h.ground s hs
    have b := h.ground t ht
    exact Prod.ext
      (w.inj _ _ (a _ (.inl rfl)) (b _ (.inl rfl)) (congrArg Prod.fst l))
      (Prod.ext
        (w.inj _ _ (a _ (.inr (.inl rfl))) (b _ (.inr (.inl rfl)))
          (congrArg Prod.fst (congrArg Prod.snd l)))
        (w.inj _ _ (a _ (.inr (.inr rfl))) (b _ (.inr (.inr rfl)))
          (congrArg Prod.snd (congrArg Prod.snd l))))
  rows := fun _ he => ok _ (w.transfer he)

theorem Backing.mono {q : Key} {T T' : Y→Y→Y→Y→Prop}
    {X : Nat→Y} {C : Row Nat→Y} (h : Backing q T X C)
    (r : ∀ a b c d, T a b c d → T' a b c d) : Backing q T' X C :=
  ⟨h.vertices,h.centers,fun e he => r _ _ _ _ (h.rows e he)⟩

/-- The survivor relation need only hold on the kept sublist. -/
theorem from_cell [DecidableEq V] {H : V→V→V→Prop} {D i : Nat}
    (lat : Rows H) (U : List V) (es : List (Row V))
    (nu : U.Nodup) (nd : es.Nodup)
    (hd : 0<D) (cap : U.length ≤ 2*span D i)
    (low : (span D i)^2 ≤ (3672*D)*es.length)
    (c : V → Fin 3)
    (ok : ∀ e∈es, InRow H e ∧ Tags c e ∧ e.1∈U ∧ e.2.1∈U ∧ e.2.2∈U)
    (T : Y→Y→Y→Y→Prop) (X : V→Y) (C : Row V→Y)
    (inj : ∀ i j, X i=X j → i=j)
    (uniq : ∀ e∈es, ∀ t∈es, C e=C t → e=t)
    (rows : ∀ e∈es, T (X e.1) (X e.2.1) (X e.2.2) (C e)) :
    ∃ q∈keys (2*span D i), Compressed D i q ∧ Realized q T := by
  have kp : 0 < span D i := Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.succ_pos _)
  have ep := positive kp low
  have hU : ∃x,x∈U := by
    have mem := List.getElem_mem (l:=es) (n:=0) ep
    exact ⟨_,(ok _ mem).2.2.1⟩
  obtain ⟨q,m,h,sz,g,w⟩ := compress lat U es hU nu nd cap c ok
  refine ⟨q,m,⟨h,?_,?_⟩,_,_,w.pull h T X C inj uniq rows⟩
  · rwa [w.size]
  · rwa [sz]

theorem freeze {D i : Nat} (T : Nat→Y→Y→Y→Y→Prop)
    (h : ∀ n, ∃ q∈keys (2*span D i), Compressed D i q ∧ Realized q (T n)) :
    ∃ q, Compressed D i q ∧ ∃ f : Nat→Nat, (∀ n,n≤f n) ∧
      (∀ n, f n < f (n+1)) ∧ (∀ n, Realized q (T (f n))) :=
  frequent (fun q n => Realized q (T n)) h

/-- Nested tests permit every prefix on a single pattern. This is
weaker than a single numerical realization for all prefixes. -/
theorem nested {D i : Nat} (T : Nat→Y→Y→Y→Y→Prop)
    (h : ∀ n, ∃ q∈keys (2*span D i), Compressed D i q ∧ Realized q (T n))
    (mono : ∀ k l, k ≤ l → ∀ a b c d, T l a b c d → T k a b c d) :
    ∃ q, Compressed D i q ∧ ∀ n, Realized q (T n) := by
  obtain ⟨q,c,f,up,_,r⟩ := freeze T h
  refine ⟨q,c,fun n => ?_⟩
  obtain ⟨X,C,rep⟩ := r n
  exact ⟨X,C,rep.mono (mono _ _ (up n))⟩

end Erdos104.M2
