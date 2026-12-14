import Envelope
namespace FL

structure Path (g p : Seq) : Prop where
  inc : Strict p
  pos : ∀ a ∈ p, 0 < a
  size : p.length = g.length
  below : ∀ i, i < p.length → val p i ≤ val g i

variable {c g p q : Seq}
theorem dom_iff (hg : Weak g) (hp : Strict p) (e : p.length = g.length) :
    (∀ i, i < p.length → val p i ≤ val g i) ↔
    ∀ b ∈ g, rank g (b+1) ≤ rank p (b+1) := by
  constructor
  · intro h b _
    apply Nat.le_of_not_gt; intro lt
    have l := rank_le g (b+1)
    have hi : rank p (b+1) < p.length := by omega
    have a := (rank_spec hg (by omega : rank p (b+1) < g.length) (b+1)).mp lt
    have r := (rank_spec hp.weak hi (b+1)).mpr (Nat.lt_of_le_of_lt (h _ hi) a)
    omega
  · intro h i hi
    have h' : i < g.length := by omega
    have r := (rank_spec hg h' (val g i + 1)).mpr (Nat.lt_succ_self _)
    have b := h _ (at_mem h')
    exact Nat.le_of_lt_succ ((rank_spec hp.weak hi _).mp (Nat.lt_of_lt_of_le r b))

def coords (c p : Seq) := pack c (inside c p)
def roof (c g p : Seq) := cap c g (outside c p) (inside c p).length
def run (c p : Seq) := zeros (coords c p)
def ret (c g p : Seq) := hits (roof c g p) (coords c p)

theorem run_exact (hc : Strict c) (hp : Strict p) (k : Nat) :
    k ≤ run c p ↔ k ≤ c.length ∧ ∀ i, i < k → val c i ∈ p := by
  unfold run coords
  rw [run_spec hc (select c hp)]
  constructor
  · rintro ⟨le,h⟩
    exact ⟨le,fun i hi => (inside_iff.mp (h i hi)).1⟩
  · rintro ⟨le,h⟩
    exact ⟨le,fun i hi => inside_iff.mpr ⟨h i hi,at_mem (by omega)⟩⟩

theorem gates_iff (hc : Strict c) (hg : Weak g) (hp : Strict p)
    (e : p.length = g.length)
    (viable : ∀ b ∈ g, rank g (b+1) ≤ rank (outside c p) (b+1) + (inside c p).length) :
    Gates c g (outside c p) (coords c p) ↔
    ∀ i, i < p.length → val p i ≤ val g i := by
  rw [dom_iff hg hp e]
  have hx := select c hp
  have en := (encode hc hx).1
  unfold coords
  constructor
  · intro h b hb
    have r := ranks c p (b+1)
    have l := lengths c p
    have l' := rank_le g (b+1)
    have lo := rank_le (outside c p) (b+1)
    by_cases v : rank (inside c p) (b+1) < (inside c p).length
    · have a := (allow_iff ..).mp (h.2 _ (by simpa using v :
          rank (inside c p) (b+1) < (pack c (inside c p)).length))
      apply Nat.le_of_not_gt; intro t
      have w := (prefix_rank hc hx v (b+1)).mpr (a.2 b hb (by omega))
      omega
    · have full := viable b hb
      omega
  · intro h
    refine ⟨en.mono,?_⟩
    intro i hi
    apply (allow_iff ..).mpr
    refine ⟨en.bound i hi,?_⟩
    rw [pack_len] at hi
    intro b hb r
    have d := h b hb
    have a := ranks c p (b+1)
    exact (prefix_rank hc hx hi (b+1)).mp (by omega)
end FL
