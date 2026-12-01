import TwoCopy
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

open SimpleGraph SimpleGraph.Walk
open scoped Sym2

namespace TerminalCycles

universe u

/-- A two-terminal graph together with uniform bounds on path length plus
one. The added unit accounts for one joining edge per copy in a ring. -/
structure PathBlock (lo hi n : ℕ) where
  Vertex : Type u
  finite : Finite Vertex
  graph : SimpleGraph Vertex
  start : Vertex
  finish : Vertex
  rootDegree : 2 ≤ valence graph start
  side : TerminalSide graph start finish
  order : Nat.card Vertex = n
  window : ∀ p : graph.Walk start finish, p.IsPath → lo ≤ p.length+1 ∧ p.length+1 ≤ hi

namespace PathBlock

/-- Join two blocks in series by a single bridge. Cycles stay in their
original blocks, and the shifted path-length intervals add. -/
def series {l h n l' h' n' : ℕ} (X : PathBlock.{u} l h n) (Y : PathBlock.{u} l' h' n') :
    PathBlock.{u} (l+l') (h+h') (n+n') := by
  letI : Finite X.Vertex := X.finite
  letI : Finite Y.Vertex := Y.finite
  let y : ExceptRoot Y.start := ⟨Y.finish,Y.side.distinct⟩
  let L := LeafGraph Y.graph Y.start
  let leaf := leafVertex (b:=Y.start)
  let term := leafEnd y
  let ls : TerminalSide L leaf term := (leaf_side Y.graph Y.side Y.rootDegree).1
  have one : 1 ≤ valence L leaf := (leaf_side Y.graph Y.side Y.rootDegree).2
  let yt : ExceptRoot leaf := ⟨term,ls.distinct⟩
  let K := wedge X.graph L X.finish leaf
  let a : WedgeVertex X.Vertex leaf := .inl X.start
  let b : WedgeVertex X.Vertex leaf := .inr yt
  have dx := X.side.target
  have degs := wedge_terminal_degrees X.graph L X.finish leaf X.start yt (by omega)
    X.rootDegree ls.target (fun z hx ha => X.side.others z ha hx) ls.others
  refine ⟨WedgeVertex X.Vertex leaf,inferInstance,K,a,b,degs.1,⟨Sum.inr_ne_inl,degs.2.1,degs.2.2,?_⟩,?_,?_⟩
  · intro yes
    exact (wedge_cycle_from_side X.graph L X.finish leaf yes).elim X.side.noCycle ls.noCycle
  · have aSize := wedge_order (V:=X.Vertex) leaf
    have bSize := leaf_order Y.start
    have cSize := X.order
    have dSize := Y.order
    change Nat.card (WedgeVertex X.Vertex leaf) = n+n'
    omega
  · intro p hp
    obtain ⟨r,q,hr,hq,sum⟩ := wedge_terminal_split X.graph L X.finish leaf X.start yt p hp
    obtain ⟨s',hs',add⟩ := leaf_path Y.graph y q hq
    have hX := X.window r.reverse hr.reverse
    have hY := Y.window s' hs'
    simp only [length_reverse] at hX
    omega

/-- A chain of r+1 copies, retaining all original vertices. -/
def chain {lo hi n : ℕ} (X : PathBlock.{u} lo hi n) (r : ℕ) :
    PathBlock.{u} ((r+1)*lo) ((r+1)*hi) ((r+1)*n) := by
  induction r with
  | zero => simpa using X
  | succ r ih => simpa only [Nat.succ_mul] using series ih X

/-- A shifted interval that misses all dyadic lengths gives an actual
finite counterexample, on the same vertices as the chain being closed. -/
theorem close_without_power {lo hi n : ℕ} (X : PathBlock.{u} lo hi n) (long : 2 < lo)
    (gap : ∀ k ≥ 2, ¬ (lo ≤ 2^k ∧ 2^k ≤ hi)) :
    ∃ (T : Type u) (_ : Finite T) (G : SimpleGraph T), Nat.card T=n ∧
      Nonempty T ∧ (∀ v, 3 ≤ valence G v) ∧ ¬ hasPowerCycle G := by
  letI : Finite X.Vertex := X.finite
  let a := X.start
  let b := X.finish
  have diff : a ≠ b := X.side.distinct.symm
  have missing : ¬ X.graph.Adj a b := by
    intro edge
    let p : X.graph.Walk a b := cons edge nil
    have good : p.IsPath := by simp [p,cons_isPath_iff,diff]
    have low := (X.window p good).1
    change lo ≤ 2 at low
    omega
  let K := completeEdge X.graph a b
  refine ⟨X.Vertex,X.finite,K,X.order,⟨a⟩,completed_minimum X.graph a b diff missing X.rootDegree X.side.target X.side.others,?_⟩
  intro yes
  obtain ⟨k,hk,p,hp,len⟩ := path_after_completion X.graph a b missing yes X.side.noCycle
  exact gap k hk (len ▸ X.window p hp)

/-- Scale an integral interval of multiplicative width strictly below two
so that it lies strictly between consecutive powers of two. -/
theorem dyadic_gap_multiplier (lo hi : ℕ) (positive : 0 < lo) (ordered : lo ≤ hi) (narrow : hi < 2*lo) :
    ∃ q j : ℕ, hi ≤ q ∧ q ≤ 2*hi ∧ 2^j < (q+1)*lo ∧ (q+1)*hi < 2^(j+1) := by
  let j := Nat.log 2 (hi*lo) + 1
  let d := 2^j
  let q := d/lo
  have pos : hi*lo ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have below : hi*lo < d := Nat.lt_pow_succ_log_self (by decide) _
  have above : d ≤ 2*(hi*lo) := by
    have bound := Nat.pow_log_le_self 2 pos
    dsimp [d,j]
    rw [pow_succ]
    omega
  have lower : hi ≤ q := (Nat.le_div_iff_mul_le positive).mpr below.le
  have upper : q ≤ 2*hi := Nat.div_le_of_le_mul (by nlinarith only [above] : d ≤ lo*(2*hi))
  have strictLow : d < (q+1)*lo := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self q)
  have qsize : q*lo ≤ d := Nat.div_mul_le_self d lo
  have cap := Nat.mul_le_mul_left q (show hi+1 ≤ 2*lo by omega)
  have strictHigh : (q+1)*hi < 2*d := by
    by_cases eq : q=hi
    · nlinarith only [cap,below,eq,show q*lo=hi*lo from congrArg (·*lo) eq]
    · have hlt : hi < q := by omega
      nlinarith only [cap,qsize,hlt]
  exact ⟨q,j,lower,upper,strictLow,by simpa only [pow_succ,Nat.mul_comm 2] using strictHigh⟩

/-- A single finite block with all terminal path lengths between m and M,
where 1 ≤ m ≤ M ≤ 2m, gives an actual counterexample on rn vertices with
2 ≤ r ≤ 2M+3. This is a sufficient certificate to disprove Erdős #64. -/
theorem narrow_window_counterexample {m M n : ℕ} (X : PathBlock.{u} (m+1) (M+1) n)
    (positive : 1 ≤ m) (ordered : m ≤ M) (narrow : M ≤ 2*m) :
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ 2*M+3 ∧ ∃ (T : Type u) (_ : Finite T) (G : SimpleGraph T),
      Nat.card T=r*n ∧ Nonempty T ∧ (∀ v, 3 ≤ valence G v) ∧ ¬ hasPowerCycle G := by
  obtain ⟨q,j,lower,upper,left,right⟩ := dyadic_gap_multiplier (m+1) (M+1) (by omega) (by omega) (by omega)
  have long : 2 < (q+1)*(m+1) := by nlinarith only [lower,positive,ordered,Nat.zero_le (q*m)]
  have gap (k : ℕ) (_ : k ≥ 2) : ¬ ((q+1)*(m+1) ≤ 2^k ∧ 2^k ≤ (q+1)*(M+1)) := by
    rintro ⟨a,b⟩
    rcases le_or_gt k j with small | big
    · exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0<2) small)) (left.trans_le a)
    · have monotone := Nat.pow_le_pow_right (by decide : 0<2) (show j+1 ≤ k by omega)
      omega
  exact ⟨q+1,by omega,by omega,(chain X q).close_without_power long gap⟩

theorem narrow_window_refutes_erdos64 {m M n : ℕ} (X : PathBlock.{u} (m+1) (M+1) n)
    (positive : 1 ≤ m) (ordered : m ≤ M) (narrow : M ≤ 2*m) : ¬ erdos64Statement.{u} := by
  classical
  intro conjecture
  obtain ⟨_,_,_,T,fin,G,_,nonempty,degree,no⟩ := X.narrow_window_counterexample positive ordered narrow
  letI : Finite T := fin
  letI : Fintype T := Fintype.ofFinite T
  letI : Nonempty T := nonempty
  exact no (conjecture T G (G.le_minDegree_of_forall_le_degree 3 (fun v => by simpa only [← valence_eq_degree] using degree v)))

end PathBlock

end TerminalCycles
