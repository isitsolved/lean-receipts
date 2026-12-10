import HeZhangSphere.Branch222
import HeZhangSphere.Branch222RaisedPeak
import HeZhangSphere.Branch222RelayReduced
import HeZhangSphere.Parallel222DoubleSame
import HeZhangSphere.Branch222IntegerFirstHeight

namespace HeZhang.FacialMap.Sphere.Branch222
open Site Fold Branch330
open Branch600 (Inward classColor initial occupancyQ saddles)
variable {n : ℕ} {G : Map n} (P : Bipartition G) (r : Face G)

/-- A matched omission of the candidate that moves the surplus from
`q` down and the missing integer slot through `t` inwards. -/
def IntegerSplitBond (q t : Face G) (K : ℕ) : Prop :=
  ∃ (k : ℕ) (f h : Fin n → ℚ) (M : Perfect G) (s : Face G → Bool) (p : Face G) (b w : Fin n),
    Branch411.Repaired P r k q f ∧ Inward P r t p b w ∧ s t ≠ s p ∧
    level P r b = K+1 ∧ level P r w = K+1 ∧
    (∀ x, level P r x = K+1 → h x = initial P r x - (if x = b then 1 else 0) - (if x = w then 1 else 0)) ∧
    (∀ g, occupancyQ P (combine (initial P r) f h) g = 1) ∧
    (∀ e : Edge G, s (left G e) ≠ s (right G e) →
      combine (initial P r) f h (src G e) = (K : ℚ) ∧ combine (initial P r) f h (dst G e) = (K : ℚ)) ∧
    (∀ a, charge P s a = 0) ∧ (∀ a x, Strict s a x → Strict s a (M.mate x))

/-- If both orientations fail, each has an actual matched bond splitting
the first inward rhombus. The simultaneous terminals lie above the first
positive level. -/
def SimultaneousIntegerBond : Prop :=
  ∃ (q t : Face G) (K : ℕ), q ≠ t ∧ 2 ≤ arity P r q ∧ 2 ≤ arity P r t ∧
    height P r (corner q) = height P r (corner t) ∧ height P r (corner t) = 6*(K+1) ∧
    0 < K ∧ IntegerSplitBond P r q t K ∧ IntegerSplitBond P r t q K

/-- An actual missed bond of the three paths for two saddles reaching
the same fractional peak. Old crossed levels below both saddles are
localized to its first crossed layer. -/
def SharedPeakRelayBond (A B C : List (List (Fin n))) : Prop :=
  ∃ (u v w : Fin n) (p t : Face G), u ≠ v ∧ p.val ∈ B ∧ t.val ∈ C ∧
    MixedExit P r u p w ∧ MixedExit P r v t w ∧
    ∃ (F : Fin n → ℚ) (ab bt ca : List (Edge G)),
      let floor := min (level P r u) (level P r v)
      let c := classColor (G := G) A B
      Binary P F ∧ (support P F).card = 2*A.length+B.length ∧ (∀ g, occupancyQ P F g = 1) ∧
      (∀ e, load P F e = load P (initial P r) e + toggle P r ab e + toggle P r bt e + toggle P r ca e) ∧
      (∃ va, RelayWalk P r c 0 1 r p va ab ∧ va.Nodup ∧
        va.map (relayRank P r c 1) = List.range' 1 (ab.length+1)) ∧
      (∃ vb, RelayWalk P r c 1 2 p t vb bt ∧ vb.Nodup) ∧
      (∃ vc, RelayWalk P r c 2 0 t r vc ca ∧ vc.Nodup ∧
        vc.reverse.map (relayRank P r c 2) = List.range' 1 (ca.length+1)) ∧
      ∃ bond : RelayBond P r A B C F ab bt ca floor,
        (∀ e : Edge G, bond.shore (left G e) ≠ bond.shore (right G e) → selected P r e →
          oldEdgeLayer P r e < floor → oldEdgeLayer P r e = bond.firstLayer) ∧
        ((bond.firstLayer < floor) →
          ((∀ g : Face G, height P r (corner g) < 6*bond.firstLayer → bond.shore g = bond.shore r) ∧
            (∀ g : Face G, 6*bond.firstLayer < height P r (corner g) → bond.shore g = !bond.shore r) ∧
            (∀ x : Fin n, Strict bond.shore (!bond.shore r) x → bond.firstLayer ≤ level P r x)) ∨
          (bond.firstLayer+1 = floor ∧ ∃ e : Edge G,
             bond.shore (left G e) ≠ bond.shore (right G e) ∧ selected P r e ∧ oldEdgeLayer P r e = floor)) ∧
        (max (level P r u) (level P r v) < bond.firstLayer →
          6*bond.firstLayer < height P r (corner p) ∨ 6*bond.firstLayer < height P r (corner t) ∨
          bond.firstLayer < level P r w ∨ (bond.firstLayer = level P r w ∧ P.part w = true))

/-- The remaining cases are specific matched omissions of constructed
supports. The bipartition, root and both supports are obtained from
the supplied face partition and quotas. -/
theorem exact_or_two_matched_bonds {A B C : List (List (Fin n))}
    (part : (A ++ B ++ C).Perm G.faces) (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 2) (qb : squares B = 2) (qc : squares C = 2) :
    cfSize G (2*A.length+B.length) ∨
    (¬Disk.AdjacentSquares G ∧
      (¬∃ R : Fin n → Bool, boundaryLength (G := G) R = 3 ∧ largeShore R ∧ largeShore (fun x => !R x)) ∧
      ∃ (Q : Bipartition G) (a : Face G), a.val ∈ A ∧ a.val.length = 4 ∧
        (SimultaneousIntegerBond Q a ∨
          (saddles Q a = ∅ ∧ SharedPeakRelayBond Q a A B C))) := by
  rcases exact_or_remaining_source_geometry part ac bc cc qa qb qc with done|⟨separated,noThree,Q,a,ra,sq,left|⟨none,inside⟩⟩
  · exact .inl done
  · obtain ⟨q,t,qt,qs,ts,eq⟩ := left
    rcases same_height_integer_split_reduction Q a part ac bc cc qa qb qc ra sq separated qs ts qt eq with done|bond
    · exact .inl done
    rcases same_height_integer_split_reduction Q a part ac bc cc qa qb qc ra sq separated ts qs qt.symm eq.symm with done|peer
    · exact .inl done
    obtain ⟨k,K,f,h,M,s,p,b,w,height',other⟩ := bond
    obtain ⟨l,L,f',h',M',s',p',b',w',height'',rev⟩ := peer
    have levels : L = K := by omega
    subst L
    have kp : 0 < K := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact no_distinct_first_height_integer_saddles Q a sq qt qs ts (by omega)
    exact .inr ⟨separated,noThree,Q,a,ra,sq,.inl
      ⟨q,t,K,qt,qs,ts,eq,height',kp,⟨k,f,h,M,s,p,b,w,other⟩,⟨l,f',h',M',s',p',b',w',rev⟩⟩⟩
  rcases inside with ⟨v,critical,exit⟩|⟨u,v,w,p,t,uv,pb,tc,first,second⟩
  · exact .inl (common_fractional_exact Q a part ac bc cc qa qb qc ra sq none critical exit separated noThree)
  · rcases mixed_relay_forces_or_bond Q a part ac bc cc qa qb qc ra sq separated none uv pb tc first second with done|bond
    · exact .inl done
    exact .inr ⟨separated,noThree,Q,a,ra,sq,.inr ⟨none,u,v,w,p,t,uv,pb,tc,first,second,bond⟩⟩

#print axioms exact_or_two_matched_bonds
end HeZhang.FacialMap.Sphere.Branch222
