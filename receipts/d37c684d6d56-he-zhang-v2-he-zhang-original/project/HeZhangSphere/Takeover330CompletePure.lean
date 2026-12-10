import HeZhangSphere.Takeover330CompleteWindow
import HeZhangSphere.Takeover330CompleteSaddleA
import HeZhangSphere.Takeover330CompleteLowUpper
import HeZhangSphere.Takeover330CompleteLastCapMatching

namespace HeZhang.FacialMap.Sphere.Branch330

open Site Fold Branch600

variable {n : ℕ} {G : Map n}
variable {A B C : List (List (Fin n))}

/-- Close the (3,3,0) quota when the fold has an integer saddle and no
fractional saddle. The certificate uses the actual capped path. -/
theorem pure_integer_complete
    (P : Bipartition G) (r : Face G)
    (part : (A ++ B ++ C).Perm G.faces)
    (ac : CoversOnce A) (bc : CoversOnce B) (cc : CoversOnce C)
    (qa : squares A = 3) (qb : squares B = 3) (qc : squares C = 0)
    (ra : r.val ∈ A) (sq : r.val.length = 4) (sep : ¬Disk.AdjacentSquares G)
    {t : Face G} (saddle : 2 ≤ arity P r t) (none : ∀ v, ¬Critical P r (center v)) :
    cfSize G (2*A.length+B.length) := by
  rcases pure_integer_forcing_or_full_trace_low_window P r part ac bc cc qa qb qc ra sq sep saddle none with
    done|⟨d,p,M,s,i,lowTrace,saddleTrace,entranceTrace,closed,conn,zero,internal,_,_,outT,outH,_,cut⟩
  · exact done
  rcases cut with eq|low
  · exact (p.no_matched_saddle_cut part ac bc cc qa qb qc ra sq saddle none closed (conn true)
      (conn false) eq (saddleTrace i eq) outT outH M (internal true) (zero true)).elim
  rcases low.upper with ⟨above,_⟩|⟨last,aFalse,_⟩
  · obtain ⟨_,fan⟩ := lowTrace i low.lower
    exact (p.no_lower_full_upper_cut part ac bc cc qa qb qc ra sq sep saddle none closed low
      outT outH above (zero true) fan).elim
  · exact (p.no_last_lower_matched_cut_with_entrance part ac bc cc qa qb qc ra sq saddle none
      closed (conn true) (conn false) last aFalse outT outH low (entranceTrace i last) M (internal true)).elim

end HeZhang.FacialMap.Sphere.Branch330

#print axioms HeZhang.FacialMap.Sphere.Branch330.pure_integer_complete
