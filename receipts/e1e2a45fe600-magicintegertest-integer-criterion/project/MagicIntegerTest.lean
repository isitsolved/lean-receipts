import A40.IntegerTest
import A40.CandidateSpectra

/-!
# An integer test for magic-state gain and exclusions for candidate code spectra

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace MagicIntegerTest

theorem integer_criterion : type_of% @A40.integer_criterion :=
  @A40.integer_criterion

theorem appendix_exclusions : type_of% @A40.HermitianCode.Candidates.appendix_exclusions :=
  @A40.HermitianCode.Candidates.appendix_exclusions

end MagicIntegerTest

#print axioms MagicIntegerTest.integer_criterion
#print axioms MagicIntegerTest.appendix_exclusions
