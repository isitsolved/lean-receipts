import N18.Triple.Result

/-!
# One-bit simulation of qubit pairs from Schmidt weight 59/100

Each declaration copies the exact type and proof of the imported result.
The names in this module correspond to the numbered statements in the note.
-/

namespace OneBitSimulation

theorem fifty_nine_hundredths_projective : type_of% @N18.fifty_nine_hundredths_projective :=
  @N18.fifty_nine_hundredths_projective

theorem fifty_nine_hundredths : type_of% @N18.fifty_nine_hundredths :=
  @N18.fifty_nine_hundredths

theorem question_iff_below_fifty_nine_hundredths : type_of% @N18.question_iff_below_fifty_nine_hundredths :=
  @N18.question_iff_below_fifty_nine_hundredths

theorem not_question_iff_fifty_nine_hundredths_witness : type_of% @N18.not_question_iff_fifty_nine_hundredths_witness :=
  @N18.not_question_iff_fifty_nine_hundredths_witness

end OneBitSimulation

#print axioms OneBitSimulation.fifty_nine_hundredths_projective
#print axioms OneBitSimulation.fifty_nine_hundredths
#print axioms OneBitSimulation.question_iff_below_fifty_nine_hundredths
#print axioms OneBitSimulation.not_question_iff_fifty_nine_hundredths_witness
