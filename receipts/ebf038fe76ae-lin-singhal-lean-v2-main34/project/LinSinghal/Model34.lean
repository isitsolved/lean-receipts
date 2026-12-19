import LinSinghal.Model34C0
import LinSinghal.Model34C1
import LinSinghal.Model34C2
import LinSinghal.Model34C3
import LinSinghal.Model34C4
import LinSinghal.Model34C5
import LinSinghal.Model34C6
import LinSinghal.Model34C7
import LinSinghal.Model34C8
import LinSinghal.Model34C9
import LinSinghal.Model34C10
import LinSinghal.Model34C11
import LinSinghal.Model34C12
import LinSinghal.Model34C13
import LinSinghal.Model34C14
import LinSinghal.Model34C15
import LinSinghal.Model34C16
import LinSinghal.Model34C17
import LinSinghal.Model34C18
import LinSinghal.Model34C19
import LinSinghal.Model34C20
import LinSinghal.Model34C21
import LinSinghal.Model34C22
import LinSinghal.Model34C23
import LinSinghal.Model34C24
import LinSinghal.Model34C25
import LinSinghal.Model34C26
import LinSinghal.Model34W0
import LinSinghal.Model34W1
import LinSinghal.Model34W2
import LinSinghal.Model34W3
import LinSinghal.Model34W4
import LinSinghal.Model34W5
import LinSinghal.Model34W6
import LinSinghal.Model34W7
import LinSinghal.Model34W8
/-!
# The monomial model for `(m,d) = (3,4)`

`M34 k` lists the Hilbert functions (trailing zeros removed) of the monomial algebras
`𝕜[x₁,…,x_k]/J` with `x₁^4,…,x_k^4 ∈ J`, for `k ≤ 3`; it is empty for `k > 3`.  Each list
entry for `k ≥ 1` is the Hilbert function of the order ideal described by the column heights in
`H34_k` at the same position; `M34_monomial_k` checks this in the kernel.  The theorem
`facts34` shows that the corrected hypotheses `Facts 4` hold for this model.
Sizes: [1, 4, 27, 807] for k = 0..3; 9322 guarded links are checked.
-/
namespace LS

/-- Every entry of `M34 2` is the Hilbert function of the order ideal of `{0,…,3}^2` with
the column heights at the same position of `H34_2`. -/
theorem M34_monomial_2 : H34_2.all (isDownHeights 4 1) = true ∧
    H34_2.map (fun h => strip (hfOfHeights 4 1 6 h)) = M34 2 := by
  have h0 := mono_M34_2_0
  have h1 := mono_M34_2_1
  have h2 := mono_M34_2_2
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2
  refine ⟨?_, ?_⟩
  · show (H34_2_0 ++ H34_2_1 ++ H34_2_2).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, Bool.and_self]
  · show (H34_2_0 ++ H34_2_1 ++ H34_2_2).map _ = M34_2_0 ++ M34_2_1 ++ M34_2_2
    simp only [List.map_append, h0.2, h1.2, h2.2]

/-- Every entry of `M34 3` is the Hilbert function of the order ideal of `{0,…,3}^3` with
the column heights at the same position of `H34_3`. -/
theorem M34_monomial_3 : H34_3.all (isDownHeights 4 2) = true ∧
    H34_3.map (fun h => strip (hfOfHeights 4 2 9 h)) = M34 3 := by
  have h0 := mono_M34_3_0
  have h1 := mono_M34_3_1
  have h2 := mono_M34_3_2
  have h3 := mono_M34_3_3
  have h4 := mono_M34_3_4
  have h5 := mono_M34_3_5
  have h6 := mono_M34_3_6
  have h7 := mono_M34_3_7
  have h8 := mono_M34_3_8
  have h9 := mono_M34_3_9
  have h10 := mono_M34_3_10
  have h11 := mono_M34_3_11
  have h12 := mono_M34_3_12
  have h13 := mono_M34_3_13
  have h14 := mono_M34_3_14
  have h15 := mono_M34_3_15
  have h16 := mono_M34_3_16
  have h17 := mono_M34_3_17
  have h18 := mono_M34_3_18
  have h19 := mono_M34_3_19
  have h20 := mono_M34_3_20
  have h21 := mono_M34_3_21
  have h22 := mono_M34_3_22
  have h23 := mono_M34_3_23
  have h24 := mono_M34_3_24
  have h25 := mono_M34_3_25
  have h26 := mono_M34_3_26
  have h27 := mono_M34_3_27
  have h28 := mono_M34_3_28
  have h29 := mono_M34_3_29
  have h30 := mono_M34_3_30
  have h31 := mono_M34_3_31
  have h32 := mono_M34_3_32
  have h33 := mono_M34_3_33
  have h34 := mono_M34_3_34
  have h35 := mono_M34_3_35
  have h36 := mono_M34_3_36
  have h37 := mono_M34_3_37
  have h38 := mono_M34_3_38
  have h39 := mono_M34_3_39
  have h40 := mono_M34_3_40
  have h41 := mono_M34_3_41
  have h42 := mono_M34_3_42
  have h43 := mono_M34_3_43
  have h44 := mono_M34_3_44
  have h45 := mono_M34_3_45
  have h46 := mono_M34_3_46
  have h47 := mono_M34_3_47
  have h48 := mono_M34_3_48
  have h49 := mono_M34_3_49
  have h50 := mono_M34_3_50
  have h51 := mono_M34_3_51
  have h52 := mono_M34_3_52
  have h53 := mono_M34_3_53
  have h54 := mono_M34_3_54
  have h55 := mono_M34_3_55
  have h56 := mono_M34_3_56
  have h57 := mono_M34_3_57
  have h58 := mono_M34_3_58
  have h59 := mono_M34_3_59
  have h60 := mono_M34_3_60
  have h61 := mono_M34_3_61
  have h62 := mono_M34_3_62
  have h63 := mono_M34_3_63
  have h64 := mono_M34_3_64
  have h65 := mono_M34_3_65
  have h66 := mono_M34_3_66
  have h67 := mono_M34_3_67
  have h68 := mono_M34_3_68
  have h69 := mono_M34_3_69
  have h70 := mono_M34_3_70
  have h71 := mono_M34_3_71
  have h72 := mono_M34_3_72
  have h73 := mono_M34_3_73
  have h74 := mono_M34_3_74
  have h75 := mono_M34_3_75
  have h76 := mono_M34_3_76
  have h77 := mono_M34_3_77
  have h78 := mono_M34_3_78
  have h79 := mono_M34_3_79
  have h80 := mono_M34_3_80
  simp only [Bool.and_eq_true, beq_iff_eq] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80
  refine ⟨?_, ?_⟩
  · show (H34_3_0 ++ H34_3_1 ++ H34_3_2 ++ H34_3_3 ++ H34_3_4 ++ H34_3_5 ++ H34_3_6 ++ H34_3_7 ++ H34_3_8 ++ H34_3_9 ++ H34_3_10 ++ H34_3_11 ++ H34_3_12 ++ H34_3_13 ++ H34_3_14 ++ H34_3_15 ++ H34_3_16 ++ H34_3_17 ++ H34_3_18 ++ H34_3_19 ++ H34_3_20 ++ H34_3_21 ++ H34_3_22 ++ H34_3_23 ++ H34_3_24 ++ H34_3_25 ++ H34_3_26 ++ H34_3_27 ++ H34_3_28 ++ H34_3_29 ++ H34_3_30 ++ H34_3_31 ++ H34_3_32 ++ H34_3_33 ++ H34_3_34 ++ H34_3_35 ++ H34_3_36 ++ H34_3_37 ++ H34_3_38 ++ H34_3_39 ++ H34_3_40 ++ H34_3_41 ++ H34_3_42 ++ H34_3_43 ++ H34_3_44 ++ H34_3_45 ++ H34_3_46 ++ H34_3_47 ++ H34_3_48 ++ H34_3_49 ++ H34_3_50 ++ H34_3_51 ++ H34_3_52 ++ H34_3_53 ++ H34_3_54 ++ H34_3_55 ++ H34_3_56 ++ H34_3_57 ++ H34_3_58 ++ H34_3_59 ++ H34_3_60 ++ H34_3_61 ++ H34_3_62 ++ H34_3_63 ++ H34_3_64 ++ H34_3_65 ++ H34_3_66 ++ H34_3_67 ++ H34_3_68 ++ H34_3_69 ++ H34_3_70 ++ H34_3_71 ++ H34_3_72 ++ H34_3_73 ++ H34_3_74 ++ H34_3_75 ++ H34_3_76 ++ H34_3_77 ++ H34_3_78 ++ H34_3_79 ++ H34_3_80).all _ = true
    simp only [List.all_append, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, h19.1, h20.1, h21.1, h22.1, h23.1, h24.1, h25.1, h26.1, h27.1, h28.1, h29.1, h30.1, h31.1, h32.1, h33.1, h34.1, h35.1, h36.1, h37.1, h38.1, h39.1, h40.1, h41.1, h42.1, h43.1, h44.1, h45.1, h46.1, h47.1, h48.1, h49.1, h50.1, h51.1, h52.1, h53.1, h54.1, h55.1, h56.1, h57.1, h58.1, h59.1, h60.1, h61.1, h62.1, h63.1, h64.1, h65.1, h66.1, h67.1, h68.1, h69.1, h70.1, h71.1, h72.1, h73.1, h74.1, h75.1, h76.1, h77.1, h78.1, h79.1, h80.1, Bool.and_self]
  · show (H34_3_0 ++ H34_3_1 ++ H34_3_2 ++ H34_3_3 ++ H34_3_4 ++ H34_3_5 ++ H34_3_6 ++ H34_3_7 ++ H34_3_8 ++ H34_3_9 ++ H34_3_10 ++ H34_3_11 ++ H34_3_12 ++ H34_3_13 ++ H34_3_14 ++ H34_3_15 ++ H34_3_16 ++ H34_3_17 ++ H34_3_18 ++ H34_3_19 ++ H34_3_20 ++ H34_3_21 ++ H34_3_22 ++ H34_3_23 ++ H34_3_24 ++ H34_3_25 ++ H34_3_26 ++ H34_3_27 ++ H34_3_28 ++ H34_3_29 ++ H34_3_30 ++ H34_3_31 ++ H34_3_32 ++ H34_3_33 ++ H34_3_34 ++ H34_3_35 ++ H34_3_36 ++ H34_3_37 ++ H34_3_38 ++ H34_3_39 ++ H34_3_40 ++ H34_3_41 ++ H34_3_42 ++ H34_3_43 ++ H34_3_44 ++ H34_3_45 ++ H34_3_46 ++ H34_3_47 ++ H34_3_48 ++ H34_3_49 ++ H34_3_50 ++ H34_3_51 ++ H34_3_52 ++ H34_3_53 ++ H34_3_54 ++ H34_3_55 ++ H34_3_56 ++ H34_3_57 ++ H34_3_58 ++ H34_3_59 ++ H34_3_60 ++ H34_3_61 ++ H34_3_62 ++ H34_3_63 ++ H34_3_64 ++ H34_3_65 ++ H34_3_66 ++ H34_3_67 ++ H34_3_68 ++ H34_3_69 ++ H34_3_70 ++ H34_3_71 ++ H34_3_72 ++ H34_3_73 ++ H34_3_74 ++ H34_3_75 ++ H34_3_76 ++ H34_3_77 ++ H34_3_78 ++ H34_3_79 ++ H34_3_80).map _ = M34_3_0 ++ M34_3_1 ++ M34_3_2 ++ M34_3_3 ++ M34_3_4 ++ M34_3_5 ++ M34_3_6 ++ M34_3_7 ++ M34_3_8 ++ M34_3_9 ++ M34_3_10 ++ M34_3_11 ++ M34_3_12 ++ M34_3_13 ++ M34_3_14 ++ M34_3_15 ++ M34_3_16 ++ M34_3_17 ++ M34_3_18 ++ M34_3_19 ++ M34_3_20 ++ M34_3_21 ++ M34_3_22 ++ M34_3_23 ++ M34_3_24 ++ M34_3_25 ++ M34_3_26 ++ M34_3_27 ++ M34_3_28 ++ M34_3_29 ++ M34_3_30 ++ M34_3_31 ++ M34_3_32 ++ M34_3_33 ++ M34_3_34 ++ M34_3_35 ++ M34_3_36 ++ M34_3_37 ++ M34_3_38 ++ M34_3_39 ++ M34_3_40 ++ M34_3_41 ++ M34_3_42 ++ M34_3_43 ++ M34_3_44 ++ M34_3_45 ++ M34_3_46 ++ M34_3_47 ++ M34_3_48 ++ M34_3_49 ++ M34_3_50 ++ M34_3_51 ++ M34_3_52 ++ M34_3_53 ++ M34_3_54 ++ M34_3_55 ++ M34_3_56 ++ M34_3_57 ++ M34_3_58 ++ M34_3_59 ++ M34_3_60 ++ M34_3_61 ++ M34_3_62 ++ M34_3_63 ++ M34_3_64 ++ M34_3_65 ++ M34_3_66 ++ M34_3_67 ++ M34_3_68 ++ M34_3_69 ++ M34_3_70 ++ M34_3_71 ++ M34_3_72 ++ M34_3_73 ++ M34_3_74 ++ M34_3_75 ++ M34_3_76 ++ M34_3_77 ++ M34_3_78 ++ M34_3_79 ++ M34_3_80
    simp only [List.map_append, h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2, h13.2, h14.2, h15.2, h16.2, h17.2, h18.2, h19.2, h20.2, h21.2, h22.2, h23.2, h24.2, h25.2, h26.2, h27.2, h28.2, h29.2, h30.2, h31.2, h32.2, h33.2, h34.2, h35.2, h36.2, h37.2, h38.2, h39.2, h40.2, h41.2, h42.2, h43.2, h44.2, h45.2, h46.2, h47.2, h48.2, h49.2, h50.2, h51.2, h52.2, h53.2, h54.2, h55.2, h56.2, h57.2, h58.2, h59.2, h60.2, h61.2, h62.2, h63.2, h64.2, h65.2, h66.2, h67.2, h68.2, h69.2, h70.2, h71.2, h72.2, h73.2, h74.2, h75.2, h76.2, h77.2, h78.2, h79.2, h80.2]

theorem checks34_0 : (M34 0).all (checkAll 4 mem34 0) = true := by decide +kernel

theorem ck_M34_1_0 : M34_1_0.all (checkAll 4 mem34 1) = true := by decide +kernel
theorem checks34_1 : (M34 1).all (checkAll 4 mem34 1) = true := ck_M34_1_0

theorem ck_M34_2_0 : M34_2_0.all (checkAll 4 mem34 2) = true := by decide +kernel
theorem ck_M34_2_1 : M34_2_1.all (checkAll 4 mem34 2) = true := by decide +kernel
theorem ck_M34_2_2 : M34_2_2.all (checkAll 4 mem34 2) = true := by decide +kernel
theorem checks34_2 : (M34 2).all (checkAll 4 mem34 2) = true := by
  show (M34_2_0 ++ M34_2_1 ++ M34_2_2).all _ = true
  simp only [List.all_append, ck_M34_2_0, ck_M34_2_1, ck_M34_2_2, Bool.and_self]

theorem checks34_3 : (M34 3).all (checkAll 4 mem34 3) = true := by
  show (M34_3_0 ++ M34_3_1 ++ M34_3_2 ++ M34_3_3 ++ M34_3_4 ++ M34_3_5 ++ M34_3_6 ++ M34_3_7 ++ M34_3_8 ++ M34_3_9 ++ M34_3_10 ++ M34_3_11 ++ M34_3_12 ++ M34_3_13 ++ M34_3_14 ++ M34_3_15 ++ M34_3_16 ++ M34_3_17 ++ M34_3_18 ++ M34_3_19 ++ M34_3_20 ++ M34_3_21 ++ M34_3_22 ++ M34_3_23 ++ M34_3_24 ++ M34_3_25 ++ M34_3_26 ++ M34_3_27 ++ M34_3_28 ++ M34_3_29 ++ M34_3_30 ++ M34_3_31 ++ M34_3_32 ++ M34_3_33 ++ M34_3_34 ++ M34_3_35 ++ M34_3_36 ++ M34_3_37 ++ M34_3_38 ++ M34_3_39 ++ M34_3_40 ++ M34_3_41 ++ M34_3_42 ++ M34_3_43 ++ M34_3_44 ++ M34_3_45 ++ M34_3_46 ++ M34_3_47 ++ M34_3_48 ++ M34_3_49 ++ M34_3_50 ++ M34_3_51 ++ M34_3_52 ++ M34_3_53 ++ M34_3_54 ++ M34_3_55 ++ M34_3_56 ++ M34_3_57 ++ M34_3_58 ++ M34_3_59 ++ M34_3_60 ++ M34_3_61 ++ M34_3_62 ++ M34_3_63 ++ M34_3_64 ++ M34_3_65 ++ M34_3_66 ++ M34_3_67 ++ M34_3_68 ++ M34_3_69 ++ M34_3_70 ++ M34_3_71 ++ M34_3_72 ++ M34_3_73 ++ M34_3_74 ++ M34_3_75 ++ M34_3_76 ++ M34_3_77 ++ M34_3_78 ++ M34_3_79 ++ M34_3_80).all _ = true
  simp only [List.all_append, ck_M34_3_0, ck_M34_3_1, ck_M34_3_2, ck_M34_3_3, ck_M34_3_4, ck_M34_3_5, ck_M34_3_6, ck_M34_3_7, ck_M34_3_8, ck_M34_3_9, ck_M34_3_10, ck_M34_3_11, ck_M34_3_12, ck_M34_3_13, ck_M34_3_14, ck_M34_3_15, ck_M34_3_16, ck_M34_3_17, ck_M34_3_18, ck_M34_3_19, ck_M34_3_20, ck_M34_3_21, ck_M34_3_22, ck_M34_3_23, ck_M34_3_24, ck_M34_3_25, ck_M34_3_26, ck_M34_3_27, ck_M34_3_28, ck_M34_3_29, ck_M34_3_30, ck_M34_3_31, ck_M34_3_32, ck_M34_3_33, ck_M34_3_34, ck_M34_3_35, ck_M34_3_36, ck_M34_3_37, ck_M34_3_38, ck_M34_3_39, ck_M34_3_40, ck_M34_3_41, ck_M34_3_42, ck_M34_3_43, ck_M34_3_44, ck_M34_3_45, ck_M34_3_46, ck_M34_3_47, ck_M34_3_48, ck_M34_3_49, ck_M34_3_50, ck_M34_3_51, ck_M34_3_52, ck_M34_3_53, ck_M34_3_54, ck_M34_3_55, ck_M34_3_56, ck_M34_3_57, ck_M34_3_58, ck_M34_3_59, ck_M34_3_60, ck_M34_3_61, ck_M34_3_62, ck_M34_3_63, ck_M34_3_64, ck_M34_3_65, ck_M34_3_66, ck_M34_3_67, ck_M34_3_68, ck_M34_3_69, ck_M34_3_70, ck_M34_3_71, ck_M34_3_72, ck_M34_3_73, ck_M34_3_74, ck_M34_3_75, ck_M34_3_76, ck_M34_3_77, ck_M34_3_78, ck_M34_3_79, ck_M34_3_80, Bool.and_self]

theorem checks34 : ∀ k, (M34 k).all (checkAll 4 mem34 k) = true
  | 0 => checks34_0
  | 1 => checks34_1
  | 2 => checks34_2
  | 3 => checks34_3
  | _+4 => rfl

/-- The model predicate. -/
def P34 (k : Nat) (a : List Nat) : Prop := strip a ∈ M34 k

/-- **Non-vacuity.**  The monomial model satisfies the corrected hypotheses `Facts 4`. -/
theorem facts34 : Facts 4 P34 := facts_of_checks mem34_sound checks34

/-- The extremal quartic Hilbert function (`J = (x⁴, y⁴, z⁴, yz³)`, length 52) is in the model. -/
theorem extremal34 : P34 3 [1,3,6,10,11,10,7,3,1] := List.contains_iff_mem.mp (by decide +kernel)

/-- Regression test for the vacuity of version 1: the corrected hypotheses `Facts 4` admit a
predicate with the extremal instance, so they cannot refute their own instances. -/
theorem not_vacuous34 : ¬ ∀ P : Nat → List Nat → Prop, Facts 4 P → ∀ {k a}, P k a → False :=
  fun h => h P34 facts34 extremal34

end LS
