import SmaleB.Decision
import SmaleB.DecisionWork.Cost

/-!
# Complete target statements and the proof route for §§10–11

Theorem 10.1 combines the two low-genus searches. Theorem A uses this
test on the factors of the input and Theorem B on the high-genus branch.
-/
set_option autoImplicit false
namespace SmaleB.Paper.Decision

theorem smoothCoverage : SmoothCoverage genusZeroSearch genusOneCandidates genusOneExponent :=
  ⟨genusZeroSound, genusZeroComplete, genusOneComplete⟩

/-- Theorem 10.1, pp. 32 and 42. -/
theorem theorem10_1 : PaperTheorem10_1 :=
  theorem10_1_of_searches smoothCoverage
    (combineLowTime _ _ genusZeroTime (genusOneTime genusOneBudget))

/-- Theorem A, pp. 3 and 43–45. -/
theorem theoremA : PaperTheoremA := by
  obtain ⟨_, _, hf, ht⟩ := factorProgram
    (factorHeight (fun _ _ _ _ _ => kroneckerIndex))
  exact theoremA_of_theorem10_1 theorem10_1 hf (algorithm1Time hf ht)

end SmaleB.Paper.Decision
