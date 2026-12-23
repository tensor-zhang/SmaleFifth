import SmaleB.Decision.LowGenus
import SmaleB.Decision.Galois
import SmaleB.Decision.RationalSingular

/-!
# Zhang–Xuan v3, §11. Reduction of Theorem A to factorization and two searches

Theorem A combines the low-genus test with the factorization and time
bounds proved in SmaleB.DecisionWork.Cost.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision

/-- A uniform exponent for Search 1 exists before choosing the
input. Once the factorization and the §10 test are supplied, no geometric
assumptions on the input are required. -/
theorem twoSearchesCorrect {factors : Equation → List Equation} {r : ℕ}
    {low : Equation → Bool} (hf : FactorizationSpec factors r) (hl : LowGenusCorrect low) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ F, algorithm1 factors low k F = true ↔ HasIntegralZero F :=
  algorithm1_correct hf hl splitSingular rationalSingularBox

/-- Theorem A conditional on Theorem 10.1, factorization with size control,
and a timed realization of the outer algorithm for an arbitrary timed subroutine. -/
theorem theoremA_of_theorem10_1 (h10 : PaperTheorem10_1)
    {factors : Equation → List Equation} {r : ℕ} (hf : FactorizationSpec factors r)
    (ht : ∀ low, SingleExponential low →
      ∀ k, SingleExponential (algorithm1 factors low k)) :
    PaperTheoremA := by
  obtain ⟨low, htime, hl⟩ := h10
  obtain ⟨k, hk⟩ := twoSearchesCorrect hf hl
  exact ⟨_, hk k le_rfl, (ht low htime k).decisionTime⟩

/-- The two sections composed, with explicit hypotheses on the searches
and factorization. Theorem B enters through the high-genus bound. -/
theorem theoremA_of_searches {param : Equation → Bool} {cubic : CandidateList}
    {j : ℕ} (hs : SmoothCoverage param cubic j)
    (hcost : ∀ K, SingleExponential (lowGenusSearch param cubic K))
    {factors : Equation → List Equation} {r : ℕ} (hf : FactorizationSpec factors r)
    (ht : ∀ low, SingleExponential low →
      ∀ k, SingleExponential (algorithm1 factors low k)) :
    PaperTheoremA :=
  theoremA_of_theorem10_1 (theorem10_1_of_searches hs hcost) hf ht

end SmaleB.Paper.Decision
