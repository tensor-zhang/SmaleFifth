import SmaleB.Decision.Statement
import SmaleB.Decision.Line
import SmaleB.Decision.Singular

/-!
# Zhang–Xuan v3, §10, pp. 32–42. Logical assembly of the searches

The genus-zero procedure may certify existence without printing a solution
to a quadratic equation. The genus-one procedure produces candidate pairs.
Each pair is verified on the original equation, even for invalid cubic data.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open MvPolynomial

abbrev CandidateList := Equation → List (Fin 2 → ℤ)

/-- Final direct check of the integral preimages in the proof on p. 42. -/
def verifyPairs (pairs : CandidateList) (f : Equation) : Bool :=
  (pairs f).any fun P => decide (eval P f = 0)

theorem verifyPairs_iff (pairs : CandidateList) (f : Equation) :
    verifyPairs pairs f = true ↔ ∃ P ∈ pairs f, eval P f = 0 := by
  simp only [verifyPairs, List.any_eq_true, decide_eq_true_eq]

/-- The two searches run without a genus oracle. Constants can also be
settled by the gcd test. -/
def lowGenusSearch (param : Equation → Bool) (cubic : CandidateList) (k : ℕ)
    (f : Equation) : Bool :=
  if f.totalDegree ≤ 1 then lineSearch f else
    boxSearch ((denseSize f + 2) ^ k) f || (param f || verifyPairs cubic f)

/-- Coverage conditions for *smooth* integral points of degree ≥ 2.
In §10.3, exceptional points with B = 0 can use the preliminary box. -/
structure SmoothCoverage (param : Equation → Bool) (cubic : CandidateList) (k : ℕ) : Prop where
  paramSound : ∀ f : Equation, 2 ≤ f.totalDegree → param f = true → HasIntegralZero f
  genusZero : ∀ f, 2 ≤ f.totalDegree → AbsolutelyIrreducible f →
    cohomologicalGenus (normalizedPlaneMap f) = 0 →
    ∀ P : Fin 2 → ℤ, eval P f = 0 → ¬ SingularAt f P → param f = true
  genusOne : ∀ f, 2 ≤ f.totalDegree → AbsolutelyIrreducible f →
    cohomologicalGenus (normalizedPlaneMap f) = 1 →
    ∀ P : Fin 2 → ℤ, eval P f = 0 → ¬ SingularAt f P →
      (∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ k)) ∨
        ∃ Q ∈ cubic f, eval Q f = 0

theorem lowGenusSearch_correct {param : Equation → Bool} {cubic : CandidateList}
    {k : ℕ} (h : SmoothCoverage param cubic k) :
    ∃ K : ℕ, LowGenusCorrect (lowGenusSearch param cubic K) := by
  obtain ⟨j, hsing⟩ := absoluteSingularBox
  refine ⟨max j k, ?_, ?_⟩
  · intro f hy
    unfold lowGenusSearch at hy
    split at hy
    · exact (lineSearch_iff f ‹_›).mp hy
    · simp only [Bool.or_eq_true, verifyPairs_iff] at hy
      rcases hy with hb | hp | ⟨P, _, hP⟩
      · exact boxSearch_sound hb
      · exact h.paramSound f (by omega) hp
      · exact ⟨P, hP⟩
  · rintro f ha hg ⟨P, hp⟩
    unfold lowGenusSearch
    split
    · exact (lineSearch_iff f ‹_›).mpr ⟨P, hp⟩
    next hd =>
      simp only [Bool.or_eq_true, verifyPairs_iff]
      have cover (i : ℕ) (hi : i ≤ max j k)
          (hb : ∀ t, (P t).natAbs < 2 ^ ((denseSize f + 2) ^ i)) :
          boxSearch ((denseSize f + 2) ^ max j k) f = true := by
        apply (boxSearch_iff _ _).mpr
        exact ⟨P, hp, fun t => (hb t).trans_le (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by omega) hi))⟩
      by_cases hs : SingularAt f P
      · exact .inl (cover j (le_max_left ..) (hsing f ha P hp hs))
      rcases hg with hg | hg
      · exact .inr (.inl (h.genusZero f (by omega) ha hg P hp hs))
      rcases h.genusOne f (by omega) ha hg P hp hs with hb | hq
      · exact .inl (cover k (le_max_right ..) hb)
      · exact .inr (.inr hq)

/-- Reduction for Theorem 10.1. Coverage and actual machine time must both be proved. -/
theorem theorem10_1_of_searches {param : Equation → Bool} {cubic : CandidateList}
    {k : ℕ} (h : SmoothCoverage param cubic k)
    (hcost : ∀ K, SingleExponential (lowGenusSearch param cubic K)) :
    PaperTheorem10_1 := by
  obtain ⟨K, hK⟩ := lowGenusSearch_correct h
  exact ⟨_, hcost K, hK⟩

end SmaleB.Paper.Decision
