import SmaleB.Growth
import SmaleB.LocalEquations
import SmaleB.Pairing
import SmaleB.SingularResultant

/-! # §6. Singular point bounds, growth, and the six errors -/

noncomputable section
namespace SmaleB
open Filter MvPolynomial

/-- §6, p. 22. The height bound follows from a nonzero partial derivative, the two elimination
resultants and the rational-root bound. No smoothness at infinity is assumed. -/
theorem singularHeight :
    ∃ a : ℕ, ∀ d : PointOnCurve, d.Singular → d.height ≤ ((d.size : ℝ) + 2) ^ a := by
  refine ⟨4, fun d hs => ?_⟩
  have hc := Elimination.singularCoordinateHeight d hs
  refine (max_le (hc 0) (hc 1)).trans (sub_nonneg.mp ?_)
  rw [show ((d.size : ℝ) + 2) ^ 4 - 10 * (d.size : ℝ) ^ 2 =
    (d.size : ℝ) ^ 4 + 8 * d.size ^ 3 + 14 * d.size ^ 2 + 32 * d.size + 16 by ring]
  positivity

/-- The growth property needed in §§6–8. -/
def Outgrows (c : ℕ → PointOnCurve) (M : ℕ → Model) : Prop :=
  ∀ b : ℕ, ∀ᶠ i in atTop, (((c i).size : ℝ) + 2) ^ b < (M i).height

/-- (6.5), before substituting the Witt coordinates. The first term contains
the Bézout error e₅ and the second is exactly the difference in (5.1). -/
theorem splitDifference {R : Type*} [CommRing R] (c b₀ b₁ y₀ y₁ A₀ A₁ : R) :
    c * A₀ - y₀ ^ 100 * (b₀ * A₀ + b₁ * A₁) =
      A₀ * (c - b₀ * y₀ ^ 100 - b₁ * y₁ ^ 100) +
      b₁ * (y₁ ^ 100 * A₀ - y₀ ^ 100 * A₁) := by
  ring

/-- Section 6.1 uses ceil rather than a second unbounded choice of T. -/
def H (M : Model) : ℝ := 1000 * M.height
def T (M : Model) : ℕ := ⌈H M⌉₊

end SmaleB
