import SmaleB.Paper.Normalization
import SmaleB.Paper.Cohomology
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Zhang–Xuan v3, §1.2, Theorem B

The input uses the actual normalization of the projective closure.
No smooth model, generating functions or comparison theorem is supplied
by the caller. The later passage to §3 is in Paper.Geometry.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper
open MvPolynomial

/-- The genus of the normalization, computed on the normalization itself. -/
def GenusAtLeastTwo (F : Equation) : Prop :=
  2 ≤ cohomologicalGenus (normalizedPlaneMap F)

/-- Uniform height bound, (1.1)–(1.2). The exponent is common to all F.
All rational points on the original affine equation are included. -/
def PaperTheoremB : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ F : Equation,
    Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F) →
    GenusAtLeastTwo F → ∀ P : Fin 2 → ℚ,
    eval₂ (Int.castRingHom ℚ) P F = 0 →
    max (rationalHeight (P 0)) (rationalHeight (P 1)) ≤ ((denseSize F : ℝ) + 2) ^ A

end SmaleB.Paper
