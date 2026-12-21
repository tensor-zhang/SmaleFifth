import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Theorem B of Zhang–Xuan, version 3, §1.2

The smooth proper model of the function field over the algebraic closure
encodes the geometric genus of the normalization. This presentation follows
the mathematical convention of the published `EffectiveMordell.HasModel`
statement. No external height bound is imported. The points in the statement
live on the original affine equation and may be singular.
-/

set_option autoImplicit false

noncomputable section

namespace SmaleB

abbrev Equation := MvPolynomial (Fin 2) ℤ
abbrev Qbar := AlgebraicClosure ℚ

/-- The exponent vector of the monomial X^i Y^j. -/
def exponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

/-- Formula (1.1). Each zero coefficient inside the degree triangle costs one bit. -/
def denseSize (F : Equation) : ℕ :=
  ∑ i ∈ Finset.range (F.totalDegree + 1),
    ∑ j ∈ Finset.range (F.totalDegree + 1 - i),
      (1 + Nat.clog 2 (1 + (F.coeff (exponent i j)).natAbs))

/-- Affine logarithmic height in lowest terms. -/
def rationalHeight (q : ℚ) : ℝ :=
  Real.log ((max q.num.natAbs q.den : ℕ) : ℝ)

section Model

open AlgebraicGeometry CategoryTheory

/-- A smooth complete curve over the algebraic closure of the rationals. -/
structure CurveModel where
  X : Scheme.{0}
  π : X ⟶ Spec (.of Qbar)
  [smooth : SmoothOfRelativeDimension 1 π]
  [proper : IsProper π]
  [integral : GeometricallyIntegral π]

namespace CurveModel

attribute [instance] smooth proper integral

variable (C : CurveModel)

instance : IsIntegral C.X :=
  GeometricallyIntegral.isIntegral_of_subsingleton C.π

/-- The function field with constants supplied by the structure morphism. -/
abbrev K := C.X.functionField

instance : Algebra Qbar C.K :=
  ((Scheme.ΓSpecIso (.of Qbar)).inv ≫ C.π.appTop ≫
    C.X.presheaf.germ ⊤ (genericPoint C.X) trivial).hom.toAlgebra

/-- Differentials regular at a point, viewed in the space of rational differentials. -/
def regularAt (x : C.X) : Submodule Qbar Ω[C.K⁄Qbar] :=
  let ι := algebraMap (C.X.presheaf.stalk x) C.K
  Submodule.span Qbar {ω | ∃ a b : C.X.presheaf.stalk x,
    ω = ι a • KaehlerDifferential.D Qbar C.K (ι b)}

/-- Rational forms regular at every point of the model. -/
def regularForms : Submodule Qbar Ω[C.K⁄Qbar] :=
  ⨅ x : C.X, C.regularAt x

/-- Geometric genus, computed as the dimension of global regular one-forms. -/
def genus : ℕ :=
  Module.finrank Qbar C.regularForms

end CurveModel

/-- A smooth proper model of the plane function field of genus at least two.
Absolute irreducibility is a separate field of `PointOnCurve`. For such a curve,
the first coordinate is nonconstant since a vertical line has genus zero. -/
def HasHighGenusModel (F : Equation) : Prop :=
  ∃ (C : CurveModel) (x y : C.K),
    Transcendental Qbar x ∧ IntermediateField.adjoin Qbar {x, y} = ⊤ ∧
    MvPolynomial.eval₂ (Int.castRingHom C.K) ![x, y] F = 0 ∧ 2 ≤ C.genus

end Model

/-- A rational affine zero of an equation satisfying the hypotheses of Theorem B. -/
structure PointOnCurve where
  F : Equation
  P : Fin 2 → ℚ
  irreducible : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F)
  model : HasHighGenusModel F
  onCurve : MvPolynomial.eval₂ (Int.castRingHom ℚ) P F = 0

namespace PointOnCurve

variable (c : PointOnCurve)

def size : ℕ := denseSize c.F

def height : ℝ := max (rationalHeight (c.P 0)) (rationalHeight (c.P 1))

/-- The two first partial derivatives vanish at the given affine point. -/
def Singular : Prop :=
  ∀ i : Fin 2,
    MvPolynomial.eval₂ (Int.castRingHom ℚ) c.P (MvPolynomial.pderiv i c.F) = 0

end PointOnCurve

/-- Formula (1.2). The exponent is chosen before the curve and the point. -/
def TheoremB : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ c : PointOnCurve, c.height ≤ ((c.size : ℝ) + 2) ^ A

/-- Beginning of §6. Choose a counterexample to each successive positive exponent. -/
theorem counterexamples (h : ¬ TheoremB) :
    ∃ c : ℕ → PointOnCurve, ∀ i, (((c i).size : ℝ) + 2) ^ (i + 1) < (c i).height := by
  have failure (i : ℕ) :
      ∃ c : PointOnCurve, ((c.size : ℝ) + 2) ^ (i + 1) < c.height := by
    by_contra hn
    apply h
    refine ⟨i + 1, Nat.succ_pos _, fun c => ?_⟩
    exact le_of_not_gt (fun hc => hn ⟨c, hc⟩)
  exact Classical.axiomOfChoice failure

end SmaleB
