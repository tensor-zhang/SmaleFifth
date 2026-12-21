import SmaleB.Arithmetic
import Mathlib.LinearAlgebra.Span.Defs

/-! # Shared lifts and the last coefficient extraction in §9

Columns of each simulation matrix are common integer linear combinations
of the signed coefficient vectors of the three row lists. Keeping that
linearity, instead of merely choosing entrywise congruent lifts, lets one
apply the polynomial identities to all the simulation columns at once.
-/

noncomputable section
namespace SmaleB

open MvPolynomial

/-- The three lists from §7 in the common basis (8.5). For row ν and basis
index b, `coeff ν b` records the b-coordinate of M₀ Rν as a polynomial in z'.
The two equations are the differences of the two sides of (6.3). -/
structure Rows where
  A : Target
  kind : Fin A.r → Fin 3
  dim : ℕ
  coeff : Fin A.r → Fin dim → MvPolynomial (Fin A.f) ℤ
  eqn : Fin 2 → MvPolynomial (Fin A.f) ℤ

namespace Rows

variable (R : Rows)

def Allowed (z : Fin R.A.f → ℤ) : Prop :=
  ∀ j, eval z (R.eqn j) = 0

/-- Signed coefficient vector for one ordinary multi-index and one basis
coordinate. The signs in (8.8) are +, −, −. -/
def response (z : Fin R.A.f → ℤ) (m : Fin R.A.f →₀ ℕ) (b : Fin R.dim) :
    Fin R.A.r → ℤ :=
  fun ν => (if R.kind ν = 0 then 1 else -1) *
    (bind₁ (fun j => C (z j) + X j) (R.coeff ν b)).coeff m

/-- All response vectors through ordinary order J = ⌊ρT⌋. -/
def responses (T : ℕ) (z : Fin R.A.f → ℤ) : Set (Fin R.A.r → ℤ) :=
  {x | ∃ (m : Fin R.A.f →₀ ℕ) (b : Fin R.dim),
    m.sum (fun _ a => a) ≤ T / 10 ^ 12 ∧ x = R.response z m b}

/-- Equation (8.8) uses a single functional on the common basis across
all rows. After clearing M₀, each column belongs to the indicated ℤ-span. -/
def SharedLift (T : ℕ) (I : Helpers R.A) : Prop :=
  ∀ i, R.Allowed (I.z i) ∧ ∀ j,
    (fun ν => I.D i ν j) ∈ Submodule.span ℤ (R.responses T (I.z i))

/-- The target identity and the vanishing obtained by extracting ordinary
coefficients in §9. This assertion has no dependence on a choice of lift. -/
def Pairing (T p : ℕ) : Prop :=
  let u : ℝ := (1 / (10 : ℝ) ^ 12) * T * p
  ∃ G : Matrix (Fin R.A.d) (Fin R.A.r) (WittJet.Scalar R.A.f p),
    (∀ a b, WittJet.degreeLE (G a b) (10 * T * p)) ∧
    WittJet.tests G R.A.S₁ R.A.z u 1 ∧
    ∀ z, R.Allowed z → ∀ x ∈ R.responses T z, ∀ a,
      WittJet.congruent z u (∑ ν, G a ν * C (x ν : ZMod p)) 0

end Rows

/-- A single translated coefficient of a fixed polynomial row applied
to an integer column. Additivity implies compatibility with ℤ-linear lifts. -/
private def jetCoordinate {r f p : ℕ} (row : Fin r → WittJet.Scalar f p)
    (z : Fin f → ℤ) (e : (Fin f × Fin 2) →₀ ℕ) : (Fin r → ℤ) →+ ZMod p where
  toFun x :=
    (bind₁ (WittJet.translateVar p z) (∑ ν, row ν * C (x ν : ZMod p))).coeff e
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

/-- The final step of §9: apply the same integer linear combination to the
vanishing translated coefficients. The test is valid for every column. -/
theorem certificate (t : Scale) (R : Rows) (I : Helpers R.A) (p : ℕ)
    (h : R.Pairing t.T p) (hl : R.SharedLift t.T I) : Certificate t R.A I p := by
  obtain ⟨G, hdeg, hid, hzero⟩ := h
  refine ⟨G, hdeg, hid, ?_⟩
  intro i a j e he
  rw [Matrix.zero_apply, sub_zero]
  let L := jetCoordinate (G a) (I.z i) e
  change L (fun ν => I.D i ν j) = 0
  obtain ⟨hz, hcol⟩ := hl i
  refine Submodule.span_induction (p := fun x _ => L x = 0) ?_ ?_ ?_ ?_ (hcol j)
  · intro x hx
    have hcoeff := hzero _ hz x hx a e he
    rw [sub_zero] at hcoeff
    exact hcoeff
  · exact map_zero L
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro n x _ hx
    rw [map_zsmul, hx, smul_zero]

end SmaleB
