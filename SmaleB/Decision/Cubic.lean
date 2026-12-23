import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Zhang–Xuan v3, §10.4, p. 39. A small norm and recovery of the cubic coordinate

The two square roots may be taken in a field depending on the point.
Divisibility is established in the ring of integers of that field before
taking norms down to the rationals.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open NumberField

section Roots

variable {F : Type*} [Field F] {x y e₁ e₂ e₃ z₁ z₂ : F}

/-- Away from the first two branch values the cubic equation supplies the
third square root without adjoining any further element. -/
theorem cubic_third_root (hy : y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃))
    (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂)
    (hx₁ : x ≠ e₁) (hx₂ : x ≠ e₂) :
    (y / (z₁ * z₂)) ^ 2 = x - e₃ := by
  rw [div_pow, mul_pow, h₁, h₂, hy]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂))

/-- Extracting either square root preserves integrality. -/
theorem cubic_root_integral (hx : IsIntegral ℤ x) (he : IsIntegral ℤ e₁)
    (h₁ : z₁ ^ 2 = x - e₁) : IsIntegral ℤ z₁ :=
  IsIntegral.of_pow (n := 2) (by decide) (h₁.symm ▸ hx.sub he)

end Roots

/-- The difference-of-squares identity used on both sides of (10.3). -/
theorem cubic_difference_mul {R : Type*} [CommRing R] {x e₁ e₂ z₁ z₂ : R}
    (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) :
    (z₁ - z₂) * (z₁ + z₂) = e₂ - e₁ := by
  calc
    _ = z₁ ^ 2 - z₂ ^ 2 := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem cubic_difference_ne_zero {R : Type*} [CommRing R] {x e₁ e₂ z₁ z₂ : R}
    (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) (he : e₁ ≠ e₂) : z₁ - z₂ ≠ 0 := by
  intro h
  apply sub_ne_zero.mpr he.symm
  rw [← cubic_difference_mul h₁ h₂, h, zero_mul]

section Norm

variable {L : Type*} [Field L] {x e₁ e₂ z₁ z₂ : 𝓞 L}

/-- Norm divisibility over ℤ follows from the factorization in the ring of integers. -/
theorem cubic_norm_dvd (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) :
    Algebra.norm ℤ (z₁ - z₂) ∣ Algebra.norm ℤ (e₂ - e₁) :=
  map_dvd (Algebra.norm ℤ) ⟨z₁ + z₂, (cubic_difference_mul h₁ h₂).symm⟩

variable [NumberField L]

theorem cubic_abs_norm_le (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) (he : e₁ ≠ e₂) :
    |Algebra.norm ℤ (z₁ - z₂)| ≤ |Algebra.norm ℤ (e₂ - e₁)| := by
  have hn : Algebra.norm ℤ (e₂ - e₁) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr he.symm)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero (cubic_norm_dvd h₁ h₂) hn)

/-- The first inequality of (10.3), stated for the field norm to ℚ. -/
theorem cubic_log_norm_le (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) (he : e₁ ≠ e₂) :
    Real.log |(Algebra.norm ℚ ((z₁ - z₂ : 𝓞 L) : L) : ℝ)| ≤
      Real.log |(Algebra.norm ℚ ((e₂ - e₁ : 𝓞 L) : L) : ℝ)| := by
  have hn : Algebra.norm ℤ (z₁ - z₂) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (cubic_difference_ne_zero h₁ h₂ he)
  rw [← Algebra.coe_norm_int, ← Algebra.coe_norm_int, Rat.cast_intCast, Rat.cast_intCast]
  apply Real.log_le_log
  · exact abs_pos.mpr (by exact_mod_cast hn)
  · exact_mod_cast cubic_abs_norm_le h₁ h₂ he

end Norm

/-- Apply the norm bound directly in the field containing the two square
roots. Only the original coordinate and branch values need be known integral. -/
theorem cubic_log_norm_le_of_integral {L : Type*} [Field L] [NumberField L]
    {x e₁ e₂ z₁ z₂ : L} (hx : IsIntegral ℤ x)
    (he₁ : IsIntegral ℤ e₁) (he₂ : IsIntegral ℤ e₂)
    (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) (he : e₁ ≠ e₂) :
    Real.log |(Algebra.norm ℚ (z₁ - z₂) : ℝ)| ≤
      Real.log |(Algebra.norm ℚ (e₂ - e₁) : ℝ)| := by
  exact cubic_log_norm_le (L := L) (x := ⟨x, hx⟩) (e₁ := ⟨e₁, he₁⟩) (e₂ := ⟨e₂, he₂⟩)
    (z₁ := ⟨z₁, cubic_root_integral hx he₁ h₁⟩) (z₂ := ⟨z₂, cubic_root_integral hx he₂ h₂⟩)
    (Subtype.ext h₁) (Subtype.ext h₂) (fun h => he (congrArg Subtype.val h))

/-- Equation (10.3) recovers the original cubic coordinate from one difference.
The distinct roots ensure the divisor is nonzero. -/
theorem cubic_recover_x {F : Type*} [Field F] [CharZero F] {x e₁ e₂ z₁ z₂ : F}
    (h₁ : z₁ ^ 2 = x - e₁) (h₂ : z₂ ^ 2 = x - e₂) (he : e₁ ≠ e₂) :
    let α := z₁ - z₂
    x = e₁ + (α + (e₂ - e₁) / α) ^ 2 / 4 := by
  have heq : (e₂ - e₁) / (z₁ - z₂) = z₁ + z₂ := by
    rw [div_eq_iff (cubic_difference_ne_zero h₁ h₂ he), mul_comm]
    exact (cubic_difference_mul h₁ h₂).symm
  dsimp only
  rw [heq, show z₁ - z₂ + (z₁ + z₂) = 2 * z₁ by ring, mul_pow, h₁]
  ring

end SmaleB.Paper.Decision
