import SmaleB.Arithmetic
import Mathlib.Tactic.Linarith

/-!
# The saving at the target

The final numerical comparison in Proposition 7.2. The two norm estimates
and the divisibility estimate use h, whereas Proposition 2.2 uses H = 1000h.
-/

namespace SmaleB

/-- Convert the estimates of §7 into the two inequalities in (2.3). -/
theorem matrixSavings (A : Target) (T : ℕ) (h : ℝ) (hp : 0 ≤ h)
    (h₁ : Real.log (Probe.size A.S₁) ≤ (9998 / 100 : ℝ) * T * h)
    (h₂ : Real.log (Probe.size A.S₂) ≤ 400 * T * h)
    (hp₁ : 0 < Probe.size A.S₁) (hp₂ : 0 < Probe.size A.S₂)
    (hc : (100 * (T : ℝ) - ((T / 10 ^ 12 / 2 : ℕ) : ℝ)) * h ≤
      Real.log (Nat.lcm (Probe.content A.S₁) (Probe.content A.S₂) : ℝ)) :
    Real.log (max (Probe.size A.S₁) (Probe.size A.S₂)) ≤ 3 * T * (1000 * h) ∧
    Probe.saving A.S₁ A.S₂ ≤ -(1 / (10 : ℝ) ^ 6) * T * (1000 * h) := by
  have hTh := mul_nonneg (Nat.cast_nonneg T : 0 ≤ (T : ℝ)) hp
  constructor
  · rcases le_total (Probe.size A.S₁) (Probe.size A.S₂) with hle | hle
    · rw [max_eq_right hle]
      linarith only [h₂, hTh]
    · rw [max_eq_left hle]
      linarith only [h₁, hTh]
  -- Bounding j₀ by T / 10¹² already suffices for ζ = 10⁻⁶.
  have hj : ((T / 10 ^ 12 / 2 : ℕ) : ℝ) * 10 ^ 12 ≤ (T : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (10 ^ 12) (Nat.div_le_self (T / 10 ^ 12) 2)).trans
      (Nat.div_mul_le_self T _)
  have hjh := mul_le_mul_of_nonneg_right hj hp
  unfold Probe.saving
  by_cases hz : (Nat.lcm (Probe.content A.S₁) (Probe.content A.S₂) : ℝ) = 0
  · rw [hz, div_zero, Real.log_zero]
    rw [hz, Real.log_zero] at hc
    linarith only [hc, hjh, hTh]
  rw [Real.log_div (ne_of_gt (lt_min hp₁ hp₂)) hz]
  have hmin := Real.log_le_log (lt_min hp₁ hp₂) (min_le_left _ _)
  linarith only [hmin, h₁, hc, hjh, hTh]

end SmaleB
