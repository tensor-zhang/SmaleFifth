import SmaleB.Definitions

/-!
# Passing to a sequence of smooth points with superpolynomial model height

The two estimates needed from §§3 and 6 are supplied as hypotheses. The
exponents in those estimates are fixed for the entire sequence. No growth
hypothesis on the sequence of input sizes is needed.
-/

set_option autoImplicit false

namespace SmaleB

open Filter

/-- §6. The polynomial bound for singular points rules them out eventually. -/
theorem eventually_smooth (c : ℕ → PointOnCurve)
    (hc : ∀ i, (((c i).size : ℝ) + 2) ^ (i + 1) < (c i).height)
    (hSing : ∃ a : ℕ, ∀ d : PointOnCurve, d.Singular → d.height ≤ ((d.size : ℝ) + 2) ^ a) :
    ∀ᶠ i in atTop, ¬ (c i).Singular := by
  obtain ⟨a, ha⟩ := hSing
  refine (eventually_ge_atTop a).mono ?_
  intro i hi hs
  have h₂ : (2 : ℝ) ≤ (c i).size + (2 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
  exact (hc i).not_ge ((ha _ hs).trans
    (pow_le_pow_right₀ (one_le_two.trans h₂) (Nat.le_succ_of_le hi)))

/-- Use (3.1) along the sequence of §6. If the model height were bounded by
the b-th power, the affine height would be at most the (a+b+1)-st power. -/
theorem height_transfer (c : ℕ → PointOnCurve)
    (hc : ∀ i, (((c i).size : ℝ) + 2) ^ (i + 1) < (c i).height)
    (h : ℕ → ℝ)
    (htr : ∃ a : ℕ, ∀ᶠ i in atTop, (c i).height ≤ (((c i).size : ℝ) + 2) ^ a * (1 + h i)) :
    ∀ b : ℕ, ∀ᶠ i in atTop, (((c i).size : ℝ) + 2) ^ b < h i := by
  obtain ⟨a, ha⟩ := htr
  intro b
  refine ((eventually_ge_atTop (a + b)).and ha).mono ?_
  rintro i ⟨hi, ht⟩
  let x := ((c i).size : ℝ) + 2
  have h₂ : 2 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₁ : 1 ≤ x := one_le_two.trans h₂
  have h₀ : 0 ≤ x := zero_le_one.trans h₁
  apply lt_of_not_ge
  intro hsmall
  exact (hc i).not_ge (calc
    (c i).height ≤ x ^ a * (1 + h i) := ht
    _ ≤ x ^ a * (x ^ b + x ^ b) := mul_le_mul_of_nonneg_left
      (add_le_add (one_le_pow₀ h₁) hsmall) (pow_nonneg h₀ _)
    _ = x ^ (a + b) * 2 := by rw [pow_add, mul_two, mul_add]
    _ ≤ x ^ (a + b) * x := mul_le_mul_of_nonneg_left h₂ (pow_nonneg h₀ _)
    _ = x ^ (a + b + 1) := (pow_succ _ _).symm
    _ ≤ x ^ (i + 1) := pow_le_pow_right₀ h₁ (Nat.succ_le_succ hi))

end SmaleB
