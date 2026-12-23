import SmaleB.Paper.Main

/-!
# Zhang–Xuan v3, §11, p. 45. The high-genus branch of Search 1

For an integral point Theorem B bounds the natural logarithm of the
maximum of one and the absolute value of each coordinate. One extra
power of the size parameter pays for conversion to binary and gives
a strict bound, including at powers of two.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision

/-- Convert a logarithmic height bound on an integer to a binary search bound. -/
theorem natAbs_lt_of_height_le {z : ℤ} {s : ℕ} {A : ℝ}
    (h : rationalHeight (z : ℚ) ≤ ((s : ℝ) + 2) ^ A) :
    z.natAbs < 2 ^ ((s + 2) ^ (⌈A⌉₊ + 1)) := by
  simp only [rationalHeight, Rat.num_intCast, Rat.den_intCast] at h
  have hs : (2 : ℝ) ≤ s + 2 := by simp
  have hb : (1 : ℝ) < (s + 2) * Real.log 2 := by
    have hlog : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog.trans_le (mul_le_mul_of_nonneg_right hs (Real.log_pos (by norm_num)).le)
  have hlt : Real.log ((max z.natAbs 1 : ℕ) : ℝ) <
      Real.log ((2 : ℝ) ^ ((s + 2) ^ (⌈A⌉₊ + 1))) := by
    refine h.trans_lt ?_
    rw [Real.log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, pow_succ, mul_assoc]
    refine lt_of_le_of_lt ?_ (lt_mul_of_one_lt_right (by positivity) hb)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  have hpos : 0 < max z.natAbs 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hbox := (Real.log_lt_log_iff (Nat.cast_pos.mpr hpos) (by positivity)).mp hlt
  exact lt_of_le_of_lt (le_max_left _ 1) (by exact_mod_cast hbox)

/-- The same integer exponent applies to all high-genus factors and their integral
points. It is chosen before the polynomial, its degree and its genus. -/
theorem highGenusBox : ∃ k : ℕ, ∀ f : Equation,
    Irreducible (MvPolynomial.map (Int.castRingHom Qbar) f) →
    GenusAtLeastTwo f → ∀ P : Fin 2 → ℤ, MvPolynomial.eval P f = 0 →
    ∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ k) := by
  obtain ⟨A, _, hB⟩ := theoremB
  refine ⟨⌈A⌉₊ + 1, ?_⟩
  intro f hf hg P hP
  have hQ : MvPolynomial.eval₂ (Int.castRingHom ℚ) ((Int.castRingHom ℚ) ∘ P) f = 0 := by
    rw [← MvPolynomial.eval₂_comp, hP, map_zero]
  have h := hB f hf hg _ hQ
  rw [Fin.forall_fin_two]
  exact ⟨natAbs_lt_of_height_le (le_max_left _ _ |>.trans h),
    natAbs_lt_of_height_le (le_max_right _ _ |>.trans h)⟩

end SmaleB.Paper.Decision
