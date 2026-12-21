import SmaleB.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The logarithmic grid and the height threshold in (8.1)–(8.2) -/

noncomputable section
namespace SmaleB

/-- Round C(1 + log(s+2)) up to a multiple of Q². -/
def grid (P : Profile) (C s : ℕ) : ℕ :=
  P.Q ^ 2 * ⌈(C : ℝ) * (1 + Real.log ((s : ℝ) + 2)) / (P.Q : ℝ) ^ 2⌉₊

/-- The coefficient and exponent are fixed before s is chosen. This is
where the linear dependence on n in the logarithm of (2.2) matters. -/
theorem grid_bounds (P : Profile) (a : ℕ) :
    ∃ C b : ℕ, 0 < C ∧ ∀ s : ℕ,
      P.n₀ ≤ grid P C s ∧ P.Q ^ 2 ∣ grid P C s ∧
      (a : ℝ) * Real.log ((s : ℝ) + 2) ≤ grid P C s ∧
      Real.exp (100000 * ((grid P C s : ℝ) * P.B)) ≤ ((s : ℝ) + 2) ^ b := by
  let C := max P.n₀ a
  let b := 100000 * ((3 * C + 2 * P.Q ^ 2) * P.B)
  have h₀ : P.n₀ ≤ C := le_max_left _ _
  have ha : a ≤ C := le_max_right _ _
  refine ⟨C, b, P.n₀pos.trans_le h₀, ?_⟩
  intro s
  let L := Real.log ((s : ℝ) + 2)
  let q := (P.Q : ℝ) ^ 2
  let y := (C : ℝ) * (1 + L)
  have hQ : 0 < P.Q := lt_of_lt_of_le (by positivity) P.Qlarge
  have hq : 0 < q := by unfold q; positivity
  have hL : 1 ≤ 2 * L := by
    have hlog : 1 - (2 : ℝ)⁻¹ ≤ L :=
      (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)).trans
        (Real.log_le_log (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg s)))
    linarith
  have hL₀ : 0 ≤ L := by linarith
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hgrid : (grid P C s : ℝ) = q * (⌈y / q⌉₊ : ℝ) := by
    simp only [grid, Nat.cast_mul, Nat.cast_pow]
    rfl
  have hlo : y ≤ (grid P C s : ℝ) := by
    rw [hgrid, mul_comm]
    exact (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hhi : (grid P C s : ℝ) ≤ y + q := by
    rw [hgrid]
    calc
      _ ≤ q * (y / q + 1) := mul_le_mul_of_nonneg_left
        (Nat.ceil_lt_add_one (div_nonneg hy hq.le)).le hq.le
      _ = y + q := by rw [mul_add, mul_div_cancel₀ _ hq.ne', mul_one]
  refine ⟨?_, dvd_mul_right _ _, ?_, ?_⟩
  · apply (Nat.cast_le (α := ℝ)).mp
    calc
      (P.n₀ : ℝ) ≤ C := Nat.cast_le.mpr h₀
      _ ≤ y := le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right hL₀)
      _ ≤ _ := hlo
  · exact (mul_le_mul (Nat.cast_le.mpr ha) (le_add_of_nonneg_left zero_le_one)
      hL₀ (Nat.cast_nonneg C)).trans hlo
  · have hpoly : (grid P C s : ℝ) ≤ (3 * C + 2 * q) * L := by
      calc
        _ ≤ y + q := hhi
        _ ≤ (C : ℝ) * (3 * L) + q * (2 * L) := add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg C))
          (le_mul_of_one_le_right hq.le hL)
        _ = _ := by ring
    calc
      _ ≤ Real.exp (100000 * (((3 * C + 2 * q) * L) * P.B)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg _)) (by norm_num))
      _ = Real.exp ((b : ℝ) * L) := by
        congr 1
        unfold b q
        push_cast
        ring
      _ = _ := by
        rw [Real.exp_nat_mul]
        unfold L
        rw [Real.exp_log (by positivity)]

/-- Absorb the polynomial losses and the logarithm of H in (8.2).
An explicit polynomial threshold suffices once the grid is fixed. -/
theorem simulation_margin {s a b : ℕ} {X H : ℝ}
    (hX : 0 ≤ X) (hexp : Real.exp (100000 * X) ≤ ((s : ℝ) + 2) ^ b)
    (hbig : ((s : ℝ) + 2) ^ ((a + b + 1) * 2) ≤ H) :
    ((s : ℝ) + 2) ^ a * (1 + Real.log H) ≤ Real.exp (-500 * X) * H := by
  let x := (s : ℝ) + 2
  have hx : 2 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hH : 0 < H := (pow_pos hx₀ _).trans_le hbig
  have hs : x ^ (a + b + 1) ≤ Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hbig
  have hlog : 1 + Real.log H ≤ 2 * Real.sqrt H := by
    have h := Real.log_pow (Real.sqrt H) 2
    rw [Real.sq_sqrt hH.le, Nat.cast_ofNat] at h
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hH)]
  have hexp' : Real.exp (500 * X) ≤ x ^ b :=
    (Real.exp_le_exp.mpr (by linarith : 500 * X ≤ 100000 * X)).trans hexp
  rw [neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (500 * X) * (x ^ a * (2 * Real.sqrt H)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog
        (pow_nonneg hx₀.le _)) (Real.exp_pos _).le
    _ ≤ x ^ b * (x ^ a * (2 * Real.sqrt H)) :=
      mul_le_mul_of_nonneg_right hexp' (by positivity)
    _ = (x ^ (a + b) * 2) * Real.sqrt H := by rw [pow_add]; ring
    _ ≤ (x ^ (a + b) * x) * Real.sqrt H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
        (pow_nonneg hx₀.le _)) (Real.sqrt_nonneg _)
    _ = x ^ (a + b + 1) * Real.sqrt H := by rw [pow_succ]
    _ ≤ Real.sqrt H * Real.sqrt H := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = H := Real.mul_self_sqrt hH.le

end SmaleB
