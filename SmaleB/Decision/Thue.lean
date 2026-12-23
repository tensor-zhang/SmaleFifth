import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zhang–Xuan v3, §10.2, p. 36. Recovering the Thue parameter

Write the reduced parameter u/v as `p : ℚ`, so `p.den` is v. Once the
large-denominator branch finds a nearby real root, its dyadic approximation
has enough precision for Legendre's criterion to recover p. The convergents
themselves are evaluated over the rationals.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision

/-- Precision transfer from a real root to its rational approximation. -/
theorem thue_legendre_bound {L : ℕ} {p q : ℚ} {α : ℝ}
    (hv : p.den < 2 ^ L)
    (hroot : |(p : ℝ) - α| < 1 / (4 * (p.den : ℝ) ^ 2))
    (happrox : |α - (q : ℝ)| < 1 / (2 : ℝ) ^ (2 * L + 4)) :
    |(q : ℝ) - (p : ℝ)| < 1 / (2 * (p.den : ℝ) ^ 2) := by
  have hv₀ : 0 < (p.den : ℝ) := by exact_mod_cast p.den_pos
  have hv₁ : (p.den : ℝ) < 2 ^ L := by exact_mod_cast hv
  have hp : 1 / (2 : ℝ) ^ (2 * L + 4) < 1 / (4 * (p.den : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [pow_add, Nat.mul_comm 2 L, pow_mul]
    nlinarith [sq_nonneg ((2 : ℝ) ^ L)]
  rw [abs_sub_comm]
  calc
    _ ≤ |(p : ℝ) - α| + |α - (q : ℝ)| := abs_sub_le _ _ _
    _ < 1 / (4 * (p.den : ℝ) ^ 2) + 1 / (4 * (p.den : ℝ) ^ 2) :=
      add_lt_add hroot (happrox.trans hp)
    _ = _ := by ring

/-- Rational recurrence for the convergents, with constant extension at termination. -/
def rationalConvergent (q : ℚ) : ℕ → ℚ
  | 0 => ⌊q⌋
  | n + 1 => ⌊q⌋ + (rationalConvergent (Int.fract q)⁻¹ n)⁻¹

theorem rationalConvergent_eq (q : ℚ) (n : ℕ) :
    rationalConvergent q n = (q : ℝ).convergent n := by
  induction n generalizing q with
  | zero => simp [rationalConvergent]
  | succ n ih => simp only [rationalConvergent, Real.convergent_succ, ih, Rat.floor_cast,
      Rat.cast_inv, Rat.cast_fract]

/-- Legendre applied to the approximation of the root, using only rational
arithmetic to describe the resulting candidate. -/
theorem thue_exists_convergent {L : ℕ} {p q : ℚ} {α : ℝ}
    (hv : p.den < 2 ^ L)
    (hroot : |(p : ℝ) - α| < 1 / (4 * (p.den : ℝ) ^ 2))
    (happrox : |α - (q : ℝ)| < 1 / (2 : ℝ) ^ (2 * L + 4)) :
    ∃ n, rationalConvergent q n = p := by
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent (thue_legendre_bound hv hroot happrox)
  exact ⟨n, (rationalConvergent_eq q n).trans hn.symm⟩

private theorem rationalConvergent_stop {q : ℚ} (h : Int.fract q = 0) (n : ℕ) :
    rationalConvergent q n = rationalConvergent q 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h₀ : rationalConvergent 0 n = 0 := by rw [rationalConvergent_eq]; simp
    simp [rationalConvergent, h, h₀]

/-- In two nonterminal Euclidean steps the denominator drops by a factor
of at least two. The second remainder is smaller than the first, and
their sum is at most the original denominator. -/
private theorem den_two_steps {q : ℚ} (h₁ : Int.fract q ≠ 0)
    (h₂ : Int.fract (Int.fract q)⁻¹ ≠ 0) :
    2 * ((Int.fract (Int.fract q)⁻¹)⁻¹).den ≤ q.den := by
  let t := (Int.fract q)⁻¹
  have hf : 0 < Int.fract q := lt_of_le_of_ne (Int.fract_nonneg q) (Ne.symm h₁)
  have hn : t.num = (q.den : ℤ) := by
    unfold t
    rw [Rat.num_inv, Int.sign_eq_one_iff_pos.mpr (Rat.num_pos.mpr hf),
      one_mul, Rat.den_intFract]
  have ht : 0 < ⌊t⌋ := Int.floor_pos.mpr ((one_lt_inv₀ hf).mpr (Int.fract_lt_one q)).le
  have h₀ : 0 ≤ (Int.fract t).num := Rat.num_nonneg.mpr (Int.fract_nonneg t)
  have hr : (Int.fract t).num = t.num - ⌊t⌋ * t.den := by
    have e : ((Int.fract t).num : ℚ) = (t.num : ℚ) - (⌊t⌋ : ℚ) * t.den := by
      rw [← Rat.mul_den_eq_num (Int.fract t), Rat.den_intFract, Int.fract, sub_mul,
        Rat.mul_den_eq_num]
    exact_mod_cast e
  have hlt : (Int.fract t).num < (t.den : ℤ) := by
    have he := Rat.num_lt_succ_floor_mul_den t
    rw [add_mul, one_mul] at he
    omega
  have hle : (t.den : ℤ) ≤ ⌊t⌋ * t.den :=
    le_mul_of_one_le_left (by positivity) (by omega)
  change 2 * ((Int.fract t)⁻¹).den ≤ q.den
  rw [Rat.den_inv_of_ne_zero (show Int.fract t ≠ 0 from h₂)]
  omega

/-- A denominator bound of 2^k suffices to restrict the convergent index to 2k. -/
theorem rationalConvergent_short {k : ℕ} {q : ℚ} (h : q.den ≤ 2 ^ k) (n : ℕ) :
    ∃ m ≤ 2 * k, rationalConvergent q m = rationalConvergent q n := by
  induction k generalizing q n with
  | zero =>
    have hd := q.den_pos
    rw [pow_zero] at h
    have hf : Int.fract q = 0 :=
      Int.fract_eq_zero_iff.mpr ⟨q.num, (Rat.den_eq_one_iff q).mp (by omega)⟩
    exact ⟨0, Nat.zero_le _, (rationalConvergent_stop hf n).symm⟩
  | succ k ih =>
    by_cases h₁ : Int.fract q = 0
    · exact ⟨0, Nat.zero_le _, (rationalConvergent_stop h₁ n).symm⟩
    match n with
    | 0 => exact ⟨0, Nat.zero_le _, rfl⟩
    | 1 => exact ⟨1, by omega, rfl⟩
    | n + 2 =>
      by_cases h₂ : Int.fract (Int.fract q)⁻¹ = 0
      · refine ⟨1, by omega, ?_⟩
        exact congrArg (fun x : ℚ => (⌊q⌋ : ℚ) + x⁻¹) (rationalConvergent_stop h₂ (n+1)).symm
      have hhalf := den_two_steps h₁ h₂
      rw [pow_succ] at h
      obtain ⟨m, hm, he⟩ := ih (q := (Int.fract (Int.fract q)⁻¹)⁻¹) (by omega) n
      exact ⟨m+2, by omega, by simp only [rationalConvergent, he]⟩

/-- Candidate parameters per root at precision 2L+4. Repetitions after the
last convergent do not affect completeness or the linear length bound. -/
def thueCandidates (q : ℚ) (L : ℕ) : List ℚ :=
  (List.range (4 * L + 9)).map (rationalConvergent q)

theorem thueCandidates_length (q : ℚ) (L : ℕ) :
    (thueCandidates q L).length = 4 * L + 9 := by simp [thueCandidates]

/-- Every reduced parameter in the large-denominator case occurs among
the first 4L+9 candidates for its approximated root. -/
theorem mem_thueCandidates {L : ℕ} {p q : ℚ} {α : ℝ}
    (hv : p.den < 2 ^ L)
    (hroot : |(p : ℝ) - α| < 1 / (4 * (p.den : ℝ) ^ 2))
    (happrox : |α - (q : ℝ)| < 1 / (2 : ℝ) ^ (2 * L + 4))
    (hq : q.den ≤ 2 ^ (2 * L + 4)) :
    p ∈ thueCandidates q L := by
  obtain ⟨n, hn⟩ := thue_exists_convergent hv hroot happrox
  obtain ⟨m, hm, he⟩ := rationalConvergent_short hq n
  exact List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), he.trans hn⟩

/-- A grid point with the specified dyadic precision, reduced automatically. -/
def thueDyadic (a : ℤ) (L : ℕ) : ℚ := Rat.divInt a ((2 : ℤ) ^ (2 * L + 4))

theorem thueDyadic_den (a : ℤ) (L : ℕ) : (thueDyadic a L).den ≤ 2 ^ (2 * L + 4) := by
  apply Nat.le_of_dvd (by positivity)
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact Rat.den_dvd _ _

/-- Rounding the real root down to the grid gives the required strict error.
Computing the integer index from the polynomial is a separate problem. -/
theorem thueDyadic_floor (α : ℝ) (L : ℕ) :
    |α - (thueDyadic ⌊α * (2 : ℝ) ^ (2 * L + 4)⌋ L : ℝ)| <
      1 / (2 : ℝ) ^ (2 * L + 4) := by
  let N := (2 : ℝ) ^ (2 * L + 4)
  have hN : 0 < N := by unfold N; positivity
  rw [thueDyadic, Rat.divInt_eq_div]
  push_cast
  change |α - ↑⌊α * N⌋ / N| < 1 / N
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).mpr (Int.floor_le _))),
    lt_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne']
  exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)

theorem mem_thueCandidates_dyadic {L : ℕ} {p : ℚ} {α : ℝ} {a : ℤ}
    (hv : p.den < 2 ^ L)
    (hroot : |(p : ℝ) - α| < 1 / (4 * (p.den : ℝ) ^ 2))
    (happrox : |α - (thueDyadic a L : ℝ)| < 1 / (2 : ℝ) ^ (2 * L + 4)) :
    p ∈ thueCandidates (thueDyadic a L) L :=
  mem_thueCandidates hv hroot happrox (thueDyadic_den a L)

end SmaleB.Paper.Decision
