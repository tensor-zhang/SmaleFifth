import SmaleB.Arithmetic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zhang–Xuan v3, §8. Auxiliary primes and the size of the common lift

The extraction denominator is fixed before the primes are chosen. The size
estimates use only the cost bound in (8.2) and the admissibility threshold.
-/

namespace SmaleB.SimEstimate

open Real

/-- Zhang–Xuan v3, §8.1, p. 28, (8.3). Bertrand gives a strictly increasing
sequence by taking one prime in each successive doubling interval. -/
theorem dyadicPrimes {M : ℕ} (hM : 0 < M) (c : ℕ) :
    ∃ S : Finset ℕ, S.card = c ∧ ∀ ℓ ∈ S, ℓ.Prime ∧ M < ℓ ∧ ℓ ≤ 2 ^ c * M := by
  choose p hp hlo hhi using fun j : ℕ =>
    Nat.exists_prime_lt_and_le_two_mul (2 ^ j * M) (by positivity)
  have upper (j : ℕ) : p j ≤ 2 ^ (j + 1) * M := by
    rw [pow_succ', mul_assoc]
    exact hhi j
  have mono : StrictMono p := by
    intro j k hjk
    exact (upper j).trans_lt ((Nat.mul_le_mul_right M
      (Nat.pow_le_pow_right (by decide : 0 < 2) hjk)).trans_lt (hlo k))
  refine ⟨(Finset.range c).image p, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ mono.injective, Finset.card_range]
  · intro ℓ hℓ
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hℓ
    refine ⟨hp j, lt_of_le_of_lt ?_ (hlo j), (upper j).trans ?_⟩
    · exact Nat.le_mul_of_pos_left _ (by positivity)
    · exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hj))

/-- Zhang–Xuan v3, §8.1, p. 28, (8.3). Rounding the starting point and
the interval count costs at most one in each logarithmic estimate. -/
theorem logInterval {A : ℝ} (hA : 1 ≤ A) :
    ∃ S : Finset ℕ, S.card = ⌈A⌉₊ ∧ ∀ ℓ ∈ S, ℓ.Prime ∧ A ≤ log ℓ ∧ log ℓ ≤ 4 * A := by
  let M := ⌈exp A⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr (exp_pos A)
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog : log M ≤ A + 1 := by
    calc
      _ ≤ log (2 * exp A) := log_le_log (by positivity) (by
        have hm : (M : ℝ) < exp A + 1 := Nat.ceil_lt_add_one (exp_pos A).le
        linarith [one_le_exp (zero_le_one.trans hA)])
      _ ≤ A + 1 := by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]; linarith
  obtain ⟨S, hc, hS⟩ := dyadicPrimes hM ⌈A⌉₊
  refine ⟨S, hc, fun ℓ hℓ => ?_⟩
  obtain ⟨hp, hlo, hhi⟩ := hS ℓ hℓ
  have hpos : 0 < (ℓ : ℝ) := by exact_mod_cast hp.pos
  refine ⟨hp, (le_log_iff_exp_le hpos).mpr ((Nat.le_ceil _).trans (Nat.cast_le.mpr hlo.le)), ?_⟩
  calc
    _ ≤ log ((2 : ℝ) ^ ⌈A⌉₊ * M) := log_le_log hpos (by exact_mod_cast hhi)
    _ = (⌈A⌉₊ : ℝ) * log 2 + log M := by rw [log_mul (by positivity) (by positivity), log_pow]
    _ ≤ 4 * A := by
      linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg ⌈A⌉₊),
        Nat.ceil_lt_add_one (zero_le_one.trans hA)]

/-- Zhang–Xuan v3, §8.1, p. 28, after (8.3). The product of the distinct
excluded primes divides the fixed positive denominator, even for an empty set. -/
theorem divisorCount {K : ℕ} {A : ℝ} {S : Finset ℕ} (hK : 0 < K)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ A ≤ log ℓ) :
    ((S.filter fun ℓ => ℓ ∣ K).card : ℝ) * A ≤ log K := by
  let D := S.filter fun ℓ => ℓ ∣ K
  have hsub : D ⊆ K.primeFactors := by
    intro ℓ hℓ
    obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hℓ
    exact Nat.mem_primeFactors.mpr ⟨(hS ℓ hs).1, hd, hK.ne'⟩
  have hdvd : (∏ ℓ ∈ D, ℓ) ∣ K :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans (Nat.prod_primeFactors_dvd K)
  have hpos (ℓ : ℕ) (hℓ : ℓ ∈ D) : 0 < (ℓ : ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp (hsub hℓ)).1.pos
  calc
    _ = ∑ _ℓ ∈ D, A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ℓ ∈ D, log ℓ := Finset.sum_le_sum fun ℓ hℓ =>
      (hS ℓ (Finset.mem_filter.mp hℓ).1).2
    _ = log (∏ ℓ ∈ D, (ℓ : ℝ)) := (log_prod fun ℓ hℓ => (hpos ℓ hℓ).ne').symm
    _ ≤ log K := log_le_log (Finset.prod_pos hpos) (by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hK hdvd))

/-- Zhang–Xuan v3, §8.1, p. 28, (8.3). At most half the candidates are
lost to divisibility, so an exact subset can be selected from the rest. -/
theorem avoidDivisors {A : ℝ} {K m : ℕ} (hA : 1 ≤ A) (hK : 0 < K)
    (hlog : 2 * log K ≤ A ^ 2) (hm : 2 * (m : ℝ) ≤ A) :
    ∃ S : Finset ℕ, S.card = m ∧
      ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ K ∧ A ≤ log ℓ ∧ log ℓ ≤ 4 * A := by
  obtain ⟨S, hc, hS⟩ := logInterval hA
  let D := S.filter fun ℓ => ℓ ∣ K
  let G := S.filter fun ℓ => ¬ ℓ ∣ K
  have hD : (D.card : ℝ) * A ≤ log K :=
    divisorCount hK fun ℓ hℓ => ⟨(hS ℓ hℓ).1, (hS ℓ hℓ).2.1⟩
  have hbad : 2 * (D.card : ℝ) ≤ A := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hA)
    linarith only [hD, hlog]
  have hsum : D.card + G.card = ⌈A⌉₊ :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun ℓ => ℓ ∣ K)).trans hc
  have hsum' : (D.card : ℝ) + G.card = ⌈A⌉₊ := by exact_mod_cast hsum
  have hgood : m ≤ G.card := by
    apply (Nat.cast_le (α := ℝ)).mp
    linarith only [hm, hbad, hsum', Nat.le_ceil A]
  obtain ⟨U, hU, hu⟩ := Finset.exists_subset_card_eq hgood
  refine ⟨U, hu, fun ℓ hℓ => ?_⟩
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp (hU hℓ)
  exact ⟨(hS ℓ hs).1, hd, (hS ℓ hs).2⟩

variable {P : Profile} {t : Scale} {U : Target}

/-- Zhang–Xuan v3, §8.1, p. 28, (8.1)–(8.3). Divisibility by Q² forces
both the label dimension and 100 below X. Shift the height threshold by −400X. -/
theorem scaleBounds (ha : Admissible P t U) :
    let X := (t.n : ℝ) * P.B
    let Y := exp X
    let A := exp (-400 * X) * t.H
    100 ≤ X ∧ 100 ≤ Y ∧ (U.f : ℝ) ≤ Y ∧ Y ≤ t.H ∧
      exp (99600 * X) ≤ A ∧ 1 ≤ A ∧ 4 * A ≤ exp (-399 * X) * t.H := by
  intro X Y A
  have hQ : 100 ≤ P.Q := by
    have hk := P.klarge
    have hq := P.Qlarge
    norm_num at hk
    omega
  have hQn : P.Q ≤ t.n := by
    apply le_trans _ (Nat.le_of_dvd (P.n₀pos.trans_le ha.nlarge) ha.ndvd)
    rw [sq]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hn : (t.n : ℝ) ≤ X :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast P.Bpos)
  have hX : 100 ≤ X := le_trans (by exact_mod_cast hQ.trans hQn) hn
  have hXY : X ≤ Y := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp X)
  have hY := hX.trans hXY
  have hf : (U.f : ℝ) ≤ Y := (Nat.cast_le.mpr (ha.fle.trans hQn)).trans (hn.trans hXY)
  have hH : Y ≤ t.H := (exp_le_exp.mpr (by linarith only [hX] : X ≤ 100000 * X)).trans
    ha.threshold
  have hA : exp (99600 * X) ≤ A := by
    calc
      _ = exp (-400 * X) * exp (100000 * X) := by rw [← exp_add]; congr 1; ring
      _ ≤ A := mul_le_mul_of_nonneg_left ha.threshold (exp_pos _).le
  have hA₁ : 1 ≤ A := (one_le_exp (by linarith only [hX] : 0 ≤ 99600 * X)).trans hA
  refine ⟨hX, hY, hf, hH, hA, hA₁, ?_⟩
  calc
    _ ≤ Y * A := mul_le_mul_of_nonneg_right (by linarith only [hY]) (zero_le_one.trans hA₁)
    _ = exp (-399 * X) * t.H := by
      unfold Y A
      rw [← mul_assoc, ← exp_add, show X + -400 * X = -399 * X by ring]

/-- Zhang–Xuan v3, §8.1, p. 28, (8.2)–(8.3). Bound the logarithmic cost
by four square roots of H, then absorb the exponential factor in the other root. -/
theorem logCost {X H : ℝ} {T : ℕ} (hX : 100 ≤ X) (hH : exp (100000 * X) ≤ H)
    (hT : (T : ℝ) ≤ 2 * H) :
    let L := 1 + log ((T : ℝ) + 2)
    1 ≤ L ∧ 4 * exp (801 * X) * L ≤ H ∧ L ≤ exp (-400 * X) * H := by
  intro L
  have hH₁ : 1 ≤ H := (one_le_exp (by linarith : 0 ≤ 100000 * X)).trans hH
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) T]))
  have hs : L ≤ 4 * √H := by
    have hu : (T : ℝ) + 2 ≤ (2 * √H) ^ 2 := by
      rw [mul_pow, sq_sqrt hH₀.le]
      linarith only [hH₁, hT]
    have hlog := log_le_log (by positivity) hu
    rw [log_pow, Nat.cast_ofNat] at hlog
    unfold L
    linarith only [hlog, log_le_sub_one_of_pos (by positivity : 0 < 2 * √H)]
  have he : 16 * exp (801 * X) ≤ √H := by
    calc
      _ ≤ exp X * exp (801 * X) :=
        mul_le_mul_of_nonneg_right (by linarith only [hX, add_one_le_exp X]) (exp_pos _).le
      _ ≤ √H := by
        apply le_sqrt_of_sq_le
        rw [sq, ← exp_add, ← exp_add]
        exact (exp_le_exp.mpr (by linarith only [hX])).trans hH
  have hcost : 4 * exp (801 * X) * L ≤ H := by
    calc
      _ ≤ 4 * exp (801 * X) * (4 * √H) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 16 * exp (801 * X) * √H := by ring
      _ ≤ √H * √H := mul_le_mul_of_nonneg_right he (sqrt_nonneg _)
      _ = H := mul_self_sqrt hH₀.le
  refine ⟨hL, hcost, ?_⟩
  rw [neg_mul, exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  have he' : exp (400 * X) ≤ exp (801 * X) := exp_le_exp.mpr (by linarith only [hX])
  exact (mul_le_mul_of_nonneg_right
    (he'.trans (le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1 : ℝ) ≤ 4)))
    (zero_le_one.trans hL)).trans hcost

/-- Zhang–Xuan v3, §8.1, p. 28, after (8.3). Twice the logarithmic budget
for K fits in the square of the lower endpoint, without division by N. -/
theorem denominatorBound {N : ℕ} (ha : Admissible P t U) (hN : (N : ℝ) ≤ exp (t.n * (P.B : ℝ))) :
    let X := (t.n : ℝ) * P.B
    2 * (t.T * (N : ℝ) * (1 + log ((t.T : ℝ) + 2))) ≤ (exp (-400 * X) * t.H) ^ 2 := by
  intro X
  let L := 1 + log ((t.T : ℝ) + 2)
  obtain ⟨hL, hc, _⟩ := logCost (scaleBounds ha).1 ha.threshold ha.upper
  have hH : 0 < t.H := (exp_pos _).trans_le ha.threshold
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  calc
    _ ≤ 2 * (2 * t.H * exp X * L) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul ha.upper hN (Nat.cast_nonneg _)
          (by positivity)) hL₀) (by norm_num)
    _ = exp (-800 * X) * t.H * (4 * exp (801 * X) * L) := by
      have he : exp X = exp (-800 * X) * exp (801 * X) := by rw [← exp_add]; congr 1; ring
      rw [he]
      ring
    _ ≤ exp (-800 * X) * t.H * t.H := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (exp (-400 * X) * t.H) ^ 2 := by
      rw [mul_pow, sq (exp _), ← exp_add, show -400 * X + -400 * X = -800 * X by ring]
      ring

/-- Zhang–Xuan v3, §8.1, p. 28, (8.3). Absorb the ceiling and the factor
two into one additional factor of exp X. -/
theorem countBounds (ha : Admissible P t U) :
    let X := (t.n : ℝ) * P.B
    let m := ⌈exp (901 * X)⌉₊
    exp (900 * X) ≤ m ∧ (m : ℝ) ≤ exp (999 * X) ∧ 2 * (m : ℝ) ≤ exp (-400 * X) * t.H := by
  intro X m
  obtain ⟨hX, hY, _, _, hA, _⟩ := scaleBounds ha
  have hlo : exp (900 * X) ≤ m :=
    (exp_le_exp.mpr (by linarith only [hX] : 900 * X ≤ 901 * X)).trans (Nat.le_ceil _)
  have hhi : 2 * (m : ℝ) ≤ exp (902 * X) := by
    calc
      _ ≤ 4 * exp (901 * X) := by
        have hm : (m : ℝ) < exp (901 * X) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
        linarith only [hm, one_le_exp (by linarith only [hX] : 0 ≤ 901 * X)]
      _ ≤ exp X * exp (901 * X) :=
        mul_le_mul_of_nonneg_right (by linarith only [hY]) (exp_pos _).le
      _ = exp (902 * X) := by rw [← exp_add]; congr 1; ring
  refine ⟨hlo, ?_, hhi.trans ((exp_le_exp.mpr ?_).trans hA)⟩
  · exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans
      (hhi.trans (exp_le_exp.mpr (by linarith only [hX])))
  · linarith only [hX]

/-- Zhang–Xuan v3, §8.1, p. 28, (8.3). Fix the denominator of the
integral extraction first. Select exactly the prescribed number of primes
avoiding it, using the logarithmic cost also to ensure that each exceeds T. -/
theorem simulationPrimes {N K : ℕ} (ha : Admissible P t U)
    (hN : (N : ℝ) ≤ exp (t.n * (P.B : ℝ))) (hK : 0 < K)
    (hlog : log K ≤ t.T * (N : ℝ) * (1 + log ((t.T : ℝ) + 2))) :
    let X := (t.n : ℝ) * P.B
    ∃ S : Finset ℕ, S.card = ⌈exp (901 * X)⌉₊ ∧
      exp (900 * X) ≤ S.card ∧ (S.card : ℝ) ≤ exp (999 * X) ∧
      ∀ ℓ ∈ S, ℓ.Prime ∧ t.T < ℓ ∧ ¬ ℓ ∣ K ∧
        exp (-400 * X) * t.H ≤ log ℓ ∧ log ℓ ≤ exp (-399 * X) * t.H := by
  intro X
  obtain ⟨hX, _, _, _, _, hA, hB⟩ := scaleBounds ha
  obtain ⟨hlo, hhi, hm⟩ := countBounds ha
  have hbudget := (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 2)).trans
    (denominatorBound ha hN)
  obtain ⟨S, hc, hS⟩ := avoidDivisors hA hK hbudget hm
  refine ⟨S, hc, hc.symm ▸ hlo, hc.symm ▸ hhi, fun ℓ hℓ => ?_⟩
  obtain ⟨hp, hd, hl, hu⟩ := hS ℓ hℓ
  refine ⟨hp, ?_, hd, hl, hu.trans hB⟩
  have hL := (logCost hX ha.threshold ha.upper).2.2
  have hlt : log ((t.T : ℝ) + 2) < log ℓ :=
    (lt_add_of_pos_left _ zero_lt_one).trans_le (hL.trans hl)
  have hlpos : 0 < (ℓ : ℝ) := by exact_mod_cast hp.pos
  have hreal := (log_lt_log_iff (by positivity) hlpos).mp hlt
  exact (Nat.cast_lt (α := ℝ)).mp (lt_trans (lt_add_of_pos_right _ (by norm_num)) hreal)

/-- Zhang–Xuan v3, §8.2, p. 29, after (8.7). The prescribed precision
fits in the ordinary truncation J, by clearing the integer divisor before rounding. -/
theorem precisionBound (ha : Admissible P t U) : Probe.precision P t ≤ t.T / 10 ^ 12 := by
  let X := (t.n : ℝ) * P.B
  have he : (10 : ℝ) ^ 12 ≤ exp (10 * X) := by
    calc
      _ ≤ (100 : ℝ) ^ 10 := by norm_num
      _ ≤ exp X ^ 10 := pow_le_pow_left₀ (by norm_num) (scaleBounds ha).2.1 _
      _ = exp (10 * X) := by simpa using (exp_nat_mul X 10).symm
  have hb : (Probe.precision P t : ℝ) ≤ exp (-10 * X) * t.T := Nat.floor_le (by positivity)
  rw [neg_mul, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)] at hb
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  exact_mod_cast (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (Probe.precision P t))).trans hb

/-- Zhang–Xuan v3, §8.1, p. 28, (8.4). Bound the chosen label and the
translation factor using the same Z, including Z = 0. -/
theorem labelBound {N ℓ : ℕ} {Z : ℝ} (ha : Admissible P t U)
    (hN : (N : ℝ) ≤ exp (t.n * (P.B : ℝ))) (hp : ℓ.Prime)
    (hℓ : log ℓ ≤ exp (-399 * (t.n * (P.B : ℝ))) * t.H)
    (hZ : 0 ≤ Z) (hz : log (max 1 Z) ≤ N * (1 + log ℓ)) :
    let X := (t.n : ℝ) * P.B
    log (max 1 Z) ≤ exp (-390 * X) * t.H ∧
      log (1 + Z) ≤ 3 * exp X * (exp (-399 * X) * t.H) := by
  intro X
  let Y := exp X
  let B := exp (-399 * X) * t.H
  obtain ⟨hX, hY, _, _, _, hA, hB⟩ := scaleBounds ha
  have hB₁ : 1 ≤ B := by linarith only [hA, hB]
  have hB₀ := zero_le_one.trans hB₁
  have hY₁ : 1 ≤ Y := by linarith only [hY]
  have hY₀ := zero_le_one.trans hY₁
  have hlog : 0 ≤ log ℓ := log_nonneg (by exact_mod_cast hp.one_le)
  have hz' : log (max 1 Z) ≤ 2 * Y * B := by
    calc
      _ ≤ N * (1 + log ℓ) := hz
      _ ≤ Y * (2 * B) := mul_le_mul hN (by linarith only [hℓ, hB₁]) (by positivity) hY₀
      _ = 2 * Y * B := by ring
  constructor
  · have hH : 0 < t.H := (exp_pos _).trans_le ha.threshold
    calc
      _ ≤ 2 * Y * B := hz'
      _ ≤ Y ^ 2 * B := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hY]) hY₀) hB₀
      _ = exp (-397 * X) * t.H := by
        unfold Y B
        rw [sq, ← mul_assoc, ← exp_add, ← exp_add]
        congr 2
        ring
      _ ≤ exp (-390 * X) * t.H :=
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hX])) hH.le
  · have hmax : 0 < max 1 Z := zero_lt_one.trans_le (le_max_left _ _)
    calc
      _ ≤ log (2 * max 1 Z) := log_le_log (by positivity)
        (by linarith only [le_max_left (1 : ℝ) Z, le_max_right (1 : ℝ) Z])
      _ = log 2 + log (max 1 Z) := log_mul (by norm_num) hmax.ne'
      _ ≤ 3 * Y * B := by
        linarith only [hz', one_le_mul_of_one_le_of_one_le hY₁ hB₁,
          log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Zhang–Xuan v3, §8.2, p. 30, after (8.8). A box with side bound T^a
costs at most a logarithmic units per coordinate. -/
theorem boxLog {T a : ℕ} {u : ℝ} (hT : 0 < T) (ha : 0 < a)
    (hu : 0 ≤ u) (huT : u ≤ (T : ℝ) ^ a) :
    log (u + 1) ≤ a * (1 + log ((T : ℝ) + 2)) := by
  have hT₁ : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog : log T ≤ log ((T : ℝ) + 2) :=
    log_le_log (by positivity) (le_add_of_nonneg_right (by norm_num))
  calc
    _ ≤ log (2 * (T : ℝ) ^ a) :=
      log_le_log (by positivity) (by linarith only [huT, one_le_pow₀ (n := a) hT₁])
    _ = log 2 + a * log T := by rw [log_mul (by norm_num) (by positivity), log_pow]
    _ ≤ _ := by
      linarith only [ha₁, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a),
        log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Zhang–Xuan v3, §8.2, p. 30, after (8.8). Take logs of the full
common lift bound. The two boxes indexed by f and the common basis contribute
separately, with powers of T bounded by 1, 2 and 5 respectively. -/
theorem matrixLog {T N d f b ℓ : ℕ} {Z W : ℝ}
    (hT : 0 < T) (hN : N ≤ T) (hd : d ≤ N * T ^ 4) (hℓ : 0 < ℓ)
    (hZ : 0 ≤ Z) (_hW : 0 ≤ W)
    (hprod : max 1 W ≤
      (((T / 10 ^ 12 : ℕ) : ℝ) + 1) ^ f * ((d : ℝ) + 1) * (ℓ : ℝ) ^ b *
      (((N * T : ℕ) : ℝ) + 1) ^ f * exp (T * (N : ℝ) * (1 + log ((T : ℝ) + 2))) *
      (1 + Z) ^ (N * T)) :
    let L := 1 + log ((T : ℝ) + 2)
    log (max 1 W) ≤ f * L + 5 * L + b * log ℓ + 2 * f * L +
      T * (N : ℝ) * L + N * (T : ℝ) * log (1 + Z) := by
  intro L
  have hJ : log (((T / 10 ^ 12 : ℕ) : ℝ) + 1) ≤ L := by
    simpa only [Nat.cast_one, one_mul] using
      boxLog hT (a := 1) (by decide) (Nat.cast_nonneg (T / 10 ^ 12))
        (by rw [pow_one]; exact Nat.cast_le.mpr (Nat.div_le_self _ _))
  have hd' : d ≤ T ^ 5 := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ']
    exact hd.trans (Nat.mul_le_mul_right _ hN)
  have hdim : log ((d : ℝ) + 1) ≤ 5 * L := by
    simpa only [Nat.cast_ofNat] using
      boxLog hT (a := 5) (by decide) (Nat.cast_nonneg d) (by exact_mod_cast hd')
  have hNT : N * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hN
  have hdeg : log (((N * T : ℕ) : ℝ) + 1) ≤ 2 * L := by
    simpa only [Nat.cast_ofNat] using
      boxLog hT (a := 2) (by decide) (Nat.cast_nonneg (N * T)) (by exact_mod_cast hNT)
  apply (log_le_log (by positivity) hprod).trans
  repeat' rw [log_mul (by positivity) (by positivity)]
  rw [log_pow, log_pow, log_pow, log_exp, log_pow]
  have hlast : ((N * T : ℕ) : ℝ) * log (1 + Z) = N * (T : ℝ) * log (1 + Z) := by
    rw [Nat.cast_mul]
  rw [hlast]
  linarith only [hdim, mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg f),
    mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg f)]

/-- Zhang–Xuan v3, §8.1 (8.4), p. 28, and §8.2 after (8.8), p. 30.
For the very label and matrix in the product estimate, absorb the six logarithmic
costs into 13 exp(2X) T B′ to obtain both bounds of Proposition 2.2(ii). -/
theorem helperBounds {N d ℓ : ℕ} {Z W : ℝ} (ha : Admissible P t U)
    (hN : (N : ℝ) ≤ exp (t.n * (P.B : ℝ))) (hd : d ≤ N * t.T ^ 4)
    (hp : ℓ.Prime) (hℓ : log ℓ ≤ exp (-399 * (t.n * (P.B : ℝ))) * t.H)
    (hZ : 0 ≤ Z) (hW : 0 ≤ W) (hz : log (max 1 Z) ≤ N * (1 + log ℓ))
    (hprod : max 1 W ≤
      (((t.T / 10 ^ 12 : ℕ) : ℝ) + 1) ^ U.f * ((d : ℝ) + 1) * (ℓ : ℝ) ^ Probe.precision P t *
      (((N * t.T : ℕ) : ℝ) + 1) ^ U.f *
      exp (t.T * (N : ℝ) * (1 + log ((t.T : ℝ) + 2))) * (1 + Z) ^ (N * t.T)) :
    let X := (t.n : ℝ) * P.B
    log (max 1 Z) ≤ exp (-390 * X) * t.H ∧
      log (max 1 W) ≤ exp (-150 * X) * t.T * t.H := by
  intro X
  let Y := exp X
  let B := exp (-399 * X) * t.H
  let L := 1 + log ((t.T : ℝ) + 2)
  obtain ⟨hz₁, hz₂⟩ := labelBound ha hN hp hℓ hZ hz
  refine ⟨hz₁, ?_⟩
  obtain ⟨hX, hY, hf, hH, _, hA, hB⟩ := scaleBounds ha
  obtain ⟨hL₁, _, hLA⟩ := logCost hX ha.threshold ha.upper
  have hL : L ≤ B := by linarith only [hLA, hA, hB]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  have hB₀ : 0 ≤ B := hL₀.trans hL
  have hY₁ : 1 ≤ Y := by linarith only [hY]
  have hY₀ := zero_le_one.trans hY₁
  have hH₀ := hY₀.trans hH
  have hT₁ := (hY₁.trans hH).trans ha.lower
  have hT : 0 < t.T := by exact_mod_cast hT₁
  have hNT : N ≤ t.T := Nat.cast_le.mp ((hN.trans hH).trans ha.lower)
  have hb : (Probe.precision P t : ℝ) ≤ t.T :=
    Nat.cast_le.mpr ((precisionBound ha).trans (Nat.div_le_self _ _))
  have hmat := matrixLog hT hNT hd hp.pos hZ hW hprod
  let R := Y * t.T * Y * B
  have hR : Y * t.T * B ≤ R :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hY₁) hB₀
  have hYB : Y * B ≤ R :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hY₀ hT₁) hB₀).trans hR
  have hTB : t.T * B ≤ R :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hY₁) hB₀).trans hR
  have hcost : L ≤ R := hL.trans ((le_mul_of_one_le_left hB₀ hY₁).trans hYB)
  have hbox : U.f * L ≤ R := (mul_le_mul hf hL hL₀ hY₀).trans hYB
  have hprec : Probe.precision P t * log ℓ ≤ R :=
    (mul_le_mul hb hℓ (log_nonneg (by exact_mod_cast hp.one_le)) (Nat.cast_nonneg _)).trans hTB
  have hcoeff : t.T * (N : ℝ) * L ≤ R := by
    rw [mul_comm (t.T : ℝ)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)) hL hL₀
      (by positivity)).trans hR
  have htrans : N * (t.T : ℝ) * log (1 + Z) ≤ 3 * R := by
    calc
      _ ≤ N * (t.T : ℝ) * (3 * Y * B) := mul_le_mul_of_nonneg_left hz₂ (by positivity)
      _ ≤ Y * t.T * (3 * Y * B) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _))
          (by positivity)
      _ = 3 * R := by unfold R; ring
  calc
    _ ≤ 13 * R := hmat.trans (by linarith only [hbox, hcost, hprec, hcoeff, htrans])
    _ ≤ Y * R := mul_le_mul_of_nonneg_right (by linarith only [hY]) (by unfold R; positivity)
    _ = exp (-396 * X) * t.T * t.H := by
      have he : exp (-396 * X) = Y * Y * Y * exp (-399 * X) := by
        unfold Y
        rw [← exp_add, ← exp_add, ← exp_add]
        congr 1
        ring
      rw [he]
      unfold R B
      ring
    _ ≤ exp (-150 * X) * t.T * t.H := by
      gcongr
      linarith only [hX]

end SmaleB.SimEstimate
