import SmaleB.Paper.BadBound

/-! §8.1. Only the logarithmic size of the product of bad factors
enters prime selection. No evaluation functional occurs in this module. -/
noncomputable section
namespace SmaleB.Paper
open Filter

namespace Term
variable {π : Profile} {a b : ℕ} (x : Term π a b)


structure Grid (e C : ℕ) : Prop where
  admissible : Admissible π (x.level C) x.A
  cost : (x.bound e : ℝ) ≤ Real.exp ((x.level C).n * (π.B : ℝ))
  margin : (x.bound e : ℝ) * (1 + Real.log (H x.M)) ≤
    Real.exp (-500 * ((x.level C).n * (π.B : ℝ))) * H x.M

/-- This grid depends only on the count and height estimates. -/
theorem grids (π : Profile) {c : ℕ → PointOnCurve} {M : ℕ → Model} (a b e : ℕ)
    (hg : Outgrows c M) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x : Term π a b,
      x.d = c i → x.M = M i → x.Budget e → x.Grid e C := by
  obtain ⟨C, q, hC, hgri⟩ := grid_bounds π e
  refine ⟨C, hC, ((hg q).and (hg ((e + q + 1) * 2))).mono ?_⟩
  rintro i ⟨hb, hbig⟩ x hd hm he
  rw [← hd, ← hm] at hb hbig
  let n := grid π C x.s
  let X := (n : ℝ) * π.B
  obtain ⟨hn, hdiv, hlog, hex⟩ := hgri x.s
  have hH : x.M.height ≤ H x.M := by
    have hp : 0 ≤ x.M.height := Real.log_natCast_nonneg _
    unfold H
    linarith
  have h₁ : 1 ≤ H x.M := by
    have hx : (1 : ℝ) ≤ (x.s : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) x.s
      linarith
    exact (one_le_pow₀ hx).trans (hb.le.trans hH)
  have hx : 0 ≤ X := by unfold X; positivity
  have hN : (x.bound e : ℝ) ≤ Real.exp n := by
    unfold bound
    push_cast
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    exact hlog
  have hB : (1 : ℝ) ≤ π.B := by exact_mod_cast π.Bpos
  refine ⟨?_, hN.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_right (Nat.cast_nonneg n) hB)), ?_⟩
  · obtain ⟨_, _, hp, hl, hr, hr', _⟩ := x.proposition72 C
    have ht : (x.t : ℝ) ≤ 2 * H x.M := by
      have hceil : (x.t : ℝ) < H x.M + 1 := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      linarith
    have hrp : 0 < x.A.r := hp.trans_le hl
    have hratio : 0 < (x.A.r : ℝ) / x.A.d := by positivity
    refine ⟨hn, hdiv, hex.trans (hb.le.trans hH), Nat.le_ceil _, ht, ?_, hrp, hp,
      π.Qlarge, hl, hr', (Real.log_le_iff_le_exp hratio).mpr (hr.trans (le_trans ?_ hN))⟩
    · change 0 < 4 * (π.k + 1) + 4
      omega
    · exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) he.1)
  · have hh := simulation_margin (a := e) hx hex (hbig.le.trans hH)
    simpa only [bound, level, X, n, s, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using hh

structure Primes (C : ℕ) (S : Finset ℕ) : Prop where
  card : S.card = ⌈Real.exp (901 * ((x.level C).n * (π.B : ℝ)))⌉₊
  lower : Real.exp (900 * ((x.level C).n * (π.B : ℝ))) ≤ S.card
  upper : (S.card : ℝ) ≤ Real.exp (999 * ((x.level C).n * (π.B : ℝ)))
  good : ∀ ℓ ∈ S, ℓ.Prime ∧ x.t < ℓ ∧ ¬ ℓ ∣ x.bad ∧
    Real.exp (-400 * ((x.level C).n * (π.B : ℝ))) * H x.M ≤ Real.log ℓ ∧
    Real.log ℓ ≤ Real.exp (-399 * ((x.level C).n * (π.B : ℝ))) * H x.M

theorem selectPrimes {e C : ℕ} (h : x.Grid e C) (hb : x.Budget e) :
    ∃ S, x.Primes C S := by
  obtain ⟨_, _, _, _, hp, hl⟩ := hb
  obtain ⟨S, hs, hl, hu, hg⟩ := SimEstimate.simulationPrimes h.admissible h.cost hp hl
  exact ⟨S, hs, hl, hu, hg⟩

end Term
end SmaleB.Paper
