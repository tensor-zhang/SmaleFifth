import SmaleB.Decision.HeightTools.Basic

/-!
# Conjugates and relative logarithmic heights

The projective estimate occurs in the Thue argument. The other lemmas
use the ring embeddings of the cubic model.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools

/-- For integral projective coordinates the finite places contribute at most
one, so a uniform archimedean bound controls the relative height. -/
lemma g0ThueProjectiveHeight {M : Type} [Field M] [NumberField M]
    {x : Fin 2 → M} (hx : x ≠ 0) (hi : ∀ i, IsIntegral ℤ (x i)) {H : ℝ}
    (hb : ∀ σ : M →ₐ[ℚ] ℂ, ∀ i, ‖σ (x i)‖ ≤ H) :
    Height.mulHeight x ≤ H ^ Module.finrank ℚ M := by
  classical
  have nonneg (f : Fin 2 → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ⨆ i, f i :=
    (hf 0).trans (le_ciSup (Set.finite_range f).bddAbove 0)
  let F (v : NumberField.FinitePlace M) := ⨆ i, v (x i)
  have hfin : (∏ᶠ v, F v) ≤ 1 := by
    by_cases hs : (Function.mulSupport F).Finite
    · rw [finprod_eq_prod_of_mulSupport_subset_of_finite F (Set.Subset.refl _) hs]
      apply Finset.prod_le_one₀
      · intro v _
        exact nonneg _ fun _ => apply_nonneg v _
      intro v _
      apply ciSup_le
      intro i
      rw [← v.norm_embedding_eq]
      exact NumberField.FinitePlace.norm_le_one M v.maximalIdeal
        (⟨x i, hi i⟩ : NumberField.RingOfIntegers M)
    · exact (finprod_of_infinite_mulSupport hs).le
  rw [NumberField.mulHeight_eq hx]
  apply (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ =>
    pow_nonneg (nonneg _ fun _ => apply_nonneg v _) _) hfin).trans
  rw [← NumberField.InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro v _
    exact pow_nonneg (nonneg _ fun _ => apply_nonneg v _) _
  intro v _
  apply pow_le_pow_left₀ (nonneg _ fun _ => apply_nonneg v _)
  apply ciSup_le
  intro i
  rw [← v.norm_embedding_eq]
  exact hb v.embedding.toRatAlgHom i

variable {K : Type} [Field K] [NumberField K]

/-- Bound the relative logarithmic height of an algebraic integer. -/
theorem logHeight_le_of_integral {x : K} (hi : IsIntegral ℤ x)
    {R : ℝ} (hR : 1 ≤ R) (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R) :
    Height.logHeight₁ x ≤ (Module.finrank ℚ K : ℝ) * Real.log R := by
  have h : Height.mulHeight₁ x ≤ R ^ Module.finrank ℚ K := by
    rw [Height.mulHeight₁_eq_mulHeight]
    apply g0ThueProjectiveHeight
    · intro he
      exact one_ne_zero (α := K) (congrFun he 1)
    · intro i
      fin_cases i
      · exact hi
      · exact isIntegral_one
    · intro σ i
      fin_cases i
      · exact hx σ.toRingHom
      · change ‖σ 1‖ ≤ R
        simpa using hR
  rw [Height.logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
  exact Real.log_le_log (zero_lt_one.trans_le (Height.one_le_mulHeight₁ _)) h

/-- Convert relative log-height bounds into conjugate bounds, including zero. -/
theorem conjugate_le_of_logHeight {x : K} {U : ℝ} (hx : Height.logHeight₁ x ≤ U)
    (σ : K →+* ℂ) : ‖σ x‖ ≤ Real.exp U := by
  rcases (norm_nonneg (σ x)).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (Real.exp_pos _).le
  exact (Real.log_le_iff_le_exp hp).mp
    ((le_abs_self _).trans ((g0ThueEmbeddingLog σ.toRatAlgHom x).trans hx))

/-- Dyadic form of the bound for use with the cubic search budget. -/
theorem conjugate_le_pow_of_logHeight {x : K} {n : ℕ}
    (hx : Height.logHeight₁ x ≤ (n : ℝ) * Real.log 2) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (2 : ℝ) ^ n := by
  simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    conjugate_le_of_logHeight hx σ

end SmaleB.Paper.Decision.HeightTools
