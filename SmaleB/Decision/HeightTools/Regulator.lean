import SmaleB.Decision.HeightTools.Units

/-!
# Bounds for units over number fields

The regulator estimate requires degree at least three. The choice of a
full-rank unit family and the bounds on its rows also apply in low degree.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools

open scoped Classical
open NumberField NumberField.Units.dirichletUnitTheorem Module

/-- The field discriminant controls the squared regulator in degree at least three. -/
theorem regulator_sq_le_discr (M : Type) [Field M] [NumberField M]
    (hr : 3 ≤ finrank ℚ M) :
    let r := finrank ℚ M
    let Δ := ((discr M).natAbs : ℝ)
    ((r-1).factorial : ℝ)^2 * (Units.regulator M)^2 ≤
      Δ * (Real.log Δ)^(2*r-2) := by
  exact g0ThueClassNumber M hr
    ((g0ThueLenstraVolume M hr rfl).trans_lt (g0ThueVolumeCompare M hr rfl))

/-- A full-rank family with bounded product of logarithmic lengths. In unit
rank zero the family is empty and the regulator is the empty determinant. -/
theorem exists_short_units (M : Type) [Field M] [NumberField M] :
    ∃ (u : Fin (Units.rank M) → (𝓞 M)ˣ) (hu : Units.IsMaxRank u),
      (∏ i, ∑ w, |Units.basisOfIsMaxRank hu i w|) ≤
        ((Units.rank M).factorial : ℝ) * Units.regulator M := by
  rcases Nat.eq_zero_or_pos (Units.rank M) with h|h
  · let : IsEmpty (Fin (Units.rank M)) := ⟨fun i => by have := i.isLt; omega⟩
    let : IsEmpty {w : InfinitePlace M // w ≠ w₀} :=
      ⟨fun w => isEmptyElim ((Units.equivFinRank M).symm w)⟩
    refine ⟨_, Units.isMaxRank_fundSystem M, ?_⟩
    rw [Fintype.prod_empty, Units.regulator_eq_det', Matrix.det_isEmpty, abs_one, h]
    norm_num
  · exact g0ThueShortUnits M h

/-- Comparison of a row length with the relative logarithmic height of its unit. -/
theorem unit_length_bounds {M : Type} [Field M] [NumberField M]
    {u : Fin (Units.rank M) → (𝓞 M)ˣ} (hu : Units.IsMaxRank u) (i : Fin (Units.rank M)) :
    let F := ∑ w, |Units.basisOfIsMaxRank hu i w|
    Height.logHeight₁ (u i : M) ≤ F ∧ F ≤ 2 * Height.logHeight₁ (u i : M) := by
  let x := Units.logEmbedding M (Additive.ofMul (u i))
  have h : 2 * Height.logHeight₁ (u i : M) = (∑ w, |x w|) + |∑ w, x w| :=
    g0ThueUnitLog (u i)
  intro F
  have hf : F = ∑ w, |x w| := by
    unfold F
    rw [Units.basisOfIsMaxRank_apply]
  rw [hf]
  exact ⟨by linarith [Finset.abs_sum_le_sum_abs x Finset.univ],
    by linarith [abs_nonneg (∑ w, x w)]⟩

/-- Bounds for each individual row of a short unit family. Enlarging the
degree to at least three lets the same bound cover every base field. -/
theorem short_unit_length_bounds {M : Type} [Field M] [NumberField M]
    {u : Fin (Units.rank M) → (𝓞 M)ˣ} (hu : Units.IsMaxRank u)
    (hp : (∏ i, ∑ w, |Units.basisOfIsMaxRank hu i w|) ≤
      ((Units.rank M).factorial : ℝ) * Units.regulator M) (i : Fin (Units.rank M)) :
    let q := Units.rank M
    let r := max 3 (finrank ℚ M)
    let F := ∑ w, |Units.basisOfIsMaxRank hu i w|
    1 / (32 * (finrank ℚ M : ℝ)) ≤ F ∧
      F ≤ q.factorial * (32 * (r : ℝ))^(q-1) * Units.regulator M := by
  intro q r F
  have hl (j) : 1 / (32 * (finrank ℚ M : ℝ)) ≤ ∑ w, |Units.basisOfIsMaxRank hu j w| :=
    (g0ThueUnitFloor hu j).trans (unit_length_bounds hu j).1
  refine ⟨hl i, g0ThueLengthCap (r := r) (le_max_left _ _) _ (fun j => ?_) hp i⟩
  have hpos : 0 < finrank ℚ M := finrank_pos
  exact le_trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right 3 _)) (by norm_num))) (hl j)

end SmaleB.Paper.Decision.HeightTools
