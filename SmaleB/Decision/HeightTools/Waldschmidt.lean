import SmaleB.Decision.HeightTools.LinearForm

/-!
# Explicit product bounds at complex embeddings

The estimates include the period correction. Heights are relative to the
ambient number field. The final theorem accepts any complex embedding.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools
open Module

/-- Distance from one of a product of nonzero algebraic numbers. The last
factor, with exponent one, may absorb a fixed multiplier. This bound uses
the relative heights in K and depends logarithmically on the largest exponent.
No generation condition on K or multiplicative independence is required. -/
theorem productLowerBound {K : IntermediateField ℚ ℂ} [NumberField K] {n : ℕ}
    (x : Fin (n+1) → K) (z : Fin (n+1) → ℤ)
    (hne : ∀ i, K.val (x i) ≠ 0) (hz : z (Fin.last n) = 1)
    (hdiff : (∏ i, K.val (x i) ^ z i) ≠ 1) :
    let k := (finrank ℚ K : ℝ)
    let B := max 3 (Finset.univ.sup fun i => (z i).natAbs)
    let d := n + 2
    let Z := max (7 + 3*Real.log d) (Real.log k)
    let G := max (4*(d:ℝ)*Z) (Real.log (k*(1+↑((n+1)*B))))
    let Y := k^2 * ∏ i, max 1 (Height.logHeight₁ (x i))
    let W := 375 * (2 * (1 + 2 * (3.3 * Real.exp 1)))^d * (d:ℝ)^(3*d+5) * (Y * G * Z)
    Real.exp (-(W + k * Real.log 2)) ≤ ‖(∏ i, K.val (x i) ^ z i) - 1‖ := by
  intro k B d Z G Y W
  let P := ∏ i, K.val (x i) ^ z i
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne i)
  have hpos : 0 < ‖P - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hdiff)
  have hk : 1 ≤ k := Nat.one_le_cast.mpr finrank_pos
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hZ : 7 + 3*Real.log ((↑(n+1 : ℕ) : ℝ) + 1) ≤ Z := by
    rw [← Nat.cast_add_one]
    exact le_max_left _ _
  have hZ0 : 0 < Z := by
    have hlog := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (n+1)) : (1:ℝ) ≤ ↑(n+1 : ℕ) + 1)
    positivity
  have hG : 4*((↑(n+1 : ℕ) : ℝ)+1)*Z ≤ G := by
    rw [← Nat.cast_add_one]
    exact le_max_left _ _
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hY0 : 0 ≤ Y := by unfold Y; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  let C := W + k * Real.log 2
  have hkc : k * Real.log 2 ≤ C := le_add_of_nonneg_left hW
  have hc : Real.log 2 ≤ C :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ Real.log 2) hk).trans hkc
  by_contra! hfail
  have hhalf : ‖P - 1‖ < 1/2 := by
    apply hfail.trans_le
    exact (Real.exp_le_exp.mpr (neg_le_neg hc)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
  have hsmall : 4 * ‖P - 1‖^2 < 1 := by nlinarith
  obtain ⟨_,hlog⟩ := g0ThueSmallLog hP rfl (le_refl 4) hpos hsmall
  let p := ∏ i, x i ^ z i
  have hp : K.val p = P := by simp [p,P]
  obtain ⟨_,hrank⟩ := g0ThueWaldRankOne p (by rwa [hp]) hkc
    (by rw [hp]; exact hpos) (by rw [hp]; exact hfail)
  rw [hp] at hrank
  obtain ⟨a,ha,he⟩ := g0ThuePrincipalLog (fun i => K.val (x i)) z hne hz rfl
  let α : Fin (n+2) → K := Fin.cons (α := fun _ => K) (-1) x
  let c : Fin (n+2) → ℤ := Fin.cons (α := fun _ => ℤ) a z
  let L (i : Fin (n+1)) := max 1 (Height.logHeight₁ (x i)) / k
  let l : Fin (n+2) → ℝ := Fin.cons (α := fun _ => ℝ) (1/k) L
  have hn (i) : K.val (α i) ≠ 0 := by
    cases i using Fin.cases with
    | zero => simp [α]
    | succ i => simpa [α] using hne i
  have hm : K.val (α 0) = -1 := by simp [α]
  have hl : c (Fin.last (n+1)) = 1 := by
    rw [show Fin.last (n+1) = (Fin.last n).succ by rfl]
    simpa [c] using hz
  have hb (i) : (c i).natAbs ≤ (n+1)*B := by
    cases i using Fin.cases with
    | zero => simpa [c,B] using ha
    | succ i =>
      simp only [c,Fin.cons_succ]
      exact ((Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)).trans
        (le_max_right 3 _)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hform : (∑ i, (c i : ℂ) * Complex.log (K.val (α i))) = Complex.log P := by
    rw [Fin.sum_univ_succ]
    unfold P
    rw [he]
    simp [α,c,add_comm]
  have hh (i) : Height.logHeight₁ (α i) / k ≤ l i ∧
      ‖Complex.log (K.val (α i))‖ / (3.3*k) ≤ l i ∧ 1/k ≤ l i := by
    have h := g0ThueLogHeights K.val (α i)
    change Height.logHeight₁ (α i) / k ≤ _ ∧ _ at h
    have heq : max 1 (Height.logHeight₁ (α i)) / k = l i := by
      cases i using Fin.cases with
      | zero => simp [l,α]
      | succ i => simp [l,α,L]
    exact heq ▸ h
  have hratio (i) : 1/l i + ((c i).natAbs : ℝ)/l (Fin.last (n+1)) ≤ Real.exp G := by
    have h1 (j) : 1/l j ≤ k := by
      simpa using one_div_le_one_div_of_le (by positivity : 0 < 1/k) (hh j).2.2
    apply le_trans _ ((Real.log_le_iff_le_exp
        (by positivity : 0 < k*(1+↑((n+1)*B)))).mp (le_max_right _ _))
    rw [mul_add,mul_one,mul_comm k,div_eq_mul_one_div ((c i).natAbs : ℝ)]
    exact add_le_add (h1 i)
      (mul_le_mul_of_nonneg_left (h1 _) (Nat.cast_nonneg _) |>.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i)) hk0.le))
  have hY : k^(n+2+2) * (∏ i, l i) = Y := by
    rw [Fin.prod_univ_succ]
    simp only [l,Fin.cons_zero,Fin.cons_succ,L,Finset.prod_div_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    unfold Y
    rw [show n+2+2 = (n+1)+3 by omega,pow_add]
    field_simp
  have hw := linearFormLowerBound α c l hn hm hl rfl hh hZ (le_max_right _ _)
    hG hratio hform hrank
  change Real.exp (-(_ * (k^(n+2+2) * _ * G * Z))) ≤ _ at hw
  rw [hY] at hw
  have hlow : Real.exp (-W) ≤ ‖Complex.log P‖ := hw
  have hC : 2 * Real.exp (-C) ≤ Real.exp (-W) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    unfold C
    linarith [le_mul_of_one_le_left (by positivity : 0 ≤ Real.log 2) hk]
  exact hlow.not_gt ((hlog.trans_lt (mul_lt_mul_of_pos_left hfail (by norm_num))).trans_le hC)

/-- Product bound at any complex embedding of a number field, with the
height factors and degree taken in the original field. Nontriviality of
the product only needs to be checked there. -/
theorem productLowerBoundAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (σ : K →+* ℂ) (x : Fin (n+1) → K) (z : Fin (n+1) → ℤ)
    (hne : ∀ i, x i ≠ 0) (hz : z (Fin.last n) = 1)
    (hdiff : (∏ i, x i ^ z i) ≠ 1) :
    let k := (finrank ℚ K : ℝ)
    let B := max 3 (Finset.univ.sup fun i => (z i).natAbs)
    let d := n + 2
    let Z := max (7 + 3*Real.log d) (Real.log k)
    let G := max (4*(d:ℝ)*Z) (Real.log (k*(1+↑((n+1)*B))))
    let Y := k^2 * ∏ i, max 1 (Height.logHeight₁ (x i))
    let W := 375 * (2 * (1 + 2 * (3.3 * Real.exp 1)))^d * (d:ℝ)^(3*d+5) * (Y * G * Z)
    Real.exp (-(W + k * Real.log 2)) ≤ ‖(∏ i, σ (x i) ^ z i) - 1‖ := by
  let F := σ.toRatAlgHom.fieldRange
  let j : K ≃ₐ[ℚ] F := σ.toRatAlgHom.equivFieldRange
  let _ : FiniteDimensional ℚ F := Module.Finite.equiv j.toLinearEquiv
  let _ : NumberField F := NumberField.of_module_finite ℚ F
  let _ : Algebra K F := j.toRingEquiv.toRingHom.toAlgebra
  let _ : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  let _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hdeg : finrank ℚ F = finrank ℚ K := j.toLinearEquiv.finrank_eq.symm
  have hrel : finrank K F = 1 := finrank_of_bijective_algebraMap j.bijective
  have ht (i) : Height.logHeight₁ (j (x i)) = Height.logHeight₁ (x i) := by
    change Height.logHeight₁ (algebraMap K F (x i)) = _
    rw [g0ThueHeightExtension,hrel,Nat.cast_one,one_mul]
  have he (i) : F.val (j (x i)) = σ (x i) := rfl
  have hσ : (∏ i, σ (x i) ^ z i) ≠ 1 := by
    rw [← show σ (∏ i, x i ^ z i) = ∏ i, σ (x i) ^ z i by simp]
    exact (map_ne_one_iff σ σ.injective).mpr hdiff
  have h := productLowerBound (K := F) (fun i => j (x i)) z
    (fun i => by rw [he]; exact (map_ne_zero_iff σ σ.injective).mpr (hne i))
    hz (by simpa only [he] using hσ)
  simpa only [hdeg,ht,he] using h

end SmaleB.Paper.Decision.HeightTools
