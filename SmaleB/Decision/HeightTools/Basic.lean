import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Number field heights, units and complex logarithms

These lemmas were extracted from the genus-zero Thue argument. They are
independent of the search, the binary form and the chosen cubic model.
The height here is relative to the field, without division by its degree.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools

open NumberField in
/-- Any one archimedean logarithm is bounded in absolute value by the
relative logarithmic height. Inversion deals with a small conjugate. -/
lemma g0ThueEmbeddingLog {K : Type} [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : K) : |Real.log ‖σ x‖| ≤ Height.logHeight₁ x := by
  let w := InfinitePlace.mk σ.toRingHom
  have h (y : K) : Real.log ‖σ y‖ ≤ Height.logHeight₁ y := by
    rw [NumberField.logHeight₁_eq]
    apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
    apply le_trans _ (Finset.single_le_sum (f := fun v : InfinitePlace K =>
      (v.mult : ℝ) * Real.posLog (v y)) (fun _ _ =>
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w))
    have hw : (1 : ℝ) ≤ w.mult := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
    apply le_trans _ (le_mul_of_one_le_left Real.posLog_nonneg hw)
    exact le_max_right _ _
  refine abs_le.mpr ⟨?_, h x⟩
  have hi := h x⁻¹
  rw [Height.logHeight₁_inv, map_inv₀, norm_inv, Real.log_inv] at hi
  exact neg_le.mp hi

/-- Extend one embedding through a finite extension, without choosing
an algebraic closure of the original coefficient field. -/
lemma g0ThueExtend {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    (j : K →ₐ[ℚ] F) (σ : K →ₐ[ℚ] ℂ) :
    ∃ τ : F →ₐ[ℚ] ℂ, ∀ x, τ (j x) = σ x := by
  let _ : Algebra K F := j.toRingHom.toAlgebra
  let _ : Algebra K ℂ := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  let τ : F →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨τ.toRingHom.toRatAlgHom, fun x => τ.commutes x⟩

section ThueGeneratedField

open scoped Classical
open NumberField Module

/-- Every embedding of the smaller field has exactly the relative
degree many extensions. Use that embedding for the scalar action. -/
lemma g0ThueExtensionCount (F K : Type) [Field F] [Field K] [NumberField F]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] (σ : F →+* ℂ) :
    (Finset.univ.filter fun τ : K →+* ℂ => τ.comp (algebraMap F K) = σ).card =
      finrank F K := by
  let : Algebra F ℂ := σ.toAlgebra
  let e : {τ : K →+* ℂ // τ.comp (algebraMap F K) = σ} ≃ (K →ₐ[F] ℂ) :=
    { toFun := fun τ => { τ.val with commutes' := fun x => DFunLike.congr_fun τ.property x }
      invFun := fun τ => ⟨τ.toRingHom,RingHom.ext fun x => τ.commutes x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, AlgHom.card]

/-- Group the product over embeddings by restriction to the base. -/
lemma g0ThueProductExtension (F K : Type) [Field F] [Field K] [NumberField F]
    [NumberField K] [Algebra F K] [FiniteDimensional F K] (f : (F →+* ℂ) → ℝ) :
    (∏ τ : K →+* ℂ, f (τ.comp (algebraMap F K))) = (∏ σ, f σ) ^ finrank F K := by
  rw [← Finset.prod_fiberwise Finset.univ (fun τ : K →+* ℂ => τ.comp (algebraMap F K)),
    ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro σ _
  rw [← g0ThueExtensionCount F K σ,← Finset.prod_const]
  exact Finset.prod_congr rfl fun τ hτ => congrArg f (Finset.mem_filter.mp hτ).2

/-- For integral coordinates the finite contribution is the reciprocal
of the norm of their span. Expand each infinite place into embeddings. -/
lemma g0ThueIntegralHeight {I K : Type} [Finite I] [Field K] [NumberField K]
    (x : I → 𝓞 K) (hx : x ≠ 0) :
    Height.mulHeight (fun i => (x i : K)) =
      (∏ σ : K →+* ℂ, ⨆ i, ‖σ (x i)‖) * (↑(Ideal.absNorm (Ideal.span (Set.range x))):ℝ)⁻¹ := by
  have hx' : (fun i => (x i : K)) ≠ 0 := by
    intro h
    apply hx
    funext i
    exact RingOfIntegers.ext (congrFun h i)
  rw [NumberField.mulHeight_eq hx']
  congr 1
  · rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk]
    apply Finset.prod_congr rfl
    intro v _
    rw [← InfinitePlace.card_filter_mk_eq v,← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro σ hσ
    rw [← (Finset.mem_filter.mp hσ).2]
    rfl
  · exact (eq_inv_of_mul_eq_one_right (NumberField.absNorm_mul_finprod_finitePlace_eq_one hx))

/-- Multiplicative heights of integral tuples scale under extension
by the same power at the finite and infinite places. -/
lemma g0ThueTupleExtension {I F : Type} [Finite I] [Field F] [NumberField F]
    (K : Type) [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K]
    (x : I → 𝓞 F) (hx : x ≠ 0) :
    Height.mulHeight (fun i => algebraMap F K (x i)) =
      Height.mulHeight (fun i => (x i : F)) ^ finrank F K := by
  let y := (algebraMap (𝓞 F) (𝓞 K)) ∘ x
  have he (i) : (y i : K) = algebraMap F K (x i) := by
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 K) K]
    rfl
  have hy : y ≠ 0 := by
    intro hz
    apply hx
    funext i
    apply RingOfIntegers.ext
    change (x i : F) = 0
    apply (algebraMap F K).injective
    rw [← he,hz]
    simp
  have hN : Ideal.absNorm (Ideal.span (Set.range y)) =
      Ideal.absNorm (Ideal.span (Set.range x)) ^ finrank F K := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K,← Ideal.absNorm_algebraMap,
      Ideal.map_span,← Set.range_comp]
  simp_rw [← he]
  rw [g0ThueIntegralHeight y hy,g0ThueIntegralHeight x hx,mul_pow,hN,Nat.cast_pow,inv_pow]
  congr 1
  simp_rw [he]
  exact g0ThueProductExtension F K (fun σ => ⨆ i, ‖σ (x i)‖)

/-- Clear one integral denominator and pass from the projective
height to the logarithmic height of an element in a tower. -/
lemma g0ThueHeightExtension {F : Type} [Field F] [NumberField F] (K : Type)
    [Field K] [NumberField K] [Algebra F K] [FiniteDimensional F K] (x : F) :
    Height.logHeight₁ (algebraMap F K x) = finrank F K * Height.logHeight₁ x := by
  obtain ⟨n,hn,_,hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  let a : 𝓞 F := ⟨_,hi⟩
  let v : Fin 2 → 𝓞 F := ![a,n]
  have hv : v ≠ 0 := fun h => (Nat.cast_ne_zero.mpr hn : (n : 𝓞 F) ≠ 0) (congrFun h 1)
  have he : (a:F) / (n:F) = x := mul_div_cancel_left₀ x (by exact_mod_cast hn)
  have h := g0ThueTupleExtension K v hv
  have h₁ : (fun i => (v i : F)) = ![(a:F),n] := by ext i; fin_cases i <;> simp [v]
  have h₂ : (fun i => algebraMap F K (v i)) =
      ![algebraMap F K (a:F),algebraMap F K (n:F)] := by ext i; fin_cases i <;> simp [v]
  rw [h₁,h₂,← Height.mulHeight₁_div_eq_mulHeight,← Height.mulHeight₁_div_eq_mulHeight,
    ← map_div₀,he] at h
  rw [Height.logHeight₁_eq_log_mulHeight₁,Height.logHeight₁_eq_log_mulHeight₁,h,Real.log_pow]

end ThueGeneratedField

open NumberField NumberField.Units.dirichletUnitTheorem in
/-- Round the coordinates of log ν in any full-rank family of units.
The residual factor γ has the same absolute norm and bounded logarithms
away from the distinguished place. -/
lemma g0ThueUnitReduction {M : Type} [Field M] [NumberField M]
    (u : Fin (Units.rank M) → (RingOfIntegers M)ˣ) (hu : Units.IsMaxRank u)
    (ν : M) (hν : ν ≠ 0) (hi : IsIntegral ℤ ν) :
    let ε (i) := algebraMap (RingOfIntegers M) M (u i : RingOfIntegers M)
    let v : logSpace M := fun w => w.val.mult * Real.log (w.val ν)
    let B := Units.basisOfIsMaxRank hu
    let z (i) := ⌊B.repr v i⌋
    ∃ γ : M, IsIntegral ℤ γ ∧ γ ≠ 0 ∧ |Algebra.norm ℚ γ| = |Algebra.norm ℚ ν| ∧
      ν = γ * ∏ i, ε i ^ z i ∧
      ∀ w : {w : InfinitePlace M // w ≠ w₀},
        |(w.val.mult : ℝ) * Real.log (w.val γ)| ≤ ∑ i, |B i w| := by
  intro ε v B z
  let e := ∏ i, u i ^ z i
  let ι := algebraMap (RingOfIntegers M) M
  have hε (i) : ε i ≠ 0 := Units.coe_ne_zero _
  have he : ι (e : RingOfIntegers M) = ∏ i, ε i ^ z i := by
    change ι ((_root_.Units.coeHom _) e) = _
    unfold e
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => Units.coe_zpow _ _
  have hinv : ι (↑e⁻¹ : RingOfIntegers M) * ι (↑e : RingOfIntegers M) = 1 := by
    rw [← map_mul, _root_.Units.inv_mul, map_one]
  let γ := ν * ι (↑e⁻¹ : RingOfIntegers M)
  have heq : ν = γ * ∏ i, ε i ^ z i := by
    unfold γ
    rw [← he, mul_assoc, hinv, mul_one]
  have hγ : γ ≠ 0 := left_ne_zero_of_mul (heq ▸ hν)
  refine ⟨γ, hi.mul (↑e⁻¹ : RingOfIntegers M).2, hγ, ?_, heq, ?_⟩
  · have hn := Int.isUnit_iff_abs_eq.mp ((e⁻¹).isUnit.map (Algebra.norm ℤ))
    unfold γ
    rw [map_mul, abs_mul]
    have hs : |Algebra.norm ℚ (ι (↑e⁻¹ : RingOfIntegers M))| = 1 := by
      rw [show Algebra.norm ℚ (ι (↑e⁻¹ : RingOfIntegers M)) = _ from
        (Algebra.coe_norm_int _).symm, ← Int.cast_abs, hn, Int.cast_one]
    rw [hs, mul_one]
  · intro w
    have hlog : v w = (w.val.mult : ℝ) * Real.log (w.val γ) + ∑ i, (z i : ℝ) * B i w := by
      change (w.val.mult : ℝ) * Real.log (w.val ν) = _
      rw [heq, map_mul, map_prod, Real.log_mul
        (InfinitePlace.pos_iff.mpr hγ).ne' (Finset.prod_ne_zero_iff.mpr
          (fun i _ => (InfinitePlace.pos_iff.mpr (zpow_ne_zero _ (hε i))).ne')),
        Real.log_prod (fun i _ => (InfinitePlace.pos_iff.mpr (zpow_ne_zero _ (hε i))).ne'),
        mul_add, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zpow₀, Real.log_zpow, show B i = _ from Units.basisOfIsMaxRank_apply hu i]
      exact mul_left_comm _ _ _
    have hsum := congrFun (B.sum_repr v) w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    have hrem : (w.val.mult : ℝ) * Real.log (w.val γ) =
        ∑ i, Int.fract (B.repr v i) * B i w := by
      simp only [Int.fract, sub_mul, Finset.sum_sub_distrib]
      exact (sub_eq_iff_eq_add.mpr (hsum.trans hlog)).symm
    rw [hrem]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

open scoped Classical in
open NumberField NumberField.Units.dirichletUnitTheorem in
/-- Recover the missing archimedean logarithm from the norm and bound
the relative logarithmic height of the integral residual factor. -/
lemma g0ThueResidualHeight {M : Type} [Field M] [NumberField M]
    {γ : M} (hγ : γ ≠ 0) (hi : IsIntegral ℤ γ) {L : ℝ} (hL : 0 ≤ L)
    (hn : Real.log (↑|Algebra.norm ℚ γ| : ℝ) ≤ L)
    (B : Module.Basis (Fin (Units.rank M)) ℝ (logSpace M))
    (hB : ∀ w : {w : InfinitePlace M // w ≠ w₀},
      |(w.val.mult : ℝ) * Real.log (w.val γ)| ≤ ∑ i, |B i w|) :
    Height.logHeight₁ γ ≤ L + 2 * ∑ w : {w : InfinitePlace M // w ≠ w₀}, ∑ i, |B i w| := by
  classical
  let f (w : InfinitePlace M) := (w.mult : ℝ) * Real.log (w γ)
  let T := ∑ w : {w : InfinitePlace M // w ≠ w₀}, ∑ i, |B i w|
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum : (∑ w, f w) ≤ L := by
    rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod (fun w _ =>
      pow_ne_zero _ (InfinitePlace.pos_iff.mpr hγ).ne')] at hn
    simpa only [f, Real.log_pow] using hn
  have hfin (v : FinitePlace M) : Real.posLog (v γ) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _), ← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one M v.maximalIdeal (⟨γ,hi⟩ : RingOfIntegers M)
  have he : Height.logHeight₁ γ = ∑ w, max 0 (f w) := by
    rw [NumberField.logHeight₁_eq]
    simp only [hfin, finsum_zero, add_zero]
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.posLog_apply, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
  let t := Finset.univ.erase (w₀ : InfinitePlace M)
  have hrest : (∑ w ∈ t, |f w|) ≤ T := by
    have heq : ∑ w ∈ t, |f w| = ∑ w : {w : InfinitePlace M // w ≠ w₀}, |f w.val| := by
      symm
      apply Finset.sum_bij' (fun w _ => w.val)
        (fun w hw => ⟨w,(Finset.mem_erase.mp hw).1⟩)
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
      · exact fun w _ => Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
      · exact fun _ _ => Finset.mem_univ _
    rw [heq]
    exact Finset.sum_le_sum fun w _ => hB w
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w₀)] at hsum
  have hlo := (abs_le.mp ((Finset.abs_sum_le_sum_abs f t).trans hrest)).1
  have htop : max 0 (f w₀) ≤ L + T := by
    change (∑ w ∈ t, f w) + f w₀ ≤ L at hsum
    exact max_le (by positivity) (by linarith)
  rw [he, ← Finset.sum_erase_add _ _ (Finset.mem_univ w₀)]
  have hrest' : (∑ w ∈ t, max 0 (f w)) ≤ T :=
    (Finset.sum_le_sum fun i _ => max_le (abs_nonneg _) (le_abs_self (f i))).trans hrest
  exact (add_le_add hrest' htop).trans_eq (by change T + (L+T) = L + 2*T; ring)

open NumberField in
/-- The product formula for the norm of a nonzero algebraic integer bounds
all its weighted archimedean logarithms in terms of the largest conjugate. -/
lemma g0ThueLogVector {M : Type} [Field M] [NumberField M]
    {ν : M} (hν : ν ≠ 0) (hi : IsIntegral ℤ ν) {X : ℝ} (hX : 1 ≤ X)
    (h : ∀ σ : M →ₐ[ℚ] ℂ, ‖σ ν‖ ≤ X) :
    ∀ w : InfinitePlace M, |(w.mult : ℝ) * Real.log (w ν)| ≤
      2 * Module.finrank ℚ M * Real.log X := by
  classical
  let f (w : InfinitePlace M) := (w.mult : ℝ) * Real.log (w ν)
  have hsum : 0 ≤ ∑ w, f w := by
    have h1 : (1 : ℝ) ≤ ↑|Algebra.norm ℚ ν| := by
      have hn := Algebra.coe_norm_int (⟨ν,hi⟩ : RingOfIntegers M)
      have he : |(Algebra.norm ℚ) ν| =
          |((Algebra.norm ℤ (⟨ν,hi⟩ : RingOfIntegers M) : ℤ) : ℚ)| := congrArg abs hn.symm
      rw [he, ← Int.cast_abs]
      have hne : Algebra.norm ℤ (⟨ν,hi⟩ : RingOfIntegers M) ≠ 0 := by
        intro hz
        apply (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hν
        exact hn.symm.trans (by simp; exact hz)
      exact_mod_cast Int.one_le_abs hne
    have hlog := Real.log_nonneg h1
    rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod (fun w _ =>
      pow_ne_zero _ (InfinitePlace.pos_iff.mpr hν).ne')] at hlog
    simpa only [f, Real.log_pow] using hlog
  intro w
  apply le_trans (Finset.single_le_sum (f := fun v => |f v|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ w))
  calc
    _ ≤ ∑ v : InfinitePlace M, (2 * (v.mult : ℝ) * Real.log X - f v) := by
      apply Finset.sum_le_sum
      intro v _
      have hv : f v ≤ (v.mult : ℝ) * Real.log X := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.log_le_log (InfinitePlace.pos_iff.mpr hν)
        rw [← v.norm_embedding_eq]
        exact h v.embedding.toRatAlgHom
      have hu := mul_nonneg (Nat.cast_nonneg (α := ℝ) v.mult) (Real.log_nonneg hX)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
        InfinitePlace.sum_mult_eq]
      exact sub_le_self _ hsum

/-- Bound the powers in the unit product by the rows of the inverse
logarithm matrix, in the form used in (6.12). -/
lemma g0ThueExponents {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (B : Module.Basis ι ℝ (κ → ℝ)) (v : κ → ℝ) {L : ℝ} (h : ∀ w, |v w| ≤ L) (i : ι) :
    |(⌊B.repr v i⌋ : ℝ)| ≤ 1 + L * ∑ w, |B.repr (Pi.single w 1) i| := by
  have he : v = ∑ w, v w • (Pi.single w (1 : ℝ) : κ → ℝ) := by
    funext w
    rw [Finset.sum_apply, Finset.sum_eq_single w]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have hc : |B.repr v i| ≤ L * ∑ w, |B.repr (Pi.single w 1) i| := by
    rw [← Module.Basis.coord_apply, he, map_sum, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro w _
    rw [map_smul, smul_eq_mul, abs_mul, Module.Basis.coord_apply]
    exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (B.repr v i)],
    by linarith [Int.floor_le (B.repr v i)]⟩

section ThuePrincipal

/-- The correction for the branch of the principal logarithm is an
integer multiple of log(-1), with coefficient bounded by the sum of the
first absolute exponents plus two. -/
lemma g0ThuePrincipalLog {n b : ℕ} (x : Fin (n+1) → ℂ) (z : Fin (n+1) → ℤ)
    (hx : ∀ i, x i ≠ 0) (hz : z (Fin.last n) = 1)
    (hb : max 3 (Finset.univ.sup fun i => (z i).natAbs) = b) :
    ∃ a : ℤ, a.natAbs ≤ (n+1)*b ∧ Complex.log (∏ i, x i ^ z i) =
      (∑ i, (z i : ℂ) * Complex.log (x i)) + a * Complex.log (-1) := by
  let P := ∏ i, x i ^ z i
  let S := ∑ i, (z i : ℂ) * Complex.log (x i)
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i)
  have he : Complex.exp (Complex.log P) = Complex.exp S := by
    rw [Complex.exp_log hp, show S = _ from rfl, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_int_mul, Complex.exp_log (hx i)]
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  let a := 2*m
  have heq : Complex.log P = S + a * Complex.log (-1) := by
    unfold a
    rw [hm, Complex.log_neg_one, Int.cast_mul, Int.cast_ofNat]
    ring
  refine ⟨a,?_,heq⟩
  have h1 : (3:ℝ) ≤ b := by exact_mod_cast (le_max_left _ _).trans_eq hb
  have h2 (i) : ((z i).natAbs : ℝ) ≤ b := by
    exact_mod_cast (Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans_eq hb)
  have hS : |S.im| ≤ n * (b * Real.pi) + Real.pi := by
    unfold S
    rw [Complex.im_sum, Fin.sum_univ_castSucc, hz]
    simp only [Int.cast_one, one_mul, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.log_im]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (Complex.abs_arg_le_pi _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _i : Fin n, (b:ℝ) * Real.pi)
    · apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact mul_le_mul (h2 _) (Complex.abs_arg_le_pi _) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have him := congrArg Complex.im heq
  simp [Complex.log_neg_one,Complex.mul_im] at him
  have hπ : |(a:ℝ)| * Real.pi ≤ ((n:ℝ)+1) * b * Real.pi := by
    rw [← abs_of_pos Real.pi_pos, ← abs_mul, eq_sub_of_add_eq' him.symm, Complex.log_im]
    apply (abs_sub _ _).trans
    rw [abs_of_pos Real.pi_pos]
    linarith [Complex.abs_arg_le_pi P, Real.pi_pos, mul_le_mul_of_nonneg_right h1 Real.pi_pos.le]
  have ha := le_of_mul_le_mul_right hπ Real.pi_pos
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at ha
  exact_mod_cast ha

/-- The upper estimate (6.14) puts the product in the half-disc around
one. Its principal logarithm is nonzero and at most twice the error. -/
lemma g0ThueSmallLog {P Λ : ℂ} {N : ℝ} (hP : P ≠ 0) (he : P - 1 = Λ)
    (hn : 4 ≤ N) (hΛ : 0 < ‖Λ‖) (h : N * ‖Λ‖^2 < 1) :
    Complex.log P ≠ 0 ∧ ‖Complex.log P‖ ≤ 2 * ‖Λ‖ := by
  constructor
  · intro h0
    have hp := Complex.exp_log hP
    rw [h0,Complex.exp_zero] at hp
    rw [← hp,sub_self] at he
    exact (norm_pos_iff.mp hΛ) he.symm
  · have hhalf : ‖Λ‖ ≤ 1/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖Λ‖)]
    have hh := Complex.norm_log_one_add_half_le_self hhalf
    rw [show 1 + Λ = P by rw [← he,add_sub_cancel]] at hh
    linarith

end ThuePrincipal

end SmaleB.Paper.Decision.HeightTools
