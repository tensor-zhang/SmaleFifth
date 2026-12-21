import SmaleB.IntegralTargets

/-!
# Heights of the two integer targets

Zhang–Xuan v3, §§3.3, 3.5, 6.1 and 7.1. Bound linear forms on each
homogeneous degree of the full cone. Precomposing with the ordered
derivations gives (3.6), then ordinary translation and the common
scale give the two real size bounds in Proposition 7.2.
-/

noncomputable section
namespace SmaleB.TargetHeights

open Filter
open ConeBasis (degree basisQ basisQ_apply)
open ConeTaylor (atLift coefficient ordinary rowEntry first second)
open RowExpansion (Key Row columns)
open IntegralTargets (scale target rowIndex columnIndex)

local notation "Exp₂" => (Fin 2 →₀ ℕ)
local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Col" k:max j:max => (Subtype (· ∈ columns k j))
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)

variable {M : Model} {P C : ℝ} {U : M.Table} {e j k t N' : ℕ}

/-- §3.3, p. 13. Allow 81 choices of pencil powers per generator. -/
def tableBound (M : Model) (P : ℝ) : ℝ := Real.exp (P + 81 * M.D)

/-- §3.5, Lemma 3.3, pp. 14–15. The denominator controls the sign of P. -/
lemma baseBounds (hu : M.tables U P) :
    0 ≤ M.height ∧ 0 ≤ P ∧ 1 ≤ Real.exp (M.height + P) ∧ 1 ≤ tableBound M P := by
  have hh : 0 ≤ M.height := Real.log_natCast_nonneg _
  obtain ⟨_, _, _, _, _, _, _, _, _, hlog, _⟩ := hu
  have hp := (Real.log_natCast_nonneg _).trans hlog
  exact ⟨hh, hp, Real.one_le_exp_iff.mpr (add_nonneg hh hp),
    Real.one_le_exp_iff.mpr (by positivity)⟩

/-- §3.5. Bound a form separately on each standard vector of degree e. -/
def OnDegree (U : M.Table) (e : ℕ) (φ : M.R →ₗ[ℚ] ℚ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v, degree U v = e → |(φ (M.standard U v) : ℝ)| ≤ C

/-- Zhang–Xuan v3, §3.3, p. 13. Read a single rational coordinate of the
cleared expansion, and use the grading only where the integer is nonzero. -/
lemma supportDegree (h : M.liftBounds P) (hu : M.tables U P) {F : M.Poly}
    (hf : F.IsHomogeneous e) {w : M.StdIndex →₀ ℤ}
    (hw : (U.den : M.R) * M.classOf F = w.sum (fun v n => (n : M.R) * M.standard U v))
    {v : M.StdIndex} (hv : v ∈ w.support) : degree U v = e := by
  apply ConeBasis.degreeQ hu h hf
  intro hz
  rw [← nsmul_eq_mul, Finsupp.sum] at hw
  have he := congrArg (fun x => (basisQ hu).repr x v) hw
  rw [map_nsmul, Finsupp.nsmul_apply, hz, smul_zero, map_sum, Finset.sum_apply',
    Finset.sum_eq_single_of_mem v hv] at he
  · rw [← zsmul_eq_mul, map_zsmul, (basisQ_apply hu v).2] at he
    simpa [Finsupp.mem_support_iff.mp hv] using he.symm
  · intro u _ hne
    rw [← zsmul_eq_mul, map_zsmul, (basisQ_apply hu u).2]
    simp [hne]

/-- §3.3, p. 13. Both pencil exponents of a low-degree index lie in 0,…,8. -/
lemma supportCard (U : M.Table) {s : Finset M.StdIndex}
    (hs : ∀ v ∈ s, degree U v ≤ 8) : s.card ≤ 81 * M.D := by
  let box := Finset.range 9 ×ˢ Finset.range 9 ×ˢ (Finset.univ : Finset (Fin M.D))
  have hsub : s ⊆ box := by
    intro v hv
    have he := hs v hv
    unfold degree at he
    simp only [box, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  refine (Finset.card_le_card hsub).trans_eq ?_
  simp only [box, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  ring

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Keep the original
integer coefficients, estimating their logarithms only on the support. -/
theorem controlledExpansion (h : M.liftBounds P) (hu : M.tables U P) {F : M.Poly}
    (hf : F.IsHomogeneous e) (he : e ≤ 8) (hc : M.controlled U P (M.classOf F)) :
    ∃ w : M.StdIndex →₀ ℤ,
      (U.den : M.R) * M.classOf F = w.sum (fun v n => (n : M.R) * M.standard U v) ∧
      (∀ v ∈ w.support, degree U v = e) ∧
      ∑ v ∈ w.support, |(w v : ℝ)| ≤ tableBound M P := by
  obtain ⟨w, hw, hl⟩ := hc
  have hd : ∀ v ∈ w.support, degree U v = e := fun _ hv => supportDegree h hu hf hw hv
  refine ⟨w, hw, hd, ?_⟩
  have hn := supportCard U (s := w.support) fun v hv => (hd v hv).le.trans he
  calc
    _ ≤ ∑ _v ∈ w.support, Real.exp P := by
      refine Finset.sum_le_sum fun v hv => (Real.log_le_iff_le_exp (abs_pos.mpr ?_)).mp (hl v)
      exact_mod_cast Finsupp.mem_support_iff.mp hv
    _ = (w.support.card : ℝ) * Real.exp P := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (81 * M.D) * Real.exp P := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hn' : (w.support.card : ℝ) ≤ 81 * M.D := by exact_mod_cast hn
      linarith only [hn', Real.add_one_le_exp (81 * M.D)]
    _ = _ := by rw [tableBound, Real.exp_add, mul_comm]

variable {φ : M.R →ₗ[ℚ] ℚ}

/-- §3.5, Lemma 3.3. Apply the form to the cleared expansion and discard
the positive integer denominator after the triangle inequality. -/
lemma OnDegree.controlled (hb : OnDegree U e φ C) (h : M.liftBounds P)
    (hu : M.tables U P) {F : M.Poly} (hf : F.IsHomogeneous e) (he : e ≤ 8)
    (hc : M.controlled U P (M.classOf F)) :
    |(φ (M.classOf F) : ℝ)| ≤ tableBound M P * C := by
  obtain ⟨w, hw, hd, hs⟩ := controlledExpansion h hu hf he hc
  have hm : (1 : ℝ) ≤ U.den := by exact_mod_cast hu.2.2.2.2.2.2.2.2.1
  rw [← nsmul_eq_mul, Finsupp.sum] at hw
  calc
    _ ≤ (U.den : ℝ) * |(φ (M.classOf F) : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) hm
    _ = |(φ (U.den • M.classOf F) : ℝ)| := by
      rw [map_nsmul, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) U.den)]
    _ ≤ ∑ v ∈ w.support, |(w v : ℝ)| * C := by
      rw [hw, map_sum, Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => ?_)
      rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb.2 v (hd v hv)) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hs hb.1

/-- §3.3, p. 13. Products of two generators have degree at most four. -/
lemma OnDegree.product {ν μ : Fin M.D}
    (hb : OnDegree U (U.degree ν + U.degree μ) φ C)
    (h : M.liftBounds P) (hu : M.tables U P) :
    |(φ (M.classOf (U.u ν) * M.classOf (U.u μ)) : ℝ)| ≤ tableBound M P * C := by
  have hn := hu.2.1 ν
  have hm := hu.2.1 μ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := id hu
  rw [← map_mul]
  exact hb.controlled h hu (hn.2.1.mul hm.2.1) (by omega) (by rw [map_mul]; exact hp ν μ)

/-- Zhang–Xuan v3, §3.3, p. 13. A degree-zero representative is constant.
Its own basis coordinate forces its index to be the index of the unit. -/
lemma degreeZero (hu : M.tables U P) {v : M.StdIndex} (hv : degree U v = 0) :
    M.standard U v = 1 := by
  obtain ⟨μ, hμ, _⟩ := RowCounts.unitIndex hu
  let u : M.StdIndex := (0, 0, μ)
  have hone : M.standard U u = 1 := by simp [u, Model.standard, hμ]
  have hf := ConeBasis.standardHomogeneous hu v
  rw [hv, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hf
  let q := (ConeBasis.standardPoly U v).coeff 0
  have he : M.standard U v = q • M.standard U u := by
    rw [hone, ← ConeBasis.classStandard, ← map_one M.classOf, ← map_smul,
      MvPolynomial.smul_eq_C_mul, mul_one, hf]
  by_cases hne : u = v
  · exact hne ▸ hone
  have hc := congrArg (fun x => (basisQ hu).repr x v) he
  rw [(basisQ_apply hu v).2, map_smul, (basisQ_apply hu u).2] at hc
  simp [hne] at hc

/-- §3.5, Lemma 3.3, pp. 14–15. Maximize the normalized evaluation on
the finite set of generators, using the unit to bound it below. -/
lemma maxGenerator (h : M.liftBounds P) (hu : M.tables U P) :
    ∃ (μ : Fin M.D) (C : ℝ), 1 ≤ C ∧
      (∀ ν, |(atLift h (M.classOf (U.u ν)) : ℝ)| ≤ C * Real.exp (M.height + P) ^ U.degree ν) ∧
      |(atLift h (M.classOf (U.u μ)) : ℝ)| = C * Real.exp (M.height + P) ^ U.degree μ := by
  let f := fun ν => |(atLift h (M.classOf (U.u ν)) : ℝ)| / Real.exp (M.height + P) ^ U.degree ν
  obtain ⟨u, hu₁, hu₀⟩ := RowCounts.unitIndex hu
  obtain ⟨μ, _, hmax⟩ := Finset.exists_max_image Finset.univ f ⟨u, Finset.mem_univ _⟩
  refine ⟨μ, f μ, ?_, fun ν => (div_le_iff₀ (by positivity)).mp (hmax ν (Finset.mem_univ _)), ?_⟩
  · simpa [f, hu₁, hu₀] using hmax u (Finset.mem_univ _)
  · exact (div_mul_cancel₀ _ (by positivity)).symm

/-- §3.5, (3.6). The two pencil powers use the projected lift bounds. -/
lemma evalFromGenerators (h : M.liftBounds P) (hc : 0 ≤ C)
    (hg : ∀ ν, |(atLift h (M.classOf (U.u ν)) : ℝ)| ≤ C * Real.exp (M.height + P) ^ U.degree ν)
    (e : ℕ) : OnDegree U e (atLift h).toLinearMap (C * Real.exp (M.height + P) ^ e) := by
  refine ⟨by positivity, fun v hv => ?_⟩
  subst e
  simp only [Model.standard, AlgHom.toLinearMap_apply, map_mul, map_pow, ConeTaylor.atPencil,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.2.2.2.2.2 _) _)
    (pow_le_pow_left₀ (abs_nonneg _) (h.2.2.2.2.2 _) _) (by positivity) (by positivity))
    (hg _) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [degree, pow_add, pow_add]
  ring

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Apply the product table to
a maximizing square. Cancel its positive normalized value and degree factor. -/
theorem evalBound (h : M.liftBounds P) (hu : M.tables U P) (e : ℕ) :
    OnDegree U e (atLift h).toLinearMap (tableBound M P * Real.exp (M.height + P) ^ e) := by
  obtain ⟨μ, c, hc, hg, hm⟩ := maxGenerator h hu
  have hc' := zero_lt_one.trans_le hc
  have hs := (evalFromGenerators h hc'.le hg (U.degree μ + U.degree μ)).product h hu
  rw [AlgHom.toLinearMap_apply, map_mul, Rat.cast_mul, abs_mul, hm, pow_add] at hs
  have hcb : c ≤ tableBound M P := by
    apply le_of_mul_le_mul_right _ (show 0 < c * (Real.exp (M.height + P) ^ U.degree μ *
      Real.exp (M.height + P) ^ U.degree μ) by positivity)
    convert hs using 1
    ring
  exact evalFromGenerators h (hc'.le.trans hcb)
    (fun ν => (hg ν).trans (mul_le_mul_of_nonneg_right hcb (by positivity))) e

/-- §3.3, p. 13. Pencil multiplication shifts the first two slots of a standard. -/
lemma shiftStandard (U : M.Table) (a b : ℕ) (v : M.StdIndex) :
    let w : M.StdIndex := (a + v.1, b + v.2.1, v.2.2)
    M.pencil 0 ^ a * M.pencil 1 ^ b * M.standard U v = M.standard U w ∧
      degree U w = a + b + degree U v := by
  simp only [Model.standard, degree, pow_add]
  constructor <;> ring

/-- §3.5. Precomposition by a pencil monomial costs only its degree. -/
lemma OnDegree.pencil {a b : ℕ} (hb : OnDegree U (a + b + e) φ C) :
    OnDegree U e (φ.comp (LinearMap.mulLeft ℚ (M.pencil 0 ^ a * M.pencil 1 ^ b))) C := by
  refine ⟨hb.1, fun v hv => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, (shiftStandard U a b v).1]
  exact hb.2 _ ((shiftStandard U a b v).2.trans (by rw [hv]))

/-- §3.5, Lemma 3.3. Shift away the pencil before using the product table. -/
lemma OnDegree.generator {ν : Fin M.D} (hb : OnDegree U (e + U.degree ν) φ C)
    (h : M.liftBounds P) (hu : M.tables U P) :
    OnDegree U e (φ.comp (LinearMap.mulLeft ℚ (M.classOf (U.u ν)))) (tableBound M P * C) := by
  refine ⟨mul_nonneg (Real.exp_pos _).le hb.1, fun v hv => ?_⟩
  rw [← hv, degree, add_assoc] at hb
  have hp := hb.pencil.product h hu
  rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, Model.standard, mul_comm,
    mul_assoc _ (M.classOf (U.u v.2.2))]
  exact hp

/-- §3.5, Lemma 3.3. The generator derivative lifts in degree at most eight. -/
lemma generatorDerivative (h : M.liftBounds P) (hu : M.tables U P) (i : Fin 2)
    (a b : ℕ) (ν : Fin M.D) (hb : OnDegree U (a + b + U.degree ν + 6) φ C) :
    |(φ (M.pencil 0 ^ a * M.pencil 1 ^ b * U.diff i (M.classOf (U.u ν))) : ℝ)| ≤
      tableBound M P * C := by
  have hn := hu.2.1 ν
  obtain ⟨_, _, _, _, _, _, _, shift, _, _, _, _, _, hd⟩ := id hu
  obtain ⟨F, hf, he⟩ := shift i _ _ hn.2.1
  have hc := hd i ν
  rw [he] at hc ⊢
  rw [add_assoc] at hb
  exact hb.pencil.controlled h hu hf (by omega) hc

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. One substitution
accounts for multiplication by the generator, the other for W. -/
lemma pencilTerm (h : M.liftBounds P) (hu : M.tables U P) (a b : ℕ) (ν : Fin M.D)
    (hb : OnDegree U (a + b + 7 + U.degree ν) φ C) :
    |(φ (M.pencil 0 ^ a * M.pencil 1 ^ b * M.classOf U.W * M.classOf (U.u ν)) : ℝ)| ≤
      tableBound M P ^ 2 * C := by
  obtain ⟨_, _, _, _, hw, _, _, _, _, _, hc, _⟩ := id hu
  rw [add_assoc] at hb
  have he := (hb.pencil.generator h hu).controlled h hu hw (by decide) hc
  rw [sq, mul_assoc (tableBound M P), mul_assoc _ (M.classOf U.W),
    mul_comm (M.classOf U.W)]
  exact he

/-- §3.5, Lemma 3.3. Differentiate a pencil power. In the diagonal case
move the remaining power into the corresponding pencil exponent. -/
lemma powerDerivative (h : M.liftBounds P) (hu : M.tables U P) (i l : Fin 2)
    (a b n : ℕ) (ν : Fin M.D) (hb : OnDegree U (a + b + n + U.degree ν + 6) φ C) :
    |(φ (M.pencil 0 ^ a * M.pencil 1 ^ b * U.diff i (M.pencil l ^ n) *
      M.classOf (U.u ν)) : ℝ)| ≤ (n : ℝ) * tableBound M P ^ 2 * C := by
  cases n with
  | zero => simp
  | succ r =>
    have hC := hb.1
    rw [Derivation.leibniz_pow, hu.2.2.2.2.2.2.1]
    split
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one]
      have he : M.pencil 0 ^ a * M.pencil 1 ^ b *
          ((↑(r + 1) : M.R) * (M.pencil l ^ r * M.classOf U.W)) * M.classOf (U.u ν) =
          (r + 1) • (M.pencil 0 ^ a * M.pencil 1 ^ b * M.pencil l ^ r *
            M.classOf U.W * M.classOf (U.u ν)) := by
        rw [nsmul_eq_mul]
        ring
      rw [he, map_nsmul, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r+1)), mul_assoc _ (tableBound M P ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · rw [show M.pencil 0 ^ a * M.pencil 1 ^ b * M.pencil 0 ^ r =
          M.pencil 0 ^ (a + r) * M.pencil 1 ^ b by rw [pow_add]; ring]
        exact pencilTerm h hu _ _ _ (by convert hb using 1; omega)
      · rw [mul_assoc (M.pencil 0 ^ a), ← pow_add]
        exact pencilTerm h hu _ _ _ (by convert hb using 1; omega)
    · simp only [smul_zero, mul_zero, zero_mul, map_zero, Rat.cast_zero, abs_zero]
      positivity

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Bound the three Leibniz
terms at a single upper degree R, charging at most (R+1)B² per step. -/
theorem OnDegree.derivative {R : ℕ} (hb : OnDegree U (e + 6) φ C)
    (h : M.liftBounds P) (hu : M.tables U P) (i : Fin 2) (hr : e ≤ R) :
    OnDegree U e (φ.comp (U.diff i).toLinearMap)
      (((R : ℝ) + 1) * tableBound M P ^ 2 * C) := by
  have hc := hb.1
  refine ⟨by positivity, fun ⟨a, b, ν⟩ hv => ?_⟩
  change a + b + U.degree ν = e at hv
  subst e
  have h₁ := generatorDerivative h hu i a b ν hb
  have h₂ := powerDerivative h hu i 1 a 0 b ν (φ := φ) (C := C) (by simpa using hb)
  have h₃ := powerDerivative h hu i 0 0 b a ν (φ := φ) (C := C) (by
    rw [zero_add, add_comm b]; exact hb)
  rw [pow_zero, mul_one] at h₂
  rw [pow_zero, one_mul] at h₃
  change |(φ (U.diff i (M.pencil 0 ^ a * M.pencil 1 ^ b * M.classOf (U.u ν))) : ℝ)| ≤ _
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_comm (M.classOf (U.u ν)), add_mul, map_add, map_add,
    Rat.cast_add, Rat.cast_add]
  refine (abs_add_le _ _).trans
    ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans ?_)
  have hB := (baseBounds hu).2.2.2
  have hB' : tableBound M P ≤ tableBound M P ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hB) hB
  have hab : (a : ℝ) + b ≤ R := by exact_mod_cast (show a + b ≤ R by omega)
  linarith only [mul_le_mul_of_nonneg_right hB' hc,
    mul_le_mul_of_nonneg_right hab (show 0 ≤ tableBound M P ^ 2 * C by positivity)]

/-- §3.5, Lemma 3.3. Precompose at the same degree ceiling throughout the block. -/
lemma OnDegree.iterate {R n : ℕ} (hb : OnDegree U (e + 6 * n) φ C)
    (h : M.liftBounds P) (hu : M.tables U P) (i : Fin 2) (hr : e + 6 * n ≤ R) :
    OnDegree U e (φ.comp ((U.diff i).toLinearMap ^ n))
      ((((R : ℝ) + 1) * tableBound M P ^ 2) ^ n * C) := by
  induction n generalizing e with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact hb
  | succ n ih =>
    rw [show e + 6 * (n + 1) = e + 6 + 6 * n by omega] at hb hr
    have hi := (ih hb hr).derivative h hu i (show e ≤ R by omega)
    rw [pow_succ, pow_succ' (((R : ℝ) + 1) * tableBound M P ^ 2), mul_assoc]
    exact hi

/-- Zhang–Xuan v3, §3.5, (3.5), pp. 14–15. Precompose evaluation with
the direction-zero block first, keeping direction one next to the input. -/
lemma orderedBound (h : M.liftBounds P) (hu : M.tables U P) {r s : ℕ} (hrs : r + s ≤ j)
    (v : M.StdIndex) :
    let R := degree U v + 6 * j
    |(atLift h ((U.diff 0)^[r] ((U.diff 1)^[s] (M.standard U v))) : ℝ)| ≤
      (((R : ℝ) + 1) * tableBound M P ^ 2) ^ j *
        (tableBound M P * Real.exp (M.height + P) ^ R) := by
  intro R
  let Q := ((R : ℝ) + 1) * tableBound M P ^ 2
  have hr : degree U v + 6 * s + 6 * r ≤ R := by unfold R; omega
  have h₀ := (evalBound h hu _).iterate h hu 0 hr
  have h₁ := h₀.iterate h hu 1 (show degree U v + 6 * s ≤ R by omega)
  have he := h₁.2 v rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    Module.End.pow_apply, Module.End.pow_apply, ← mul_assoc, ← pow_add] at he
  obtain ⟨_, _, hA, hB⟩ := baseBounds hu
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hB)
  have hB' := zero_le_one.trans hB
  refine he.trans (mul_le_mul (pow_le_pow_right₀ hQ (by omega : s + r ≤ j))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hr) hB') (by positivity) ?_)
  exact pow_nonneg (zero_le_one.trans hQ) _

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, (3.6), p. 15. Discard the factorial
divisor and group the powers of the evaluation and substitution bounds. -/
lemma coefficientBound (h : M.liftBounds P) (hu : M.tables U P) {η : Exp₂}
    (hη : η.degree ≤ j) (v : M.StdIndex) :
    let R := degree U v + 6 * j
    |(coefficient h U η (M.standard U v) : ℝ)| ≤
      Real.exp ((R : ℝ) * (M.height + P) + (2 * (j : ℝ) + 1) * (P + 81 * M.D) +
        j * Real.log ((R : ℝ) + 2)) := by
  intro R
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hη
  have ho := orderedBound h hu hη v
  rw [ConeTaylor.coefficientFormula, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, abs_div]
  have hd : (1 : ℝ) ≤ |((η 0).factorial : ℝ) * (η 1).factorial| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos _)
      (by exact_mod_cast Nat.factorial_pos _)
  refine (div_le_self (abs_nonneg _) hd).trans (ho.trans ?_)
  have hpow : Real.exp ((2 * (j : ℝ) + 1) * (P + 81 * M.D)) =
      tableBound M P ^ (2 * j + 1) := by
    rw [tableBound, ← Real.exp_nat_mul]
    push_cast
    rfl
  rw [Real.exp_add _ (j * Real.log _), Real.exp_add ((R : ℝ) * _) _, Real.exp_nat_mul,
    hpow, Real.exp_nat_mul, Real.exp_log (by positivity),
    pow_succ (tableBound M P) (2 * j), pow_mul]
  have hB : 0 ≤ tableBound M P := (Real.exp_pos _).le
  calc
    _ ≤ (((R : ℝ) + 2) * tableBound M P ^ 2) ^ j *
          (tableBound M P * Real.exp (M.height + P) ^ R) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by unfold R; linarith) (sq_nonneg _)) _
    _ = _ := by rw [mul_pow]; ring

local notation "costP" c:max a:max => (((PointOnCurve.size c : ℝ) + 2) ^ (a : ℕ))
local notation "budget" c:max a:max => (costP c (max a 4))

variable {c : PointOnCurve} {a : ℕ}

/-- §3.5, Lemma 3.3, p. 15. Enlarge the dense input exponent only to
max(a,4), using the degree bound from validity for the number of generators. -/
lemma denseCost (hv : M.Valid c a) :
    1 ≤ budget c a ∧ 0 ≤ costP c a ∧ costP c a ≤ budget c a ∧
    (M.D : ℝ) ≤ budget c a ∧ costP c a + 81 * M.D ≤ 82 * budget c a := by
  have hx : 1 ≤ (c.size : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) c.size]
  have hp := pow_le_pow_right₀ hx (le_max_left a 4)
  have hd : (M.D : ℝ) ≤ costP c 4 := by exact_mod_cast (RowCounts.modelDegree hv).1
  have hd' := hd.trans (pow_le_pow_right₀ hx (le_max_right a 4))
  exact ⟨one_le_pow₀ hx, by positivity, hp, hd', by linarith only [hp, hd']⟩

/-- §3.5, (3.6). For positive combined degree the constant table cost
fits in three copies per unit, giving 6 + 3·82 ≤ 256. -/
lemma exponentBound (hv : M.Valid c a) (he : 1 ≤ e + j) :
    ((e : ℝ) + 6 * j) * costP c a + (2 * (j : ℝ) + 1) * (costP c a + 81 * M.D) ≤
      256 * ((e : ℝ) + j) * budget c a := by
  obtain ⟨hs, _, hp, _, hb⟩ := denseCost hv
  have hr : (e : ℝ) + 6 * j ≤ 6 * ((e : ℝ) + j) := by
    exact_mod_cast (show e + 6 * j ≤ 6 * (e + j) by omega)
  have hj : 2 * (j : ℝ) + 1 ≤ 3 * ((e : ℝ) + j) := by
    exact_mod_cast (show 2 * j + 1 ≤ 3 * (e + j) by omega)
  refine (add_le_add (mul_le_mul hr hp (by positivity) (by positivity))
    (mul_le_mul hj hb (by positivity) (by positivity))).trans ?_
  linarith only [show 0 ≤ ((e : ℝ) + j) * budget c a by positivity]

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, (3.6), p. 15. The polynomial is
256(s+2)^max(a,4) and the logarithmic coefficient is one. At e+j = 0
evaluate the unit directly so the bound is exactly one. -/
theorem coefficientHeight (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) {η : Exp₂} (hη : η.degree ≤ j) (v : M.StdIndex) :
    let d := degree U v
    |(coefficient h U η (M.standard U v) : ℝ)| ≤
      Real.exp (((d : ℝ) + 6 * j) * M.height + 256 * ((d : ℝ) + j) * budget c a +
        j * Real.log ((d : ℝ) + 6 * j + 2)) := by
  intro d
  by_cases he : 1 ≤ d + j
  · refine (coefficientBound h hu hη v).trans (Real.exp_le_exp.mpr ?_)
    change (↑(d + 6 * j) : ℝ) * _ + _ + _ ≤ _
    push_cast
    linarith only [exponentBound hv he]
  · have hd : degree U v = 0 := show d = 0 by omega
    have hj : j = 0 := by omega
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hη
    have h₀ : η 0 = 0 := by omega
    have h₁ : η 1 = 0 := by omega
    simp [ConeTaylor.coefficientFormula, h₀, h₁, degreeZero hu hd, d, hd, hj]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Shift the standard
index before taking the coefficient, so all derivatives see the prefactor. -/
lemma prefactorHeight (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) {η : Exp₂} (hη : η.degree ≤ j) (q : ℕ) (v : M.StdIndex) :
    let d := q + degree U v
    |(coefficient h U η (M.pencil 0 ^ q * M.standard U v) : ℝ)| ≤
      Real.exp (((d : ℝ) + 6 * j) * M.height + 256 * ((d : ℝ) + j) * budget c a +
        j * Real.log ((d : ℝ) + 6 * j + 2)) := by
  obtain ⟨he, hd⟩ := shiftStandard U q 0 v
  rw [pow_zero, mul_one] at he
  rw [add_zero] at hd
  rw [he]
  simpa only [hd] using coefficientHeight hv h hu hη (q + v.1, 0 + v.2.1, v.2.2)

/-- §7.1, Proposition 7.2, p. 27. Ordinary translation costs at most one
extra logarithmic unit per input variable, including constant monomials. -/
lemma kernelHeight {f : ℕ} {y : Fin f → ℤ} {K : ℝ} (hk : 0 ≤ K)
    (hy : ∀ i, Real.log (max 1 |(y i : ℝ)|) ≤ K) (I α : Fin f →₀ ℕ) :
    |(ResponseLift.kernel y I α : ℝ)| ≤ Real.exp ((I.degree : ℝ) * (K + 1)) := by
  have hcoord (i) : |(y i : ℝ)| ≤ Real.exp K :=
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (hy i))
  refine (ResponseLift.kernelBound (Real.exp_pos _).le hcoord I α).trans ?_
  rw [Real.exp_nat_mul, Real.exp_add]
  apply pow_le_pow_left₀ (by positivity)
  have htwo : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  linarith only [Real.one_le_exp_iff.mpr hk,
    mul_le_mul_of_nonneg_left htwo (Real.exp_pos K).le]

/-- Zhang–Xuan v3, §6.1, p. 22. Retain the sharp digit bound h/k+1
when passing from the label supremum to a single coordinate. -/
lemma labelHeight {z : Idx k → ℤ}
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1) (i : Idx k) :
    Real.log (max 1 |(z i : ℝ)|) ≤ M.height / k + 1 := by
  refine (Real.log_le_log (by positivity) (max_le_max le_rfl ?_)).trans hz
  rw [Probe.labelSize, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
  exact Finset.le_sup (f := fun l => (z l).natAbs) (Finset.mem_univ i)

variable {z : Idx k → ℤ}

/-- Zhang–Xuan v3, §§6.1, 7.1, pp. 22, 27. Apply the translation estimate
separately to the label and to the two integers from (3.4). -/
lemma ordinaryHeight (hu : M.tables U P) (hb : M.bezout P)
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1)
    (I : Idx k →₀ ℕ) (β : Exp₂) (δ : Col k j) :
    |(ordinary z M.b I β δ : ℝ)| ≤ Real.exp ((I.degree : ℝ) * (M.height / k + 2) +
      (β.degree : ℝ) * (100 * M.height + P + 1)) := by
  obtain ⟨hh, hp, _⟩ := baseBounds hu
  have h₁ := kernelHeight (by positivity) (labelHeight hz) I δ.val.1
  have h₂ := kernelHeight (by positivity) hb.2.2.2 β δ.val.2.1
  rw [show M.height / k + 1 + 1 = M.height / k + 2 by ring] at h₁
  rw [ordinary, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast, abs_mul, Real.exp_add]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

/-- Zhang–Xuan v3, §7, (7.1), p. 25. Charge the prefactor to the cone
degree and divide only the digit contribution by k. -/
def rowWeight (U : M.Table) (q : ℕ) (u : Key M k) : ℝ :=
  (u.1.degree : ℝ) / k + 110 * u.2.1.degree + ↑(q + degree U u.2.2)

/-- §7.1, p. 26. Convert the cutoff in hundredths to a real weight
by division by 100k before adding the prefactor. -/
lemma listWeight (hk : 1 ≤ k) {n : ℕ} {u : Key M k}
    (hu : u ∈ RowExpansion.costKeys U k (n * t)) (q : ℕ) :
    rowWeight U q u ≤ (n : ℝ) / 100 * t + q := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have he := (RowExpansion.memCostKeys hk).mp hu
  unfold RowExpansion.cost at he
  have hcast := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast at hcast
  have hdiv := (div_le_div_of_nonneg_right hcast (show (0 : ℝ) ≤ 100 * k by positivity))
  rw [rowWeight, Nat.cast_add]
  field_simp at hdiv ⊢
  linarith only [hdiv]

/-- §7.1, p. 27. The larger list bounds each of the three nonnegative costs. -/
lemma rowRanges (hk : 1 ≤ k) {u : Key M k} (hw : rowWeight U 0 u ≤ 220 * (t : ℝ))
    {q : ℕ} (hq : q ≤ 100 * t) :
    (u.1.degree : ℝ) ≤ 220 * k * t ∧ (u.2.1.degree : ℝ) ≤ 2 * t ∧
      (↑(q + degree U u.2.2) : ℝ) ≤ 320 * t := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq' : (q : ℝ) ≤ 100 * t := by exact_mod_cast hq
  rw [rowWeight, zero_add] at hw
  have hI : 0 ≤ (u.1.degree : ℝ) / k := by positivity
  have hβ := Nat.cast_nonneg (α := ℝ) u.2.1.degree
  have hd := Nat.cast_nonneg (α := ℝ) (degree U u.2.2)
  refine ⟨?_, by linarith only [hw, hI, hd], ?_⟩
  · have hi : (u.1.degree : ℝ) / k ≤ 220 * t := by linarith only [hw, hβ, hd]
    rw [mul_right_comm]
    exact (div_le_iff₀ hk').mp hi
  · rw [Nat.cast_add]
    linarith only [hw, hI, hβ, hq']

/-- §7.1, p. 26. Use the two natural divisions defining j₀, also for small t. -/
lemma targetOrder (t : ℕ) : ord₀ t ≤ t ∧ 10 ^ 12 * (ord₀ t) ≤ t := by
  have hj := Nat.div_le_self (t / 10 ^ 12) 2
  refine ⟨hj.trans (Nat.div_le_self _ _), (Nat.mul_le_mul_left _ hj).trans ?_⟩
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

/-- §7.1, Proposition 7.2. Split off log 326 from the degree allowance. -/
lemma degreeLog (he : (e : ℝ) ≤ 320 * t) :
    (e : ℝ) + (ord₀ t : ℕ) ≤ 321 * t ∧
    Real.log ((e : ℝ) + 6 * (ord₀ t : ℕ) + 2) ≤ 325 + Real.log ((t : ℝ) + 2) := by
  have hj : ((ord₀ t : ℕ) : ℝ) ≤ t := Nat.cast_le.mpr (targetOrder t).1
  refine ⟨by linarith only [he, hj], ?_⟩
  have hb : (e : ℝ) + 6 * (ord₀ t : ℕ) + 2 ≤ 326 * ((t : ℝ) + 2) := by
    linarith only [he, hj]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 326)]

/-- §7.1, p. 27. Uniform cost for the rows and the common scale.
Only k and the dense model exponent a enter the polynomial. -/
def rowError (c : PointOnCurve) (a k t : ℕ) : ℝ :=
  (440 * (k : ℝ) + 83000) * t * budget c a + 2 * t * Real.log ((t : ℝ) + 2)

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, p. 27. Budget for both
translations, (3.6) and (7.2) using the same order and input size. -/
lemma errorBound (hv : M.Valid c a) (hk : 1 ≤ k) {u : Key M k}
    (hw : rowWeight U 0 u ≤ 220 * (t : ℝ)) {q : ℕ} (hq : q ≤ 100 * t) :
    let d := q + degree U u.2.2
    let j₀ : ℕ := ord₀ t
    2 * (u.1.degree : ℝ) + u.2.1.degree * (costP c a + 1) +
      256 * ((d : ℝ) + j₀) * budget c a + j₀ * Real.log ((d : ℝ) + 6 * j₀ + 2) +
      t * (costP c a + Real.log ((t : ℝ) + 2)) ≤ rowError c a k t := by
  intro d j₀
  obtain ⟨hs, _, hp, _⟩ := denseCost hv
  obtain ⟨hi, hb, hd⟩ := rowRanges hk hw hq
  obtain ⟨hdj, hlog⟩ := degreeLog hd
  have hj : (j₀ : ℝ) ≤ t := Nat.cast_le.mpr (targetOrder t).1
  have hl : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have h₁ := hi.trans (le_mul_of_one_le_right (by positivity) hs)
  have h₂ := mul_le_mul hb (show costP c a + 1 ≤ 2 * budget c a by linarith only [hp, hs])
    (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hdj (zero_le_one.trans hs)
  have h₄ := (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j₀)).trans
    (mul_le_mul_of_nonneg_right hj (by positivity))
  have h₅ := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg t)
  have h₆ := le_mul_of_one_le_right (Nat.cast_nonneg t) hs
  unfold j₀ at h₄
  unfold rowError d j₀
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, Nat.cast_nonneg (α := ℝ) t]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, p. 27. Multiply the estimates
for L₀, ordinary translation and the prefactored jet. The allowance 110
for each Bézout variable dominates the coefficient 100 from (3.4). -/
theorem rowHeight (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) (hk : 1 ≤ k)
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1) {u : Key M k}
    (hw : rowWeight U 0 u ≤ 220 * (t : ℝ)) {q : ℕ} (hq : q ≤ 100 * t)
    (δ : Col k (ord₀ t)) :
    |(((scale U (ord₀ t) : ℚ) * rowEntry h U (M.pencil 0 ^ q) z u δ : ℚ) : ℝ)| ≤
      Real.exp ((rowWeight U q u + 6 * (ord₀ t : ℕ)) * M.height + rowError c a k t) := by
  have hη : δ.val.2.2.degree ≤ ord₀ t :=
    (Nat.le_add_left _ _).trans (RowExpansion.memColumns.mp δ.property)
  have ho := ordinaryHeight hu hv.integral hz u.1 u.2.1 δ
  have hc := prefactorHeight hv h hu hη q u.2.2
  obtain ⟨hs, hl⟩ := IntegralTargets.targetScale hu t
  have hs' : (0 : ℝ) < scale U (ord₀ t) := Nat.cast_pos.mpr hs
  have hL := (Real.log_le_iff_le_exp hs').mp hl
  rw [rowEntry, Rat.cast_mul, Rat.cast_natCast, Rat.cast_mul, abs_mul,
    abs_of_pos hs', abs_mul]
  refine (mul_le_mul hL (mul_le_mul ho hc (abs_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, rowWeight, div_eq_mul_inv,
    div_eq_mul_inv]
  have he := errorBound hv hk hw hq
  dsimp only at he
  linarith only [he, mul_nonneg (Nat.cast_nonneg u.2.1.degree) (baseBounds hu).1]

/-- §7.1, Proposition 7.2. Absorb the common error at the growth threshold
10⁸(k+1), multiplying by t without assuming that it is positive. -/
lemma absorbError {h : ℝ} (hg : 10 ^ 8 * ((k : ℝ) + 1) * budget c a *
    (1 + Real.log ((t : ℝ) + 2)) < h) : rowError c a k t ≤ (t : ℝ) * h / 1000 := by
  let S := budget c a
  let L := Real.log ((t : ℝ) + 2)
  have hs : 1 ≤ S := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) c.size])
  have hl : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hsl : S ≤ S * (1 + L) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hls : L ≤ S * (1 + L) :=
    (show L ≤ 1 + L by linarith).trans (le_mul_of_one_le_left (by positivity) hs)
  have hk : 440 * (k : ℝ) + 83002 ≤ 100000 * (k + 1 : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : (440 * (k : ℝ) + 83000) * S + 2 * L ≤ h / 1000 := by
    change 10 ^ 8 * ((k : ℝ) + 1) * S * (1 + L) < h at hg
    linarith only [hg, hls, mul_le_mul_of_nonneg_left hsl
      (show 0 ≤ 440 * (k : ℝ) + 83000 by positivity),
      mul_le_mul_of_nonneg_right hk (show 0 ≤ S * (1 + L) by positivity)]
  unfold rowError
  unfold S L at he
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)]

/-- §7.1, Proposition 7.2, p. 27. The derivative loss and the error
together use at most one hundredth of t·h. -/
lemma margins {h E : ℝ} (hh : 0 ≤ h) (he : E ≤ (t : ℝ) * h / 1000) :
    (9997 / 100 * (t : ℝ) + 6 * (ord₀ t : ℕ)) * h + E ≤ 9998 / 100 * t * h ∧
    (320 * (t : ℝ) + 6 * (ord₀ t : ℕ)) * h + E ≤ 400 * t * h := by
  have hj : 10 ^ 12 * ((ord₀ t : ℕ) : ℝ) ≤ t := by exact_mod_cast (targetOrder t).2
  have hd := mul_le_mul_of_nonneg_right hj hh
  have ht := mul_nonneg (Nat.cast_nonneg t) hh
  constructor <;> linarith only [he, hd, ht]

/-- Zhang–Xuan v3, §7.1, p. 27. The first list has cutoff 99.97t,
and both other lists give zero in the first target. -/
lemma firstHeight (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) (hk : 1 ≤ k)
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1)
    (he : rowError c a k t ≤ (t : ℝ) * M.height / 1000)
    (r : Row U k t N') (δ : Col k (ord₀ t)) :
    |(((scale U (ord₀ t) : ℚ) * first h U z t N' r δ : ℚ) : ℝ)| ≤
      Real.exp (9998 / 100 * t * M.height) := by
  cases r with
  | inl u =>
    have hh := (baseBounds hu).1
    have hw : rowWeight U 0 u.val ≤ 9997 / 100 * (t : ℝ) := by
      simpa only [Nat.cast_ofNat, Nat.cast_zero, add_zero] using listWeight hk u.property 0
    have hw' : rowWeight U 0 u.val ≤ 220 * (t : ℝ) := by
      linarith only [hw, Nat.cast_nonneg (α := ℝ) t]
    have hb := rowHeight hv h hu hk hz hw' (Nat.zero_le _) δ
    rw [pow_zero] at hb
    exact hb.trans (Real.exp_le_exp.mpr ((add_le_add_left
      (mul_le_mul_of_nonneg_right (add_le_add_left hw _) hh) _).trans (margins hh he).1))
  | inr _ => simp [first, (Real.exp_pos _).le]

/-- Zhang–Xuan v3, §7.1, p. 27. Add the 100t prefactor to the second
list's 220t allowance. Only this list contributes to the second target. -/
lemma secondHeight (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) (hk : 1 ≤ k)
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1)
    (he : rowError c a k t ≤ (t : ℝ) * M.height / 1000)
    (r : Row U k t N') (δ : Col k (ord₀ t)) :
    |(((scale U (ord₀ t) : ℚ) * second h U z t N' r δ : ℚ) : ℝ)| ≤
      Real.exp (400 * t * M.height) := by
  rcases r with _ | u | _
  · simp [second, (Real.exp_pos _).le]
  · have hh := (baseBounds hu).1
    have hw : rowWeight U 0 u.val ≤ 220 * (t : ℝ) := by
      linarith only [listWeight hk u.property 0]
    have hq : rowWeight U (100 * t) u.val ≤ 320 * (t : ℝ) := by
      have hq' := listWeight hk u.property (100 * t)
      push_cast at hq'
      linarith only [hq']
    refine (rowHeight hv h hu hk hz hw le_rfl δ).trans (Real.exp_le_exp.mpr ?_)
    linarith only [(margins hh he).2, mul_le_mul_of_nonneg_right hq hh]
  · simp [second, (Real.exp_pos _).le]

/-- §7.1, Proposition 7.2. Take the finite supremum of the natural
absolute values before applying the real logarithm. -/
lemma logSize {r d : ℕ} {V : Matrix (Fin r) (Fin d) ℤ} {b : ℝ}
    (hp : 0 < Probe.size V) (hv : ∀ i l, |(V i l : ℝ)| ≤ Real.exp b) :
    Real.log (Probe.size V) ≤ b := by
  apply (Real.log_le_iff_le_exp hp).mpr
  rw [Probe.size, ← Nat.le_floor_iff (Real.exp_pos _).le]
  refine Finset.sup_le fun p _ => ?_
  rw [Nat.le_floor_iff (Real.exp_pos _).le, Nat.cast_natAbs, Int.cast_abs]
  exact hv p.1 p.2

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Re-embed both
numerators at the same indices using (7.2). Positivity follows from
the rank and content argument for these very matrices. -/
theorem targetSizes (hv : M.Valid c a) (h : M.liftBounds (costP c a))
    (hu : M.tables U (costP c a)) (hk : 1 ≤ k)
    (hz : Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1)
    (hg : 10 ^ 8 * ((k : ℝ) + 1) * budget c a *
      (1 + Real.log ((t : ℝ) + 2)) < M.height) (N' : ℕ) :
    let A := target h U z t N'
    Real.log (Probe.size A.S₁) ≤ (9998 / 100 : ℝ) * t * M.height ∧
    Real.log (Probe.size A.S₂) ≤ 400 * t * M.height := by
  intro A
  have he := absorbError hg
  have hentry := IntegralTargets.targetEntries h hu z t N'
  obtain ⟨hp₁, hp₂, _⟩ := IntegralTargets.targetDivisor h hu hk z t N'
  refine ⟨logSize hp₁ fun i l => ?_, logSize hp₂ fun i l => ?_⟩
  · have hb := firstHeight hv h hu hk hz he (rowIndex U k t N' i) (columnIndex k t l)
    rw [← (hentry i l).1, Rat.cast_intCast] at hb
    exact hb
  · have hb := secondHeight hv h hu hk hz he (rowIndex U k t N' i) (columnIndex k t l)
    rw [← (hentry i l).2.1, Rat.cast_intCast] at hb
    exact hb

/-- Zhang–Xuan v3, §6.1, p. 22 and §7.1, Proposition 7.2, pp. 26–27.
Intersect the validity, digit and growth tails once, using the same label
for every auxiliary comparison and both target sizes. The starting index
depends only on the sequences, a and the profile, uniformly in the table,
N' and the primes. -/
theorem eventuallyTargets (π : Profile) (c : ℕ → PointOnCurve) (M : ℕ → Model) (a : ℕ)
    (hv : ∀ᶠ i in atTop, (M i).Valid (c i) a) (hg : Outgrows c M) :
    let b := a + 2 + Nat.clog 2 (3 * π.k + 10000)
    ∀ᶠ i in atTop,
      let m := M i
      ∃ z : Idx π.k → ℤ,
        (fun j => MvPolynomial.eval z (DigitLabel.input π.k j)) =
          ![m.X 0, m.X 1, m.X 2, m.X 3, 0, 0, 0] ∧
        (∀ j, MvPolynomial.eval z (DigitLabel.equation m π.k j) = 0) ∧
        Real.log (max 1 (Probe.labelSize z)) ≤ m.height / π.k + 1 ∧
        Probe.labelSize z ≤ Real.exp (2 * H m / π.k) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ∃ z' : Idx π.k → ℤ,
          (∀ j, MvPolynomial.eval z' (DigitLabel.equation m π.k j) = 0) ∧
          (∀ j, z' j ≡ z j [ZMOD (ℓ : ℤ) ^ 2]) ∧
          Real.log (max 1 (Probe.labelSize z')) ≤ costP (c i) b * (1 + Real.log ℓ)) ∧
        ∀ (h : m.liftBounds (costP (c i) a)) (U : m.Table), m.tables U (costP (c i) a) →
          ∀ N' : ℕ, let A := target h U z (T m) N'
                    Real.log (Probe.size A.S₁) ≤ (9998 / 100 : ℝ) * T m * m.height ∧
                    Real.log (Probe.size A.S₂) ≤ 400 * T m * m.height := by
  intro b
  filter_upwards [hv, DigitLabel.eventuallyLabels π c M a hv hg,
    RowCounts.eventuallySmall hg (10 ^ 8 * (π.k + 1)) (max a 4)] with i hi hz hs
  intro m
  obtain ⟨d, _, _, hX, hQ, hlog, hsize, haux⟩ := hz
  refine ⟨_, hX, hQ, hlog, hsize, ?_, ?_⟩
  · intro ℓ hℓ
    obtain ⟨z', hQ', hmod, hl⟩ := haux ℓ hℓ
    refine ⟨z', hQ', hmod, ?_⟩
    push_cast at hl
    exact hl
  · intro h U hu N'
    have hk : 1 ≤ π.k := (by decide : 1 ≤ 10 ^ 8).trans π.klarge.le
    have ht := hs.2
    push_cast at ht
    apply targetSizes hi h hu hk hlog _ N'
    norm_num
    exact ht

end SmaleB.TargetHeights
