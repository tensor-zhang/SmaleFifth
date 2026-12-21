import SmaleB.TargetHeights
import SmaleB.Savings
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# The localized rows of Zhang–Xuan v3, §§7.1 and 8.2

Take the ordered series on the full cone, then translate the two ordinary
blocks. Read every row at the same denominator and the same integral label.
-/

set_option autoImplicit false

noncomputable section
namespace SmaleB.LocalizedRows

open MvPolynomial
open RowExpansion (Key Row columns memColumns kind)
open ConeTaylor (atLift series rowEntry first second)
open IntegralTargets (scale target rowIndex columnIndex)

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Exp₂" => (Fin 2 →₀ ℕ)
local notation "Col" k:max j:max => (Subtype (· ∈ columns k j))
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)
local notation "Inner" M:max => MvPolynomial (Fin 2) (Model.R M)
local notation "Outer" M:max k:max => MvPolynomial (Idx k) (Inner M)
local notation "Series₂" => MvPowerSeries (Fin 2) ℚ
local notation "ShiftB" => MvPolynomial (Fin 2) Series₂
local notation "ShiftA" k:max => MvPolynomial (Idx k) ShiftB

variable {M : Model} {P : ℝ} {U : M.Table} {c : PointOnCurve} {a b k j t N N' : ℕ}

section Translation

variable {D E : Type} [CommRing D] [CommRing E] {f : ℕ}

/-- Zhang–Xuan v3, §7.1, p. 26. Translate a polynomial block and apply
the given coefficient map before including the coefficients as constants. -/
def shiftMap (ρ : D →+* E) (z : Fin f → ℤ) :
    MvPolynomial (Fin f) D →+* MvPolynomial (Fin f) E :=
  eval₂Hom (C.comp ρ) (fun i => C (z i : E) + X i)

/-- Zhang–Xuan v3, §7.1, p. 26. On integral polynomials the two substitution maps
coincide on coefficients and each variable. -/
lemma shiftIntegral (ρ : D →+* E) (z : Fin f → ℤ) (Q : MvPolynomial (Fin f) ℤ) :
    shiftMap ρ z (map (Int.castRingHom D) Q) =
      map (Int.castRingHom E) (ResponseLift.shift z Q) := by
  have he : (shiftMap ρ z).comp (map (Int.castRingHom D)) =
      (map (Int.castRingHom E)).comp (ResponseLift.shift z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [shiftMap, ResponseLift.shift]
    · intro i
      simp [shiftMap, ResponseLift.shift]
  exact DFunLike.congr_fun he Q

/-- Zhang–Xuan v3, §7.1, p. 26. Pull out the coefficient, then read the integral
translation kernel on the monomial of coefficient one. -/
lemma shiftMonomial (ρ : D →+* E) (z : Fin f → ℤ) (I α : Fin f →₀ ℕ) (u : D) :
    (shiftMap ρ z (monomial I u)).coeff α = ρ u * (ResponseLift.kernel z I α : E) := by
  have he := shiftIntegral ρ z (monomial I 1)
  rw [map_monomial, map_one] at he
  rw [show monomial I u = C u * monomial I 1 by rw [C_mul_monomial, mul_one],
    map_mul, he, show shiftMap ρ z (C u) = C (ρ u) from eval₂Hom_C _ _ _,
    coeff_C_mul, coeff_map]
  rfl

end Translation

/-- Zhang–Xuan v3, §3.5 (3.5), p. 14 and §7.1, p. 26. First expand
the full cone, then translate the two Bézout variables. -/
def bShift (h : M.liftBounds P) (U : M.Table) : Inner M →+* ShiftB :=
  shiftMap (series h U).toRingHom M.b

/-- Zhang–Xuan v3, §7.1, p. 26. Translate the outer variables at the integral label. -/
def expand (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) :
    Outer M k →+* ShiftA k :=
  shiftMap (D := Inner M) (E := ShiftB) (bShift h U) z

/-- Zhang–Xuan v3, §7.1, p. 26. Set the v, w and ordered cone increments to zero in turn. -/
def origin (k : ℕ) : ShiftA k →+* ℚ :=
  MvPowerSeries.constantCoeff.comp (constantCoeff.comp constantCoeff)

/-- Zhang–Xuan v3, §7.1, p. 26. The three constant coefficients give
the prescribed point on the outer, inner and cone generators. -/
lemma centerValues (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) :
    let o := (origin k).comp (expand h U z)
    (∀ i, o (X i) = (z i : ℚ)) ∧ (∀ i, o (C (X i)) = (M.b i : ℚ)) ∧
      ∀ g, o (C (C g)) = atLift h g := by
  simp [origin, expand, bShift, shiftMap, ConeTaylor.seriesValue]

/-- Zhang–Xuan v3, §5, p. 20. Apply the projection matrix to the full cone classes. -/
def projected (M : Model) (i : Fin 4) : M.R :=
  M.project (fun j => M.classOf (X j)) i

/-- Zhang–Xuan v3, §5, p. 20. Each projected class recovers its integral coordinate. -/
lemma projectedValue (h : M.liftBounds P) (i : Fin 4) :
    atLift h (projected M i) = (M.X i : ℚ) := by
  simp [projected, h.2.2.2.1, Model.project, ConeTaylor.atClass]

/-- Zhang–Xuan v3, §5, p. 20. Evaluate the Jacobian minor at all
four projected classes and multiply by the first pencil element. -/
def chart (M : Model) : M.R := projected M 0 * SixStep.ev (projected M) M.minor

/-- Zhang–Xuan v3, §5, p. 20 and §7.1, p. 26. Commute lift evaluation through the
integral minor to compute the constant of the denominator series. -/
lemma chartValue (h : M.liftBounds P) (U : M.Table) :
    MvPowerSeries.constantCoeff (series h U (chart M)) =
      (M.X 0 : ℚ) * (eval M.X M.minor : ℚ) := by
  rw [ConeTaylor.seriesValue, chart, map_mul, projectedValue]
  congr 1
  change (atLift h).toRingHom _ = (Int.castRingHom ℚ) (eval M.X M.minor)
  rw [SixStep.evMap, eval₂_comp]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, projectedValue]
  rfl

/-- Zhang–Xuan v3, §7.1, p. 26. The pencil and the minor are both
nonzero at the lift, so the formal inverse cancels the chart factor. -/
theorem chartUnit (hv : M.Valid c a) (U : M.Table) :
    let D := series hv.bounds U (chart M)
    MvPowerSeries.constantCoeff D ≠ 0 ∧ IsUnit D ∧ D⁻¹ * D = 1 := by
  intro D
  have hx := ConeTaylor.pencilNe hv.bounds 1
  rw [pow_one, ConeTaylor.atPencil] at hx
  have hD : MvPowerSeries.constantCoeff D ≠ 0 := by
    unfold D
    rw [chartValue]
    exact mul_ne_zero hx (by exact_mod_cast hv.localEquations.2.1)
  exact ⟨hD, MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hD),
    MvPowerSeries.inv_mul_cancel D hD⟩

/-- Zhang–Xuan v3, §6.1, p. 22 and (6.10), p. 24. The digit inputs,
u and the Bézout discrepancy in the order of `JetSeparation.error`. -/
def error (M : Model) (k : ℕ) (i : Fin 6) : Outer M k :=
  letI : CommRing M.R := inferInstance
  let input := fun j => SixStep.ev (fun t => (X t : Outer M k)) (DigitLabel.input k j)
  if hi : i.val < 4 then
    input (i.castLE (by decide)) - C (C (projected M ⟨i.val, hi⟩))
  else if i = 4 then input 4
  else (M.c : Outer M k) - C (X 0) * C (C (projected M 0)) ^ 100 -
    C (X 1) * C (C (projected M 1)) ^ 100

variable {z : Idx k → ℤ}
local notation "Values" M:max z:max k:max =>
  ((fun j => eval z (DigitLabel.input k j)) =
    ![Model.X M 0, Model.X M 1, Model.X M 2, Model.X M 3, 0, 0, 0])

/-- Zhang–Xuan v3, §3.5 (3.4), p. 14 and (6.10), p. 24. Specialize
the digit inputs and projected classes, then use the integral Bézout identity. -/
lemma errorValue (hv : M.Valid c a) (U : M.Table) (hz : Values M z k) (i : Fin 6) :
    origin k (expand hv.bounds U z (error M k i)) = 0 := by
  let _ : CommRing M.R := inferInstance
  let o := (origin k).comp (expand hv.bounds U z)
  obtain ⟨hx, hb, hg⟩ := centerValues hv.bounds U z
  have hy (l : Fin 4) : o (C (C (projected M l))) = (M.X l : ℚ) :=
    (hg _).trans (projectedValue hv.bounds l)
  have hi (j : Fin 7) :
      o (SixStep.ev (fun t => (X t : Outer M k)) (DigitLabel.input k j)) =
        (eval z (DigitLabel.input k j) : ℚ) := by
    rw [SixStep.evMap (R := Outer M k) o (fun i => X i) (DigitLabel.input k j)]
    change _ = (Int.castRingHom ℚ) (eval z _)
    rw [eval₂_comp]
    simp only [o, hx]
    rfl
  change o (error M k i) = 0
  unfold error
  dsimp only
  split
  · rename_i h
    rw [map_sub, hi, hy, congrFun hz (i.castLE (by decide))]
    have he (j : Fin 4) :
        (![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0] : Fin 7 → ℤ) (j.castLE (by decide)) =
          M.X j := by fin_cases j <;> rfl
    exact sub_eq_zero.mpr (congrArg (Int.cast : ℤ → ℚ) (he ⟨i.val, h⟩))
  · split
    · rw [hi, congrFun hz 4]
      exact Int.cast_zero
    · have hbez := congrArg (Int.cast : ℤ → ℚ) hv.integral.2.1
      push_cast at hbez
      rw [map_sub, map_sub, map_natCast, map_mul, map_mul, map_pow, map_pow, hy, hy,
        show o (C (X 0)) = _ from hb 0, show o (C (X 1)) = _ from hb 1, ← hbez]
      abel

/-- Zhang–Xuan v3, (6.10), p. 24 and §7.1, p. 26. After extracting
the outer coefficient, apply the power divisibility again to its factorization. -/
lemma doubleDvd {σ τ R : Type} [CommRing R] (G H : MvPolynomial σ (MvPolynomial τ R))
    (n : ℕ) (α : σ →₀ ℕ) (γ : τ →₀ ℕ) :
    (G.coeff 0).coeff 0 ^ (n - α.degree - γ.degree) ∣ ((G ^ n * H).coeff α).coeff γ := by
  obtain ⟨H₁, he⟩ := JetSeparation.powerCoeffDvd G H n α
  rw [he]
  exact JetSeparation.powerCoeffDvd (G.coeff 0) H₁ (n - α.degree) γ

/-- Zhang–Xuan v3, §7.1, p. 26. The order of a series divisible by the r-th power
of a series with zero constant is at least r, also for infinite order. -/
lemma seriesVanish {g h : Series₂} {r : ℕ} {η : Exp₂}
    (hg : MvPowerSeries.constantCoeff g = 0) (hd : g ^ r ∣ h) (hlt : η.degree < r) :
    MvPowerSeries.coeff η h = 0 := by
  obtain ⟨q, rfl⟩ := hd
  apply MvPowerSeries.coeff_of_lt_order
  have ho := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero r hg
  exact lt_of_lt_of_le (by exact_mod_cast hlt : (η.degree : ℕ∞) < r)
    ((ho.trans le_self_add).trans MvPowerSeries.le_order_mul)

/-- Zhang–Xuan v3, §7.1, p. 26. Subtract the two ordinary degrees
from the same exponent before comparing the remaining series order. -/
theorem mixedVanish (G H : ShiftA k) {n : ℕ} {α : Idx k →₀ ℕ} {γ η : Exp₂}
    (hg : origin k G = 0) (hlt : α.degree + γ.degree + η.degree < n) :
    MvPowerSeries.coeff η (((G ^ n * H).coeff α).coeff γ) = 0 := by
  simp only [origin, RingHom.comp_apply, constantCoeff_eq] at hg
  exact seriesVanish hg (doubleDvd G H n α γ) (by omega)

/-- Zhang–Xuan v3, §7.1, p. 26 and §8.2, p. 29. Include the inverse
power of the chart series through both ordinary polynomial layers. -/
def normalize (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (d : ℕ)
    (F : Outer M k) : ShiftA k :=
  C (C ((series h U (chart M))⁻¹ ^ d)) * expand h U z F

/-- Zhang–Xuan v3, §7.1, p. 26. A common chart power in the numerator cancels
against the inverse series, including at exponent zero. -/
lemma cancelPower (hv : M.Valid c a) (U : M.Table) (z : Idx k → ℤ)
    (d : ℕ) (F : Outer M k) :
    normalize hv.bounds U z d (C (C (chart M ^ d)) * F) = expand hv.bounds U z F := by
  have he : expand hv.bounds U z (C (C (chart M ^ d))) =
      C (C (series hv.bounds U (chart M) ^ d)) := by
    simp [expand, bShift, shiftMap]
  rw [normalize, map_mul, he, ← mul_assoc, ← map_mul, ← map_mul, ← mul_pow,
    (chartUnit hv U).2.2, one_pow, map_one, map_one, one_mul]

/-- Zhang–Xuan v3, §7.1, p. 26. Clear the witness power first, then
cancel both poles. This also works for cone algebras with zero divisors. -/
lemma sameFraction (hv : M.Valid c a) (U : M.Table) (z : Idx k → ℤ)
    {d e q : ℕ} {F G : Outer M k} :
    let _ : CommRing M.R := inferInstance
    C (C (chart M ^ q)) * (C (C (chart M ^ e)) * F - C (C (chart M ^ d)) * G) = 0 →
    normalize hv.bounds U z d F = normalize hv.bounds U z e G := by
  intro _ he
  have he' := congrArg (normalize hv.bounds U z q) he
  rw [cancelPower hv, map_sub, normalize, map_zero, mul_zero, sub_eq_zero] at he'
  let u (m : ℕ) : ShiftA k := C (C ((series hv.bounds U (chart M))⁻¹ ^ m))
  calc
    _ = u d * normalize hv.bounds U z e (C (C (chart M ^ e)) * F) := by
      rw [cancelPower hv]
      rfl
    _ = u e * normalize hv.bounds U z d (C (C (chart M ^ d)) * G) := by
      unfold normalize
      rw [he']
      exact mul_left_comm _ _ _
    _ = _ := by rw [cancelPower hv]; rfl

/-- Zhang–Xuan v3, §7.1, pp. 26–27. Extract v, w and τ after the
common normalization. Additivity gives rational linearity. -/
def readJet (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (d : ℕ)
    (δ : Col k j) : Outer M k →ₗ[ℚ] ℚ :=
  letI : CommRing M.R := inferInstance
  let norm : Outer M k →+ ShiftA k :=
    { toFun := normalize h U z d
      map_zero' := by simp [normalize]
      map_add' := by intros; simp only [normalize, map_add, mul_add] }
  AddMonoidHom.toRatLinearMap (M := Outer M k) (M₂ := ℚ)
    ((MvPowerSeries.coeff δ.val.2.2).toAddMonoidHom.comp
      ((coeffAddMonoidHom δ.val.2.1).comp ((coeffAddMonoidHom δ.val.1).comp norm)))

/-- Zhang–Xuan v3, §7.1 (7.1), p. 26. Use the full standard element in the inner
monomial and retain the prefactor inside its cone coefficient. -/
def atom (U : M.Table) (g : M.R) (s : Key M k) : Outer M k :=
  monomial s.1 (monomial s.2.1 (g * M.standard U s.2.2))

/-- Zhang–Xuan v3, §3.5 (3.5), p. 14 and §7.1, p. 26. Cancel
the denominator, then extract the two integral translation kernels
and the ordered coefficient of the full prefactored element. -/
lemma atomEntry (hv : M.Valid c a) (U : M.Table) (z : Idx k → ℤ) (d : ℕ)
    (g : M.R) (s : Key M k) (δ : Col k j) :
    readJet hv.bounds U z d δ (C (C (chart M ^ d)) * atom U g s) =
      rowEntry hv.bounds U g z s δ := by
  change MvPowerSeries.coeff δ.val.2.2
    (((normalize hv.bounds U z d _).coeff δ.val.1).coeff δ.val.2.1) = _
  rw [cancelPower hv, atom, expand,
    shiftMonomial (D := Inner M) (E := ShiftB) (bShift hv.bounds U)]
  have hout (n : ℤ) : (n : ShiftB) = C (MvPowerSeries.C (n : ℚ)) := by simp
  have hin (n : ℤ) : (n : Series₂) = MvPowerSeries.C (n : ℚ) := by simp
  rw [hout, mul_comm _ (C _), coeff_C_mul, bShift, shiftMonomial, hin,
    MvPowerSeries.coeff_C_mul, mul_comm _ (MvPowerSeries.C _), MvPowerSeries.coeff_C_mul,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ConeTaylor.seriesCoeff, ← mul_assoc]
  rfl

/-- Zhang–Xuan v3, §7.1, p. 26 and §8.2, p. 29. Give all three lists
the same positive sign and scale. Clear the chart power in lists one and two. -/
def numerator (U : M.Table) (N l : ℕ) : Row U k t N' → Outer M k
  | .inl s => l • (C (C (chart M ^ (N * t))) * atom U 1 s.val)
  | .inr (.inl s) =>
    l • (C (C (chart M ^ (N * t))) * atom U (M.pencil 0 ^ (100 * t)) s.val)
  | .inr (.inr (i, s)) => l • (error M k i ^ (3 * (t / 10 ^ 12)) * atom U 1 s.val)

/-- Zhang–Xuan v3, §7.1, p. 26. Apply mixed vanishing to the actual
third numerator, leaving the inverse chart power in the multiplier.
The strict gap at j₀ uses J ≥ 1. -/
theorem thirdZero (hv : M.Valid c a) (U : M.Table) (hz : Values M z k)
    (hJ : 1 ≤ t / 10 ^ 12) (N l : ℕ) (i : Fin 6) (s : ↥(RowExpansion.degreeKeys U k (N' * t)))
    (δ : Col k (ord₀ t)) :
    readJet hv.bounds U z (N * t) δ
      (numerator U N l (.inr (.inr (i, s)) : Row U k t N')) = 0 := by
  change MvPowerSeries.coeff δ.val.2.2
    (((normalize hv.bounds U z (N * t) _).coeff δ.val.1).coeff δ.val.2.1) = 0
  rw [normalize, numerator, nsmul_eq_mul, map_mul, map_mul, map_pow (expand hv.bounds U z)]
  rw [mul_left_comm _ (_ ^ _), mul_left_comm _ (_ ^ _)]
  apply mixedVanish _ _ (errorValue hv U hz i)
  have hd := memColumns.mp δ.property
  omega

local notation "rowSign" r:max => (ite (kind r = 0) (1 : ℤ) (-1))

/-- Zhang–Xuan v3, §§7.1, 8.2, pp. 26, 29–30. Use the unsigned value
for the sum, introducing +, −, − only for the difference. -/
lemma rowValues (hv : M.Valid c a) (U : M.Table) (hz : Values M z k)
    (hJ : 1 ≤ t / 10 ^ 12) (N l : ℕ) (r : Row U k t N') (δ : Col k (ord₀ t)) :
    let u := readJet hv.bounds U z (N * t) δ (numerator U N l r)
    let x := first hv.bounds U z t N' r δ
    let y := second hv.bounds U z t N' r δ
    u = (l : ℚ) * (x + y) ∧ ((rowSign r : ℤ) : ℚ) * u = (l : ℚ) * (x - y) := by
  rcases r with s | s | ⟨i, s⟩
  · simp only [numerator, map_nsmul, atomEntry hv]
    simp [nsmul_eq_mul, first, second, kind]
  · simp only [numerator, map_nsmul, atomEntry hv]
    simp [nsmul_eq_mul, first, second, kind]
  · simp [thirdZero hv U hz hJ, first, second]

/-- Zhang–Xuan v3, §7.1 and §8.2, pp. 26, 29–30. Compare both
values with the same scale, row enumeration and column enumeration. -/
def Matches (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (t N N' : ℕ) : Prop :=
  let A := target h U z t N'
  ∀ (i : Fin A.r) (j : Fin A.d),
    let r := rowIndex U k t N' i
    let u := readJet h U z (N * t) (columnIndex k t j) (numerator U N (scale U (ord₀ t)) r)
    u = (A.S₁ i j : ℚ) + A.S₂ i j ∧ ((rowSign r : ℤ) : ℚ) * u = (A.S₁ i j : ℚ) - A.S₂ i j

/-- Zhang–Xuan v3, §7.1 (7.2), pp. 26–27 and §8.2, p. 29. Re-embed
the two scaled entries over ℚ at precisely the indices of the localized row. -/
theorem targetMatches (hv : M.Valid c a) (hu : M.tables U (((c.size : ℝ) + 2) ^ a))
    (hz : Values M z k) (hJ : 1 ≤ t / 10 ^ 12) (N N' : ℕ) :
    Matches hv.bounds U z t N N' := by
  intro i j r u
  obtain ⟨h₁, h₂, _⟩ := IntegralTargets.targetEntries hv.bounds hu z t N' i j
  rw [h₁, h₂, ← mul_add, ← mul_sub]
  exact rowValues hv U hz hJ N (scale U (ord₀ t)) r (columnIndex k t j)

/-- Zhang–Xuan v3, §8.2, p. 29. For fixed b and cone exponents
the same linear functional applies to every row and every outer polynomial. -/
def functional (h : M.liftBounds P) (U : M.Table) (d : ℕ) (γ η : Exp₂) :
    Inner M →ₗ[ℚ] ℚ :=
  let norm : Inner M →+ ShiftB :=
    { toFun := fun Q => C ((series h U (chart M))⁻¹ ^ d) * bShift h U Q
      map_zero' := by simp
      map_add' := by intros; simp only [map_add, mul_add] }
  AddMonoidHom.toRatLinearMap (M := Inner M) (M₂ := ℚ)
    ((MvPowerSeries.coeff η).toAddMonoidHom.comp ((coeffAddMonoidHom γ).comp norm))

/-- Zhang–Xuan v3, §8.2, p. 29. Extract the label coefficient of an
integral polynomial separately from the pole and the two inner blocks. -/
lemma readSeparated (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (d : ℕ)
    (δ : Col k j) (Q : Inner M) (F : MvPolynomial (Idx k) ℤ) :
    readJet h U z d δ (C Q * map (Int.castRingHom (Inner M)) F) =
      ((ResponseLift.shift z F).coeff δ.val.1 : ℚ) * functional h U d δ.val.2.1 δ.val.2.2 Q := by
  change MvPowerSeries.coeff δ.val.2.2
    (((normalize h U z d _).coeff δ.val.1).coeff δ.val.2.1) = _
  have hQ : expand h U z (C Q) = C (bShift h U Q) := by simp [expand, shiftMap]
  have he := shiftIntegral (D := Inner M) (E := ShiftB) (bShift h U) z F
  rw [normalize, map_mul, hQ, expand, he, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_map]
  have hz' (n : ℤ) : Int.castRingHom ShiftB n = C (MvPowerSeries.C (n : ℚ)) := by simp
  rw [hz', mul_comm _ (C _), coeff_C_mul, MvPowerSeries.coeff_C_mul]
  rfl

/-- Zhang–Xuan v3, §8.2, p. 29. Apply the same additive extraction to a finite
coordinate expansion after multiplying by the supplied natural scale. -/
lemma readSum {ι : Type*} (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (d : ℕ)
    (δ : Col k j) {m : ℕ} {F : Outer M k} (I : Finset ι) (Q : ι → Inner M)
    (W : ι → MvPolynomial (Idx k) ℤ)
    (he : (m : Outer M k) * F = ∑ i ∈ I, C (Q i) * map (Int.castRingHom (Inner M)) (W i)) :
    (m : ℚ) * readJet h U z d δ F =
      ∑ i ∈ I, ((ResponseLift.shift z (W i)).coeff δ.val.1 : ℚ) *
        functional h U d δ.val.2.1 δ.val.2.2 (Q i) := by
  rw [← nsmul_eq_mul] at he
  rw [← nsmul_eq_mul, ← map_nsmul, he, map_sum]
  exact Finset.sum_congr rfl fun i _ => readSeparated h U z d δ (Q i) (W i)

/-- Zhang–Xuan v3, §8.2, (8.5)–(8.8), pp. 29–30. For any given common
expansion, the same rational functional produces the scaled signed column.
The identity makes no assertion about the cost of clearing its denominators. -/
theorem signedCoordinates {ι : Type*} {h : M.liftBounds P} (hm : Matches h U z t N N')
    (M₀ : ℕ) (I : Finset ι) (Q : ι → Inner M)
    (W : Fin (target h U z t N').r → ι → MvPolynomial (Idx k) ℤ)
    (he : ∀ i, (M₀ : Outer M k) * numerator U N (scale U (ord₀ t)) (rowIndex U k t N' i) =
      ∑ l ∈ I, C (Q l) * map (Int.castRingHom (Inner M)) (W i l)) :
    let A := target h U z t N'
    ∀ (i : Fin A.r) (j : Fin A.d),
      let r := rowIndex U k t N' i
      let δ := columnIndex k t j
      (M₀ : ℚ) * ((A.S₁ i j : ℚ) - A.S₂ i j) =
        ∑ l ∈ I, functional h U (N * t) δ.val.2.1 δ.val.2.2 (Q l) *
          ((rowSign r * (ResponseLift.shift z (W i l)).coeff δ.val.1 : ℤ) : ℚ) := by
  intro A i j r δ
  unfold A
  rw [← (hm i j).2, mul_left_comm, readSum h U z (N * t) δ I Q (W i) (he i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Int.cast_mul, mul_comm (functional _ _ _ _ _ _), mul_assoc]

local notation "costP" c:max a:max => (((PointOnCurve.size c : ℝ) + 2) ^ (a : ℕ))
local notation "listWidth" s:max b:max k:max =>
  (RowCost.width ((s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))) k)

/-- Zhang–Xuan v3, §7.1 (7.2)–(7.4), pp. 26–27 and §8.2, p. 29.
Retain all counts and the inclusion test together with the localized
identities for the same target. At dense length s the scale cost uses a,
while the pole exponent per T uses b and the count exponent uses b and k. -/
def Ready (π : Profile) (hv : M.Valid c a) (b : ℕ) (U : M.Table) (z : Idx π.k → ℤ) : Prop :=
  let x := c.size + 2
  let t := T M
  let N' := listWidth c.size b π.k
  let A := target hv.bounds U z t N'
  let L₀ := scale U (ord₀ t)
  RowCounts.Estimates c U b π.k ∧ Matches hv.bounds U z t (x ^ b) N' ∧
  A.z = z ∧ A.f = 4 * (π.k + 1) + 4 ∧ Probe.labelSize A.z ≤ Real.exp (2 * H M / π.k) ∧
  A.d = Nat.choose (ord₀ t + (A.f + 4)) (A.f + 4) ∧ 0 < A.d ∧ 2 * A.d ≤ A.r ∧
  (A.r : ℝ) / A.d ≤ ((x ^ RowCounts.countPower b π.k : ℕ) : ℝ) ∧ Real.log A.r ≤ H M ∧
  0 < L₀ ∧ Real.log L₀ ≤ (t : ℝ) * (costP c a + Real.log ((t : ℝ) + 2)) ∧
  Probe.fullRank A.S₁ ∧ Probe.fullRank A.S₂ ∧
  (∀ i, (∀ j, A.S₁ i j = 0) ∨ (∀ j, A.S₂ i j = 0)) ∧
  0 < Probe.size A.S₁ ∧ 0 < Probe.size A.S₂ ∧
  Real.log (Probe.size A.S₁) ≤ (9998 / 100 : ℝ) * t * M.height ∧
  Real.log (Probe.size A.S₂) ≤ 400 * t * M.height ∧
  (100 * (t : ℝ) - (ord₀ t : ℕ)) * M.height ≤
    Real.log (Nat.lcm (Probe.content A.S₁) (Probe.content A.S₂) : ℝ)

variable {π : Profile}

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Combine the
arithmetic and the row calculation at one table, using J ≥ 1 from the counts. -/
theorem readyAtTerm (π : Profile) (hv : M.Valid c a) (hu : M.tables U (costP c a))
    {z : Idx π.k → ℤ} (hz : Values M z π.k) (hdig : Probe.labelSize z ≤ Real.exp (2 * H M / π.k))
    (hc : RowCounts.Estimates c U b π.k)
    (hs : let A := target hv.bounds U z (T M) (listWidth c.size b π.k)
          Real.log (Probe.size A.S₁) ≤ (9998 / 100 : ℝ) * T M * M.height ∧
          Real.log (Probe.size A.S₂) ≤ 400 * T M * M.height) :
    Ready π hv b U z := by
  have hk : 1 ≤ π.k := (by decide : 1 ≤ 10 ^ 8).trans π.klarge.le
  have ⟨_, _, hJ, _, _, _, _, hratio, hlog, _⟩ := hc
  obtain ⟨hz', hf, hd, hdpos, hr, hL, hLlog, _, hr₁, hr₂, hdis, hp₁, hp₂, _, _, _, _, hlcm⟩ :=
    IntegralTargets.targetArithmetic hv.bounds hu hk z (T M) (listWidth c.size b π.k)
  exact ⟨hc, targetMatches hv hu hz hJ _ _, hz', hf, hdig, hd, hdpos, hr, hratio, hlog,
    hL, hLlog, hr₁, hr₂, hdis, hp₁, hp₂, hs.1, hs.2, hlcm⟩

open Filter

/-- Zhang–Xuan v3, §6.1, p. 22, §7.1, pp. 26–27 and §8.2, pp. 29–30.
Intersect the validity, size and counting tails before selecting one table.
The threshold depends on the two sequences, their validity and growth,
π, a and b. The auxiliary exponent depends only on a and k. Neither
the table nor the target depends on a certificate prime. -/
theorem eventuallyRows (π : Profile) (c : ℕ → PointOnCurve) (M : ℕ → Model) (a b : ℕ)
    (hv : ∀ᶠ i in atTop, (M i).Valid (c i) a) (hg : Outgrows c M) :
    let e := a + 2 + Nat.clog 2 (3 * π.k + 10000)
    ∀ᶠ i in atTop,
      let m := M i
      ∃ (h : m.Valid (c i) a) (U : m.Table) (z : Idx π.k → ℤ),
        m.tables U (costP (c i) a) ∧ Ready π h b U z ∧ Values m z π.k ∧
        (∀ j, eval z (DigitLabel.equation m π.k j) = 0) ∧
        Real.log (max 1 (Probe.labelSize z)) ≤ m.height / π.k + 1 ∧
        Probe.labelSize z ≤ Real.exp (2 * H m / π.k) ∧
        ∀ ℓ : ℕ, ℓ.Prime → ∃ z' : Idx π.k → ℤ,
          (∀ j, eval z' (DigitLabel.equation m π.k j) = 0) ∧
          (∀ j, z' j ≡ z j [ZMOD (ℓ : ℤ) ^ 2]) ∧
          Real.log (max 1 (Probe.labelSize z')) ≤ costP (c i) e * (1 + Real.log ℓ) := by
  intro e
  filter_upwards [hv, TargetHeights.eventuallyTargets π c M a hv hg,
    RowCounts.eventuallyCounts π a b hv hg] with i hi ht hc
  intro m
  obtain ⟨z, hz, hq, hl, hd, haux, hs⟩ := ht
  obtain ⟨U, hu⟩ := hi.freeBasis
  exact ⟨hi, U, z, hu, readyAtTerm π hi hu hz hd (hc U hu) (hs hi.bounds U hu _),
    hz, hq, hl, hd, haux⟩

/-- Zhang–Xuan v3, §7.1, Proposition 7.2 (7.4), p. 27. Compare
the two real sizes and the finite-place lcm saving with H = 1000h.
This target satisfies condition (i) for every grid index n. -/
theorem Ready.targetBound {hv : M.Valid c a} {z : Idx π.k → ℤ} (hr : Ready π hv b U z)
    (n : ℕ) : TargetBound π ⟨n, H M, T M⟩
      (target hv.bounds U z (T M) (listWidth c.size b π.k)) := by
  obtain ⟨_, _, _, _, hd, _, _, _, _, _, _, _, hr₁, hr₂, hdis, hp₁, hp₂, hs₁, hs₂, hlcm⟩ := hr
  have hh : 0 ≤ M.height := Real.log_natCast_nonneg _
  exact ⟨hd, hr₁, hr₂, hdis, matrixSavings _ (T M) M.height hh hs₁ hs₂ hp₁ hp₂ hlcm⟩

end SmaleB.LocalizedRows
