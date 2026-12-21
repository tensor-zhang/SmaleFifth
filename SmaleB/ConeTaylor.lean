import SmaleB.RowCounts
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Ordered cone Taylor expansion and target ranks

Zhang–Xuan v3, §3.5, (3.5), pp. 14–15 and §7.1, Proposition 7.2,
pp. 26–27. Keep the derivations in order on the full cone, then lift
jets through the pencil and restrict both targets to their pencil rows.
-/

noncomputable section
namespace SmaleB.ConeTaylor

open MvPolynomial
open RowExpansion (Key Row columns memColumns)
open ResponseLift (orders memOrders kernel kernelStep)

local notation "Exp₂" => (Fin 2 →₀ ℕ)
local notation "Poly₂" => MvPolynomial (Fin 2) ℚ
local notation "Series₂" => MvPowerSeries (Fin 2) ℚ
local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Col" k:max j:max => (Subtype (· ∈ columns k j))
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)

variable {M : Model} {P : ℝ} {U : M.Table} {k j t N' : ℕ}

/-- §3.5. Each integral generator still vanishes after extending scalars. -/
lemma idealEval (h : M.liftBounds P) :
    M.ideal ≤ RingHom.ker (aeval (R := ℚ) fun i => (M.Y i : ℚ)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨r, hr, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, aeval_eq_eval, ← eval₂_eq_eval_map]
  have he := congrArg (Int.castRingHom ℚ) (h.2.1 r hr).2
  rw [eval₂_comp, map_zero] at he
  exact he

/-- §3.5. Rational evaluation at the lift descends to the full cone. -/
def atLift (h : M.liftBounds P) : M.R →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ M.ideal (aeval fun i => (M.Y i : ℚ)) (fun _ hr => idealEval h hr)

/-- §3.5. Evaluate a class on any polynomial representative. -/
lemma atClass (h : M.liftBounds P) (F : M.Poly) :
    atLift h (M.classOf F) = eval (fun i => (M.Y i : ℚ)) F := by
  rw [← aeval_eq_eval]
  rfl

/-- §3.5. The pencil specializes to the first two projected coordinates. -/
lemma atPencil (h : M.liftBounds P) (i : Fin 2) :
    atLift h (M.pencil i) = (M.X (i.castLE (by decide)) : ℚ) := by
  simp [Model.pencil, h.2.2.2.1, Model.project, atClass]

/-- §3.5, (3.1). The height lower bound excludes zero for every power. -/
lemma pencilNe (h : M.liftBounds P) (m : ℕ) : atLift h (M.pencil 0 ^ m) ≠ 0 := by
  rw [map_pow, atPencil]
  apply pow_ne_zero
  change (M.X 0 : ℚ) ≠ 0
  have hx := abs_pos.mp ((Real.exp_pos _).trans_le h.2.2.2.2.1)
  exact_mod_cast hx

/-- §3.5. The common diagonal derivative has nonzero value at the lift. -/
lemma wNe (h : M.liftBounds P) (hu : M.tables U P) :
    atLift h (M.classOf U.W) ≠ 0 := by
  rw [atClass]
  exact hu.2.2.2.2.2.1

section OneVariable

variable {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)

/-- Zhang–Xuan v3, §3.5, (3.5), pp. 14–15. Apply Leibniz once more
and combine the two shifted antidiagonals by Pascal's rule. -/
lemma iterateProduct (n : ℕ) (a b : A) :
    D^[n] (a * b) = ∑ p ∈ Finset.antidiagonal n,
      n.choose p.1 • (D^[p.1] a * D^[p.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_nsmul (fun i l => D^[i] a * D^[l] b),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_nsmul, D.leibniz, smul_eq_mul, smul_eq_mul, smul_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.mp hp).symm,
      mul_comm (D^[p.2] b)]

/-- §3.5. The two smaller factorials absorb the binomial coefficient. -/
lemma factorialSplit {i l n : ℕ} (h : i + l = n) :
    (n.factorial : ℚ)⁻¹ * n.choose i =
      (i.factorial : ℚ)⁻¹ * (l.factorial : ℚ)⁻¹ := by
  rw [Nat.choose_symm_of_eq_add h.symm]
  subst n
  have he : (((i + l).choose l : ℚ) * i.factorial * l.factorial) = (i + l).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i l
  field_simp
  linarith

/-- §3.5. The divided iterate of a single rational derivation. -/
def divided (n : ℕ) : A →ₗ[ℚ] A :=
  (n.factorial : ℚ)⁻¹ • D.toLinearMap ^ n

/-- §3.5. Scaling the product rule gives convolution without weights. -/
lemma dividedProduct (n : ℕ) (a b : A) :
    divided D n (a * b) = ∑ p ∈ Finset.antidiagonal n,
      divided D p.1 a * divided D p.2 b := by
  simp only [divided, LinearMap.smul_apply, Module.End.pow_apply]
  rw [show ⇑D.toLinearMap = ⇑D from rfl, iterateProduct, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul,
    factorialSplit (Finset.mem_antidiagonal.mp hp), mul_smul, smul_mul_assoc, mul_smul_comm]

/-- §3.5. Only the zeroth iterate retains a base scalar. -/
lemma dividedScalar (n : ℕ) (q : ℚ) :
    divided D n (algebraMap ℚ A q) = if n = 0 then algebraMap ℚ A q else 0 := by
  cases n with
  | zero => simp [divided]
  | succ n =>
    rw [divided, LinearMap.smul_apply, pow_succ, Module.End.mul_apply]
    simp [show D.toLinearMap (algebraMap ℚ A q) = 0 from D.map_algebraMap q]

end OneVariable

/-- Zhang–Xuan v3, §3.5, (3.5), p. 14. Apply direction one first,
direction zero second, and evaluate on the full cone last. -/
def coefficient (h : M.liftBounds P) (U : M.Table) (η : Exp₂) : M.R →ₗ[ℚ] ℚ :=
  (atLift h).toLinearMap.comp
    ((divided (U.diff 0) (η 0)).comp (divided (U.diff 1) (η 1)))

/-- §3.5, (3.5). Move both factorials past evaluation by linearity. -/
lemma coefficientFormula (h : M.liftBounds P) (U : M.Table) (η : Exp₂) (a : M.R) :
    coefficient h U η a = atLift h ((U.diff 0)^[η 0] ((U.diff 1)^[η 1] a)) /
      ((η 0).factorial * ((η 1).factorial : ℚ)) := by
  simp only [coefficient, divided, LinearMap.comp_apply, LinearMap.smul_apply, map_smul,
    AlgHom.toLinearMap_apply, Module.End.pow_apply, smul_eq_mul]
  rw [show ⇑(U.diff 0).toLinearMap = ⇑(U.diff 0) from rfl,
    show ⇑(U.diff 1).toLinearMap = ⇑(U.diff 1) from rfl]
  rw [div_eq_mul_inv, mul_inv]
  ring

local notation "pair₂" r:max t:max => (Finsupp.equivFunOnFinite.symm ![r, t] : Exp₂)

/-- §3.5. Split the vector antidiagonal into the two scalar ones,
with the direction-one splitting on the outside. -/
lemma splitPairs (η : Exp₂) (F : Exp₂ → Exp₂ → ℚ) :
    ∑ p ∈ Finset.antidiagonal η, F p.1 p.2 =
      ∑ tu ∈ Finset.antidiagonal (η 1), ∑ rs ∈ Finset.antidiagonal (η 0),
        F (pair₂ rs.1 tu.1) (pair₂ rs.2 tu.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => ((p.1 1, p.2 1), (p.1 0, p.2 0)))
    (fun q _ => (pair₂ q.2.1 q.1.1, pair₂ q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal,
      ← Finset.mem_antidiagonal.mp hp]
    exact ⟨rfl, rfl⟩
  · intro q hq
    rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hq
    apply Finset.mem_antidiagonal.mpr
    ext i
    fin_cases i
    · exact hq.2
    · exact hq.1
  · intro p _
    ext i <;> fin_cases i <;> rfl
  · exact fun _ _ => rfl
  · intro p _
    congr 1 <;> ext i <;> fin_cases i <;> rfl

/-- Zhang–Xuan v3, §3.5, (3.5), pp. 14–15. Expand each divided
derivation on products without interchanging the two derivations. -/
lemma coefficientProduct (h : M.liftBounds P) (U : M.Table) (η : Exp₂) (a b : M.R) :
    coefficient h U η (a * b) = ∑ p ∈ Finset.antidiagonal η,
      coefficient h U p.1 a * coefficient h U p.2 b := by
  rw [splitPairs η (fun μ ν => coefficient h U μ a * coefficient h U ν b)]
  simp only [coefficient, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    dividedProduct, map_sum, map_mul]
  rfl

/-- §3.5. Both positions must have order zero to retain a scalar. -/
lemma coefficientScalar (h : M.liftBounds P) (U : M.Table) (η : Exp₂) (q : ℚ) :
    coefficient h U η (algebraMap ℚ M.R q) = if η = 0 then q else 0 := by
  have hz : η = 0 ↔ η 0 = 0 ∧ η 1 = 0 := by
    refine ⟨by rintro rfl; simp, fun he => ?_⟩
    ext i
    fin_cases i
    · exact he.1
    · exact he.2
  by_cases h₁ : η 1 = 0
  · simp [coefficient, dividedScalar, h₁, hz, apply_ite (atLift h)]
  · simp [coefficient, dividedScalar, h₁, hz]

/-- Zhang–Xuan v3, §3.5, (3.5), pp. 14–15. Package all orders into
one formal series using convolution at each individual exponent. -/
def series (h : M.liftBounds P) (U : M.Table) : M.R →ₐ[ℚ] Series₂ where
  toFun a η := coefficient h U η a
  map_zero' := MvPowerSeries.ext fun η => by
    change coefficient h U η 0 = _
    rw [map_zero, map_zero]
  map_add' a b := MvPowerSeries.ext fun η => by
    exact map_add (coefficient h U η) a b
  map_one' := MvPowerSeries.ext fun η => by
    rw [MvPowerSeries.coeff_one]
    change coefficient h U η 1 = _
    simpa only [map_one] using coefficientScalar h U η 1
  map_mul' a b := MvPowerSeries.ext fun η => by
    exact (coefficientProduct h U η a b).trans (MvPowerSeries.coeff_mul η
      (fun μ => coefficient h U μ a) (fun ν => coefficient h U ν b)).symm
  commutes' q := MvPowerSeries.ext fun η => by
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    exact coefficientScalar h U η q

/-- §3.5. Read a coefficient of the ordered series. -/
lemma seriesCoeff (h : M.liftBounds P) (U : M.Table) (η : Exp₂) (a : M.R) :
    MvPowerSeries.coeff η (series h U a) = coefficient h U η a := rfl

/-- §3.5. The two zeroth iterates recover evaluation. -/
lemma seriesValue (h : M.liftBounds P) (U : M.Table) (a : M.R) :
    MvPowerSeries.constantCoeff (series h U a) = atLift h a := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, seriesCoeff, coefficientFormula]
  simp

/-- Zhang–Xuan v3, §3.5, (3.5), p. 14. Use the polynomial representative
with total degrees strictly below j + 1. -/
def jet (h : M.liftBounds P) (U : M.Table) (j : ℕ) : M.R →ₗ[ℚ] Poly₂ :=
  (MvPowerSeries.truncTotal (j + 1)).comp (series h U).toLinearMap

/-- §3.5. Truncation keeps the boundary degree j. -/
lemma jetCoeff (h : M.liftBounds P) (U : M.Table) (j : ℕ) (a : M.R) (η : Exp₂) :
    (jet h U j a).coeff η = if η.degree ≤ j then coefficient h U η a else 0 := by
  simp only [jet, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MvPowerSeries.coeff_truncTotal_eq_ite, Nat.lt_succ_iff, seriesCoeff]

/-- §3.5. All surviving degrees are at most j. -/
lemma jetDegree (h : M.liftBounds P) (U : M.Table) (j : ℕ) (a : M.R) :
    (jet h U j a).totalDegree ≤ j :=
  Nat.le_of_lt_succ (MvPowerSeries.totalDegree_truncTotal_lt (series h U a)
    (Nat.succ_ne_zero j))

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. Truncating either input
preserves every convolution through degree j. -/
theorem jetProduct (h : M.liftBounds P) (U : M.Table) (j : ℕ) (a b : M.R)
    {η : Exp₂} (hη : η.degree ≤ j) :
    (jet h U j (a * b)).coeff η = (jet h U j a * jet h U j b).coeff η := by
  rw [jetCoeff, ite_eq_left hη, ← seriesCoeff, map_mul]
  exact (MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul
    (series h U a) (series h U b) (Nat.lt_succ_of_le hη)).symm

/-- §3.5, (3.5). The table identifies both first derivatives of the pencil. -/
lemma pencilLinear (h : M.liftBounds P) (hu : M.tables U P) (i l : Fin 2) :
    coefficient h U (Finsupp.single l 1) (M.pencil i) =
      if l = i then atLift h (M.classOf U.W) else 0 := by
  rw [coefficientFormula]
  fin_cases l <;> simp [hu.2.2.2.2.2.2.1, apply_ite (atLift h)]

/-- §3.5. Keep the order bound even when the designated coefficient vanishes. -/
def Leading (S : Series₂) (η : Exp₂) (a : ℚ) : Prop :=
  ↑η.degree ≤ S.order ∧
    MvPowerSeries.homogeneousComponent η.degree S = MvPowerSeries.monomial η a

variable {S S' : Series₂} {η μ : Exp₂} {a b : ℚ}

/-- §3.5. Read all coefficients up to the designated homogeneous component. -/
lemma Leading.coeff (hs : Leading S η a) (hm : μ.degree ≤ η.degree) :
    MvPowerSeries.coeff μ S = if μ = η then a else 0 := by
  rcases hm.eq_or_lt with he | hl
  · have hc := congrArg (MvPowerSeries.coeff μ) hs.2
    rwa [MvPowerSeries.coeff_homogeneousComponent, ite_eq_left he,
      MvPowerSeries.coeff_monomial] at hc
  · rw [ite_eq_right (show μ ≠ η from fun e => hl.ne (congrArg Finsupp.degree e))]
    exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hl) hs.1)

/-- §3.5. The two order bounds force a single contributing pair of degrees. -/
lemma Leading.mul (hs : Leading S η a) (ht : Leading S' μ b) :
    Leading (S * S') (η + μ) (a * b) := by
  rw [Leading, map_add, Nat.cast_add]
  refine ⟨(add_le_add hs.1 ht.1).trans MvPowerSeries.le_order_mul, ?_⟩
  rw [MvPowerSeries.homogeneousComponent_mul_of_le_order hs.1 ht.1,
    hs.2, ht.2, MvPowerSeries.monomial_mul_monomial]

/-- §3.5. The zeroth power starts with the constant one. -/
lemma Leading.pow (hs : Leading S η a) (n : ℕ) :
    Leading (S ^ n) (n • η) (a ^ n) := by
  induction n with
  | zero =>
    simp only [zero_smul, pow_zero, Leading, map_zero, Nat.cast_zero]
    refine ⟨bot_le, MvPowerSeries.ext fun ν => ?_⟩
    simp [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_one,
      Finsupp.degree_eq_zero_iff]
  | succ n ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact ih.mul hs

/-- §3.5. The leading data in degree zero are just evaluation at the lift. -/
lemma leadingValue (h : M.liftBounds P) (U : M.Table) (g : M.R) :
    Leading (series h U g) 0 (atLift h g) := by
  rw [Leading, map_zero, Nat.cast_zero]
  refine ⟨bot_le, MvPowerSeries.ext fun ν => ?_⟩
  simp only [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_monomial,
    Finsupp.degree_eq_zero_iff]
  by_cases hν : ν = 0
  · subst ν
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, seriesValue]
  · simp [hν]

/-- §3.5. Center the two pencil variables at their projected integral values. -/
def centered (M : Model) (i : Fin 2) : Poly₂ :=
  X i - C (M.X (i.castLE (by decide)) : ℚ)

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. Centering kills degree zero.
The two table equations then identify the entire degree-one component. -/
lemma leadingCentered (h : M.liftBounds P) (hu : M.tables U P) (i : Fin 2) :
    Leading (series h U (aeval M.pencil (centered M i))) (Finsupp.single i 1)
      (atLift h (M.classOf U.W)) := by
  rw [Leading, Finsupp.degree_single, Nat.cast_one, centered, map_sub, aeval_X, aeval_C]
  constructor
  · rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, seriesValue,
      map_sub, atPencil, AlgHom.commutes]
    simp
  · apply MvPowerSeries.ext
    intro ν
    rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_monomial]
    by_cases hd : ν.degree = 1
    · have he : ∃ l, ν = Finsupp.single l 1 := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
        by_cases h₀ : ν 0 = 1
        · refine ⟨0, ?_⟩
          ext l
          fin_cases l <;> simp <;> omega
        · refine ⟨1, ?_⟩
          ext l
          fin_cases l <;> simp <;> omega
      obtain ⟨l, rfl⟩ := he
      rw [ite_eq_left hd, seriesCoeff, map_sub, pencilLinear h hu, coefficientScalar]
      simp [Finsupp.single_eq_single_iff]
    · have hne : ν ≠ Finsupp.single i 1 := fun he => hd (by rw [he, Finsupp.degree_single])
      simp [hd, hne]

/-- §3.5. A centered monomial in the two pencil variables. -/
def centeredProduct (M : Model) (η : Exp₂) : Poly₂ :=
  centered M 0 ^ η 0 * centered M 1 ^ η 1

/-- §3.5. Centering preserves the upper degree bound of each monomial. -/
lemma centeredDegree (M : Model) (η : Exp₂) :
    (centeredProduct M η).totalDegree ≤ η.degree := by
  have hc (i : Fin 2) : (centered M i ^ η i).totalDegree ≤ η i := by
    refine (totalDegree_pow _ _).trans ?_
    refine (Nat.mul_le_mul_left _ (totalDegree_sub_C_le _ _)).trans ?_
    simp
  rw [centeredProduct, Finsupp.degree_eq_sum, Fin.sum_univ_two]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hc 0) (hc 1))

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. Multiply the two centered
powers and the degree-zero component of the full prefactor. -/
lemma leadingProduct (h : M.liftBounds P) (hu : M.tables U P) (g : M.R) (η : Exp₂) :
    Leading (series h U (g * aeval M.pencil (centeredProduct M η))) η
      (atLift h g * atLift h (M.classOf U.W) ^ η.degree) := by
  have he : η 0 • Finsupp.single (0 : Fin 2) 1 + η 1 • Finsupp.single 1 1 = η := by
    ext i
    fin_cases i <;> simp
  rw [centeredProduct, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow,
    Finsupp.degree_eq_sum, Fin.sum_univ_two, pow_add]
  have hp := ((leadingCentered h hu 0).pow (η 0)).mul ((leadingCentered h hu 1).pow (η 1))
  rw [he] at hp
  simpa only [zero_add] using (leadingValue h U g).mul hp

/-- §3.5. Test one coefficient after substitution and multiplication by g. -/
def test (h : M.liftBounds P) (U : M.Table) (g : M.R) (μ : Exp₂) : Poly₂ →ₗ[ℚ] ℚ :=
  (coefficient h U μ).comp
    ((LinearMap.mulLeft ℚ g).comp (aeval M.pencil).toLinearMap)

/-- §3.5. The centered tests are diagonal through their own degree. -/
lemma centeredTest (h : M.liftBounds P) (hu : M.tables U P) (g : M.R)
    (hm : μ.degree ≤ η.degree) :
    test h U g μ (centeredProduct M η) =
      if μ = η then atLift h g * atLift h (M.classOf U.W) ^ η.degree else 0 :=
  (leadingProduct h hu g η).coeff hm

/-- §3.5. Normalize the centered monomials of one order by their diagonal values. -/
def layer (h : M.liftBounds P) (U : M.Table) (g : M.R) (n : ℕ) (b : Exp₂ → ℚ) : Poly₂ :=
  ∑ η ∈ (orders 2 n).filter (fun η => η.degree = n),
    (b η / (atLift h g * atLift h (M.classOf U.W) ^ n)) • centeredProduct M η

/-- §3.5. Each layer is a polynomial of degree at most its order. -/
lemma layerDegree (h : M.liftBounds P) (U : M.Table) (g : M.R) (n : ℕ) (b : Exp₂ → ℚ) :
    (layer h U g n b).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro η hη
  exact (totalDegree_smul_le _ _).trans
    ((centeredDegree M η).trans_eq (Finset.mem_filter.mp hη).2)

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. Only the matching monomial
can contribute, and its diagonal value cancels the normalization. -/
lemma layerTest (h : M.liftBounds P) (hu : M.tables U P) {g : M.R} (hg : atLift h g ≠ 0)
    (n : ℕ) (b : Exp₂ → ℚ) (hm : μ.degree ≤ n) :
    test h U g μ (layer h U g n b) = if μ.degree = n then b μ else 0 := by
  rw [layer, map_sum]
  have hoff (η : Exp₂) (he : η.degree = n) (hne : η ≠ μ) :
      test h U g μ ((b η / (atLift h g * atLift h (M.classOf U.W) ^ n)) •
        centeredProduct M η) = 0 := by
    rw [map_smul, centeredTest h hu g (hm.trans_eq he.symm), ite_eq_right hne.symm,
      smul_zero]
  by_cases he : μ.degree = n
  · rw [ite_eq_left he, Finset.sum_eq_single_of_mem μ
      (Finset.mem_filter.mpr ⟨memOrders.mpr hm, he⟩)
      (fun η hη => hoff η (Finset.mem_filter.mp hη).2)]
    rw [map_smul, centeredTest h hu g le_rfl, ite_eq_left rfl, he, smul_eq_mul]
    exact div_mul_cancel₀ _ (mul_ne_zero hg (pow_ne_zero _ (wNe h hu)))
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun η hη => hoff η (Finset.mem_filter.mp hη).2 ?_
    rintro rfl
    exact he (Finset.mem_filter.mp hη).2

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. Start at order zero and
correct just the residual family of the next order at every step. -/
theorem liftJets (h : M.liftBounds P) (hu : M.tables U P) {g : M.R} (hg : atLift h g ≠ 0)
    (j : ℕ) (b : Exp₂ → ℚ) :
    ∃ F : Poly₂, F.totalDegree ≤ j ∧ ∀ μ : Exp₂, μ.degree ≤ j → test h U g μ F = b μ := by
  induction j with
  | zero =>
    refine ⟨layer h U g 0 b, layerDegree .., fun μ hm => ?_⟩
    rw [layerTest h hu hg 0 b hm, ite_eq_left (Nat.eq_zero_of_le_zero hm)]
  | succ j ih =>
    obtain ⟨F, hf, hf'⟩ := ih
    let d (μ : Exp₂) := b μ - test h U g μ F
    refine ⟨F + layer h U g (j + 1) d, (totalDegree_add _ _).trans
      (max_le (Nat.le_succ_of_le hf) (layerDegree ..)), fun μ hm => ?_⟩
    rw [map_add, layerTest h hu hg _ d hm]
    split
    · exact add_sub_cancel _ _
    · rw [add_zero]
      exact hf' μ (by omega)

/-- Zhang–Xuan v3, §3.5, (3.5), p. 15. One bounded polynomial lifts
the target jet and also realizes its coefficients with separately truncated factors. -/
theorem jetSurjective (h : M.liftBounds P) (hu : M.tables U P) {g : M.R}
    (hg : atLift h g ≠ 0) (j : ℕ) (Q : Poly₂) (hq : Q.totalDegree ≤ j) :
    ∃ F : Poly₂, F.totalDegree ≤ j ∧ jet h U j (g * aeval M.pencil F) = Q ∧
      ∀ μ : Exp₂, μ.degree ≤ j →
        (jet h U j g * jet h U j (aeval M.pencil F)).coeff μ = Q.coeff μ := by
  obtain ⟨F, hf, hf'⟩ := liftJets h hu hg j (fun μ => Q.coeff μ)
  have he : jet h U j (g * aeval M.pencil F) = Q := by
    ext μ
    rw [jetCoeff]
    split
    next hm => exact hf' μ hm
    next hm =>
      symm
      apply notMem_support_iff.mp
      intro hμ
      exact hm ((le_totalDegree hμ).trans hq)
  refine ⟨F, hf, he, fun μ hm => ?_⟩
  rw [← jetProduct h U j _ _ hm, he]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Adjoining a
variable in a translated monomial only raises the top degree via its linear term. -/
lemma kernelTop {f : ℕ} (z : Fin f → ℤ) (I α : Fin f →₀ ℕ) (h : I.degree ≤ α.degree) :
    kernel z I α = if α = I then 1 else 0 := by
  induction I using Finsupp.induction₂ generalizing α with
  | zero =>
    simp only [kernel, monomial_zero', map_one, coeff_one, eq_comm]
  | add_single i n I _ hn ih =>
    clear hn
    induction n generalizing α with
    | zero => simpa using ih α (by simpa using h)
    | succ n step =>
      rw [Finsupp.single_add, ← add_assoc, map_add, Finsupp.degree_single] at h
      rw [Finsupp.single_add, ← add_assoc, kernelStep, step α (by omega),
        ite_eq_right (show α ≠ I + Finsupp.single i n from fun e => by rw [e] at h; omega),
        mul_zero, zero_add]
      by_cases hi : i ∈ α.support
      · have hle : Finsupp.single i 1 ≤ α :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hc := tsub_add_cancel_of_le hle
        have hd := congrArg Finsupp.degree hc
        rw [map_add, Finsupp.degree_single] at hd
        rw [ite_eq_left hi, step _ (by omega)]
        have he : α - Finsupp.single i 1 = I + Finsupp.single i n ↔
            α = I + Finsupp.single i n + Finsupp.single i 1 := by
          rw [← add_left_inj (Finsupp.single i 1), hc]
        simp only [he]
      · have hne : α ≠ I + Finsupp.single i n + Finsupp.single i 1 := by
          rintro rfl
          simp at hi
        rw [ite_eq_right hi, ite_eq_right hne]

/-- §7.1. Translate the label and b blocks independently over the integers. -/
def ordinary (z : Idx k → ℤ) (b : Fin 2 → ℤ) (I : Idx k →₀ ℕ) (B : Exp₂)
    (δ : Col k j) : ℚ :=
  (kernel z I δ.val.1 : ℚ) * kernel b B δ.val.2.1

/-- §7.1. If the sum of the two output degrees is large enough, the
only possible contribution has both ordinary exponents unchanged. -/
lemma ordinaryTop (z : Idx k → ℤ) (b : Fin 2 → ℤ) (I : Idx k →₀ ℕ) (B : Exp₂)
    (δ : Col k j) (h : I.degree + B.degree ≤ δ.val.1.degree + δ.val.2.1.degree) :
    ordinary z b I B δ = if δ.val.1 = I ∧ δ.val.2.1 = B then 1 else 0 := by
  unfold ordinary
  by_cases hi : I.degree < δ.val.1.degree
  · have hn : δ.val.1 ≠ I := fun e => hi.ne (congrArg Finsupp.degree e.symm)
    simp [kernelTop z I _ hi.le, hn]
  by_cases hb : B.degree < δ.val.2.1.degree
  · have hn : δ.val.2.1 ≠ B := fun e => hb.ne (congrArg Finsupp.degree e.symm)
    simp [kernelTop b B _ hb.le, hn]
  rw [kernelTop z I _ (by omega), kernelTop b B _ (by omega)]
  split_ifs <;> simp_all

/-- §7.1, Proposition 7.2. The square array of pencil rows for a common prefactor. -/
def pencilEntry (h : M.liftBounds P) (U : M.Table) (g : M.R) (z : Idx k → ℤ)
    (b : Fin 2 → ℤ) (ρ δ : Col k j) : ℚ :=
  ordinary z b ρ.val.1 ρ.val.2.1 δ * coefficient h U δ.val.2.2
    (g * (M.pencil 0 ^ ρ.val.2.2 0 * M.pencil 1 ^ ρ.val.2.2 1))

/-- §7.1. Substitute both pencil powers in a single term of the test polynomial. -/
lemma testMonomial (h : M.liftBounds P) (U : M.Table) (g : M.R) (η θ : Exp₂) (a : ℚ) :
    test h U g η (monomial θ a) = a * coefficient h U η
      (g * (M.pencil 0 ^ θ 0 * M.pencil 1 ^ θ 1)) := by
  change coefficient h U η (g * aeval M.pencil (monomial θ a)) = _
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    ← Algebra.smul_def, mul_smul_comm, map_smul, smul_eq_mul]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Expand F on
its original monomial support. The degree bound admits each such row. -/
lemma testRelation (h : M.liftBounds P) (U : M.Table) (g : M.R) (z : Idx k → ℤ)
    (b : Fin 2 → ℤ) (a : Col k j → ℚ)
    (ha : ∀ ρ, ∑ δ, a δ * pencilEntry h U g z b ρ δ = 0)
    (I : Idx k →₀ ℕ) (B : Exp₂) (F : Poly₂) (hf : I.degree + B.degree + F.totalDegree ≤ j) :
    ∑ δ, a δ * (ordinary z b I B δ * test h U g δ.val.2.2 F) = 0 := by
  rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum, testMonomial]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun θ hθ => ?_
  have hd : θ.degree ≤ F.totalDegree := le_totalDegree hθ
  let ρ : Col k j := ⟨(I, B, θ), memColumns.mpr (by dsimp only; omega)⟩
  rw [← mul_zero (F.coeff θ), ← ha ρ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  dsimp only [pencilEntry, ρ]
  ring

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Spend the remaining
degree on a single cone monomial and use ordinary triangularity on the rest. -/
lemma separateColumn (h : M.liftBounds P) (hu : M.tables U P) {g : M.R}
    (hg : atLift h g ≠ 0) (z : Idx k → ℤ) (b : Fin 2 → ℤ) (ρ : Col k j) :
    ∃ F : Poly₂, ρ.val.1.degree + ρ.val.2.1.degree + F.totalDegree ≤ j ∧
      ∀ δ : Col k j, ρ.val.1.degree + ρ.val.2.1.degree ≤ δ.val.1.degree + δ.val.2.1.degree →
        ordinary z b ρ.val.1 ρ.val.2.1 δ * test h U g δ.val.2.2 F =
          if δ = ρ then 1 else 0 := by
  have hr := memColumns.mp ρ.property
  let n := j - ρ.val.1.degree - ρ.val.2.1.degree
  have hθ : ρ.val.2.2.degree ≤ n := by unfold n; omega
  obtain ⟨F, hf, he, _⟩ := jetSurjective h hu hg n (monomial ρ.val.2.2 1)
    ((totalDegree_monomial_le _ _).trans hθ)
  refine ⟨F, by unfold n at hf; omega, fun δ hd => ?_⟩
  rw [ordinaryTop z b _ _ δ hd]
  split
  next heq =>
    have hδ := memColumns.mp δ.property
    rw [heq.1, heq.2] at hδ
    have hm : δ.val.2.2.degree ≤ n := by unfold n; omega
    have hc := congrArg (fun Q : Poly₂ => Q.coeff δ.val.2.2) he
    rw [jetCoeff, ite_eq_left hm, coeff_monomial] at hc
    have hiff : ρ.val.2.2 = δ.val.2.2 ↔ δ = ρ :=
      ⟨fun e => Subtype.ext (Prod.ext heq.1 (Prod.ext heq.2 e.symm)), by rintro rfl; rfl⟩
    rw [one_mul]
    simp only [hiff] at hc
    exact hc
  next hne =>
    have hδ : δ ≠ ρ := by rintro rfl; exact hne ⟨rfl, rfl⟩
    rw [zero_mul, ite_eq_right hδ]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. A nonzero
relation would survive the test separating its least ordinary degree column. -/
theorem pencilRank (h : M.liftBounds P) (hu : M.tables U P) {g : M.R}
    (hg : atLift h g ≠ 0) (z : Idx k → ℤ) (b : Fin 2 → ℤ) (j : ℕ) :
    LinearIndependent ℚ (fun δ : Col k j => fun ρ => pencilEntry h U g z b ρ δ) := by
  by_contra hn
  obtain ⟨a, ha, δ₀, h₀⟩ := Fintype.not_linearIndependent_iff.mp hn
  let s := Finset.univ.filter (fun δ => a δ ≠ 0)
  have hs : s.Nonempty := ⟨δ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩⟩
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image s
    (fun δ => δ.val.1.degree + δ.val.2.1.degree) hs
  obtain ⟨F, hf, hsep⟩ := separateColumn h hu hg z b ρ
  have hrel (r : Col k j) : ∑ δ, a δ * pencilEntry h U g z b r δ = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun ha r
  have he := testRelation h U g z b a hrel ρ.val.1 ρ.val.2.1 F hf
  rw [Finset.sum_eq_single_of_mem ρ (Finset.mem_univ _) (by
    intro δ _ hne
    by_cases hd : a δ = 0
    · rw [hd, zero_mul]
    · rw [hsep δ (hmin δ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)),
        ite_eq_right hne, mul_zero]), hsep ρ le_rfl, ite_eq_left rfl, mul_one] at he
  exact (Finset.mem_filter.mp hρ).2 he

/-- Zhang–Xuan v3, §7.1, p. 26. Translate the two ordinary blocks
and take the cone coefficient after inserting the whole prefactor. -/
def rowEntry (h : M.liftBounds P) (U : M.Table) (g : M.R) (z : Idx k → ℤ)
    (s : Key M k) (δ : Col k j) : ℚ :=
  ordinary z M.b s.1 s.2.1 δ * coefficient h U δ.val.2.2 (g * M.standard U s.2.2)

/-- §7.1, p. 26. Only the first list contributes to the first target. -/
def first (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (t N' : ℕ) :
    Matrix (Row U k t N') (Col k (ord₀ t)) ℚ :=
  Matrix.of fun r δ => match r with
    | .inl s => rowEntry h U 1 z s.val δ
    | .inr _ => 0

/-- §7.1, p. 26. The second target includes the power of the pencil
inside the jet. The third list has zero target entries by definition. -/
def second (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (t N' : ℕ) :
    Matrix (Row U k t N') (Col k (ord₀ t)) ℚ :=
  Matrix.of fun r δ => match r with
    | .inr (.inl s) => rowEntry h U (M.pencil 0 ^ (100 * t)) z s.val δ
    | _ => 0

/-- §7.1, Proposition 7.2. Choose the zero side before quantifying over columns. -/
lemma disjoint (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (t N' : ℕ)
    (r : Row U k t N') :
    (∀ δ, first h U z t N' r δ = 0) ∨ (∀ δ, second h U z t N' r δ = 0) := by
  cases r with
  | inl _ => exact Or.inr fun _ => rfl
  | inr _ => exact Or.inl fun _ => rfl

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Restrict to
the same degree-zero unit in each list to recover the two square arrays. -/
lemma pencilEntries (h : M.liftBounds P) (hk : 1 ≤ k) {ν : Fin M.D}
    (hu : U.u ν = 1) (hd : U.degree ν = 0) (z : Idx k → ℤ) (t N' : ℕ)
    (ρ δ : Col k (ord₀ t)) :
    first h U z t N' (RowCounts.firstRow hk hd t N' ρ) δ =
      pencilEntry h U 1 z M.b ρ δ ∧
    second h U z t N' (RowCounts.secondRow hk hd t N' ρ) δ =
      pencilEntry h U (M.pencil 0 ^ (100 * t)) z M.b ρ δ := by
  simp [first, second, RowCounts.firstRow, RowCounts.secondRow, RowCounts.pencilKey,
    rowEntry, pencilEntry, Model.standard, hu]

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. A relation on
each target restricts to its pencil copy. Both prefactors are units at the lift. -/
theorem rationalRanks (h : M.liftBounds P) (hu : M.tables U P) (hk : 1 ≤ k)
    (z : Idx k → ℤ) (t N' : ℕ) :
    LinearIndependent ℚ (fun δ => fun r => first h U z t N' r δ) ∧
    LinearIndependent ℚ (fun δ => fun r => second h U z t N' r δ) ∧
    ∀ r, (∀ δ, first h U z t N' r δ = 0) ∨ (∀ δ, second h U z t N' r δ = 0) := by
  obtain ⟨ν, hν, hd⟩ := RowCounts.unitIndex hu
  have he := pencilEntries h hk hν hd z t N'
  refine ⟨Fintype.linearIndependent_iff.mpr ?_, Fintype.linearIndependent_iff.mpr ?_,
    disjoint h U z t N'⟩
  · intro a ha
    apply Fintype.linearIndependent_iff.mp (pencilRank h hu (g := 1) (by simp) z M.b (ord₀ t)) a
    funext ρ
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, fun δ => (he ρ δ).1] using
      congrFun ha (RowCounts.firstRow hk hd t N' ρ)
  · intro a ha
    apply Fintype.linearIndependent_iff.mp
      (pencilRank h hu (pencilNe h (100 * t)) z M.b (ord₀ t)) a
    funext ρ
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, fun δ => (he ρ δ).2] using
      congrFun ha (RowCounts.secondRow hk hd t N' ρ)

/-- §7.1, Proposition 7.2. Undo the row numbering and cancel the common
nonzero rational scale in a relation on the reindexed columns. -/
lemma transferRank {I C : Type*} {r d L : ℕ} (A : Matrix I C ℚ)
    (ha : LinearIndependent ℚ (fun j => fun i => A i j))
    (u : Fin r ≃ I) (v : Fin d ≃ C) (hL : 0 < L) (S : Matrix (Fin r) (Fin d) ℤ)
    (hs : ∀ i j, (S i j : ℚ) = L * A (u i) (v j)) : Probe.fullRank S := by
  refine Fintype.linearIndependent_iff.mpr fun a he => ?_
  apply Fintype.linearIndependent_iff.mp (ha.comp v v.injective) a
  funext i
  have hi := congrFun he (u.symm i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hs,
    Equiv.apply_symm_apply] at hi
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply]
  apply (mul_eq_zero.mp (show (L : ℚ) * ∑ j, a j * A i (v j) = 0 from ?_)).resolve_left
    (Nat.cast_ne_zero.mpr hL.ne')
  rw [Finset.mul_sum]
  simpa only [mul_left_comm (L : ℚ)] using hi

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Transfer both
ranks and the row support dichotomy using one positive denominator
and the same two numberings for both targets. -/
theorem integerRanks (h : M.liftBounds P) (hu : M.tables U P) (hk : 1 ≤ k)
    (z : Idx k → ℤ) (t N' : ℕ) {r d L₀ : ℕ} (hL : 0 < L₀)
    (u : Fin r ≃ Row U k t N') (v : Fin d ≃ Col k (ord₀ t))
    (S₁ S₂ : Matrix (Fin r) (Fin d) ℤ)
    (h₁ : ∀ i j, (S₁ i j : ℚ) = L₀ * first h U z t N' (u i) (v j))
    (h₂ : ∀ i j, (S₂ i j : ℚ) = L₀ * second h U z t N' (u i) (v j)) :
    Probe.fullRank S₁ ∧ Probe.fullRank S₂ ∧ ∀ i, (∀ j, S₁ i j = 0) ∨ (∀ j, S₂ i j = 0) := by
  obtain ⟨ha, hb, hz⟩ := rationalRanks h hu hk z t N'
  refine ⟨transferRank _ ha u v hL S₁ h₁, transferRank _ hb u v hL S₂ h₂, fun i => ?_⟩
  rcases hz (u i) with hi | hi
  · left
    intro j
    have he := h₁ i j
    rw [hi, mul_zero] at he
    exact_mod_cast he
  · right
    intro j
    have he := h₂ i j
    rw [hi, mul_zero] at he
    exact_mod_cast he

end SmaleB.ConeTaylor
