import SmaleB.ConeTaylor
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# One common denominator for the integer targets

Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15 and §7.1, (7.2) and
Proposition 7.2, pp. 26–27. Work in the generated subring until
evaluation. This controls denominators of values at the lift, without
requiring integral standard coordinates of products in the cone.
-/

noncomputable section
namespace SmaleB.IntegralTargets

open ConeTaylor (atLift atClass atPencil coefficient jet ordinary rowEntry first second)
open RowExpansion (Key Row columns memColumns)

local notation "Exp₂" => (Fin 2 →₀ ℕ)
local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Col" k:max j:max => (Subtype (· ∈ columns k j))
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)

variable {M : Model} {P : ℝ} {U : M.Table} {k j t N' : ℕ}

/-- §3.5. Generate a subring of the full cone using the pencil and the table classes. -/
def integralRing (U : M.Table) : Subring M.R :=
  Subring.closure (Set.range M.pencil ∪ Set.range fun ν => M.classOf (U.u ν))

/-- §3.5. The first range contains both pencil elements. -/
lemma pencilMem (U : M.Table) (i : Fin 2) : M.pencil i ∈ integralRing U :=
  Subring.subset_closure (Or.inl ⟨i, rfl⟩)

/-- §3.5. The second range contains every generator class. -/
lemma generatorMem (U : M.Table) (ν : Fin M.D) : M.classOf (U.u ν) ∈ integralRing U :=
  Subring.subset_closure (Or.inr ⟨ν, rfl⟩)

/-- §3.5. A standard element is a product of three elements in the subring. -/
lemma standardMem (U : M.Table) (v : M.StdIndex) : M.standard U v ∈ integralRing U := by
  let B := integralRing U
  exact B.mul_mem (B.mul_mem (B.pow_mem (pencilMem U 0) v.1)
    (B.pow_mem (pencilMem U 1) v.2.1)) (generatorMem U v.2.2)

/-- §3.5, Lemma 3.3. Clearing one table denominator gives an integral linear combination. -/
lemma controlledMem {F : M.R} (hc : M.controlled U P F) :
    (U.den : M.R) * F ∈ integralRing U := by
  obtain ⟨w, hw, _⟩ := hc
  rw [hw, Finsupp.sum]
  exact (integralRing U).sum_mem fun v _ =>
    (integralRing U).mul_mem (intCast_mem _ _) (standardMem U v)

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Evaluate the two kinds
of generators integrally and propagate the witnesses by ring operations. -/
lemma evalIntegral (h : M.liftBounds P) (hu : M.tables U P) {F : M.R}
    (hF : F ∈ integralRing U) : ∃ z : ℤ, atLift h F = (z : ℚ) := by
  unfold integralRing at hF
  induction hF using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨ν, rfl⟩
    · exact ⟨_, atPencil h i⟩
    · rw [atClass]
      exact (hu.2.1 ν).2.2
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨1, by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨a, ha⟩ := ix
    obtain ⟨b, hb⟩ := iy
    exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩
  | neg x _ ix =>
    obtain ⟨a, ha⟩ := ix
    exact ⟨-a, by rw [map_neg, ha, Int.cast_neg]⟩
  | mul x y _ _ ix iy =>
    obtain ⟨a, ha⟩ := ix
    obtain ⟨b, hb⟩ := iy
    exact ⟨a * b, by rw [map_mul, ha, hb, Int.cast_mul]⟩

/-- §3.5. Use one factor of the table denominator per differentiation. -/
def scaledDiff (U : M.Table) (i : Fin 2) : Derivation ℚ M.R M.R :=
  (U.den : M.R) • U.diff i

/-- §3.5. Scaling the diagonal pencil rule clears the denominator of W. -/
lemma scaledPencil (hu : M.tables U P) (i l : Fin 2) :
    scaledDiff U i (M.pencil l) = if i = l then (U.den : M.R) * M.classOf U.W else 0 := by
  rw [scaledDiff, Derivation.smul_apply, smul_eq_mul, hu.2.2.2.2.2.2.1]
  split <;> simp

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Apply the table on
generators only. The product rule stays inside the generated subring. -/
lemma scaledMem (hu : M.tables U P) (i : Fin 2) {F : M.R} (hF : F ∈ integralRing U) :
    scaledDiff U i F ∈ integralRing U := by
  let B := integralRing U
  unfold integralRing at hF
  induction hF using Subring.closure_induction with
  | mem x hx =>
    have hp := scaledPencil hu
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _, _, hd⟩ := hu
    rcases hx with ⟨l, rfl⟩ | ⟨ν, rfl⟩
    · rw [hp]
      split
      · exact controlledMem hw
      · exact B.zero_mem
    · rw [scaledDiff, Derivation.smul_apply, smul_eq_mul]
      exact controlledMem (hd i ν)
  | zero => rw [map_zero]; exact B.zero_mem
  | one => simp
  | add x y _ _ ix iy => rw [map_add]; exact B.add_mem ix iy
  | neg x _ ix => rw [map_neg]; exact B.neg_mem ix
  | mul x y hx hy ix iy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem hx iy) (B.mul_mem hy ix)

/-- §3.5. The quotient after extracting a pencil power must still belong to the subring. -/
def HasPower (U : M.Table) (a : ℕ) (F : M.R) : Prop :=
  ∃ G ∈ integralRing U, F = M.pencil 0 ^ a * G

/-- §3.5. Combine the prefactor and the first exponent of a standard element. -/
lemma standardPower (U : M.Table) (q : ℕ) (v : M.StdIndex) :
    HasPower U (q + v.1) (M.pencil 0 ^ q * M.standard U v) := by
  refine ⟨M.pencil 1 ^ v.2.1 * M.classOf (U.u v.2.2),
    (integralRing U).mul_mem ((integralRing U).pow_mem (pencilMem U 1) _)
      (generatorMem U v.2.2), ?_⟩
  simp only [Model.standard, pow_add, mul_assoc]

variable {a : ℕ} {F : M.R}

/-- §3.5. Evaluate the factorization without dividing by the first projected coordinate. -/
lemma HasPower.evaluate (hf : HasPower U a F) (h : M.liftBounds P) (hu : M.tables U P) :
    ∃ z : ℤ, atLift h F = (M.X 0 : ℚ) ^ a * z := by
  obtain ⟨G, hg, rfl⟩ := hf
  obtain ⟨z, hz⟩ := evalIntegral h hu hg
  refine ⟨z, ?_⟩
  rw [map_mul, map_pow, atPencil, hz]
  rfl

/-- §3.5, (3.5). Direction one kills the entire first pencil power. -/
lemma HasPower.stepOne (hf : HasPower U a F) (hu : M.tables U P) :
    HasPower U a (scaledDiff U 1 F) := by
  obtain ⟨G, hg, rfl⟩ := hf
  refine ⟨_, scaledMem hu 1 hg, ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz_pow, scaledPencil hu]
  simp [smul_eq_mul]

/-- Zhang–Xuan v3, §3.5, Lemma 3.3 and §7.1, Proposition 7.2, p. 27.
For positive exponent factor the two Leibniz terms by the preceding power.
At exponent zero use stability of the subring directly. -/
lemma HasPower.stepZero (hf : HasPower U a F) (hu : M.tables U P) :
    HasPower U (a - 1) (scaledDiff U 0 F) := by
  obtain ⟨G, hg, rfl⟩ := hf
  cases a with
  | zero => exact ⟨_, scaledMem hu 0 hg, by simp⟩
  | succ b =>
    let B := integralRing U
    have hx := pencilMem U 0
    refine ⟨M.pencil 0 * scaledDiff U 0 G +
      G * ((↑(b + 1) : M.R) * scaledDiff U 0 (M.pencil 0)),
      B.add_mem (B.mul_mem hx (scaledMem hu 0 hg))
        (B.mul_mem hg (B.mul_mem (natCast_mem _ _) (scaledMem hu 0 hx))), ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.succ_sub_one, pow_succ]
    ring

/-- §3.5, (3.5). First retain the power through direction one,
then lose at most one factor per use of direction zero. -/
lemma HasPower.ordered (hf : HasPower U a F) (hu : M.tables U P) (r t : ℕ) :
    HasPower U (a - r) ((scaledDiff U 0)^[r] ((scaledDiff U 1)^[t] F)) := by
  have ht : HasPower U a ((scaledDiff U 1)^[t] F) := by
    induction t with
    | zero => exact hf
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.stepOne hu
  induction r with
  | zero => exact ht
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact ih.stepZero hu

/-- §3.5. Natural scalar multiplication commutes with each additive derivative. -/
lemma iterateScale (U : M.Table) (i : Fin 2) (n : ℕ) (F : M.R) :
    (scaledDiff U i)^[n] F = (U.den : M.R) ^ n * (U.diff i)^[n] F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', scaledDiff,
      Derivation.smul_apply, smul_eq_mul, ← Nat.cast_pow, ← nsmul_eq_mul (U.den ^ n),
      map_nsmul, nsmul_eq_mul, Nat.cast_pow, pow_succ', mul_assoc]

/-- §3.5, (3.5). Move the inner natural scalar through the additive
outer iterate, leaving the order of the two derivations unchanged. -/
lemma orderedScale (U : M.Table) (r t : ℕ) (F : M.R) :
    (scaledDiff U 0)^[r] ((scaledDiff U 1)^[t] F) =
      (U.den : M.R) ^ (r + t) * (U.diff 0)^[r] ((U.diff 1)^[t] F) := by
  rw [iterateScale, iterateScale, ← Nat.cast_pow, ← Nat.cast_pow, ← nsmul_eq_mul,
    ← nsmul_eq_mul, show ⇑(U.diff 0) = ⇑(U.diff 0).toLinearMap from rfl,
    ← Module.End.pow_apply, map_nsmul, Module.End.pow_apply, smul_smul, ← pow_add,
    nsmul_eq_mul, Nat.cast_pow]

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Evaluate after both
scaled blocks. Only the outer block reduces the retained exponent. -/
theorem orderedIntegral (h : M.liftBounds P) (hu : M.tables U P) (hf : HasPower U a F)
    (r t : ℕ) : ∃ z : ℤ,
    (U.den : ℚ) ^ (r + t) * atLift h ((U.diff 0)^[r] ((U.diff 1)^[t] F)) =
      (M.X 0 : ℚ) ^ (a - r) * z := by
  obtain ⟨z, hz⟩ := (hf.ordered hu r t).evaluate h hu
  rw [orderedScale, map_mul, map_pow, map_natCast] at hz
  exact ⟨z, hz⟩

/-- §3.5. A single denominator for all total orders through j. -/
def scale (U : M.Table) (j : ℕ) : ℕ := j.factorial * U.den ^ j

/-- §3.5. The table denominator and the factorial are positive, even at order zero. -/
lemma scalePos (hu : M.tables U P) (j : ℕ) : 0 < scale U j :=
  Nat.mul_pos (Nat.factorial_pos j) (pow_pos hu.2.2.2.2.2.2.2.2.1 j)

/-- §3.5, Lemma 3.3. Use the binomial coefficient and then factorial divisibility. -/
lemma factorialFactor {r t j : ℕ} (hrt : r + t ≤ j) :
    ∃ d : ℕ, j.factorial = r.factorial * t.factorial * d :=
  (Nat.factorial_mul_factorial_dvd_factorial_add r t).trans
    (Nat.factorial_dvd_factorial hrt)

/-- §3.5, Lemma 3.3. Cancel only the factorials in ℚ. The unused
derivatives contribute a further nonnegative power of the denominator. -/
lemma absorbFactorial (U : M.Table) {r t j : ℕ} (hrt : r + t ≤ j) :
    ∃ c : ℕ, ∀ v : ℚ, (scale U j : ℚ) * (v / (r.factorial * (t.factorial : ℚ))) =
      c * ((U.den : ℚ) ^ (r + t) * v) := by
  obtain ⟨d, hd⟩ := factorialFactor hrt
  refine ⟨d * U.den ^ (j - (r + t)), fun v => ?_⟩
  have hp : U.den ^ j = U.den ^ (j - (r + t)) * U.den ^ (r + t) := by
    rw [← pow_add, Nat.sub_add_cancel hrt]
  rw [scale, hd, hp]
  push_cast
  field_simp

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. Apply the factorial
identity to the ordered evaluation before multiplying integer witnesses. -/
theorem coefficientMultiple (h : M.liftBounds P) (hu : M.tables U P) (hf : HasPower U a F)
    {η : Exp₂} (hη : η.degree ≤ j) :
    ∃ w : ℤ, (scale U j : ℚ) * coefficient h U η F = (M.X 0 : ℚ) ^ (a - η 0) * w := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hη
  obtain ⟨c, hc⟩ := absorbFactorial U hη
  obtain ⟨z, hz⟩ := orderedIntegral h hu hf (η 0) (η 1)
  refine ⟨(c : ℤ) * z, ?_⟩
  rw [ConeTaylor.coefficientFormula, hc, hz, Int.cast_mul, Int.cast_natCast, mul_left_comm]

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, pp. 14–15. A nonzero truncated
coefficient has degree at most j. Keep the prefactor inside the jet so
the residual integer has the same denominator bound as for q = 0. -/
theorem standardJet (h : M.liftBounds P) (hu : M.tables U P) (q : ℕ) (v : M.StdIndex)
    (j : ℕ) (η : Exp₂) : ∃ w : ℤ,
    (scale U j : ℚ) * (jet h U j (M.pencil 0 ^ q * M.standard U v)).coeff η =
      (M.X 0 : ℚ) ^ (q + v.1 - η 0) * w := by
  by_cases hz : (jet h U j (M.pencil 0 ^ q * M.standard U v)).coeff η = 0
  · exact ⟨0, by rw [hz, Int.cast_zero, mul_zero, mul_zero]⟩
  have hη : η.degree ≤ j :=
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hz)).trans
      (ConeTaylor.jetDegree h U j _)
  rw [ConeTaylor.jetCoeff, ite_eq_left hη]
  exact coefficientMultiple h hu (standardPower U q v) hη

/-- §7.1, (7.2). Bound j! by (t+2)^j and use the table's logarithmic cost. -/
lemma scaleLog (hu : M.tables U P) (hjt : j ≤ t) :
    Real.log (scale U j) ≤ (j : ℝ) * (Real.log ((t : ℝ) + 2) + P) := by
  obtain ⟨_, _, _, _, _, _, _, _, hm, hlog, _⟩ := hu
  have hf := (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left (show j ≤ t + 2 by omega) j)
  have hf' : (j.factorial : ℝ) ≤ ((t : ℝ) + 2) ^ j := by exact_mod_cast hf
  have hfpos : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hmp : (0 : ℝ) < U.den := Nat.cast_pos.mpr hm
  have hlf := Real.log_le_log hfpos hf'
  rw [Real.log_pow] at hlf
  rw [scale, Nat.cast_mul, Nat.cast_pow, Real.log_mul hfpos.ne' (pow_pos hmp j).ne',
    Real.log_pow, mul_add]
  exact add_le_add hlf (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg j))

/-- Zhang–Xuan v3, §7.1, (7.2), p. 26. Here the exponent of the table
denominator is exactly j₀. Both log costs are nonnegative, so j₀ ≤ t
suffices, with no lower threshold on t or extra model exponent. -/
theorem targetScale (hu : M.tables U P) (t : ℕ) :
    0 < scale U (ord₀ t) ∧
    Real.log (scale U (ord₀ t)) ≤ (t : ℝ) * (P + Real.log ((t : ℝ) + 2)) := by
  have hj : ord₀ t ≤ t := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  refine ⟨scalePos hu _, (scaleLog hu hj).trans ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hm, hlog, _⟩ := hu
  have hp : 0 ≤ P :=
    (Real.log_nonneg (show (1 : ℝ) ≤ U.den by exact_mod_cast hm)).trans hlog
  rw [add_comm P]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (add_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])) hp)

/-- §7.1. Both ordinary translations have integer coefficients before extending scalars. -/
lemma ordinaryIntegral (z : Idx k → ℤ) (b : Fin 2 → ℤ) (I : Idx k →₀ ℕ) (B : Exp₂)
    (δ : Col k j) : ∃ c : ℤ, ordinary z b I B δ = (c : ℚ) := by
  exact ⟨ResponseLift.kernel z I δ.val.1 * ResponseLift.kernel b B δ.val.2.1,
    (Int.cast_mul _ _).symm⟩

/-- Zhang–Xuan v3, §7.1, pp. 26–27. The column budget bounds the
number of differentiations in direction zero. Absorb any extra pencil
power and both translation coefficients into the integer witness. -/
lemma rowMultiple (h : M.liftBounds P) (hu : M.tables U P) (q : ℕ) (z : Idx k → ℤ)
    (s : Key M k) (δ : Col k j) :
    ∃ w : ℤ, (scale U j : ℚ) * rowEntry h U (M.pencil 0 ^ q) z s δ =
      (M.X 0 : ℚ) ^ (q - j) * w := by
  have hη : δ.val.2.2.degree ≤ j :=
    (Nat.le_add_left _ _).trans (memColumns.mp δ.property)
  have he : q - j ≤ q + s.2.2.1 - δ.val.2.2 0 := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hη
    omega
  obtain ⟨c, hc⟩ := ordinaryIntegral z M.b s.1 s.2.1 δ
  obtain ⟨w, hw⟩ := standardJet h hu q s.2.2 j δ.val.2.2
  rw [ConeTaylor.jetCoeff, ite_eq_left hη, ← Nat.add_sub_of_le he, pow_add] at hw
  refine ⟨c * (M.X 0 ^ (q + s.2.2.1 - δ.val.2.2 0 - (q - j)) * w), ?_⟩
  rw [rowEntry, hc, mul_left_comm, hw, mul_assoc, mul_left_comm, Int.cast_mul,
    Int.cast_mul, Int.cast_pow]

/-- §7.1, (7.2). On the first list use the trivial prefactor, and use
the zero witness on both other lists. -/
lemma firstIntegral (h : M.liftBounds P) (hu : M.tables U P) (z : Idx k → ℤ)
    (r : Row U k t N') (δ : Col k (ord₀ t)) :
    ∃ w : ℤ, (scale U (ord₀ t) : ℚ) * first h U z t N' r δ = (w : ℚ) := by
  cases r with
  | inl s =>
    simpa [first] using rowMultiple h hu 0 z s.val δ
  | inr _ => exact ⟨0, by simp [first]⟩

/-- Zhang–Xuan v3, §7.1, (7.2) and Proposition 7.2, pp. 26–27.
Apply the same denominator after retaining the pencil power inside
the second jet. The first and third lists have zero second target. -/
theorem secondMultiple (h : M.liftBounds P) (hu : M.tables U P) (z : Idx k → ℤ)
    (r : Row U k t N') (δ : Col k (ord₀ t)) :
    ∃ w : ℤ, (scale U (ord₀ t) : ℚ) * second h U z t N' r δ =
      (M.X 0 : ℚ) ^ (100 * t - ord₀ t) * w := by
  rcases r with _ | s | _
  · exact ⟨0, by simp [second]⟩
  · exact rowMultiple h hu (100 * t) z s.val δ
  · exact ⟨0, by simp [second]⟩

/-- §7.1. Enumerate the disjoint union, preserving the tag of each row. -/
def rowIndex (U : M.Table) (k t N' : ℕ) :
    Fin (Fintype.card (Row U k t N')) ≃ Row U k t N' :=
  (Fintype.equivFin _).symm

/-- §7.1. Enumerate the actual finite column set at the ordinary target order. -/
def columnIndex (k t : ℕ) : Fin (columns k (ord₀ t)).card ≃ Col k (ord₀ t) :=
  (columns k (ord₀ t)).equivFin.symm

/-- §7.1. For a rational integer product the reduced signed numerator
recovers the value and is divisible by the specified factor. -/
lemma numeratorSpec {v : ℚ} {c w : ℤ} (hv : v = (c : ℚ) * w) :
    (v.num : ℚ) = v ∧ c ∣ v.num := by
  rw [← Int.cast_mul] at hv
  rw [hv, Rat.num_intCast]
  exact ⟨rfl, dvd_mul_right _ _⟩

/-- Zhang–Xuan v3, §7.1, p. 26. Use one scale and the same two
enumerations for both matrices. All data are fixed before varying the prime. -/
def target (h : M.liftBounds P) (U : M.Table) (z : Idx k → ℤ) (t N' : ℕ) : Target where
  f := 4 * (k + 1) + 4
  r := Fintype.card (Row U k t N')
  d := (columns k (ord₀ t)).card
  z := z
  S₁ := Matrix.of fun i l => ((scale U (ord₀ t) : ℚ) *
    first h U z t N' (rowIndex U k t N' i) (columnIndex k t l)).num
  S₂ := Matrix.of fun i l => ((scale U (ord₀ t) : ℚ) *
    second h U z t N' (rowIndex U k t N' i) (columnIndex k t l)).num

/-- Zhang–Xuan v3, §7.1, (7.2) and Proposition 7.2, pp. 26–27.
Re-embed both numerators exactly and keep divisibility over the integers. -/
theorem targetEntries (h : M.liftBounds P) (hu : M.tables U P) (z : Idx k → ℤ) (t N' : ℕ) :
    let A := target h U z t N'
    ∀ (i : Fin A.r) (l : Fin A.d),
      (A.S₁ i l : ℚ) = scale U (ord₀ t) *
        first h U z t N' (rowIndex U k t N' i) (columnIndex k t l) ∧
      (A.S₂ i l : ℚ) = scale U (ord₀ t) *
        second h U z t N' (rowIndex U k t N' i) (columnIndex k t l) ∧
      M.X 0 ^ (100 * t - ord₀ t) ∣ A.S₂ i l := by
  intro A i l
  obtain ⟨w, hw⟩ := firstIntegral h hu z (rowIndex U k t N' i) (columnIndex k t l)
  obtain ⟨v, hv⟩ := secondMultiple h hu z (rowIndex U k t N' i) (columnIndex k t l)
  rw [← Int.cast_pow] at hv
  exact ⟨(numeratorSpec (c := 1) (w := w) (by rw [Int.cast_one, one_mul]; exact hw)).1,
    numeratorSpec hv⟩

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, pp. 26–27. Transfer both
ranks through the exact identities, choosing the zero side for the entire row. -/
theorem targetRanks (h : M.liftBounds P) (hu : M.tables U P) (hk : 1 ≤ k)
    (z : Idx k → ℤ) (t N' : ℕ) :
    let A := target h U z t N'
    Probe.fullRank A.S₁ ∧ Probe.fullRank A.S₂ ∧
    ∀ i, (∀ l, A.S₁ i l = 0) ∨ (∀ l, A.S₂ i l = 0) := by
  intro A
  have he := targetEntries h hu z t N'
  exact ConeTaylor.integerRanks h hu hk z t N' (scalePos hu (ord₀ t))
    (rowIndex U k t N') (columnIndex k t) A.S₁ A.S₂
    (fun i l => (he i l).1) (fun i l => (he i l).2.1)

variable {r d : ℕ} {S : Matrix (Fin r) (Fin d) ℤ}

/-- §7.1, Proposition 7.2. The first column in a nonempty independent family is nonzero. -/
lemma nonzeroEntry (hs : Probe.fullRank S) (hd : 0 < d) :
    ∃ i l, S i l ≠ 0 := by
  unfold Probe.fullRank at hs
  by_contra! hz
  apply hs.ne_zero ⟨0, hd⟩
  funext i
  simp [hz]

/-- §7.1, Proposition 7.2. A nonzero entry gives a positive supremum
of absolute values and prevents the content from being zero. -/
lemma sizeContentPos (hs : Probe.fullRank S) (hd : 0 < d) :
    0 < Probe.size S ∧ 0 < Probe.content S := by
  obtain ⟨i, l, hi⟩ := nonzeroEntry hs hd
  have ha := Int.natAbs_pos.mpr hi
  have hm := Finset.mem_univ (i, l)
  exact ⟨Nat.cast_pos.mpr (ha.trans_le (Finset.le_sup
    (f := fun p : Fin r × Fin d => (S p.1 p.2).natAbs) hm)),
    Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨(i, l), hm, ha.ne'⟩)⟩

/-- §7.1, Proposition 7.2. Pass the signed power to natural absolute
values and then take the gcd over all entries. -/
lemma contentDvd {x : ℤ} {e : ℕ} (hs : ∀ i l, x ^ e ∣ S i l) :
    x.natAbs ^ e ∣ Probe.content S := by
  rw [← Int.natAbs_pow]
  exact Finset.dvd_gcd fun p _ => Int.natAbs_dvd_natAbs.mpr (hs p.1 p.2)

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, p. 27. Use (3.1) before
taking logs of the power bound supplied by positive divisibility. -/
lemma pencilLog (h : M.liftBounds P) {e C : ℕ} (hc : 0 < C)
    (hdiv : (M.X 0).natAbs ^ e ∣ C) :
    (e : ℝ) * M.height ≤ Real.log C := by
  have hx := h.2.2.2.2.1
  have hxpos := (Real.exp_pos _).trans_le hx
  have hlog := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hlog
  have hle : (((M.X 0).natAbs ^ e : ℕ) : ℝ) ≤ C :=
    Nat.cast_le.mpr (Nat.le_of_dvd hc hdiv)
  rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at hle
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg e)).trans ?_
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos hxpos e) hle

/-- Zhang–Xuan v3, §7.1, Proposition 7.2, p. 27. Full rank gives
positive contents. The second content carries the full power into the
lcm, and j₀ ≤ t makes the cast of the exponent exact. -/
theorem targetDivisor (h : M.liftBounds P) (hu : M.tables U P) (hk : 1 ≤ k)
    (z : Idx k → ℤ) (t N' : ℕ) :
    let A := target h U z t N'
    let c₁ := Probe.content A.S₁
    let c₂ := Probe.content A.S₂
    0 < Probe.size A.S₁ ∧ 0 < Probe.size A.S₂ ∧
    0 < c₁ ∧ 0 < c₂ ∧ (M.X 0).natAbs ^ (100 * t - ord₀ t) ∣ c₂ ∧
    0 < Nat.lcm c₁ c₂ ∧
    (100 * (t : ℝ) - (ord₀ t : ℕ)) * M.height ≤ Real.log (Nat.lcm c₁ c₂ : ℝ) := by
  intro A c₁ c₂
  obtain ⟨hr₁, hr₂, _⟩ := targetRanks h hu hk z t N'
  have hd : 0 < A.d := RowCounts.columnPos k (ord₀ t)
  obtain ⟨hp₁, hc₁⟩ := sizeContentPos hr₁ hd
  obtain ⟨hp₂, hc₂⟩ := sizeContentPos hr₂ hd
  have hdiv : (M.X 0).natAbs ^ (100 * t - ord₀ t) ∣ c₂ :=
    contentDvd (S := A.S₂) fun i l => (targetEntries h hu z t N' i l).2.2
  have hc := Nat.lcm_pos hc₁ hc₂
  refine ⟨hp₁, hp₂, hc₁, hc₂, hdiv, hc, ?_⟩
  have hj : ord₀ t ≤ t := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have he : ord₀ t ≤ 100 * t := by omega
  have hl := pencilLog h hc (hdiv.trans (Nat.dvd_lcm_right c₁ c₂))
  rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_ofNat] at hl
  exact hl

/-- Zhang–Xuan v3, §7.1, (7.2)–(7.3) and Proposition 7.2, pp. 26–27.
Combine the counts, exact entries, ranks and finite-place bound for
one target. For dense input length s and P = (s+2)^a, the scale bound
uses only the supplied exponent a and has absolute log coefficient one. -/
theorem targetArithmetic (h : M.liftBounds P) (hu : M.tables U P) (hk : 1 ≤ k)
    (z : Idx k → ℤ) (t N' : ℕ) :
    let A := target h U z t N'
    let L₀ := scale U (ord₀ t)
    let c₁ := Probe.content A.S₁
    let c₂ := Probe.content A.S₂
    A.z = z ∧ A.f = 4 * (k + 1) + 4 ∧
    A.d = Nat.choose (ord₀ t + (A.f + 4)) (A.f + 4) ∧ 0 < A.d ∧ 2 * A.d ≤ A.r ∧
    0 < L₀ ∧ Real.log L₀ ≤ (t : ℝ) * (P + Real.log ((t : ℝ) + 2)) ∧
    (∀ (i : Fin A.r) (l : Fin A.d),
      (A.S₁ i l : ℚ) = L₀ * first h U z t N' (rowIndex U k t N' i) (columnIndex k t l) ∧
      (A.S₂ i l : ℚ) = L₀ * second h U z t N' (rowIndex U k t N' i) (columnIndex k t l) ∧
      M.X 0 ^ (100 * t - ord₀ t) ∣ A.S₂ i l) ∧
    Probe.fullRank A.S₁ ∧ Probe.fullRank A.S₂ ∧
    (∀ i, (∀ l, A.S₁ i l = 0) ∨ (∀ l, A.S₂ i l = 0)) ∧
    0 < Probe.size A.S₁ ∧ 0 < Probe.size A.S₂ ∧
    0 < c₁ ∧ 0 < c₂ ∧ (M.X 0).natAbs ^ (100 * t - ord₀ t) ∣ c₂ ∧
    0 < Nat.lcm c₁ c₂ ∧
    (100 * (t : ℝ) - (ord₀ t : ℕ)) * M.height ≤ Real.log (Nat.lcm c₁ c₂ : ℝ) := by
  intro A L₀ c₁ c₂
  obtain ⟨hpos, hlog⟩ := targetScale hu t
  obtain ⟨hr₁, hr₂, hdis⟩ := targetRanks h hu hk z t N'
  exact ⟨rfl, rfl, RowCounts.columnCard k (ord₀ t), RowCounts.columnPos k (ord₀ t),
    RowCounts.twiceColumns hu hk t N', hpos, hlog, targetEntries h hu z t N',
    hr₁, hr₂, hdis, targetDivisor h hu hk z t N'⟩

end SmaleB.IntegralTargets
