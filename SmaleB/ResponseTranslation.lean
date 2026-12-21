import SmaleB.Pairing
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Weight

/-!
# Ordinary translation and the common integral lift

Zhang–Xuan v3, §8.2, pp. 29–30, (8.7)–(8.8). The input polynomials
already include M₀. We translate their ordinary coefficients, collect
the extraction coefficients on the common basis, then reduce one array
per column before applying it to all three signed lists.
-/

noncomputable section
namespace SmaleB.ResponseLift

open MvPolynomial

variable {f : ℕ}

/-- The complete set of ordinary exponents through degree `h`. -/
def orders (f h : ℕ) : Finset (Fin f →₀ ℕ) :=
  (Finsupp.finite_of_degree_le h).toFinset

/-- Degree counts the multiplicities over the support, as in `Rows.responses`. -/
@[simp] theorem memOrders {I : Fin f →₀ ℕ} {h : ℕ} :
    I ∈ orders f h ↔ I.degree ≤ h :=
  Set.Finite.mem_toFinset _

/-- Count the box containing all the allowed exponents, including the empty tuple. -/
theorem cardOrders (f h : ℕ) : (orders f h).card ≤ (h + 1) ^ f := by
  let box (I : ↥(orders f h)) (i : Fin f) : Fin (h + 1) :=
    ⟨I.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i I.val).trans (memOrders.mp I.property))⟩
  have hinj : Function.Injective box := by
    intro I J hIJ
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun hIJ i))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective box hinj

/-- Ordinary translation in the label variables of (8.7). -/
def shift (z : Fin f → ℤ) : MvPolynomial (Fin f) ℤ →ₐ[ℤ] MvPolynomial (Fin f) ℤ :=
  bind₁ fun i => C (z i) + X i

/-- Zhang–Xuan v3, §8.2, p. 29. Translate at the auxiliary label first,
then by the difference to the target, checking the substitution on variables. -/
theorem shiftCompose (z z₀ : Fin f → ℤ) (P : MvPolynomial (Fin f) ℤ) :
    shift (z₀ - z) (shift z P) = shift z₀ P := by
  unfold shift
  rw [bind₁_bind₁]
  simp only [map_add, bind₁_C_right, bind₁_X_right, Pi.sub_apply]
  simp only [← add_assoc, ← map_add, add_sub_cancel]

/-- Coefficient of a translated ordinary monomial, including the zero entries
outside the componentwise order in (8.7). -/
def kernel (z : Fin f → ℤ) (I α : Fin f →₀ ℕ) : ℤ :=
  (shift z (monomial I 1)).coeff α

/-- One more input variable contributes its constant and linear terms separately. -/
theorem kernelStep (z : Fin f → ℤ) (I α : Fin f →₀ ℕ) (i : Fin f) :
    kernel z (I + Finsupp.single i 1) α = z i * kernel z I α +
      if i ∈ α.support then kernel z I (α - Finsupp.single i 1) else 0 := by
  unfold kernel shift
  rw [monomial_add_single, pow_one, map_mul, bind₁_X_right, mul_add,
    mul_comm _ (C _), AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_mul_X']

/-- Zhang–Xuan v3, §8.2, (8.7), p. 29. Each constant factor supplies
two powers of ℓ. Taking the variable term lowers the output degree by one. -/
theorem kernelDvd {ℓ : ℕ} {Δ : Fin f → ℤ} (hΔ : ∀ i, (ℓ : ℤ) ^ 2 ∣ Δ i)
    (I α : Fin f →₀ ℕ) :
    (ℓ : ℤ) ^ (2 * (I.degree - α.degree)) ∣ kernel Δ I α := by
  induction I using Finsupp.induction₂ generalizing α with
  | zero => simp
  | add_single i n I _ hn ih =>
    clear hn
    induction n generalizing α with
    | zero => simpa using ih α
    | succ n step =>
      rw [Finsupp.single_add, ← add_assoc, kernelStep, map_add, Finsupp.degree_single]
      apply dvd_add
      · have hd := mul_dvd_mul (hΔ i) (step α)
        rw [← pow_add] at hd
        refine dvd_trans ?_ hd
        exact pow_dvd_pow _ (by omega)
      · split
        next hi =>
          have hle : Finsupp.single i 1 ≤ α :=
            Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
          have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single] at he
          refine dvd_trans ?_ (step (α - Finsupp.single i 1))
          exact pow_dvd_pow _ (by omega)
        next => exact dvd_zero _

/-- Zhang–Xuan v3, §8.2, p. 30. The constant and variable terms together
cost at most one factor of `1 + Z` per input variable. -/
theorem kernelBound {z : Fin f → ℤ} {Z : ℝ} (hZ : 0 ≤ Z)
    (hz : ∀ i, |(z i : ℝ)| ≤ Z) (I α : Fin f →₀ ℕ) :
    |(kernel z I α : ℝ)| ≤ (1 + Z) ^ I.degree := by
  induction I using Finsupp.induction₂ generalizing α with
  | zero =>
    simp only [kernel, monomial_zero', map_one, coeff_one, map_zero, pow_zero]
    split <;> simp
  | add_single i n I _ hn ih =>
    clear hn
    induction n generalizing α with
    | zero => simpa using ih α
    | succ n step =>
      rw [Finsupp.single_add, ← add_assoc, kernelStep, map_add, Finsupp.degree_single,
        pow_succ', add_mul, one_mul, add_comm (_ ^ _) (Z * _), Int.cast_add, Int.cast_mul]
      apply (abs_add_le _ _).trans
      apply add_le_add
      · rw [abs_mul]
        exact mul_le_mul (hz i) (step α) (abs_nonneg _) hZ
      · split
        · exact step _
        · rw [Int.cast_zero, abs_zero]
          positivity

/-- Expand on any finite superset of the support. Translation fixes the
integer factors, leaving one kernel entry per input monomial. -/
theorem shiftCoeff (z : Fin f → ℤ) (P : MvPolynomial (Fin f) ℤ)
    (α : Fin f →₀ ℕ) {S : Finset (Fin f →₀ ℕ)} (hS : P.support ⊆ S) :
    (shift z P).coeff α = ∑ I ∈ S, kernel z I α * P.coeff I := by
  calc
    _ = ∑ I ∈ P.support, kernel z I α * P.coeff I := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hm : monomial I (P.coeff I) = C (P.coeff I) * monomial I 1 := by
        rw [C_mul_monomial, mul_one]
      unfold kernel shift
      rw [hm, map_mul, bind₁_C_right, coeff_C_mul, mul_comm]
    _ = _ := Finset.sum_subset hS fun I _ hI => by
      rw [MvPolynomial.notMem_support_iff.mp hI, mul_zero]

/-- Zhang–Xuan v3, §8.2, p. 30. Count the support inside the degree box
and apply the monomial bound to each summand of the translated coefficient. -/
theorem shiftBound {z : Fin f → ℤ} {P : MvPolynomial (Fin f) ℤ} {h : ℕ} {C Z : ℝ}
    (hdeg : P.totalDegree ≤ h) (hC : 0 ≤ C) (hc : ∀ I, |(P.coeff I : ℝ)| ≤ C)
    (hZ : 0 ≤ Z) (hz : ∀ i, |(z i : ℝ)| ≤ Z) (α : Fin f →₀ ℕ) :
    |((shift z P).coeff α : ℝ)| ≤ ((h : ℝ) + 1) ^ f * C * (1 + Z) ^ h := by
  have hs : P.support ⊆ orders f h := fun _ hI =>
    memOrders.mpr ((le_totalDegree hI).trans hdeg)
  rw [shiftCoeff z P α hs, Int.cast_sum, mul_assoc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ (orders f h).card • (C * (1 + Z) ^ h) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun I hI => ?_
      rw [Int.cast_mul, abs_mul, mul_comm]
      exact mul_le_mul (hc I) ((kernelBound hZ hz I α).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right hZ) (memOrders.mp hI))) (abs_nonneg _) hC
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cardOrders f h) (by positivity)

/-- Zhang–Xuan v3, §8.2, (8.7), p. 29. Expand at the difference of labels
and discard only terms above J, which supply at least J + 2 powers of ℓ. -/
theorem translateCoeff {J b ℓ : ℕ} {z z₀ : Fin f → ℤ}
    (hb : b ≤ J) (hz : ∀ i, z i ≡ z₀ i [ZMOD (ℓ : ℤ) ^ 2])
    {α : Fin f →₀ ℕ} (hα : 2 * α.degree ≤ J) (P : MvPolynomial (Fin f) ℤ) :
    (shift z₀ P).coeff α ≡
      ∑ I ∈ orders f J, kernel (z₀ - z) I α * (shift z P).coeff I [ZMOD (ℓ : ℤ) ^ b] := by
  have hΔ : ∀ i, (ℓ : ℤ) ^ 2 ∣ (z₀ - z) i := fun i => Int.modEq_iff_dvd.mp (hz i)
  let S := orders f J ∪ (shift z P).support
  have hS : (shift z P).support ⊆ S := Finset.subset_union_right
  have hE : orders f J ⊆ S := Finset.subset_union_left
  rw [← shiftCompose z z₀ P, shiftCoeff _ _ _ hS]
  symm
  rw [Int.modEq_iff_dvd, ← Finset.sum_sdiff_eq_sub hE]
  refine Finset.dvd_sum fun I hI => dvd_mul_of_dvd_left ?_ _
  have hlt : J < I.degree := lt_of_not_ge (mt memOrders.mpr (Finset.mem_sdiff.mp hI).2)
  have he : J + 2 ≤ 2 * (I.degree - α.degree) := by omega
  exact (pow_dvd_pow _ (hb.trans (Nat.le_add_right J 2 |>.trans he))).trans (kernelDvd hΔ I α)

variable (R : Rows) {T b ℓ : ℕ} {z : Fin R.A.f → ℤ}

/-- Zhang–Xuan v3, §8.2, (8.7), p. 29. The sign multiplies the whole
translated coefficient identity and the kernel is the same in every row. -/
theorem responseCongr {J : ℕ} (hb : b ≤ J)
    (hz : ∀ i, z i ≡ R.A.z i [ZMOD (ℓ : ℤ) ^ 2])
    {α : Fin R.A.f →₀ ℕ} (hα : 2 * α.degree ≤ J) (u : Fin R.dim) (ν : Fin R.A.r) :
    R.response R.A.z α u ν ≡
      ∑ I ∈ orders R.A.f J, kernel (R.A.z - z) I α * R.response z I u ν
        [ZMOD (ℓ : ℤ) ^ b] := by
  let ε : ℤ := if R.kind ν = 0 then 1 else -1
  have h := (translateCoeff hb hz hα (R.coeff ν u)).mul_left ε
  rw [Finset.mul_sum] at h
  simpa only [mul_left_comm ε] using! h

/-- The common integer combination in (8.8), with one coefficient for
each ordinary exponent and each index of the cleared basis. -/
def combine (T : ℕ) (z : Fin R.A.f → ℤ) (c : (Fin R.A.f →₀ ℕ) → Fin R.dim → ℤ) :
    Fin R.A.r → ℤ :=
  ∑ I ∈ orders R.A.f (T / 10 ^ 12), ∑ u, c I u • R.response z I u

/-- Evaluate the two finite sums at a row, preserving the same array. -/
theorem combineApply (T : ℕ) (z : Fin R.A.f → ℤ)
    (c : (Fin R.A.f →₀ ℕ) → Fin R.dim → ℤ) (ν : Fin R.A.r) :
    combine R T z c ν =
      ∑ I ∈ orders R.A.f (T / 10 ^ 12), ∑ u, c I u * R.response z I u ν := by
  simp [combine, Finset.sum_apply]

/-- Every vector in the sum is a response through the full auxiliary order. -/
theorem combineMem (T : ℕ) (z : Fin R.A.f → ℤ)
    (c : (Fin R.A.f →₀ ℕ) → Fin R.dim → ℤ) :
    combine R T z c ∈ Submodule.span ℤ (R.responses T z) := by
  refine Submodule.sum_mem _ fun I hI => Submodule.sum_mem _ fun u _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, u, memOrders.mp hI, rfl⟩)

/-- Zhang–Xuan v3, §8.2, (8.7), p. 29. Induct on the integer span
and collect every contribution to each pair (I,u) before taking residues. -/
theorem transportSpan (hb : b ≤ T / 10 ^ 12)
    (hz : ∀ i, z i ≡ R.A.z i [ZMOD (ℓ : ℤ) ^ 2])
    {y : Fin R.A.r → ℤ} (hy : y ∈ Submodule.span ℤ (R.responses (T / 2) R.A.z)) :
    ∃ c, ∀ ν, y ν ≡ combine R T z c ν [ZMOD (ℓ : ℤ) ^ b] := by
  refine Submodule.span_induction (p := fun y _ =>
    ∃ c, ∀ ν, y ν ≡ combine R T z c ν [ZMOD (ℓ : ℤ) ^ b]) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨α, u, hα, rfl⟩
    change α.degree ≤ T / 2 / 10 ^ 12 at hα
    have hd : T / 2 / 10 ^ 12 = T / 10 ^ 12 / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hd] at hα
    have hsmall : 2 * α.degree ≤ T / 10 ^ 12 := by omega
    refine ⟨fun I v => if v = u then kernel (R.A.z - z) I α else 0, fun ν => ?_⟩
    simpa [combineApply, ite_mul] using responseCongr R hb hz hsmall u ν
  · exact ⟨fun _ _ => 0, by simp [combineApply]⟩
  · rintro x y _ _ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨fun I u => c I u + d I u, fun ν => ?_⟩
    simpa only [Pi.add_apply, combineApply, add_mul, Finset.sum_add_distrib] using
      (hc ν).add (hd ν)
  · rintro a x _ ⟨c, hc⟩
    refine ⟨fun I u => a * c I u, fun ν => ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, combineApply, mul_assoc, Finset.mul_sum] using
      (hc ν).mul_left a

/-- Reduce the scaled coefficients on the common basis. The two sums
preserve the congruence at every row, also for modulus one. -/
theorem reduceArray (T : ℕ) (z : Fin R.A.f → ℤ) {q : ℤ} (hq : 0 < q)
    (a : ℤ) (c : (Fin R.A.f →₀ ℕ) → Fin R.dim → ℤ) :
    ∃ t, (∀ I u, 0 ≤ t I u ∧ t I u < q) ∧
      ∀ ν, a * combine R T z c ν ≡ combine R T z t ν [ZMOD q] := by
  refine ⟨fun I u => (a * c I u) % q,
    fun I u => ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩, fun ν => ?_⟩
  simp only [combineApply, Finset.mul_sum, ← mul_assoc]
  exact Int.ModEq.sum fun I _ => Int.ModEq.sum fun u _ =>
    (Int.mod_modEq (a * c I u) q).symm.mul_right _

/-- Zhang–Xuan v3, §8.2, p. 30, before (8.8). K clears the extraction
on rows already scaled by M₀. Invert K once and reduce the collected array
for the entire column. -/
theorem liftColumn {K : ℕ} (hℓ : ℓ.Prime) (hK : ¬ ℓ ∣ K) (hb : b ≤ T / 10 ^ 12)
    (hz : ∀ i, z i ≡ R.A.z i [ZMOD (ℓ : ℤ) ^ 2]) {y : Fin R.A.r → ℤ}
    (hy : (fun ν => (K : ℤ) * y ν) ∈ Submodule.span ℤ (R.responses (T / 2) R.A.z)) :
    ∃ t, (∀ I u, 0 ≤ t I u ∧ t I u < (ℓ : ℤ) ^ b) ∧
      ∀ ν, y ν ≡ combine R T z t ν [ZMOD (ℓ : ℤ) ^ b] := by
  obtain ⟨c, hc⟩ := transportSpan R hb hz hy
  obtain ⟨a, ha⟩ := Int.mod_coprime (hℓ.coprime_pow_of_not_dvd (m := b) hK)
  rw [Nat.cast_pow, mul_comm] at ha
  have hq : 0 < (ℓ : ℤ) ^ b := pow_pos (by exact_mod_cast hℓ.pos) _
  obtain ⟨t, ht, hmod⟩ := reduceArray R T z hq a c
  refine ⟨t, ht, fun ν => ?_⟩
  have hinv : y ν ≡ a * ((K : ℤ) * y ν) [ZMOD (ℓ : ℤ) ^ b] := by
    simpa only [one_mul, mul_assoc] using ha.symm.mul_right (y ν)
  exact hinv.trans (((hc ν).mul_left a).trans (hmod ν))

/-- Zhang–Xuan v3, §8.2, (8.8), p. 30. The signs have absolute value
one. Bound each translated coefficient, then count the basis indices and
the ordinary exponents in the two sums. -/
theorem combineBound {h : ℕ} {C Z : ℝ} {q : ℤ}
    (hdeg : ∀ ν u, (R.coeff ν u).totalDegree ≤ h)
    (hC : 0 ≤ C) (hc : ∀ ν u I, |((R.coeff ν u).coeff I : ℝ)| ≤ C)
    (hZ : 0 ≤ Z) (hz : ∀ i, |(z i : ℝ)| ≤ Z) (hq : 0 ≤ q)
    {t : (Fin R.A.f →₀ ℕ) → Fin R.dim → ℤ} (ht : ∀ I u, 0 ≤ t I u ∧ t I u < q)
    (T : ℕ) (ν : Fin R.A.r) :
    |(combine R T z t ν : ℝ)| ≤
      (((T / 10 ^ 12 : ℕ) : ℝ) + 1) ^ R.A.f * R.dim * q *
      ((h : ℝ) + 1) ^ R.A.f * C * (1 + Z) ^ h := by
  let J := T / 10 ^ 12
  let B := ((h : ℝ) + 1) ^ R.A.f * C * (1 + Z) ^ h
  have hB : 0 ≤ B := by unfold B; positivity
  have hresp (I : Fin R.A.f →₀ ℕ) (u : Fin R.dim) :
      |(R.response z I u ν : ℝ)| ≤ B := by
    have hsign : |((if R.kind ν = 0 then 1 else -1 : ℤ) : ℝ)| = 1 := by
      split <;> simp
    unfold Rows.response
    rw [Int.cast_mul, abs_mul, hsign, one_mul]
    exact shiftBound (hdeg ν u) hC (hc ν u) hZ hz I
  rw [combineApply, Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ (orders R.A.f J).card • (Finset.univ (α := Fin R.dim)).card • ((q : ℝ) * B) := by
      refine Finset.sum_le_card_nsmul _ _ _ fun I _ => ?_
      rw [Int.cast_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
      rw [Int.cast_mul, abs_mul, abs_of_nonneg (Int.cast_nonneg (ht I u).1)]
      exact mul_le_mul (by exact_mod_cast (ht I u).2.le) (hresp I u) (abs_nonneg _)
        (Int.cast_nonneg hq)
    _ ≤ _ := by
      rw [nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      have hn : ((orders R.A.f J).card : ℝ) ≤ ((J : ℝ) + 1) ^ R.A.f := by
        exact_mod_cast cardOrders R.A.f J
      simpa only [B, J, mul_assoc] using mul_le_mul_of_nonneg_right hn
        (show 0 ≤ (R.dim : ℝ) * ((q : ℝ) * B) by positivity)

/-- Zhang–Xuan v3, §8.2, (8.7)–(8.8), pp. 29–30. Choose one array for
each extracted column, use its whole response vector in the matrix, and
bound the finite supremum with a factor `R.dim + 1` even for an empty basis. -/
theorem liftMatrix {h K : ℕ} {C : ℝ} (hC : 1 ≤ C)
    (hdeg : ∀ ν u, (R.coeff ν u).totalDegree ≤ h)
    (hc : ∀ ν u I, |((R.coeff ν u).coeff I : ℝ)| ≤ C)
    (hex : ∀ j, (fun ν => (K : ℤ) * (R.A.S₁ ν j - R.A.S₂ ν j)) ∈
      Submodule.span ℤ (R.responses (T / 2) R.A.z))
    (hℓ : ℓ.Prime) (hK : ¬ ℓ ∣ K) (hb : b ≤ T / 10 ^ 12)
    (hz : ∀ i, z i ≡ R.A.z i [ZMOD (ℓ : ℤ) ^ 2]) :
    ∃ D : Matrix (Fin R.A.r) (Fin R.A.d) ℤ,
      (∀ ν j, (R.A.S₁ ν j - R.A.S₂ ν j) ≡ D ν j [ZMOD (ℓ : ℤ) ^ b]) ∧
      (∀ j, (fun ν => D ν j) ∈ Submodule.span ℤ (R.responses T z)) ∧
      max 1 (Probe.size D) ≤
        (((T / 10 ^ 12 : ℕ) : ℝ) + 1) ^ R.A.f * ((R.dim : ℝ) + 1) * (ℓ : ℝ) ^ b *
        ((h : ℝ) + 1) ^ R.A.f * C * (1 + Probe.labelSize z) ^ h := by
  choose t ht hmod using fun j =>
    liftColumn R hℓ hK hb hz (y := fun ν => R.A.S₁ ν j - R.A.S₂ ν j) (hex j)
  let D : Matrix (Fin R.A.r) (Fin R.A.d) ℤ :=
    Matrix.of fun ν j => combine R T z (t j) ν
  refine ⟨D, fun ν j => hmod j ν, fun j => combineMem R T z (t j), ?_⟩
  have hZ : 0 ≤ Probe.labelSize z := Nat.cast_nonneg _
  have hcoord (i : Fin R.A.f) : |(z i : ℝ)| ≤ Probe.labelSize z := by
    rw [Probe.labelSize, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    exact Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ i)
  let B := (((T / 10 ^ 12 : ℕ) : ℝ) + 1) ^ R.A.f * ((R.dim : ℝ) + 1) * (ℓ : ℝ) ^ b *
    ((h : ℝ) + 1) ^ R.A.f * C * (1 + Probe.labelSize z) ^ h
  have hℓ' : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.one_le
  have hB : 1 ≤ B := by
    unfold B
    repeat' apply one_le_mul_of_one_le_of_one_le
    · exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · exact one_le_pow₀ hℓ'
    · exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact hC
    · exact one_le_pow₀ (le_add_of_nonneg_right hZ)
  refine max_le hB ?_
  have hB₀ := zero_le_one.trans hB
  rw [Probe.size, ← Nat.le_floor_iff hB₀]
  refine Finset.sup_le ?_
  rintro ⟨ν, j⟩ _
  rw [Nat.le_floor_iff hB₀, Nat.cast_natAbs, Int.cast_abs]
  have he := combineBound R hdeg (zero_le_one.trans hC) hc hZ hcoord
    (show 0 ≤ (ℓ : ℤ) ^ b by positivity) (ht j) T ν
  rw [Int.cast_pow, Int.cast_natCast] at he
  apply he.trans
  unfold B
  gcongr
  exact le_add_of_nonneg_right zero_le_one

end SmaleB.ResponseLift
