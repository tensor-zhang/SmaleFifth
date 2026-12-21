import SmaleB.WittDigits
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The binomial tail in Lemma 6.2

Zhang–Xuan v3, §6.3, pp. 24–25. Keep the head of (6.8) unchanged.
Clear a common denominator in the tail, partition its products before
testing the labels, and extract six powers in the polynomial ring.
-/

noncomputable section
namespace SmaleB.BinomialTail

open MvPolynomial WittJet TargetJet
open WittDigits (Poly Bound pull value)

variable {M : Model} {p k N T r j o w v o' w' v' : ℕ}
variable {P Q Pₐ Pᵦ Λ S : Poly M p k}

/-- Zhang–Xuan v3, §6.3, (6.8), p. 24. Only the differences in the
first 5000J powers can introduce copies of the second polynomial. -/
def phiA (T : ℕ) (Pₐ Pᵦ : Poly M p k) : Poly M p k :=
  ∑ j ∈ Finset.range (5000 * (T / 10^12) + 1),
    (Pᵦ - Pₐ) ^ j * Pₐ ^ (T - j) * (T.choose j : Poly M p k)

/-- Zhang–Xuan v3, §6.3, (6.8), p. 24. Split the binomial expansion
at the first omitted index, including the case of an empty tail. -/
theorem tailIdentity (T : ℕ) (Pₐ Pᵦ : Poly M p k) :
    Pᵦ ^ T - phiA T Pₐ Pᵦ =
      ∑ j ∈ Finset.Ico (5000 * (T / 10^12) + 1) (T + 1),
        (Pᵦ - Pₐ) ^ j * Pₐ ^ (T - j) * (T.choose j : Poly M p k) := by
  have h : 5000 * (T / 10^12) + 1 ≤ T + 1 := by omega
  rw [sub_eq_iff_eq_add, add_comm _ (phiA T Pₐ Pᵦ), phiA, Finset.sum_range_add_sum_Ico _ h,
    ← add_pow, sub_add_cancel]

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 25. At the target only the
zeroth summand survives, and the common value is nonzero. -/
theorem phiTarget [Fact p.Prime] (T : ℕ) {z : Fin (4 * (k + 1) + 4) → ℤ}
    (he : value M p z Pᵦ = value M p z Pₐ) (ha : value M p z Pₐ ≠ 0) :
    value M p z (phiA T Pₐ Pᵦ) = value M p z Pₐ ^ T ∧
    value M p z (phiA T Pₐ Pᵦ) ≠ 0 := by
  suffices h : value M p z (phiA T Pₐ Pᵦ) = value M p z Pₐ ^ T from
    ⟨h, h.symm ▸ pow_ne_zero T ha⟩
  rw [phiA, map_sum, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    simp [he, zero_pow hj]

/-- §6.3, p. 24. Each occurrence of the pulled numerator uses r
of the NT copies of the ordinary denominator. -/
def cleared (T N r : ℕ) (Λ Pₐ S : Poly M p k) : Poly M p k :=
  ∑ j ∈ Finset.Ico (5000 * (T / 10^12) + 1) (T + 1),
    S ^ j * Pₐ ^ (T - j) * (T.choose j : Poly M p k) * Λ ^ (N * T - r * j)

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Substitute (6.7) in the
quotient and recombine powers of Λ without cancelling any factor. -/
theorem clearTail (T : ℕ) {I : Ideal (Poly M p k)} (hr : r ≤ N)
    (h : Λ ^ r * (Pᵦ - Pₐ) - S ∈ I) :
    Λ ^ (N * T) * (Pᵦ ^ T - phiA T Pₐ Pᵦ) - cleared T N r Λ Pₐ S ∈ I := by
  rw [← Ideal.Quotient.eq] at h ⊢
  rw [tailIdentity, Finset.mul_sum, cleared, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle := Nat.mul_le_mul hr (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)
  simp only [map_mul, map_pow, ← h]
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hle, pow_add]
  ring

/-- §6.3, Lemma 6.2, p. 24. Bound the outer total degree and both
inner degrees on the polynomial representative. -/
def Box (o w v : ℕ) (P : Poly M p k) : Prop :=
  P.totalDegree ≤ o ∧ ∀ m, Bound w v (P.coeff m)

/-- Increase any of the three upper bounds. -/
theorem Box.mono (h : Box o w v P) (ho : o ≤ o') (hw : w ≤ w') (hv : v ≤ v') :
    Box o' w' v' P :=
  ⟨h.1.trans ho, fun m => (h.2 m).mono hw hv⟩

/-- A difference preserves the common bounds on both supports. -/
theorem Box.sub (h : Box o w v P) (g : Box o w v Q) : Box o w v (P - Q) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le h.1 g.1), fun m => ?_⟩
  rw [coeff_sub]
  exact (h.2 m).sub (g.2 m)

/-- Each inner exponent of a sum survives from some summand. -/
theorem boxSum {ι : Type} {s : Finset ι} {f : ι → Poly M p k}
    (h : ∀ i ∈ s, Box o w v (f i)) : Box o w v (∑ i ∈ s, f i) := by
  refine ⟨totalDegree_finsetSum_le fun i hi => (h i hi).1, fun m e he => ?_⟩
  rw [coeff_sum] at he
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (support_sum he)
  exact (h i hi).2 m e hei

/-- The ordinary coefficient convolution adds the two inner bounds. -/
theorem Box.mul (h : Box o w v P) (g : Box o' w' v' Q) :
    Box (o + o') (w + w') (v + v') (P * Q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 g.1), fun m e he => ?_⟩
  rw [coeff_mul] at he
  obtain ⟨⟨x,y⟩, _, hxy⟩ := Finset.mem_biUnion.mp (support_sum he)
  exact ((h.2 x).mul (g.2 y)) e hxy

/-- Natural scalars have degree zero in each family. -/
theorem boxNat (n : ℕ) : Box 0 0 0 (n : Poly M p k) := by
  suffices h : Box 0 0 0 (C (C (n : ZMod p)) : Poly M p k) by simpa using h
  refine ⟨by rw [totalDegree_C], fun m => ?_⟩
  rw [coeff_C]
  split
  · exact WittDigits.boundConst _
  · simp [Bound]

/-- A power repeats each cost with multiplicity. -/
theorem Box.pow (h : Box o w v P) (n : ℕ) :
    Box (n * o) (n * w) (n * v) (P ^ n) := by
  induction n with
  | zero => simpa using boxNat (M := M) (p := p) (k := k) 1
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- Count one copy of the common bounds for each position in a product. -/
theorem boxProd {ι : Type} {s : Finset ι} {f : ι → Poly M p k}
    (h : ∀ i ∈ s, Box o w v (f i)) :
    Box (s.card * o) (s.card * w) (s.card * v) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boxNat (M := M) (p := p) (k := k) 1
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, mul_comm (f i)]
    simp only [Nat.succ_mul]
    exact (ih fun l hl => h l (Finset.mem_insert_of_mem hl)).mul (h i (by simp))

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Exchange ordinary and
Witt variables on double monomials, then add the coefficients back. -/
theorem swapCoeff (P : Poly M p k) (m : Errors.Ordinary M →₀ ℕ)
    (d : Fin (4 * (k + 1) + 4) × Fin 2 →₀ ℕ) :
    (((commAlgEquiv (ZMod p) _ _ P).coeff d).coeff m) = (P.coeff m).coeff d := by
  classical
  have swap (x : Errors.Ordinary M →₀ ℕ) (y : Fin (4 * (k + 1) + 4) × Fin 2 →₀ ℕ)
      (c : ZMod p) : commAlgEquiv (ZMod p) _ _ (monomial x (monomial y c)) =
        monomial y (monomial x c) :=
    AddMonoidAlgebra.commAlgEquiv_single_single (R := ZMod p) x y c
  rw [P.as_sum, map_sum, coeff_sum, coeff_sum, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [(P.coeff x).as_sum, map_sum, map_sum, coeff_sum, coeff_sum, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [swap]
  by_cases hx : x = m <;> by_cases hy : y = d <;> simp [coeff_monomial, hx, hy]

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, pp. 24–25. For a nonzero
multiple, take top degrees after exchanging the two variable families.
A zero multiple always has the bounded quotient zero. -/
theorem Box.quotient [Fact p.Prime] (h : Box o w v P) (hd : Q ∣ P) :
    ∃ R, P = Q * R ∧ Box o w v R := by
  by_cases hp : P = 0
  · exact ⟨0, by simp [hp], by simp [Box, Bound]⟩
  obtain ⟨R, rfl⟩ := hd
  refine ⟨R, rfl, ?_, ?_⟩
  · have ht := h.1
    rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp)] at ht
    exact (Nat.le_add_left _ _).trans ht
  let ι := commAlgEquiv (ZMod p) (Errors.Ordinary M) (Fin (4 * (k + 1) + 4) × Fin 2)
  have hn : ι Q * ι R ≠ 0 := by rw [← map_mul]; exact (map_ne_zero_iff ι ι.injective).mpr hp
  have hb : ∀ d ∈ (ι Q * ι R).support, weight p d ≤ w ∧
      (∑ i : Fin (4 * (k + 1) + 4), d (i, 1)) ≤ v := by
    rw [← map_mul]
    intro d hd
    obtain ⟨m, hm⟩ := support_nonempty.mpr (mem_support_iff.mp hd)
    apply h.2 m d
    rw [mem_support_iff, ← swapCoeff]
    exact mem_support_iff.mp hm
  obtain ⟨x, hx⟩ := support_nonempty.mpr (left_ne_zero_of_mul hn)
  intro m d hd
  have hR : d ∈ (ι R).support := by
    rw [mem_support_iff]
    intro he
    apply mem_support_iff.mp hd
    rw [← swapCoeff]
    change ((ι R).coeff d).coeff m = 0
    simp [he]
  have hw := SixStep.factorDegree (weight p) (weightAdd p) hn
    (fun y hy => (hb y hy).1) x hx d hR
  have hv := SixStep.factorDegree (fun y => ∑ i : Fin (4 * (k + 1) + 4), y (i, 1))
    (by simp [Finset.sum_add_distrib]) hn (fun y hy => (hb y hy).2) x hx d hR
  exact ⟨(Nat.le_add_left _ _).trans hw, (Nat.le_add_left _ _).trans hv⟩

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2). Digit substitution scales
the weight bound and preserves the total second-slot bound. -/
theorem pullBox (k : ℕ) [Fact p.Prime] {u : ℕ} {F : Errors.Poly M p}
    (h : SixStep.Box o u v F) :
    Box o ((k + 1) * (u + p * v)) v (pull M p k F) := by
  have sub : (pull M p k F).support ⊆ F.support := support_map_subset _ _
  refine ⟨(Finset.sup_mono sub).trans h.1, ?_⟩
  intro m
  rw [pull, coeff_map]
  change Bound _ _ (bind₁ (WittDigits.slot p k) (F.coeff m))
  rw [(F.coeff m).as_sum, map_sum]
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp (support_sum hx)
  obtain ⟨h₀, h₁⟩ := h.2 m e he
  have hw : weight p e ≤ u + p * v := by
    unfold weight
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [Nat.mul_comm p v]
    exact Nat.add_le_add h₀ (Nat.mul_le_mul_right p h₁)
  exact (WittDigits.monomialBound k e ((F.coeff m).coeff e)).mono
    (Nat.mul_le_mul_left _ hw) h₁ x hxe

variable {c : PointOnCurve} {a : ℕ} {A : Fin 2 → LocalChart.Poly M p}

/-- Zhang–Xuan v3, §§6.2–6.3, (6.4), (6.8), pp. 23–24. Use (4.5)
before pulling back the pencil. The denominator is purely ordinary,
with the degree of the minor plus one. -/
theorem inputBoxes (k N : ℕ) [Fact p.Prime] (hv : M.Valid c a)
    (ha : LocalChart.Representatives M p A) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A 0)
    let B := X (.inr 0) * chart (A 0) + X (.inr 1) * chart (A 1)
    let Pᵦ := Y 0 ^ 100 * B
    let U := N + 201
    let W := (k + 1) * (U + 1) * p
    Box (2 * M.D + 1) 0 0 Λ ∧ Box U W 1 Pₐ ∧ Box U W 1 B ∧ Box U W 1 Pᵦ := by
  intro Y chart Λ Pₐ B Pᵦ U W
  have hrep (i) : SixStep.Box 100 (100 * p) 1 (SixStep.φ M p (A i)) := by
    apply SixStep.boxSubst
    intro m hm
    obtain ⟨h₁, _, he⟩ := ha.1 i m hm
    refine ⟨h₁, by omega, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
    rw [mul_comm p 100]
    omega
  have hl : SixStep.Box (2 * M.D + 1) 0 0 (SixStep.φ M p (LocalChart.lambda M p)) := by
    rw [LocalChart.lambda, map_mul, SixStep.substY, SixStep.substLift]
    simp only [SixStep.substY]
    simpa only [mul_zero, mul_one, zero_add, add_comm 1] using
      (SixStep.boxY (M := M) (p := p) 0).mul
        (SixStep.boxEval (SixStep.minorDegree hv) (SixStep.boxY (M := M) (p := p)))
  have hc : SixStep.Box 0 0 0 (M.c : Errors.Poly M p) := by
    simpa using SixStep.boxConst (M := M) (M.c : ZMod p)
  have hb (i : Fin 2) : SixStep.Box 101 (100 * p) 1
      (X (.inr i) * SixStep.φ M p (A i)) := by
    simpa using (SixStep.boxX (.inr i)).mul (hrep i)
  have hp := (hb 0).add (hb 1)
  have lift {o : ℕ} {F : Errors.Poly M p} (h : SixStep.Box o (100 * p) 1 F) (ho : o ≤ U) :
      Box U W 1 (pull M p k F) := by
    apply (pullBox k h).mono ho _ le_rfl
    unfold W
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by
      rw [Nat.mul_one, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right p (by unfold U; omega))
  have hy : pull M p k (Errors.coneCoord M p 0) = Y 0 := by
    simp [pull, Errors.coneCoord, Y, Model.project]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Λ, chart, SixStep.substEq] using pullBox k hl
  · simpa [Pₐ, chart, SixStep.substEq] using
      lift (by simpa using hc.mul (hrep 0) :
        SixStep.Box 100 (100 * p) 1 ((M.c : Errors.Poly M p) * SixStep.φ M p (A 0)))
        (by unfold U; omega)
  · simpa [B, chart, SixStep.substEq, pull] using lift hp (by unfold U; omega)
  · have hb' := ((SixStep.boxY 0).pow 100).mul hp
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hb'
    have h := lift hb' (by unfold U; omega)
    rw [map_mul, map_pow, hy] at h
    simpa [Pᵦ, B, chart, SixStep.substEq, pull] using h

/-- Zhang–Xuan v3, §6.3, (6.8), p. 24. Each head term uses exactly
T factors of the same cost. The scalar carries no degree. -/
theorem phiBounds (T : ℕ) (ha : Box o w 1 Pₐ) (hb : Box o w 1 Pᵦ) :
    Box (T * o) (T * w) T (phiA T Pₐ Pᵦ) ∧ Box (T * o) (T * w) T (Pᵦ ^ T) := by
  refine ⟨boxSum ?_, by simpa using hb.pow T⟩
  intro j hj
  have hj' : j ≤ T := by rw [Finset.mem_range] at hj; omega
  have h := (((hb.sub ha).pow j).mul (ha.pow (T - j))).mul (boxNat (T.choose j))
  simpa only [add_zero, ← Nat.add_mul, Nat.add_sub_of_le hj', Nat.mul_one] using h

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Absorb the digit factor,
the constant degrees and NT copies of the denominator into a dense
size exponent independent of the prime and the representatives. -/
theorem tailBudget (hv : M.Valid c a) (b k : ℕ) :
    let N := (c.size + 2) ^ b
    let U := N + 201
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    N ≤ L ∧ U + N * (2 * M.D + 1) ≤ L ∧ (k + 1) * (U + 1) ≤ L := by
  intro N U L
  let B := N * (2 * M.D + 1) + M.D + 1202
  obtain ⟨hn, hb⟩ : N ≤ B ∧ B ≤ (c.size + 2) ^ (b + 13) := SixStep.costBound hv b
  have hk : k + 2 ≤ (c.size + 2) ^ Nat.clog 2 (k + 2) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_left (by omega) _)
  have hL : (k + 2) * B ≤ L := by
    unfold L
    rw [pow_add, Nat.mul_comm (k + 2)]
    exact Nat.mul_le_mul hb hk
  have h₂ : 2 * B ≤ L := (Nat.mul_le_mul_right B (by omega : 2 ≤ k + 2)).trans hL
  have hN : N ≤ N * (2 * M.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨by omega, ?_, (Nat.mul_le_mul (by omega : k + 1 ≤ k + 2) ?_).trans hL⟩ <;>
    unfold U B at * <;> omega

variable {n q m : ℕ}

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Test each ordinary
coefficient at every integral label satisfying (6.3). -/
def High (n : ℕ) (P : Poly M p k) : Prop :=
  ∀ z, (∀ i, eval z (DigitLabel.equation M k i) = 0) → ∀ m,
    OrderAtLeast n (bind₁ (translateVar p z) (P.coeff m))

/-- §2.1, Definition 2.1 and §6.3, p. 24. The first allowed weight
is one above the floor because the real cutoff is inclusive. -/
theorem highIff (t : ℕ) {b : ℕ} (hb : 0 < b) :
    High (t / b + 1) P ↔
      ∀ z, (∀ i, eval z (DigitLabel.equation M k i) = 0) → ∀ m,
        congruent z ((t : ℝ) / b) (P.coeff m) 0 := by
  have ht : (0 : ℝ) ≤ (t : ℝ) / b := by positivity
  simp only [High, jetCriterion ht, sub_zero, Nat.floor_div_eq_div]

/-- Translation respects the ordinary coefficient convolution. -/
theorem High.mul (h : High n P) (g : High q Q) : High (n + q) (P * Q) := by
  intro z hz m
  rw [coeff_mul, map_sum]
  apply orderSum
  rintro ⟨u,v⟩ _
  rw [map_mul]
  exact orderMul (h z hz u) (g z hz v)

/-- Summing polynomials preserves a common lower bound at all labels. -/
theorem highSum {ι : Type} {s : Finset ι} {f : ι → Poly M p k}
    (h : ∀ i ∈ s, High n (f i)) : High n (∑ i ∈ s, f i) := by
  intro z hz m
  rw [coeff_sum, map_sum]
  exact orderSum fun i hi => h i hi z hz m

/-- A cofactor has nonnegative order, so a divisible polynomial
retains the order supplied by the power. -/
theorem highOfPowerDvd (h : High q Q) (hd : Q ^ m ∣ P) (hn : n ≤ m * q) :
    High n P := by
  have hp (l : ℕ) : High (l * q) (Q ^ l) := by
    induction l with
    | zero => simp [High, OrderAtLeast]
    | succ l ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h
  obtain ⟨R, rfl⟩ := hd
  have hr : High 0 R := fun _ _ _ _ _ => Nat.zero_le _
  exact fun z hz i e he => hn.trans (((hp m).mul hr) z hz i e he)

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. More than ⌊T/10⁹⌋
remainder factors force order strictly above the product jet cutoff. -/
theorem discardOrder (h : High (p / 1000 + 1) Q) (hd : Q ^ m ∣ P)
    (hm : T / 10^9 < m) : High (T * p / 10^12 + 1) P := by
  apply highOfPowerDvd h hd
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10^12)).mpr
  have ht : T < m * 10^9 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10^9)).mp hm
  have hp : p < (p / 1000 + 1) * 1000 := by omega
  calc
    T * p ≤ m * 10^9 * p := Nat.mul_le_mul_right p ht.le
    _ < m * 10^9 * ((p / 1000 + 1) * 1000) := Nat.mul_lt_mul_of_pos_left hp (by omega)
    _ = m * (p / 1000 + 1) * 10^12 := by ring

/-- §6.3, p. 24. Count the occurrences of one letter in the ordered
expansion, using `none` for the remainder and `some i` for product i. -/
def multiplicity (σ : Fin j → Option (Fin 6)) (t : Option (Fin 6)) : ℕ :=
  (Finset.univ.filter fun l => σ l = t).card

/-- Partitioning by letter exhibits each repeated factor as a divisor. -/
theorem powerDvd (V : Option (Fin 6) → Poly M p k) (σ : Fin j → Option (Fin 6))
    (t : Option (Fin 6)) :
    V t ^ multiplicity σ t ∣ ∏ l, V (σ l) := by
  rw [← Finset.prod_fiberwise' Finset.univ σ V]
  simp only [Finset.prod_const, multiplicity]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t)

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. The six ordinary fibers
cannot all be small in a retained word. At J = 0 any index suffices. -/
theorem abundant (σ : Fin j → Option (Fin 6)) (hj : 5000 * (T / 10^12) < j)
    (hm : multiplicity σ none ≤ T / 10^9) :
    ∃ i, 10 * (T / 10^12) ≤ multiplicity σ (some i) := by
  by_cases hJ : T / 10^12 = 0
  · exact ⟨0, by rw [hJ, Nat.mul_zero]; exact Nat.zero_le _⟩
  have ht : multiplicity σ none + ∑ i, multiplicity σ (some i) = j := by
    rw [← Fintype.sum_option (multiplicity σ)]
    simp [multiplicity, Finset.sum_card_fiberwise_eq_card_filter]
  by_contra! h
  have hs : (∑ i, multiplicity σ (some i)) ≤ ∑ _i : Fin 6, 10 * (T / 10^12) :=
    Finset.sum_le_sum fun i _ => (h i).le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

variable {e : Fin 6 → Poly M p k} {h : ℕ}

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Group bounded numerators
by the assigned power. All six are fixed before testing the difference. -/
def Split (e : Fin 6 → Poly M p k) (h n o w v : ℕ) (P : Poly M p k) : Prop :=
  Box o w v P ∧ ∃ F : Fin 6 → Poly M p k,
    (∀ i, e i ^ h ∣ F i ∧ Box o w v (F i)) ∧ High n (P - ∑ i, F i)

/-- Retain the same witnesses when enlarging the three degree bounds. -/
theorem Split.mono (hs : Split e h n o w v P) (ho : o ≤ o') (hw : w ≤ w') (hv : v ≤ v') :
    Split e h n o' w' v' P := by
  obtain ⟨hp, F, hf, hr⟩ := hs
  exact ⟨hp.mono ho hw hv, F, fun i => ⟨(hf i).1, (hf i).2.mono ho hw hv⟩, hr⟩

/-- Assign a retained product to exactly one index. -/
theorem splitKeep (hp : Box o w v P) (i : Fin 6) (hi : e i ^ h ∣ P) :
    Split e h n o w v P := by
  refine ⟨hp, fun l => if l = i then P else 0, ?_, by simp [High, OrderAtLeast]⟩
  intro l
  dsimp only
  split
  · subst l
    exact ⟨hi, hp⟩
  · exact ⟨dvd_zero _, by simp [Box, Bound]⟩

/-- A discarded product has all six retained numerators zero. -/
theorem splitDrop (hp : Box o w v P) (hn : High n P) : Split e h n o w v P :=
  ⟨hp, fun _ => 0, fun _ => ⟨dvd_zero _, by simp [Box, Bound]⟩, by simpa using hn⟩

/-- §6.3, p. 24. Combine all products assigned to an index and
commute the sums to add their remainders. -/
theorem splitSum {ι : Type} {s : Finset ι} {f : ι → Poly M p k}
    (hs : ∀ t ∈ s, Split e h n o w v (f t)) : Split e h n o w v (∑ t ∈ s, f t) := by
  classical
  choose! F hf hr using fun t ht => (hs t ht).2
  refine ⟨boxSum (fun t ht => (hs t ht).1), fun i => ∑ t ∈ s, F t i, ?_, ?_⟩
  · intro i
    exact ⟨Finset.dvd_sum fun t ht => (hf t ht i).1, boxSum fun t ht => (hf t ht i).2⟩
  · rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact highSum hr

/-- A bounded factor preserves divisibility and cannot lower the order. -/
theorem Split.mul (hs : Split e h n o w v P) (hg : Box o' w' v' Q) :
    Split e h n (o + o') (w + w') (v + v') (P * Q) := by
  obtain ⟨hp, F, hf, hr⟩ := hs
  refine ⟨hp.mul hg, fun i => F i * Q,
    fun i => ⟨dvd_mul_of_dvd_left (hf i).1 _, (hf i).2.mul hg⟩, ?_⟩
  rw [← Finset.sum_mul, ← sub_mul]
  exact hr.mul (q := 0) (fun _ _ _ _ _ => Nat.zero_le _)

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, pp. 24–25. Divide after summing
by index. The same bounded remainder works at every label. -/
theorem Split.extract [Fact p.Prime] (hs : Split e h n o w v P) :
    ∃ (Q : Fin 6 → Poly M p k) (R : Poly M p k),
      P = (∑ i, e i ^ h * Q i) + R ∧ High n R ∧ Box o w v R ∧
      ∀ i, Box o w v (Q i) ∧ Box o w v (e i ^ h * Q i) := by
  obtain ⟨hp, F, hf, hr⟩ := hs
  choose Q he hq using fun i => (hf i).2.quotient (hf i).1
  refine ⟨Q, P - ∑ i, F i, ?_, hr, hp.sub (boxSum fun i _ => (hf i).2),
    fun i => ⟨hq i, he i ▸ (hf i).2⟩⟩
  simp only [← he, add_sub_cancel]

variable {L : Fin 6 → Poly M p k} {E : Poly M p k}

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Expand in ordered words.
Discard those with too many copies of E and assign each other word
to a single abundant index, using only bounds on the products. -/
theorem splitPower (hl : ∀ i, Box o w 1 (L i * e i)) (he : Box o w 1 E)
    (hz : High (p / 1000 + 1) E) (hj : 5000 * (T / 10^12) < j) :
    Split e (10 * (T / 10^12)) (T * p / 10^12 + 1) (j * o) (j * w) j
      (((∑ i, L i * e i) + E) ^ j) := by
  let V : Option (Fin 6) → Poly M p k
    | none => E
    | some i => L i * e i
  have hv (t) : Box o w 1 (V t) := by
    cases t with
    | none => exact he
    | some i => exact hl i
  have hs : (∑ i, L i * e i) + E = ∑ t, V t := by
    rw [Fintype.sum_option, add_comm _ E]
  rw [hs, Fintype.sum_pow]
  apply splitSum
  intro σ _
  have hb : Box (j * o) (j * w) j (∏ l, V (σ l)) := by
    simpa using boxProd (s := Finset.univ) (f := fun l => V (σ l)) (fun l _ => hv _)
  by_cases hm : T / 10^9 < multiplicity σ none
  · exact splitDrop hb (discardOrder hz (powerDvd V σ none) hm)
  · obtain ⟨i, hi⟩ := abundant σ hj (le_of_not_gt hm)
    exact splitKeep hb i ((pow_dvd_pow_of_dvd_of_le (dvd_mul_left (e i) (L i)) hi).trans
      (powerDvd V σ (some i)))

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Multiply the split powers
by the remaining head factors and the unused denominator power.
Only the ordinary degree pays for the common denominator. -/
theorem splitTail (T : ℕ) {d : ℕ} (hr : r ≤ N) (hΛ : Box d 0 0 Λ) (ha : Box o w 1 Pₐ)
    (hl : ∀ i, Box o w 1 (L i * e i)) (he : Box o w 1 E) (hz : High (p / 1000 + 1) E) :
    Split e (10 * (T / 10^12)) (T * p / 10^12 + 1) (T * (o + N * d)) (T * w) T
      (cleared T N r Λ Pₐ ((∑ i, L i * e i) + E)) := by
  apply splitSum
  intro j hj
  obtain ⟨hj₀, hj₁⟩ := Finset.mem_Ico.mp hj
  have ht : j ≤ T := Nat.le_of_lt_succ hj₁
  have hle : r * j ≤ N * T := Nat.mul_le_mul hr ht
  have hs := (((splitPower hl he hz (show 5000 * (T / 10^12) < j from hj₀)).mul
    (ha.pow (T - j))).mul (boxNat (T.choose j))).mul (hΛ.pow (N * T - r * j))
  simp only [Nat.mul_zero, add_zero, ← Nat.add_mul, Nat.add_sub_of_le ht] at hs
  apply hs.mono _ le_rfl (by omega)
  rw [Nat.mul_add, ← Nat.mul_assoc T N, Nat.mul_comm T N]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right d
    ((Nat.le_add_right _ _).trans_eq (Nat.sub_add_cancel hle))) _

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 24. Use (6.7) for the given
representatives, split the cleared tail before reducing modulo the cone,
and test the one discarded polynomial through the inclusive cutoff. -/
theorem tail (k T : ℕ) [Fact p.Prime] (hv : M.Valid c a)
    (ha : LocalChart.Representatives M p A) (hd : Errors.Decomposition M p N A) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A 0)
    let B := X (.inr 0) * chart (A 0) + X (.inr 1) * chart (A 1)
    let Pᵦ := Y 0 ^ 100 * B
    let e := fun i : Fin 6 =>
      if hi : i.val < 4 then
        C (SixStep.ev (fun t => (X (t, 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
          (DigitLabel.input k (i.castLE (by decide)))) - Y ⟨i.val, hi⟩
      else if i = 4 then
        C ((X (DigitLabel.index k (.inr 1), 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
      else (M.c : Poly M p k) - X (.inr 0) * Y 0 ^ 100 - X (.inr 1) * Y 1 ^ 100
    let J := T / 10^12
    let U := N + 201
    let W := (k + 1) * (U + 1) * p
    let O := U + N * (2 * M.D + 1)
    ∃ (Q : Fin 6 → Poly M p k) (R : Poly M p k),
      Λ ^ (N * T) * (Pᵦ ^ T - phiA T Pₐ Pᵦ) - ((∑ i, e i ^ (10 * J) * Q i) + R) ∈
        Ideal.map (pull M p k) (Errors.coneIdeal M p) ∧
      Box (T * O) (T * W) T R ∧
      (∀ i, Box (T * O) (T * W) T (Q i) ∧ Box (T * O) (T * W) T (e i ^ (10 * J) * Q i)) ∧
      ∀ z, (∀ l, eval z (DigitLabel.equation M k l) = 0) → ∀ m,
        congruent z ((T : ℝ) * p / 10^12) (R.coeff m) 0 := by
  intro Y chart Λ Pₐ B Pᵦ e J U W O
  obtain ⟨r, hr, L, E, hid, hl, he, hz⟩ := WittDigits.pullDecomposition k hd
  obtain ⟨hΛ, hA, _, _⟩ := inputBoxes k N hv ha
  have cost {F : Poly M p k} (h : WittDigits.Cost N F) : Box U W 1 F := by
    refine ⟨h.1.trans (by unfold U; omega), ?_⟩
    intro m
    by_cases hm : m ∈ F.support
    · exact (h.2 m hm).mono (Nat.mul_le_mul_right p
        (Nat.mul_le_mul_left _ (by unfold U; omega))) le_rfl
    · rw [notMem_support_iff.mp hm]
      simp [Bound]
  have hE : High (p / 1000 + 1) E := by
    apply (highIff p (by decide : 0 < 1000)).mpr
    simpa using hz
  have hs := splitTail T hr hΛ hA (fun i => cost (hl i)) (cost he) hE
  obtain ⟨Q, R, heq, hhigh, hR, hQ⟩ := hs.extract
  refine ⟨Q, R, ?_, hR, hQ, ?_⟩
  · have h := clearTail T hr hid
    rw [heq] at h
    exact h
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (highIff (T * p) (by decide : 0 < 10^12)).mp hhigh

/-- Zhang–Xuan v3, §6.3, (6.8) and Lemma 6.2, pp. 24–25. Before
separating pth powers, keep the target value, the full Y₀ factor,
and all six selected powers with a single dense-size budget. -/
theorem amplifiedTail (b T : ℕ) (hv : M.Valid c a)
    {z : Fin (4 * (k + 1) + 4) → ℤ}
    (hz : (fun i => eval z (DigitLabel.input k i)) =
      ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ l, eval z (DigitLabel.equation M k l) = 0)
    [Fact p.Prime] (hp : max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs) < p)
    (ha : LocalChart.Representatives M p A)
    (hd : Errors.Decomposition M p ((c.size + 2) ^ b) A) :
    let N := (c.size + 2) ^ b
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A 0)
    let B := X (.inr 0) * chart (A 0) + X (.inr 1) * chart (A 1)
    let Pᵦ := Y 0 ^ 100 * B
    let e := fun i : Fin 6 =>
      if hi : i.val < 4 then
        C (SixStep.ev (fun t => (X (t, 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
          (DigitLabel.input k (i.castLE (by decide)))) - Y ⟨i.val, hi⟩
      else if i = 4 then
        C ((X (DigitLabel.index k (.inr 1), 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
      else (M.c : Poly M p k) - X (.inr 0) * Y 0 ^ 100 - X (.inr 1) * Y 1 ^ 100
    let J := T / 10^12
    let ε := value M p z
    ε Λ ≠ 0 ∧ ε (phiA T Pₐ Pᵦ) = ε Pₐ ^ T ∧ ε (phiA T Pₐ Pᵦ) ≠ 0 ∧
    Pᵦ ^ T = Y 0 ^ (100 * T) * B ^ T ∧
    Box (T * L) (T * L * p) T (phiA T Pₐ Pᵦ) ∧
    Box (T * L) (T * L * p) T (Pᵦ ^ T) ∧ Box (T * L) (T * L * p) T (B ^ T) ∧
    N ≤ L ∧
    ∃ (Q : Fin 6 → Poly M p k) (R : Poly M p k),
      Λ ^ (N * T) * (Pᵦ ^ T - phiA T Pₐ Pᵦ) - ((∑ i, e i ^ (10 * J) * Q i) + R) ∈
        Ideal.map (pull M p k) (Errors.coneIdeal M p) ∧
      Box (T * L) (T * L * p) T R ∧
      (∀ i, Box (T * L) (T * L * p) T (Q i) ∧
        Box (T * L) (T * L * p) T (e i ^ (10 * J) * Q i)) ∧
      ∀ z', (∀ l, eval z' (DigitLabel.equation M k l) = 0) → ∀ m,
        congruent z' ((1 / 10^12 : ℝ) * T * p) (R.coeff m) 0 := by
  intro N L Y chart Λ Pₐ B Pᵦ e J ε
  obtain ⟨hΛ, he, hne⟩ := WittDigits.targetValue hv hz heq ha hd hp
  obtain ⟨hval, hnonzero⟩ := phiTarget T he hne
  obtain ⟨_, hA, hB, hP⟩ := inputBoxes k N hv ha
  obtain ⟨hΦa, hΦb⟩ := phiBounds T hA hP
  obtain ⟨hn, ho, hw⟩ := tailBudget hv b k
  have hu : N + 201 ≤ L := (Nat.le_add_right _ _).trans ho
  have hwt : T * ((k + 1) * (N + 201 + 1) * p) ≤ T * L * p := by
    rw [Nat.mul_assoc T L]
    exact Nat.mul_le_mul_left T (Nat.mul_le_mul_right p hw)
  have hot := Nat.mul_le_mul_left T ho
  have hut := Nat.mul_le_mul_left T hu
  refine ⟨hΛ, hval, hnonzero, ?_, hΦa.mono hut hwt le_rfl, hΦb.mono hut hwt le_rfl,
    (hB.pow T).mono hut hwt (by simp), hn, ?_⟩
  · rw [show Pᵦ = Y 0 ^ 100 * B from rfl, mul_pow, pow_mul]
  obtain ⟨Q, R, hid, hR, hQ, hr⟩ := tail k T hv ha hd
  refine ⟨Q, R, hid, hR.mono hot hwt le_rfl,
    fun i => ⟨(hQ i).1.mono hot hwt le_rfl, (hQ i).2.mono hot hwt le_rfl⟩, ?_⟩
  rw [show (1 / 10^12 : ℝ) * T * p = (T : ℝ) * p / 10^12 by ring]
  exact hr

end SmaleB.BinomialTail
