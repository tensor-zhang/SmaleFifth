import SmaleB.JetSeparation

/-!
# Costs of the three row products

Zhang–Xuan v3, §7, pp. 25–26. Track the ordinary and Witt exponents
together until separation, then multiply the three lists by the same
column monomial. All bounds here precede the homogeneous basis change.
-/

noncomputable section
namespace SmaleB.RowCost

open MvPolynomial WittJet TargetJet JetSeparation
open WittDigits (Poly pull value)
open BinomialTail (phiA)

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)

variable {M : Model} {p k T d d' w w' n j : ℕ}
variable {P Q : Poly M p k} {F G : Family M p k}

/-- §7, (7.1). Each pencil variable already occurs once in the total degree. -/
def ordinary (m : Errors.Ordinary M →₀ ℕ) : ℕ :=
  m.degree + 109 * (m (.inr 0) + m (.inr 1))

/-- §4, (4.5). Uniform budget of one representative after the digit substitution. -/
def unitBound (k p : ℕ) : ℕ := (k + 1) * (100 * p - p / 20)

/-- §7.1. Total ordinary degree across both families and independent Witt weight. -/
def Joint (d w : ℕ) (F : Family M p k) : Prop :=
  ∀ I m e, Occurs F I m e → I.degree + m.degree ≤ d ∧ weight p e ≤ w

/-- §9, (9.1). Ordinary column monomial before target inversion. -/
def column (M : Model) (p : ℕ) (α : Idx k →₀ ℕ) (β η : Fin 2 →₀ ℕ) : Family M p k :=
  let Y := M.project (fun j => (X (.inl j) : Poly M p k))
  monomial α 1 * C (X (.inr 0)) ^ β 0 * C (X (.inr 1)) ^ β 1 *
    C (Y 0) ^ η 0 * C (Y 1) ^ η 1

/-- §7.1, list (3). Add the two numerator degrees and allow a column of degree T. -/
def width (L k : ℕ) : ℕ := 2 * (L + k + 101) + 1

/-- Zhang–Xuan v3, (8.8) and (9.1), p. 31. Multiply the cleared relation by
−V. The negative third block in (9.1) contributes a positive error sum. -/
theorem signedProduct {𝔞 : Ideal (Family M p k)} {A B R l : Family M p k}
    {U : Fin 6 → Family M p k} (h : l * (B - A) - ((∑ i, U i) + R) ∈ 𝔞)
    (V : Family M p k) :
    l * (V * A - V * B) + (∑ i, V * U i) + V * R ∈ 𝔞 ∧
      ∀ T z, Vanishing T z R → Vanishing T z (V * R) := by
  constructor
  · rw [← Finset.mul_sum]
    convert 𝔞.mul_mem_left (-V) h using 1
    ring
  · intro T z hz
    rw [mul_comm]
    exact hz.mul V

/-- Splitting the indices gives the cone and pencil contributions in (7.1). -/
theorem ordinarySpec (m : Errors.Ordinary M →₀ ℕ) :
    ordinary m = (∑ i : LocalChart.Coord M, m (.inl i)) +
      110 * (m (.inr 0) + m (.inr 1)) ∧
    m.degree ≤ ordinary m ∧ ordinary m ≤ 110 * m.degree := by
  unfold ordinary
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two]
  omega

/-- Both the total degree and each pencil multiplicity are additive. -/
theorem ordinaryAdd (m u : Errors.Ordinary M →₀ ℕ) :
    ordinary (m + u) = ordinary m + ordinary u := by
  simp only [ordinary, map_add, Finsupp.add_apply]
  omega

/-- §7, Lemma 7.1. Budget on a single supported pair before any carries. -/
def Before (d : ℕ) (P : Poly M p k) : Prop :=
  ∀ m e, (P.coeff m).coeff e ≠ 0 → weight p e + k * p * ordinary m ≤ d

/-- Enlarge the budget on the same support. -/
theorem Before.mono (h : Before d P) (hd : d ≤ d') : Before d' P :=
  fun m e he => (h m e he).trans hd

/-- A nonzero inner coefficient of a sum occurs at the same pair in a summand. -/
theorem beforeSum {ι : Type} {s : Finset ι} {f : ι → Poly M p k}
    (h : ∀ i ∈ s, Before d (f i)) : Before d (∑ i ∈ s, f i) := by
  intro m e he
  rw [coeff_sum, coeff_sum] at he
  obtain ⟨i, hi, hei⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact h i hi m e hei

/-- Addition preserves a common budget even when terms cancel. -/
theorem Before.add (h : Before d P) (g : Before d Q) : Before d (P + Q) := by
  intro m e he
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  by_cases hx : (P.coeff m).coeff e = 0
  · exact g m e (by simpa [hx] using he)
  · exact h m e hx

/-- A surviving term in a difference has a witness in one of its inputs. -/
theorem Before.sub (h : Before d P) (g : Before d Q) : Before d (P - Q) := by
  intro m e he
  rw [coeff_sub, coeff_sub] at he
  by_cases hx : (Q.coeff m).coeff e = 0
  · exact h m e (by simpa [hx] using he)
  · exact g m e hx

/-- Zhang–Xuan v3, Lemma 7.1, p. 25. Split both exponents in the
same convolution and add the costs before dividing by p. -/
theorem Before.mul (h : Before d P) (g : Before d' Q) : Before (d + d') (P * Q) := by
  intro m e he
  have hc : Occurs (C P * C Q : Family M p k) 0 m e := by
    rw [← map_mul]
    simpa [Occurs] using he
  obtain ⟨i, j, u, v, x, y, hi, hj, _, rfl, rfl⟩ := occursMul hc
  unfold Occurs at hi hj
  rw [coeff_C] at hi hj
  split at hi <;> [skip; simp at hi]
  split at hj <;> [skip; simp at hj]
  rw [weightAdd, ordinaryAdd, Nat.mul_add (k * p), add_add_add_comm]
  exact Nat.add_le_add (h u x hi) (g v y hj)

/-- A Witt polynomial as an ordinary constant has no ordinary cost. -/
theorem beforeWitt {R : Scalar (4 * (k + 1) + 4) p} {v : ℕ}
    (h : WittDigits.Bound d v R) : Before d (C R : Poly M p k) := by
  intro m e he
  rw [coeff_C] at he
  split at he
  · subst m
    simpa [ordinary] using (h e (mem_support_iff.mpr he)).1
  · simp at he

/-- A reduced scalar costs zero in both gradings. -/
theorem beforeScalar (M : Model) (k : ℕ) (a : ZMod p) :
    Before 0 (C (C a) : Poly M p k) :=
  beforeWitt (WittDigits.boundConst a)

/-- Powers repeat the same cost with multiplicity. -/
theorem Before.pow (h : Before d P) (n : ℕ) : Before (n * d) (P ^ n) := by
  induction n with
  | zero => simpa using beforeScalar M k (1 : ZMod p)
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- Add the budgets of the factors of a finite product. -/
theorem beforeProd {ι : Type} {s : Finset ι} {f : ι → Poly M p k} {D : ι → ℕ}
    (h : ∀ i ∈ s, Before (D i) (f i)) : Before (∑ i ∈ s, D i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using beforeScalar M k (1 : ZMod p)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- §7, (7.1). A full cone coordinate has weight one and a pencil weight 110. -/
theorem beforeVar (p k : ℕ) (i : Errors.Ordinary M) :
    Before (k * p * Sum.elim (fun _ => 1) (fun _ => 110) i) (X i : Poly M p k) := by
  intro m e he
  rw [coeff_X] at he
  split at he
  · rw [coeff_one] at he
    split at he
    · subst m e
      rcases i with i | i
      · simp [ordinary, Finsupp.degree_single, weight]
      · fin_cases i <;> simp [ordinary, Finsupp.degree_single, weight]
    · contradiction
  · simp at he

/-- §7, Lemma 7.1. Linear projection preserves the cost of one cone coordinate. -/
theorem beforeProject (M : Model) (p k : ℕ) (i : Fin 4) :
    Before (k * p) (M.project (fun j => (X (.inl j) : Poly M p k)) i) := by
  unfold Model.project
  apply beforeSum
  intro j _
  have hc : Before 0 (M.proj i j : Poly M p k) := by
    simpa using beforeScalar M k (M.proj i j : ZMod p)
  simpa using hc.mul (beforeVar (M := M) p k (.inl j))

/-- Zhang–Xuan v3, (4.5) and Lemma 7.1, pp. 18, 25. Evaluate one
monomial in the chart, then pull its two slots through (6.2). Sum
their costs with the cone multiplicities of this very monomial. -/
theorem beforeMonomial (k : ℕ) [Fact p.Prime] (m : LocalChart.Variable M →₀ ℕ) (c : ZMod p) :
    Before ((k + 1) * (LocalChart.udeg M m + p * LocalChart.vdeg M m) +
        k * p * LocalChart.ydeg M m)
      (pull M p k (Errors.substChart M p (monomial m c))) := by
  let g : LocalChart.Variable M → Errors.Poly M p := fun
    | .inl (i, j) => Errors.slot M p (i.castLE (by decide)) j
    | .inr i => X (.inl i)
  let D : LocalChart.Variable M → ℕ :=
    Sum.elim (fun v => (k + 1) * p ^ v.2.val) (fun _ => k * p)
  have hg (i) : Before (D i) (pull M p k (g i)) := by
    rcases i with ⟨i, j⟩ | i
    · simpa [D, g, pull, Errors.slot] using
        beforeWitt (M := M) ((WittDigits.slotSpec p k).1 (i.castLE (by decide), j))
    · simpa [D, g, pull] using beforeVar (M := M) p k (.inl i)
  have hd : (∑ i, m i * D i) =
      (k + 1) * (LocalChart.udeg M m + p * LocalChart.vdeg M m) +
        k * p * LocalChart.ydeg M m := by
    simp only [D, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      Finset.sum_add_distrib, ← Finset.sum_mul, LocalChart.udeg, LocalChart.vdeg,
      LocalChart.ydeg]
    ring
  rw [SixStep.substEq, ← hd]
  change Before _ (pull M p k (eval₂ (C.comp C) g (monomial m c)))
  rw [eval₂_monomial, Finsupp.prod_fintype m _ (by simp), map_mul, map_prod]
  have hc : Before 0 (pull M p k ((C.comp C) c)) := by
    simpa [pull] using beforeScalar M k c
  have hprod := beforeProd (s := Finset.univ) (D := fun i => m i * D i)
    (f := fun i => pull M p k (g i) ^ m i) (fun i _ => (hg i).pow (m i))
  simpa only [map_pow, zero_add] using hc.mul hprod

/-- Zhang–Xuan v3, §4, (4.5), p. 18 and Lemma 7.1, p. 25.
Use the shape equality before summation, saving p per cone coordinate. -/
theorem representative (k : ℕ) [Fact p.Prime] {A : LocalChart.Poly M p}
    (ha : LocalChart.Shape M p A) :
    Before (unitBound k p) (pull M p k (Errors.substChart M p A)) := by
  rw [SixStep.substEq, A.as_sum, map_sum, map_sum]
  apply beforeSum
  intro m hm
  rw [← SixStep.substEq]
  apply (beforeMonomial k m _).mono
  rw [unitBound, ← (ha m hm).2.2, Nat.mul_add (k + 1) _ (p * LocalChart.ydeg M m)]
  exact Nat.add_le_add_left (by rw [← Nat.mul_assoc]; gcongr; omega) _

/-- Zhang–Xuan v3, §6.2, (6.4), p. 23. A pencil costs 110 and
the hundredth power of the projection adds another 100, in units of kp. -/
theorem inputBounds (k : ℕ) [Fact p.Prime] {A₀ : Fin 2 → LocalChart.Poly M p}
    (ha : ∀ i, LocalChart.Shape M p (A₀ i)) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    Before (unitBound k p) Pₐ ∧ Before (unitBound k p + 110 * k * p) B' ∧
      Before (unitBound k p + 210 * k * p) Pᵦ := by
  intro Y chart Pₐ B' Pᵦ
  have hc : Before 0 (M.c : Poly M p k) := by
    simpa using beforeScalar M k (M.c : ZMod p)
  have hb (i : Fin 2) : Before (unitBound k p + 110 * k * p)
      (X (.inr i) * chart (A₀ i)) := by
    rw [show unitBound k p + 110 * k * p = k * p * 110 + unitBound k p by ring]
    exact (beforeVar (M := M) p k (.inr i)).mul (representative k (ha i))
  have hB : Before (unitBound k p + 110 * k * p) B' := (hb 0).add (hb 1)
  refine ⟨by simpa only [zero_add] using hc.mul (representative k (ha 0)), hB, ?_⟩
  rw [show unitBound k p + 210 * k * p = 100 * (k * p) + (unitBound k p + 110 * k * p)
    by ring]
  exact ((beforeProject M p k 0).pow 100).mul hB

/-- Zhang–Xuan v3, §6.3, (6.8), p. 24 and Lemma 7.1, p. 26.
Charge the larger cost only to the i differences in the ith summand.
The second input is powered with its entire Y₀ prefactor set aside. -/
theorem headBounds (k T : ℕ) [Fact p.Prime] {A₀ : Fin 2 → LocalChart.Poly M p}
    (ha : ∀ i, LocalChart.Shape M p (A₀ i)) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    Before (T * unitBound k p + 210 * k * p * (5000 * (T / 10^12))) (phiA T Pₐ Pᵦ) ∧
      Before (T * (unitBound k p + 110 * k * p)) (B' ^ T) := by
  intro Y chart Pₐ B' Pᵦ
  obtain ⟨ha', hb, hpb⟩ := inputBounds k ha
  refine ⟨?_, hb.pow T⟩
  unfold phiA
  apply beforeSum
  intro i hi
  have hir := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hit : i ≤ T := by omega
  have hc : Before 0 (T.choose i : Poly M p k) := by
    simpa using beforeScalar M k (T.choose i : ZMod p)
  have hdiff := hpb.sub (ha'.mono (Nat.le_add_right _ _))
  apply (((hdiff.pow i).mul (ha'.pow (T - i))).mul hc).mono
  calc
    _ = (i + (T - i)) * unitBound k p + 210 * k * p * i := by ring
    _ ≤ _ := by rw [Nat.add_sub_of_le hit]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hir) _

/-- Zhang–Xuan v3, §7, (7.1), p. 25. Clear the denominator k in the ordinary cost. -/
def scaled (k : ℕ) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ) : ℕ :=
  I.degree + k * ordinary m

/-- Compare (7.1) before a homogeneous basis change with total ordinary degree. -/
theorem scaledSpec (hk : 1 ≤ k) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ) :
    scaled k I m = I.degree + k * ((∑ i : LocalChart.Coord M, m (.inl i)) +
      110 * (m (.inr 0) + m (.inr 1))) ∧
    I.degree + m.degree ≤ scaled k I m ∧
    scaled k I m ≤ 110 * k * (I.degree + m.degree) := by
  obtain ⟨he, hl, hu⟩ := ordinarySpec m
  unfold scaled
  refine ⟨by rw [he], Nat.add_le_add_left (hl.trans (Nat.le_mul_of_pos_left _ hk)) _, ?_⟩
  rw [Nat.mul_add (110 * k)]
  refine Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) ?_
  exact (Nat.mul_le_mul_left k hu).trans_eq (by ring)

/-- A product adds the two scaled costs. -/
theorem scaledAdd (k : ℕ) (I I' : Idx k →₀ ℕ) (m u : Errors.Ordinary M →₀ ℕ) :
    scaled k (I + I') (m + u) = scaled k I m + scaled k I' u := by
  rw [scaled, map_add, ordinaryAdd, Nat.mul_add k, add_add_add_comm]
  rfl

/-- Cost at most n hundredths, imposed on each surviving triple. -/
def Fits (n : ℕ) (F : Family M p k) : Prop :=
  ∀ I m e, Occurs F I m e → 100 * scaled k I m ≤ k * n

/-- Zhang–Xuan v3, §7, Lemma 7.1, p. 25. A single preimage supplies
both the first-slot degree and the ordinary exponent. Cancel only p. -/
theorem transferCost (T : ℕ) [Fact p.Prime] (h : Before d P) (hd : 100 * d ≤ p * k * n) :
    Fits n (separate T (transfer P)) := by
  intro I m e he
  obtain ⟨x, hx, hi, _, _⟩ := separateTransferSupport he
  have hp := (Fact.out : p.Prime).pos
  have hw := hi.trans (splitExponents hp x).2.2.1
  have hs : p * scaled k I m ≤ d := calc
    _ = p * I.degree + k * p * ordinary m := by unfold scaled; ring
    _ ≤ weight p x + k * p * ordinary m := Nat.add_le_add_right hw _
    _ ≤ d := h m x hx
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = 100 * (p * scaled k I m) := by ring
    _ ≤ 100 * d := Nat.mul_le_mul_left _ hs
    _ ≤ p * k * n := hd
    _ = _ := by ring

/-- Lemma 7.1, pp. 25–26. Absorb the floor error and the extra digit
using the lower bounds on p and k. -/
theorem unitEstimate (hp : 1000 ≤ p) (hk : 10^8 < k) :
    1000 * unitBound k p ≤ 99952 * k * p := by
  have hq : 1000 * (100 * p - p / 20) ≤ 99951 * p := by omega
  calc
    _ = (k + 1) * (1000 * (100 * p - p / 20)) := by unfold unitBound; ring
    _ ≤ (k + 1) * (99951 * p) := Nat.mul_le_mul_left _ hq
    _ = (99951 * (k + 1)) * p := by ring
    _ ≤ _ := Nat.mul_le_mul_right p (by omega)

/-- Zhang–Xuan v3, Lemma 7.1, p. 26. Bound the extra 5000J terms
in thousandths and compare natural numbers without dividing by T. -/
theorem costEstimates (T : ℕ) (hp : 1000 ≤ p) (hk : 10^8 < k) :
    100 * (T * unitBound k p + 210 * k * p * (5000 * (T / 10^12))) ≤ p * k * (9996 * T) ∧
    100 * (T * (unitBound k p + 110 * k * p)) ≤ p * k * (21100 * T) := by
  have hu := Nat.mul_le_mul_left T (unitEstimate hp hk)
  have hj : 1000 * 210 * (5000 * (T / 10^12)) ≤ T := by omega
  have hr := Nat.mul_le_mul_left (k * p) hj
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
    calc
      _ = T * (1000 * unitBound k p) + k * p * (1000 * 210 * (5000 * (T / 10^12))) := by ring
      _ ≤ T * (99952 * k * p) + k * p * T := Nat.add_le_add hu hr
      _ = 99953 * (k * p * T) := by ring
      _ ≤ 99960 * (k * p * T) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
    calc
      _ = T * (1000 * unitBound k p) + 110000 * (k * p * T) := by ring
      _ ≤ T * (99952 * k * p) + 110000 * (k * p * T) := Nat.add_le_add_right hu _
      _ = 209952 * (k * p * T) := by ring
      _ ≤ 211000 * (k * p * T) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

/-- Zhang–Xuan v3, §7, Lemma 7.1, pp. 25–26. Transfer each whole
polynomial, yielding the costs 99.96T and 211T before changing basis. -/
theorem separatedCosts (π : Profile) (T : ℕ) [Fact p.Prime] (hp : 1000 ≤ p)
    {A₀ : Fin 2 → LocalChart.Poly M p} (ha : ∀ i, LocalChart.Shape M p (A₀ i)) :
    let k := π.k
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    let A := separate T (transfer (phiA T Pₐ Pᵦ))
    let B₀ := separate T (transfer (B' ^ T))
    Fits (9996 * T) A ∧ Fits (21100 * T) B₀ := by
  obtain ⟨hA, hB⟩ := headBounds π.k T ha
  obtain ⟨hd, hd'⟩ := costEstimates T hp π.klarge
  exact ⟨transferCost T hA hd, transferCost T hB hd'⟩

/-- Enlarge the ordinary and Witt bounds independently. -/
theorem Joint.mono (h : Joint d w F) (hd : d ≤ d') (hw : w ≤ w') : Joint d' w' F := by
  intro I m e he
  obtain ⟨hm, hx⟩ := h I m e he
  exact ⟨hm.trans hd, hx.trans hw⟩

/-- Combine the separate bounds on the label and cone/pencil degrees. -/
theorem jointOfBounds (h : Bounds d d' w F) : Joint (d + d') w F := by
  intro I m e he
  obtain ⟨hi, hm, hx⟩ := h I m e he
  exact ⟨Nat.add_le_add hi hm, hx⟩

/-- A finite sum inherits both bounds from one summand. -/
theorem jointSum {ι : Type} {s : Finset ι} {f : ι → Family M p k}
    (h : ∀ i ∈ s, Joint d w (f i)) : Joint d w (∑ i ∈ s, f i) := by
  intro I m e he
  obtain ⟨i, hi, hx⟩ := occursSum he
  exact h i hi I m e hx

/-- A convolution adds the ordinary totals and Witt weights separately. -/
theorem Joint.mul (h : Joint d w F) (g : Joint d' w' G) :
    Joint (d + d') (w + w') (F * G) := by
  intro I m e he
  obtain ⟨i, j, u, v, x, y, h₁, h₂, rfl, rfl, rfl⟩ := occursMul he
  obtain ⟨hu, hx⟩ := h i u x h₁
  obtain ⟨hv, hy⟩ := g j v y h₂
  rw [map_add, map_add, add_add_add_comm, weightAdd]
  exact ⟨Nat.add_le_add hu hv, Nat.add_le_add hx hy⟩

/-- Each copy in a power contributes its two bounds. -/
theorem Joint.pow (h : Joint d w F) (n : ℕ) : Joint (n * d) (n * w) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro I m e he
    obtain ⟨rfl, rfl, rfl⟩ := occursOne he
    simp [weight]
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- A pure ordinary monomial has its given two exponents and zero Witt weight. -/
theorem jointMonomial (α : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ) (c : ZMod p) :
    Joint (α.degree + m.degree) 0 (monomial α (monomial m (C c)) : Family M p k) := by
  intro I u e he
  unfold Occurs at he
  rw [coeff_monomial] at he
  split at he
  · rw [coeff_monomial] at he
    split at he
    · rw [coeff_C] at he
      split at he
      · subst I u e
        simp [weight]
      · contradiction
    · simp at he
  · simp at he

/-- §7.1. Each projected coordinate is a sum of ordinary linear monomials. -/
theorem jointProject (M : Model) (p k : ℕ) (i : Fin 4) :
    Joint 1 0 (C (M.project (fun j => (X (.inl j) : Poly M p k)) i) : Family M p k) := by
  rw [Model.project, map_sum]
  apply jointSum
  intro j _
  rw [← map_intCast (C : Scalar (4 * (k + 1) + 4) p →+* Poly M p k),
    C_mul_X_eq_monomial]
  simpa [Finsupp.degree_single] using
    jointMonomial (M := M) (k := k) 0 (Finsupp.single (.inl j) 1) (M.proj i j : ZMod p)

/-- §7.1 and (9.1). The ordinary degree of a column is at most the
sum of its five groups of exponents, and it uses no Witt variables. -/
theorem columnBound (M : Model) (p : ℕ) {α : Idx k →₀ ℕ} {β η : Fin 2 →₀ ℕ}
    (h : α.degree + β.degree + η.degree ≤ j) : Joint j 0 (column M p α β η) := by
  have hz : Joint α.degree 0 (monomial α 1 : Family M p k) := by
    simpa using jointMonomial (M := M) α 0 (1 : ZMod p)
  have hb (i : Fin 2) : Joint 1 0 (C (X (.inr i)) : Family M p k) := by
    simpa [X, Finsupp.degree_single] using
      jointMonomial (M := M) (k := k) 0 (Finsupp.single (.inr i) 1) (1 : ZMod p)
  have hy := jointProject M p k
  rw [Finsupp.degree_eq_sum β, Finsupp.degree_eq_sum η, Fin.sum_univ_two,
    Fin.sum_univ_two] at h
  apply ((((hz.mul ((hb 0).pow (β 0))).mul ((hb 1).pow (β 1))).mul
    ((hy 0).pow (η 0))).mul ((hy 1).pow (η 1))).mono
  · omega
  · simp

/-- §7.1. Each extra ordinary degree costs at most 110 in (7.1). -/
theorem Fits.column {n' : ℕ} (h : Fits n F) (hk : 1 ≤ k) (hv : Joint j 0 G)
    (hn : n + 11000 * j ≤ n') : Fits n' (G * F) := by
  intro I m e he
  obtain ⟨i, i', u, v, x, y, h₁, h₂, rfl, rfl, rfl⟩ := occursMul he
  have hu := (scaledSpec hk i u).2.2.trans
    (Nat.mul_le_mul_left _ (hv i u x h₁).1)
  rw [scaledAdd, Nat.mul_add 100]
  calc
    _ ≤ 100 * (110 * k * j) + k * n := Nat.add_le_add (Nat.mul_le_mul_left _ hu) (h i' v y h₂)
    _ = k * (n + 11000 * j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left k hn

/-- Zhang–Xuan v3, §7.1, lists (1)–(2), p. 26 and (9.1), p. 31.
Allow a multiplier of degree j₀ in both lists, still excluding Y₀^(100T). -/
theorem columnCosts (π : Profile) (T : ℕ) [Fact p.Prime] (hp : 1000 ≤ p)
    {A₀ : Fin 2 → LocalChart.Poly M p} (ha : ∀ i, LocalChart.Shape M p (A₀ i))
    {V : Family M p π.k} (hv : Joint (T / 10^12 / 2) 0 V) :
    let k := π.k
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    let A := separate T (transfer (phiA T Pₐ Pᵦ))
    let B₀ := separate T (transfer (B' ^ T))
    Fits (9997 * T) (V * A) ∧ Fits (22000 * T) (V * B₀) := by
  have hk : 1 ≤ π.k := le_trans (by decide : 1 ≤ 10^8) π.klarge.le
  have hj : 11000 * (T / 10^12 / 2) ≤ T := by omega
  obtain ⟨hA, hB⟩ := separatedCosts π T hp ha
  exact ⟨hA.column hk hv (by omega), hB.column hk hv (by omega)⟩

/-- Zhang–Xuan v3, §7.1, p. 26. A common polynomial in the dense input
length dominates the three degree coefficients before p is chosen. -/
theorem widthEstimate (s b k : ℕ) :
    let N := (s + 2) ^ b
    let L := (s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    0 < N ∧ N ≤ L ∧ 0 < width L k ∧
      max (220 * k) (width L k) ≤ 256 * L ∧
      256 * L ≤ (s + 2) ^ (b + 21 + Nat.clog 2 (k + 2)) := by
  intro N L
  have hn : 0 < N := by unfold N; positivity
  have hnl : N ≤ L := Nat.pow_le_pow_right (by omega) (by omega)
  have hk : k + 2 ≤ L := calc
    _ ≤ 2 ^ Nat.clog 2 (k + 2) := Nat.le_pow_clog (by decide) _
    _ ≤ (s + 2) ^ Nat.clog 2 (k + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ L := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hn, hnl, by unfold width; omega, by unfold width; omega, ?_⟩
  calc
    _ ≤ (s + 2) ^ 8 * L := Nat.mul_le_mul_right L
      (Nat.pow_le_pow_left (by omega : 2 ≤ s + 2) 8)
    _ = _ := by unfold L; rw [← pow_add]; congr 1; omega

/-- §7.1, list (3). Combine two numerator bounds and allow the extra
column degree without increasing the Witt weight. -/
theorem productBound {L : ℕ} (hv : Joint (T / 10^12 / 2) 0 G)
    (hd : d ≤ T * (L + k + 101)) (h : Bounds d d (2 * T * p) F) :
    Joint (width L k * T) (2 * T * p) (G * F) := by
  apply (hv.mul (jointOfBounds h)).mono
  · rw [show width L k * T = T + 2 * (T * (L + k + 101)) by unfold width; ring]
    omega
  · simp

/-- Zhang–Xuan v3, Lemma 7.1 and §7.1, pp. 25–26, and (9.1), p. 31.
Use Lemma 6.2 once for all columns and all allowed centers. Keep the
cleared relation in the extended cone ideal and the full power of Y₀
outside the second list. The bounds N, L and N' depend only on s, b and k. -/
theorem rowProducts (π : Profile) {c : PointOnCurve} {a : ℕ} (b T : ℕ)
    (hv : M.Valid c a) {z : Idx π.k → ℤ}
    (hz : (fun i => eval z (DigitLabel.input π.k i)) =
      ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ l, eval z (DigitLabel.equation M π.k l) = 0)
    (ht : 2 * (4 * (π.k + 1) + 4) ≤ T)
    {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    (hgood : max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs) < p)
    {A₀ : Fin 2 → LocalChart.Poly M p} (ha : LocalChart.Representatives M p A₀)
    (hd : Errors.Decomposition M p ((c.size + 2) ^ b) A₀) :
    let k := π.k
    let N := (c.size + 2) ^ b
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    let N' := width L k
    let J := T / 10^12
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    let A := separate T (transfer (phiA T Pₐ Pᵦ))
    let B₀ := separate T (transfer (B' ^ T))
    let B := C (Y 0) ^ (100 * T) * B₀
    let E := error M p k
    let l := (C Λ : Family M p k) ^ (N * T)
    let 𝔞 := Ideal.map (C : Poly M p k →+* Family M p k)
      (Ideal.map (pull M p k) (Errors.coneIdeal M p))
    let ε := value M p z
    let ε' := eval₂Hom ε (fun i => (z i : ZMod p))
    0 < N ∧ N ≤ L ∧ 0 < N' ∧ max (220 * k) N' ≤ 256 * L ∧
    256 * L ≤ (c.size + 2) ^ (b + 21 + Nat.clog 2 (k + 2)) ∧
    ε Λ ≠ 0 ∧ ε' A = ε Pₐ ^ T ∧ ε' A ≠ 0 ∧
    Fits (9996 * T) A ∧ Fits (21100 * T) B₀ ∧
    ∃ (H : Fin 6 → Family M p k) (R' : Family M p k),
      l * (B - A) - ((∑ i, E i ^ (3 * J) * H i) + R') ∈ 𝔞 ∧
      (∀ z', (∀ t, eval z' (DigitLabel.equation M k t) = 0) → Vanishing T z' R') ∧
      ∀ (α : Idx k →₀ ℕ) (β η : Fin 2 →₀ ℕ), α.degree + β.degree + η.degree ≤ J / 2 →
        let V := column M p α β η
        Fits (9997 * T) (V * A) ∧ Fits (22000 * T) (V * B₀) ∧
        Joint (N' * T) (2 * T * p) (V * A) ∧ Joint (N' * T) (2 * T * p) (V * B₀) ∧
        (∀ i, Joint (N' * T) (2 * T * p) (V * H i)) ∧
        l * (V * A - C (Y 0) ^ (100 * T) * (V * B₀)) +
          (∑ i, E i ^ (3 * J) * (V * H i)) + V * R' ∈ 𝔞 ∧
        ∀ z', (∀ t, eval z' (DigitLabel.equation M k t) = 0) → Vanishing T z' (V * R') := by
  intro k N L N' J Y chart Λ Pₐ B' Pᵦ A B₀ B E l 𝔞 ε ε'
  obtain ⟨hn, hnl, hn', hmax, hpow⟩ := widthEstimate c.size b k
  obtain ⟨hΛ, hva, hne, hA, hB₀, _, _, _, _, _, _, _, _, _, _, H, R', hH, hid, hr⟩ :=
    separatedTail b T hv hz heq hgood ha hd (weightThreshold ht)
  have hvan (z' : Idx k → ℤ) (hz' : ∀ t, eval z' (DigitLabel.equation M k t) = 0) :
      Vanishing T z' R' := vanishingIff.mpr (hr z' hz')
  obtain ⟨hfa, hfb⟩ := separatedCosts π T hp ha.1
  refine ⟨hn, hnl, hn', hmax, hpow, hΛ, hva, hne, hfa, hfb, H, R', hid, hvan, ?_⟩
  intro α β η hδ V
  have hV : Joint (T / 10^12 / 2) 0 V := columnBound M p hδ
  obtain ⟨hca, hcb⟩ := columnCosts π T hp ha.1 hV
  have hL : T * L ≤ T * (L + k + 101) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hs, hsR⟩ := signedProduct (U := fun i => E i ^ (3 * J) * H i) hid V
  refine ⟨hca, hcb, productBound hV hL hA, productBound hV hL hB₀,
    fun i => productBound hV le_rfl (hH i).2.2, ?_, fun z' hz' => hsR T z' (hvan z' hz')⟩
  simpa only [B, mul_left_comm V] using hs

end SmaleB.RowCost
