import SmaleB.BinomialTail
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Separating the two jets in Lemma 6.2

Zhang–Xuan v3, §6.3, pp. 24–25. Transfer first-slot powers to independent
label variables. Truncate the formal expansion before passing to the cone.
-/

noncomputable section
namespace SmaleB.JetSeparation

open MvPolynomial WittJet TargetJet
open WittDigits (Poly pull value)
open BinomialTail (Box phiA)

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)

/-- §6.3. Adjoin the ordinary label outside the full cone and pencil variables. -/
abbrev Family (M : Model) (p k : ℕ) := MvPolynomial (Idx k) (Poly M p k)

variable {M : Model} {p k T : ℕ} {F G : Family M p k}
variable {I α : Idx k →₀ ℕ} {m : Errors.Ordinary M →₀ ℕ} {e : Idx k × Fin 2 →₀ ℕ}

/-- Read the label, ordinary and Witt exponents in this order. -/
def Occurs (F : Family M p k) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ)
    (e : Idx k × Fin 2 →₀ ℕ) : Prop :=
  ((F.coeff I).coeff m).coeff e ≠ 0

/-- A triple surviving a sum comes from a single summand. -/
theorem occursSum {ι : Type} {s : Finset ι} {f : ι → Family M p k}
    (h : Occurs (∑ i ∈ s, f i) I m e) : ∃ i ∈ s, Occurs (f i) I m e := by
  unfold Occurs at *
  rw [coeff_sum, coeff_sum, coeff_sum] at h
  exact Finset.exists_ne_zero_of_sum_ne_zero h

/-- Taking a difference can only remove terms from the union. -/
theorem occursSub (h : Occurs (F - G) I m e) :
    Occurs F I m e ∨ Occurs G I m e := by
  unfold Occurs at *
  rw [coeff_sub, coeff_sub, coeff_sub] at h
  exact not_and_or.mp (fun ⟨h₁, h₂⟩ => h (by rw [h₁, h₂, sub_zero]))

/-- §6.3. Select one nonzero term at each of the three convolutions. -/
theorem occursMul (h : Occurs (F * G) I m e) :
    ∃ I₁ I₂ m₁ m₂ e₁ e₂, Occurs F I₁ m₁ e₁ ∧ Occurs G I₂ m₂ e₂ ∧
      I₁ + I₂ = I ∧ m₁ + m₂ = m ∧ e₁ + e₂ = e := by
  unfold Occurs at h
  rw [coeff_mul, coeff_sum, coeff_sum] at h
  obtain ⟨⟨i,j⟩, hij, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  dsimp only at h'
  rw [coeff_mul, coeff_sum] at h'
  obtain ⟨⟨u,v⟩, huv, h''⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.mem_add.mp (support_mul _ _ (mem_support_iff.mpr h''))
  exact ⟨i,j,u,v,x,y, mem_support_iff.mp hx, mem_support_iff.mp hy,
    Finset.mem_antidiagonal.mp hij, Finset.mem_antidiagonal.mp huv, hxy⟩

variable {z : Idx k → ℤ}

/-- §6.3. Translate the label first, then apply Witt translation to each scalar. -/
def shift (M : Model) (p : ℕ) (z : Idx k → ℤ) : Family M p k →+* Family M p k :=
  (MvPolynomial.map (MvPolynomial.map (bind₁ (translateVar p z)).toRingHom)).comp
    (bind₁ (fun i => (z i : Family M p k) + X i)).toRingHom

/-- §6.3, (6.9). Exclude the closed rectangle in the two independent degrees. -/
def Vanishing (T : ℕ) (z : Idx k → ℤ) (F : Family M p k) : Prop :=
  ∀ I m e, Occurs (shift M p z F) I m e →
    T / 10^12 < I.degree ∨ T * p / 10^12 < weight p e

/-- §6.3, Lemma 6.2. Convert the inclusive real weight cutoff after
ordinary translation, leaving every ordinary coefficient free. -/
theorem vanishingIff : Vanishing T z F ↔
    ∀ I : Idx k →₀ ℕ, I.degree ≤ T / 10^12 → ∀ m,
      congruent z ((1 / 10^12 : ℝ) * T * p)
        (((bind₁ (fun i => (z i : Family M p k) + X i) F).coeff I).coeff m) 0 := by
  have hu : (0 : ℝ) ≤ ((T * p : ℕ) : ℝ) / (↑(10^12 : ℕ) : ℝ) := by positivity
  rw [show (1 / 10^12 : ℝ) * T * p = ((T * p : ℕ) : ℝ) / (↑(10^12 : ℕ) : ℝ) by
    push_cast; ring]
  simp only [Vanishing, Occurs, shift, RingHom.comp_apply, coeff_map,
    jetCriterion hu, Nat.floor_div_eq_div, sub_zero, OrderAtLeast, mem_support_iff]
  constructor
  · intro h I hi m e he
    exact (h I m e he).resolve_left (not_lt_of_ge hi)
  · intro h I m e he
    exact or_iff_not_imp_left.mpr fun hi => h I (le_of_not_gt hi) m e he

/-- A constant in the label only requires the zeroth ordinary jet. -/
theorem vanishingConst {P : Poly M p k}
    (h : ∀ m, congruent z ((1 / 10^12 : ℝ) * T * p) (P.coeff m) 0) :
    Vanishing T z (C P) := by
  rw [vanishingIff]
  intro I _ m
  rw [bind₁_C_right, coeff_C]
  split
  · exact h m
  · simp [congruent]

/-- Translation and taking a difference commute. -/
theorem Vanishing.sub (h : Vanishing T z F) (g : Vanishing T z G) :
    Vanishing T z (F - G) := by
  intro I m e he
  rw [map_sub] at he
  exact (occursSub he).elim (h I m e) (g I m e)

/-- A finite sum preserves the two jet tests. -/
theorem vanishingSum {ι : Type} {s : Finset ι} {f : ι → Family M p k}
    (h : ∀ i ∈ s, Vanishing T z (f i)) : Vanishing T z (∑ i ∈ s, f i) := by
  intro I m e he
  rw [map_sum] at he
  obtain ⟨i, hi, h'⟩ := occursSum he
  exact h i hi I m e h'

/-- Both degrees are additive, so any cofactor preserves vanishing. -/
theorem Vanishing.mul (h : Vanishing T z F) (G : Family M p k) :
    Vanishing T z (F * G) := by
  intro I m e he
  rw [map_mul] at he
  obtain ⟨i,j,u,v,x,y,h₁,_,rfl,rfl,rfl⟩ := occursMul he
  rw [map_add, weightAdd]
  exact (h i u x h₁).imp (fun a => a.trans_le (Nat.le_add_right _ _))
    (fun a => a.trans_le (Nat.le_add_right _ _))

/-- Zhang–Xuan v3, §6.3, p. 25. The difference substituted for w. -/
def gap (M : Model) (p : ℕ) (i : Idx k) : Family M p k :=
  C (C ((X (i, 0) : Scalar (4 * (k + 1) + 4) p) ^ p)) - X i

/-- §6.3. Frobenius fixes the reduced center, so the constant terms cancel. -/
theorem shiftGap (M : Model) (p : ℕ) [Fact p.Prime] (z : Idx k → ℤ) (i : Idx k) :
    shift M p z (gap M p i) = gap M p i := by
  have h := congrArg (fun a : ZMod p => (C (C (C a)) : Family M p k))
    (ZMod.pow_card (z i : ZMod p))
  simp only [map_pow, map_intCast] at h
  simp [shift, gap, translateVar, add_pow_char, h]
  ring

/-- The monomial in w evaluated at the gap tuple. -/
def gapPower (M : Model) (p : ℕ) (α : Idx k →₀ ℕ) : Family M p k :=
  eval (gap M p) (monomial α 1)

/-- Induct on a multi-index one variable at a time, including repeated factors. -/
theorem exponentInduction {σ : Type} {motive : (σ →₀ ℕ) → Prop} (q : σ →₀ ℕ)
    (zero : motive 0) (step : ∀ (q : σ →₀ ℕ) i, motive q → motive (q + Finsupp.single i 1)) :
    motive q := by
  induction q using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n q _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

/-- The unit has only the zero triple. -/
theorem occursOne (h : Occurs (1 : Family M p k) I m e) : I = 0 ∧ m = 0 ∧ e = 0 := by
  unfold Occurs at h
  rw [coeff_one] at h
  split at h
  · rw [coeff_one] at h
    split at h
    · rw [coeff_one] at h
      split at h <;> simp_all
    · simp at h
  · simp at h

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 25. A gap contributes exactly
p units to Witt weight plus p times label degree, with no second slots. -/
theorem gapSupport (M : Model) (p : ℕ) [Fact p.Prime] (z : Idx k → ℤ) (α : Idx k →₀ ℕ) :
    shift M p z (gapPower M p α) = gapPower M p α ∧
    ∀ I m e, Occurs (gapPower M p α) I m e →
      m = 0 ∧ (∑ i : Idx k, e (i, 1)) = 0 ∧ weight p e + p * I.degree = p * α.degree ∧
      I.degree ≤ α.degree ∧ weight p e ≤ p * α.degree := by
  have single (i : Idx k) {I m e} (h : Occurs (gap M p i) I m e) :
      m = 0 ∧ (∑ j : Idx k, e (j, 1)) = 0 ∧ weight p e + p * I.degree = p := by
    rcases occursSub h with h|h
    · unfold Occurs at h
      rw [coeff_C] at h
      split at h
      · rw [coeff_C] at h
        split at h
        · rw [X_pow_eq_monomial, coeff_monomial] at h
          split at h
          · subst I m e
            simp [weight]
          · contradiction
        · simp at h
      · simp at h
    · unfold Occurs at h
      rw [coeff_X] at h
      split at h
      · rw [coeff_one] at h
        split at h
        · rw [coeff_one] at h
          split at h
          · subst I m e
            simp [weight, Finsupp.degree_single]
          · contradiction
        · simp at h
      · simp at h
  induction α using exponentInduction with
  | zero =>
    simp only [gapPower, monomial_zero', map_one]
    refine ⟨trivial, ?_⟩
    intro I m e h
    obtain ⟨rfl,rfl,rfl⟩ := occursOne h
    simp [weight]
  | step α i ih =>
    have he : gapPower M p (α + Finsupp.single i 1) = gapPower M p α * gap M p i := by
      rw [gapPower, monomial_add_single, pow_one, map_mul, eval_X, gapPower]
    rw [he, map_mul, ih.1, shiftGap]
    refine ⟨rfl, ?_⟩
    intro I m e h
    obtain ⟨a,b,u,v,x,y,h₁,h₂,rfl,rfl,rfl⟩ := occursMul h
    obtain ⟨rfl,hx,ha,_,_⟩ := ih.2 _ _ _ h₁
    obtain ⟨rfl,hy,hb⟩ := single i h₂
    have eq : weight p (x + y) + p * (a + b).degree =
        p * (α + Finsupp.single i 1).degree := by
      simp only [weightAdd, map_add, Finsupp.degree_single, Nat.mul_add p, Nat.mul_one]
      omega
    exact ⟨zero_add _, by simp [Finset.sum_add_distrib, hx, hy], eq,
      Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans_eq eq) (Fact.out : p.Prime).pos,
      (Nat.le_add_right _ _).trans_eq eq⟩

/-- The floor of Tp/10¹² is strictly less than p(J+1), also when J = 0. -/
theorem cutoff {a b : ℕ} (hp : 0 < p)
    (ha : p * a ≤ T * p / 10^12 + p * b) (hb : b ≤ T / 10^12) :
    a ≤ 2 * (T / 10^12) := by
  have h : T * p / 10^12 < p * (T / 10^12 + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10^12), Nat.mul_comm T p, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp
  have h' : a < T / 10^12 + 1 + b := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [Nat.mul_add p (_ + 1) b]
    exact ha.trans_lt (Nat.add_lt_add_right h _)
  omega

/-- Zhang–Xuan v3, §6.3, Lemma 6.2. Discard only orders strictly above 2J. -/
theorem discard [Fact p.Prime] (z : Idx k → ℤ) (F : Family M p k)
    (hα : 2 * (T / 10^12) < α.degree) : Vanishing T z (F * gapPower M p α) := by
  rw [mul_comm]
  apply Vanishing.mul
  intro I m e he
  obtain ⟨hs, hw⟩ := gapSupport M p z α
  rw [hs] at he
  by_contra! h
  exact hα.not_ge (cutoff (Fact.out : p.Prime).pos
    ((hw I m e he).2.2.1.symm.trans_le (Nat.add_le_add_right h.2 _)) h.1)

/-- Specialize the independent label at the pth powers of the first slots. -/
def specialize (M : Model) (p k : ℕ) : Family M p k →+* Poly M p k :=
  eval (fun i => C ((X (i, 0) : Scalar (4 * (k + 1) + 4) p) ^ p))

/-- §6.3, p. 25. Formal expansion at z′ + w over the original family. -/
def develop (M : Model) (p k : ℕ) :
    Family M p k →+* MvPolynomial (Idx k) (Family M p k) :=
  eval₂Hom (C.comp C) (fun i => C (X i) + X i)

/-- §6.3. Evaluation at zero recovers the input and at g gives its specialization. -/
theorem developEval (F : Family M p k) :
    (develop M p k F).coeff 0 = F ∧
    (∑ α ∈ (develop M p k F).support, (develop M p k F).coeff α * gapPower M p α) =
      C (specialize M p k F) := by
  have h₀ : constantCoeff.comp (develop M p k) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [develop]
  have hg : (eval (gap M p)).comp (develop M p k) = C.comp (specialize M p k) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [develop, specialize, gap]
    ring
  refine ⟨(constantCoeff_eq _).symm.trans (DFunLike.congr_fun h₀ F), ?_⟩
  have h : eval (gap M p) (develop M p k F) = C (specialize M p k F) :=
    DFunLike.congr_fun hg F
  rw [eval_eq] at h
  simpa only [gapPower, eval_monomial, one_mul, Finsupp.prod] using h

/-- Keep all expansion orders through 2J, independent of the center. -/
def separate (T : ℕ) (F : Family M p k) : Family M p k :=
  ∑ α ∈ (develop M p k F).support.filter (fun α => α.degree ≤ 2 * (T / 10^12)),
    (develop M p k F).coeff α * gapPower M p α

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 25. Partition the expansion at
the last retained order. The entire complementary sum vanishes. -/
theorem separateJet (T : ℕ) [Fact p.Prime] (z : Idx k → ℤ) (F : Family M p k) :
    Vanishing T z (separate T F - C (specialize M p k F)) := by
  rw [← (developEval F).2, ← Finset.sum_filter_add_sum_filter_not _
    (fun α => α.degree ≤ 2 * (T / 10^12)), separate,
    show ∀ a b : Family M p k, a - (a + b) = 0 - b by intros; ring]
  apply Vanishing.sub
  · simp [Vanishing, Occurs]
  apply vanishingSum
  intro α hα
  exact discard z _ (lt_of_not_ge (Finset.mem_filter.mp hα).2)

/-- §6.3. Adding one variable gives two lowerings. The scalar multiplicity
is integral and nonnegative, even when some terms cancel modulo p. -/
theorem developMonomial (q : Idx k →₀ ℕ) (r : Poly M p k) (I α : Idx k →₀ ℕ) :
    let a := ((develop M p k (monomial q r)).coeff α).coeff I
    ∃ n : ℕ, a = n • r ∧ (a ≠ 0 → I.degree + α.degree = q.degree) := by
  have lower (i : Idx k) (x : Idx k →₀ ℕ) (h : i ∈ x.support) :
      (x - Finsupp.single i 1).degree + 1 = x.degree := by
    have hs : Finsupp.single i 1 ≤ x :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h))
    simpa only [map_add, Finsupp.degree_single] using
      congrArg Finsupp.degree (tsub_add_cancel_of_le hs)
  induction q using exponentInduction generalizing I α with
  | zero =>
    rw [monomial_zero', develop, eval₂Hom_C, RingHom.comp_apply, coeff_C]
    split
    · subst α
      rw [coeff_C]
      split
      · subst I
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  | step q i ih =>
    let P := develop M p k (monomial q r)
    let good (a : Poly M p k) :=
      ∃ n : ℕ, a = n • r ∧ (a ≠ 0 → I.degree + α.degree = q.degree + 1)
    have h₁ : good (((P.coeff α) * X i).coeff I) := by
      rw [coeff_mul_X']
      split
      · next hi =>
        obtain ⟨n, hn, hd⟩ := ih (I - Finsupp.single i 1) α
        refine ⟨n, hn, fun h => ?_⟩
        have := hd h
        rw [← lower i I hi]
        omega
      · exact ⟨0, by simp⟩
    have h₂ : good (((P * X i).coeff α).coeff I) := by
      rw [coeff_mul_X']
      split
      · next hi =>
        obtain ⟨n, hn, hd⟩ := ih I (α - Finsupp.single i 1)
        refine ⟨n, hn, fun h => ?_⟩
        have := hd h
        rw [← lower i α hi]
        omega
      · exact ⟨0, by simp⟩
    rw [monomial_add_single, pow_one, map_mul,
      show develop M p k (X i) = C (X i) + X i by simp [develop],
      mul_add (develop M p k _), mul_comm _ (C _), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, coeff_C_mul, mul_comm (X i), AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,
      map_add, Finsupp.degree_single]
    obtain ⟨n, hn, hd⟩ := h₁
    obtain ⟨l, hl, hd'⟩ := h₂
    refine ⟨n + l, (congrArg₂ (· + ·) hn hl).trans (add_smul _ _ _).symm, fun h => ?_⟩
    by_contra hne
    exact h (by
      change ((P.coeff α * X i).coeff I) + ((P * X i).coeff α).coeff I = 0
      rw [not_ne_iff.mp (mt hd hne), not_ne_iff.mp (mt hd' hne), zero_add])

/-- §6.3. Trace a coefficient of the expansion to one input monomial. -/
theorem developSupport (h : Occurs ((develop M p k F).coeff α) I m e) :
    ∃ q, Occurs F q m e ∧ I.degree + α.degree = q.degree := by
  rw [F.as_sum, map_sum, coeff_sum] at h
  obtain ⟨q, _, hq⟩ := occursSum h
  obtain ⟨n, hn, hd⟩ := developMonomial q (F.coeff q) I α
  unfold Occurs at hq
  refine ⟨q, ?_, hd (fun hz => hq (by rw [hz]; simp))⟩
  rw [hn, coeff_smul, coeff_smul] at hq
  exact fun hz => hq (by rw [hz, smul_zero])

/-- Zhang–Xuan v3, §6.3, p. 25. The entire ordinary exponent is
inherited from one monomial. The extra weight is at most 2Jp. -/
theorem separateSupport [Fact p.Prime] (h : Occurs (separate T F) I m e) :
    ∃ q d, Occurs F q m d ∧ I.degree ≤ q.degree ∧
      weight p e ≤ weight p d + 2 * (T / 10^12) * p ∧
      (∑ i : Idx k, e (i, 1)) = ∑ i : Idx k, d (i, 1) := by
  obtain ⟨α, hα, ha⟩ := occursSum h
  obtain ⟨a,b,u,v,x,y,h₁,h₂,rfl,rfl,rfl⟩ := occursMul ha
  obtain ⟨q, hq, hdeg⟩ := developSupport h₁
  obtain ⟨rfl,hy,_,hb,hw⟩ := (gapSupport M p 0 α).2 _ _ _ h₂
  rw [add_zero, map_add, weightAdd, show (∑ i : Idx k, (x + y) (i, 1)) =
    ∑ i : Idx k, x (i, 1) by simp [Finset.sum_add_distrib, hy]]
  refine ⟨q,x,hq, (Nat.add_le_add_left hb _).trans_eq hdeg,
    Nat.add_le_add_left (hw.trans ?_) _, rfl⟩
  rw [Nat.mul_comm p]
  exact Nat.mul_le_mul_right p (Finset.mem_filter.mp hα).2

variable {f : ℕ}

/-- §6.3, p. 24. Read the quotient on the first slots of a full monomial. -/
def baseQuot (p : ℕ) (e : Fin f × Fin 2 →₀ ℕ) : Fin f →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => e (i, 0) / p)

/-- Reduce the first exponents modulo p and keep the second slots intact. -/
def residue (p : ℕ) (e : Fin f × Fin 2 →₀ ℕ) : Fin f × Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if i.2 = 0 then e i % p else e i)

/-- §6.3. Euclidean division and both degree estimates for the very same exponent. -/
theorem splitExponents (hp : 0 < p) (e : Fin f × Fin 2 →₀ ℕ) :
    e = residue p e + p • (baseQuot p e).mapDomain (fun i => (i, (0 : Fin 2))) ∧
    p * (baseQuot p e).degree ≤ ∑ i : Fin f, e (i, 0) ∧
    (∑ i : Fin f, e (i, 0)) ≤ weight p e ∧
    weight p (residue p e) ≤ f * (p - 1) + p * ∑ i : Fin f, e (i, 1) ∧
    (∑ i : Fin f, residue p e (i, 1)) = ∑ i : Fin f, e (i, 1) := by
  have h₀ (i : Fin f) : residue p e (i, 0) = e (i, 0) % p := rfl
  have h₁ (i : Fin f) : residue p e (i, 1) = e (i, 1) := rfl
  have hq (i : Fin f) : baseQuot p e i = e (i, 0) / p := rfl
  have wt (x : Fin f × Fin 2 →₀ ℕ) :
      weight p x = (∑ i : Fin f, x (i, 0)) + p * ∑ i : Fin f, x (i, 1) := by
    unfold weight
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.mul_comm p]
  refine ⟨?_, ?_, by rw [wt]; exact Nat.le_add_right _ _, ?_, by simp only [h₁]⟩
  · ext ⟨i,j⟩
    rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have inj : Function.Injective (fun a : Fin f => (a, (0 : Fin 2))) :=
        fun _ _ h => congrArg Prod.fst h
      rw [Finsupp.mapDomain_apply_of_injective inj, h₀, hq, Nat.mod_add_div]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), h₁, Nat.mul_zero, add_zero]
  · rw [Finsupp.degree_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [hq]; exact Nat.mul_div_le _ _
  · simp only [wt, h₀, h₁]
    apply Nat.add_le_add_right
    have hh : (∑ i : Fin f, e (i, 0) % p) ≤ ∑ _i : Fin f, (p - 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ hp)
    simpa using hh

/-- Zhang–Xuan v3, §6.3, pp. 24–25. Transfer after multiplication so
every carry from a first-slot exponent goes to the label. -/
def transfer (P : Poly M p k) : Family M p k :=
  ∑ m ∈ P.support, ∑ e ∈ (P.coeff m).support,
    monomial (baseQuot p e) (monomial m (monomial (residue p e) ((P.coeff m).coeff e)))

/-- §6.3. Renaming into the first slots and expanding by p restores
the removed multiple. Neither operation touches the residue. -/
theorem specializeTransfer [Fact p.Prime] (P : Poly M p k) :
    specialize M p k (transfer P) = P := by
  have hp (q : Idx k →₀ ℕ) :
      (q.prod fun i n => (C ((X (i, 0) : Scalar (4 * (k + 1) + 4) p) ^ p) :
        Poly M p k) ^ n) =
      C (monomial (p • q.mapDomain (fun i => (i, (0 : Fin 2)))) 1) := by
    rw [← expand_monomial, ← rename_monomial, monomial_eq]
    simp only [Finsupp.prod, map_one, one_mul, map_prod, map_pow, rename_X, expand_X]
  rw [transfer, map_sum]
  conv_rhs => rw [P.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_sum]
  conv_rhs => rw [(P.coeff m).as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [specialize, eval_monomial, hp, mul_comm, C_mul_monomial, monomial_mul_monomial,
    one_mul, add_comm _ (residue p e), ← (splitExponents (Fact.out : p.Prime).pos e).1]

/-- The surviving triple determines one contributing original monomial. -/
theorem transferSupport {P : Poly M p k} (h : Occurs (transfer P) I m e) :
    ∃ d, (P.coeff m).coeff d ≠ 0 ∧ I = baseQuot p d ∧ e = residue p d := by
  obtain ⟨u, _, hu⟩ := occursSum h
  obtain ⟨d, hd, he⟩ := occursSum hu
  unfold Occurs at he
  rw [coeff_monomial] at he
  split at he
  · rw [coeff_monomial] at he
    split at he
    · rw [coeff_monomial] at he
      split at he
      · subst I m e
        exact ⟨d, mem_support_iff.mp hd, rfl, rfl⟩
      · contradiction
    · simp at he
  · simp at he

/-- Zhang–Xuan v3, §6.3 and (7.1). Preserve the full ordinary exponent
and the sharp first-slot bound from one witness before changing basis. -/
theorem separateTransferSupport [Fact p.Prime] {P : Poly M p k}
    (h : Occurs (separate T (transfer P)) I m e) :
    ∃ d, (P.coeff m).coeff d ≠ 0 ∧ p * I.degree ≤ ∑ i : Idx k, d (i, 0) ∧
      (∑ i : Idx k, e (i, 1)) = (∑ i : Idx k, d (i, 1)) ∧
      weight p e ≤ (4 * (k + 1) + 4) * (p - 1) + p * (∑ i : Idx k, d (i, 1)) +
        2 * (T / 10^12) * p := by
  obtain ⟨q, x, hx, hi, hw, hs⟩ := separateSupport h
  obtain ⟨d, hd, rfl, rfl⟩ := transferSupport hx
  obtain ⟨_, hq, _, hr, h₁⟩ := splitExponents (Fact.out : p.Prime).pos d
  exact ⟨d, hd, (Nat.mul_le_mul_left p hi).trans hq, hs.trans h₁,
    hw.trans (Nat.add_le_add_right hr _)⟩

variable {d o a d' o' a' L : ℕ}

/-- §6.3. Simultaneous bounds for the label, the other ordinary variables
and the Witt weight in the polynomial ring. -/
def Bounds (d o a : ℕ) (F : Family M p k) : Prop :=
  ∀ I m e, Occurs F I m e → I.degree ≤ d ∧ m.degree ≤ o ∧ weight p e ≤ a

/-- Enlarge each bound separately. -/
theorem Bounds.mono (h : Bounds d o a F) (hd : d ≤ d') (ho : o ≤ o') (ha : a ≤ a') :
    Bounds d' o' a' F := by
  intro I m e he
  obtain ⟨hx,hy,hz⟩ := h I m e he
  exact ⟨hx.trans hd, hy.trans ho, hz.trans ha⟩

/-- A sum inherits all three bounds from a surviving term. -/
theorem boundsSum {ι : Type} {s : Finset ι} {f : ι → Family M p k}
    (h : ∀ i ∈ s, Bounds d o a (f i)) : Bounds d o a (∑ i ∈ s, f i) := by
  intro I m e he
  obtain ⟨i, hi, h'⟩ := occursSum he
  exact h i hi I m e h'

/-- Taking a difference preserves common upper bounds. -/
theorem Bounds.sub (h : Bounds d o a F) (g : Bounds d o a G) : Bounds d o a (F - G) := by
  intro I m e he
  exact (occursSub he).elim (h I m e) (g I m e)

/-- The three degrees add along a convolution. -/
theorem Bounds.mul (h : Bounds d o a F) (g : Bounds d' o' a' G) :
    Bounds (d + d') (o + o') (a + a') (F * G) := by
  intro I m e he
  obtain ⟨i,j,u,v,x,y,h₁,h₂,rfl,rfl,rfl⟩ := occursMul he
  obtain ⟨hi,hu,hx⟩ := h i u x h₁
  obtain ⟨hj,hv,hy⟩ := g j v y h₂
  rw [map_add, map_add, weightAdd]
  exact ⟨Nat.add_le_add hi hj, Nat.add_le_add hu hv, Nat.add_le_add hx hy⟩

/-- A power repeats all three costs with multiplicity. -/
theorem Bounds.pow (h : Bounds d o a F) (n : ℕ) :
    Bounds (n * d) (n * o) (n * a) (F ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro I m e he
    obtain ⟨rfl,rfl,rfl⟩ := occursOne he
    simp [weight]
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- §6.3. Transfer lowers the weight to a residue cost plus the
unchanged second degree. The quotient gives the new label degree. -/
theorem transferBounds [Fact p.Prime] {P : Poly M p k} {t : ℕ}
    (h : Box o (d * p) t P) :
    Bounds d o ((4 * (k + 1) + 4) * (p - 1) + p * t) (transfer P) := by
  intro I m e he
  obtain ⟨x,hx,rfl,rfl⟩ := transferSupport he
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨_,hq,hw,hr,_⟩ := splitExponents hp x
  obtain ⟨hd,ht⟩ := h.2 m x (mem_support_iff.mpr hx)
  have hm : m ∈ P.support := mem_support_iff.mpr (fun hz => hx (by rw [hz]; simp))
  refine ⟨Nat.le_of_mul_le_mul_left ?_ hp, (le_totalDegree hm).trans h.1,
    hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_left p ht) _)⟩
  exact ((hq.trans hw).trans hd).trans_eq (Nat.mul_comm d p)

/-- Separation costs at most 2Jp in Witt weight and no ordinary degree. -/
theorem Bounds.separate [Fact p.Prime] (h : Bounds d o a F) (T : ℕ) :
    Bounds d o (a + 2 * (T / 10^12) * p) (JetSeparation.separate T F) := by
  intro I m e he
  obtain ⟨q,x,hx,hi,hw,_⟩ := separateSupport he
  obtain ⟨hq,hm,ha⟩ := h q m x hx
  exact ⟨hi.trans hq, hm, hw.trans (Nat.add_le_add_right ha _)⟩

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, p. 25. Absorb residual first powers
and the expansion into the spare Tp. The threshold 2f suffices. -/
theorem weightBudget [Fact p.Prime] (ht : 4 * (k + 1) + 4 + 2 * (T / 10^12) ≤ T)
    (h : Bounds d o ((4 * (k + 1) + 4) * (p - 1) + p * T) F) :
    Bounds d o (2 * T * p) (separate T F) := by
  apply (h.separate T).mono le_rfl le_rfl
  calc
    _ ≤ (4 * (k + 1) + 4) * p + p * T + 2 * (T / 10^12) * p :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _) _
    _ = (4 * (k + 1) + 4 + 2 * (T / 10^12)) * p + T * p := by ring
    _ ≤ T * p + T * p := Nat.add_le_add_right (Nat.mul_le_mul_right p ht) _
    _ = _ := by ring

/-- §6.3. Exchange two families over any commutative coefficient ring by
checking a double monomial and summing twice. -/
theorem exchangeCoeff {R σ τ : Type} [CommRing R] (P : MvPolynomial σ (MvPolynomial τ R))
    (m : σ →₀ ℕ) (d : τ →₀ ℕ) :
    (((commAlgEquiv R _ _ P).coeff d).coeff m) = (P.coeff m).coeff d := by
  classical
  have swap (x : σ →₀ ℕ) (y : τ →₀ ℕ) (c : R) :
      commAlgEquiv R _ _ (monomial x (monomial y c)) = monomial y (monomial x c) :=
    AddMonoidAlgebra.commAlgEquiv_single_single (R := R) x y c
  rw [P.as_sum, map_sum, coeff_sum, coeff_sum, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [(P.coeff x).as_sum, map_sum, map_sum, coeff_sum, coeff_sum, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [swap]
  by_cases hx : x = m <;> by_cases hy : y = d <;> simp [coeff_monomial, hx, hy]

/-- Zhang–Xuan v3, §6.3, pp. 24–25. Bound a quotient in the polynomial
domain by taking each of the three variable families outermost in turn. -/
theorem Bounds.quotient [Fact p.Prime] (h : Bounds d o a F) (hd : G ∣ F) :
    ∃ H, F = G * H ∧ Bounds d o a H := by
  by_cases hz : F = 0
  · exact ⟨0, by simp [hz], by simp [Bounds, Occurs]⟩
  obtain ⟨H, rfl⟩ := hd
  have bound {σ τ υ : Type} {n : ℕ}
      (φ : Family M p k ≃+* MvPolynomial σ (MvPolynomial τ (MvPolynomial υ (ZMod p))))
      (w : (σ →₀ ℕ) → ℕ) (hw : ∀ i j, w (i + j) = w i + w j)
      (hb : ∀ x y z, (((φ (G * H)).coeff x).coeff y).coeff z ≠ 0 → w x ≤ n)
      (x y z) (hx : (((φ H).coeff x).coeff y).coeff z ≠ 0) : w x ≤ n := by
    have hn : φ G * φ H ≠ 0 := by rw [← map_mul]; exact (map_ne_zero_iff φ φ.injective).mpr hz
    have hs : ∀ i ∈ (φ G * φ H).support, w i ≤ n := by
      rw [← map_mul]
      intro i hi
      obtain ⟨j,hj⟩ := support_nonempty.mpr (mem_support_iff.mp hi)
      obtain ⟨l,hl⟩ := support_nonempty.mpr (mem_support_iff.mp hj)
      exact hb i j l (mem_support_iff.mp hl)
    have hm : x ∈ (φ H).support := mem_support_iff.mpr fun he => hx (by rw [he]; simp)
    obtain ⟨i,hi⟩ := support_nonempty.mpr (left_ne_zero_of_mul hn)
    exact (Nat.le_add_left _ _).trans (SixStep.factorDegree w hw hn hs i hi x hm)
  let ψ := (commAlgEquiv (Scalar (4 * (k + 1) + 4) p) (Idx k) (Errors.Ordinary M)).toRingEquiv
  let ι := (commAlgEquiv (ZMod p) (Errors.Ordinary M) (Idx k × Fin 2)).toRingEquiv
  let φ := (mapEquiv (Idx k) ι).trans
    (commAlgEquiv (MvPolynomial (Errors.Ordinary M) (ZMod p)) (Idx k) (Idx k × Fin 2)).toRingEquiv
  have hc (P : Family M p k) (I m e) :
      (((φ P).coeff e).coeff I).coeff m = ((P.coeff I).coeff m).coeff e := by
    change (((commAlgEquiv _ _ _ (MvPolynomial.map ι.toRingHom P)).coeff e).coeff I).coeff m = _
    rw [exchangeCoeff, coeff_map]
    exact exchangeCoeff (P.coeff I) m e
  refine ⟨H, rfl, ?_⟩
  intro I m e he
  refine ⟨bound (RingEquiv.refl _) Finsupp.degree (map_add _)
    (fun i j l hl => (h i j l hl).1) I m e he,
    bound ψ Finsupp.degree (map_add _) ?_ m I e ?_,
    bound φ (weight p) (weightAdd p) ?_ e I m ?_⟩
  · intro u i x hx
    apply (h i u x _).2.1
    unfold Occurs
    rw [← exchangeCoeff (G * H) i u]
    exact hx
  · change (((commAlgEquiv _ _ _ H).coeff m).coeff I).coeff e ≠ 0
    rw [exchangeCoeff]
    exact he
  · intro x i u hx
    rw [hc] at hx
    exact (h i u x hx).2.2
  · rw [hc]
    exact he

/-- §6.3, Lemma 6.2, p. 25. Each nonconstant choice in the convolution
uses at least one unit of the expansion order. -/
theorem powerCoeffDvd {σ R : Type} [CommRing R] (G H : MvPolynomial σ R)
    (n : ℕ) (α : σ →₀ ℕ) :
    G.coeff 0 ^ (n - α.degree) ∣ (G ^ n * H).coeff α := by
  classical
  induction n generalizing α with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨β,γ⟩ h
    have hab : β + γ = α := Finset.mem_antidiagonal.mp h
    subst α
    dsimp only
    rw [map_add]
    by_cases hb : β = 0
    · subst β
      apply dvd_trans (pow_dvd_pow (G.coeff 0)
        (show n + 1 - (Finsupp.degree 0 + γ.degree) ≤ n - γ.degree + 1 by simp; omega))
      rw [pow_succ']
      exact mul_dvd_mul (dvd_refl _) (ih γ)
    · have hp : β.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff β).mp hb
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (ih γ)) _

/-- Zhang–Xuan v3, §6.3, p. 25. At least 8J of the 10J selected factors
survive every retained order as constant factors. -/
theorem separateDvd (T : ℕ) (E F : Family M p k) :
    E ^ (8 * (T / 10^12)) ∣ separate T (E ^ (10 * (T / 10^12)) * F) := by
  apply Finset.dvd_sum
  intro α hα
  have h := (Finset.mem_filter.mp hα).2
  apply dvd_mul_of_dvd_left
  rw [map_mul, map_pow]
  have hd := powerCoeffDvd (R := Family M p k) (develop M p k E) (develop M p k F)
    (10 * (T / 10^12)) α
  rw [(developEval E).1] at hd
  exact (pow_dvd_pow _ (by omega)).trans hd

/-- Zhang–Xuan v3, §6.3, (6.10). Transfer only the quotient, expand the
whole product and extract 3J copies before passing to the cone. -/
theorem thirdList [Fact p.Prime] {E : Family M p k} {Q : Poly M p k} {c₀ : ℕ}
    (ht : 4 * (k + 1) + 4 + 2 * (T / 10^12) ≤ T) (he : Bounds c₀ c₀ 0 E)
    (hq : Box (T * L) (T * L * p) T Q) :
    let J := T / 10^12
    let d := T * (L + c₀)
    let P := separate T (E ^ (10 * J) * transfer Q)
    ∃ H, P = E ^ (3 * J) * H ∧ Bounds d d (2 * T * p) P ∧ Bounds d d (2 * T * p) H := by
  intro J d P
  have hm : 10 * J * c₀ + T * L ≤ d := by
    rw [show d = T * c₀ + T * L by unfold d; ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right c₀ (by unfold J; omega)) _
  have hb : Bounds d d (2 * T * p) P := by
    apply weightBudget ht
    exact ((he.pow (10 * J)).mul (transferBounds hq)).mono hm hm (by simp)
  have hd : E ^ (3 * J) ∣ P :=
    (pow_dvd_pow E (show 3 * J ≤ 8 * (T / 10^12) by unfold J; omega)).trans
      (separateDvd T E (transfer Q))
  obtain ⟨H, hH, hh⟩ := hb.quotient hd
  exact ⟨H,hH,hb,hh⟩

/-- Specializing sends each positive-order gap monomial to zero, including
all the omitted terms. -/
theorem specializeSeparate (T : ℕ) (F : Family M p k) :
    specialize M p k (separate T F) = specialize M p k F := by
  have hz (α : Idx k →₀ ℕ) (ha : ¬ α.degree ≤ 2 * (T / 10^12)) :
      specialize M p k (gapPower M p α) = 0 := by
    have hα : α ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hα
    rw [gapPower, eval_monomial, one_mul, Finsupp.prod, map_prod]
    apply Finset.prod_eq_zero hi
    rw [map_pow, show specialize M p k (gap M p i) = 0 by simp [gap, specialize],
      zero_pow (Finsupp.mem_support_iff.mp hi)]
  have h := congrArg (specialize M p k) (developEval F).2
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => α.degree ≤ 2 * (T / 10^12)),
    map_add] at h
  have hC (P : Poly M p k) : specialize M p k (C P) = P := eval_C P
  rw [hC, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.filter
    (fun α : Idx k →₀ ℕ => ¬ α.degree ≤ 2 * (T / 10^12)) (develop M p k F).support)
    (fun α ha => by rw [map_mul, hz α (Finset.mem_filter.mp ha).2, mul_zero]), add_zero] at h
  rw [separate, map_sum]
  exact h

/-- §6.3, p. 25. Evaluation at the joint center factors through specialization,
so transfer followed by separation preserves the target value. -/
theorem valueSpecialize (M : Model) (p T : ℕ) [Fact p.Prime] (z : Idx k → ℤ) :
    let ε := value M p z
    let ε' := eval₂Hom ε (fun i => (z i : ZMod p))
    ε' = ε.comp (specialize M p k) ∧
      ∀ P : Poly M p k, ε' (separate T (transfer P)) = ε P := by
  intro ε ε'
  have h : ε' = ε.comp (specialize M p k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ε', specialize]
    · intro i
      simp [ε', ε, specialize, value, translateVar, ZMod.pow_card]
  exact ⟨h, fun P => by rw [h, RingHom.comp_apply, specializeSeparate, specializeTransfer]⟩

/-- Zhang–Xuan v3, §6.3, (6.10). The six ordinary errors use the same
integral digit polynomials, projected coordinates and pencil. -/
def error (M : Model) (p k : ℕ) (i : Fin 6) : Family M p k :=
  let Y := M.project (fun j => (X (.inl j) : Poly M p k))
  if hi : i.val < 4 then
    SixStep.ev (fun t => (X t : Family M p k)) (DigitLabel.input k (i.castLE (by decide))) -
      C (Y ⟨i.val, hi⟩)
  else if i = 4 then X (DigitLabel.index k (.inr 1))
  else C ((M.c : Poly M p k) - X (.inr 0) * Y 0 ^ 100 - X (.inr 1) * Y 1 ^ 100)

/-- §6.3, (6.10). Evaluation commutes with the two inclusions of integer
coefficients and recovers exactly the errors used in the tail. -/
theorem specializeError (M : Model) (p k : ℕ) [Fact p.Prime] (i : Fin 6) :
    specialize M p k (error M p k i) = pull M p k (Errors.term M p i) := by
  rw [WittDigits.pullTerm]
  unfold error
  dsimp only
  split
  · rw [map_sub, SixStep.evMap (R := Family M p k) (S := Poly M p k) (specialize M p k),
      SixStep.evMap]
    simp [specialize]
  · split <;> simp [specialize]

/-- §6.3, (6.2), (6.10). The digit has at most k radix factors, the
pencil costs 101 ordinary degrees, and neither uses a Witt variable. -/
theorem errorBounds (M : Model) (p k : ℕ) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    (∀ i, Bounds (k + 101) (k + 101) 0 (error M p k i)) ∧
      Bounds 0 1 0 (C (Y 0)) := by
  intro Y
  have mono (q : Idx k →₀ ℕ) (u : Errors.Ordinary M →₀ ℕ) (a : ZMod p) :
      Bounds q.degree u.degree 0 (monomial q (monomial u (C a)) : Family M p k) := by
    intro I m e h
    unfold Occurs at h
    rw [coeff_monomial] at h
    split at h
    · rw [coeff_monomial] at h
      split at h
      · rw [coeff_C] at h
        split at h
        · subst I m e
          simp [weight]
        · contradiction
      · simp at h
    · simp at h
  have scalar (a : ℤ) : Bounds 0 0 0 (a : Family M p k) := by
    simpa using mono 0 0 (a : ZMod p)
  have label (j : Idx k) : Bounds 1 0 0 (X j : Family M p k) := by
    simpa [Finsupp.degree_single, X] using mono (Finsupp.single j 1) 0 1
  have ordinary (j : Errors.Ordinary M) : Bounds 0 1 0 (C (X j) : Family M p k) := by
    simpa [Finsupp.degree_single, X] using mono 0 (Finsupp.single j 1) 1
  have proj (i : Fin 4) : Bounds 0 1 0 (C (Y i)) := by
    rw [show Y i = ∑ j, (M.proj i j : Poly M p k) * X (.inl j) from rfl, map_sum]
    apply boundsSum
    intro j _
    rw [map_mul, map_intCast]
    exact (scalar _).mul (ordinary _)
  have digit (i : Fin 4) : Bounds (k + 1) 0 0
      (∑ r : Fin (k + 1), (X (DigitLabel.index k (.inl (i,r))) : Family M p k) *
        X (DigitLabel.index k (.inr 0)) ^ r.val) := by
    apply boundsSum
    intro r _
    exact ((label _).mul ((label _).pow r.val)).mono (by omega) (by simp) (by simp)
  have input (i : Fin 7) : Bounds (k + 1) 0 0
      (SixStep.ev (fun t => (X t : Family M p k)) (DigitLabel.input k i)) := by
    have extra (j : Fin 4) := (label (DigitLabel.index k (.inr j))).mono
      (show 1 ≤ k + 1 by omega) le_rfl le_rfl
    fin_cases i <;> simp [DigitLabel.input, SixStep.ev, digit, extra]
  have pencil (i : Fin 2) (j : Fin 4) :
      Bounds 0 101 0 (C (X (.inr i) * Y j ^ 100)) := by
    rw [map_mul, map_pow]
    exact (ordinary _).mul ((proj _).pow 100)
  refine ⟨fun i => ?_, proj 0⟩
  unfold error
  dsimp only
  split
  · exact ((input _).mono (by omega) (Nat.zero_le _) le_rfl).sub
      ((proj _).mono (Nat.zero_le _) (by omega) le_rfl)
  · split
    · exact (label _).mono (by omega) (Nat.zero_le _) le_rfl
    · have c : Bounds 0 101 0 (C (M.c : Poly M p k)) := by
        simpa using (scalar M.c).mono le_rfl (Nat.zero_le 101) le_rfl
      rw [map_sub, map_sub]
      exact ((c.sub (pencil 0 0)).sub (pencil 1 1)).mono (Nat.zero_le _) (by omega) le_rfl

/-- Zhang–Xuan v3, §6.3, (6.9). Fix a single remainder from the old
one and the separation differences before testing any center. -/
theorem collect {𝔞 : Ideal (Poly M p k)} {l Pₐ Pᵦ R : Poly M p k}
    {X' : Fin 6 → Poly M p k} {A B : Family M p k} {U : Fin 6 → Family M p k}
    (hid : l * (Pᵦ - Pₐ) - ((∑ i, X' i) + R) ∈ 𝔞)
    (hr : ∀ z, (∀ j, eval z (DigitLabel.equation M k j) = 0) → ∀ m,
      congruent z ((1 / 10^12 : ℝ) * T * p) (R.coeff m) 0)
    (ha : ∀ z, (∀ j, eval z (DigitLabel.equation M k j) = 0) → Vanishing T z (A - C Pₐ))
    (hb : ∀ z, (∀ j, eval z (DigitLabel.equation M k j) = 0) → Vanishing T z (B - C Pᵦ))
    (hu : ∀ i z, (∀ j, eval z (DigitLabel.equation M k j) = 0) →
      Vanishing T z (U i - C (X' i))) :
    ∃ R' : Family M p k, C l * (B - A) - ((∑ i, U i) + R') ∈ Ideal.map C 𝔞 ∧
      ∀ z, (∀ j, eval z (DigitLabel.equation M k j) = 0) → Vanishing T z R' := by
  refine ⟨C R - ((∑ i, (U i - C (X' i))) - ((B - C Pᵦ) - (A - C Pₐ)) * C l), ?_, ?_⟩
  · have h := Ideal.mem_map_of_mem (C : Poly M p k →+* Family M p k) hid
    rw [map_sub, map_mul, map_sub, map_add, map_sum] at h
    rw [Finset.sum_sub_distrib (f := U) (g := fun i => (C (X' i) : Family M p k))]
    convert h using 1
    ring
  · intro z hz
    exact (vanishingConst (hr z hz)).sub ((vanishingSum (fun i _ => hu i z hz)).sub
      (((hb z hz).sub (ha z hz)).mul _))

/-- The threshold T ≥ 2f ensures the spare Witt budget uniformly in p. -/
theorem weightThreshold (ht : 2 * f ≤ T) : f + 2 * (T / 10^12) ≤ T := by omega

/-- Zhang–Xuan v3, §6.3, Lemma 6.2, (6.8)–(6.10), pp. 24–25.
Separate the actual head and the pencil without its Y₀ prefactor. Use
one cleared tail for all centers, keeping its six quotients and remainder.
The last identity is in the extended cone ideal without cancelling Λ. -/
theorem separatedTail {c : PointOnCurve} {A₀ : Fin 2 → LocalChart.Poly M p}
    (b T : ℕ) (hv : M.Valid c a)
    {z : Idx k → ℤ}
    (hz : (fun i => eval z (DigitLabel.input k i)) =
      ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ l, eval z (DigitLabel.equation M k l) = 0)
    [Fact p.Prime] (hp : max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs) < p)
    (ha : LocalChart.Representatives M p A₀)
    (hd : Errors.Decomposition M p ((c.size + 2) ^ b) A₀)
    (ht : 4 * (k + 1) + 4 + 2 * (T / 10^12) ≤ T) :
    let N := (c.size + 2) ^ b
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    let Φₐ := phiA T Pₐ Pᵦ
    let A := separate T (transfer Φₐ)
    let B₀ := separate T (transfer (B' ^ T))
    let B := C (Y 0) ^ (100 * T) * B₀
    let E := error M p k
    let e := fun i => pull M p k (Errors.term M p i)
    let J := T / 10^12
    let d := T * (L + k + 101)
    let 𝔞 := Ideal.map (pull M p k) (Errors.coneIdeal M p)
    let ε := value M p z
    let ε' := eval₂Hom ε (fun i => (z i : ZMod p))
    let sharp (P : Poly M p k) (F : Family M p k) :=
      ∀ I m x, Occurs F I m x → ∃ y, (P.coeff m).coeff y ≠ 0 ∧
        p * I.degree ≤ ∑ i : Idx k, y (i, 0) ∧
        (∑ i : Idx k, x (i, 1)) = (∑ i : Idx k, y (i, 1)) ∧
        weight p x ≤ (4 * (k + 1) + 4) * (p - 1) + p * (∑ i : Idx k, y (i, 1)) + 2 * J * p
    ε Λ ≠ 0 ∧ ε' A = ε Pₐ ^ T ∧ ε' A ≠ 0 ∧
    Bounds (T * L) (T * L) (2 * T * p) A ∧
    Bounds (T * L) (T * L) (2 * T * p) B₀ ∧
    Bounds (T * L) (T * L + 100 * T) (2 * T * p) B ∧
    sharp Φₐ A ∧ sharp (B' ^ T) B₀ ∧ N ≤ L ∧
    ∃ (Q : Fin 6 → Poly M p k) (R : Poly M p k),
      Λ ^ (N * T) * (Pᵦ ^ T - Φₐ) - ((∑ i, e i ^ (10 * J) * Q i) + R) ∈ 𝔞 ∧
      Box (T * L) (T * L * p) T R ∧
      (∀ i, Box (T * L) (T * L * p) T (Q i) ∧
        Box (T * L) (T * L * p) T (e i ^ (10 * J) * Q i)) ∧
      (∀ z', (∀ l, eval z' (DigitLabel.equation M k l) = 0) → ∀ m,
        congruent z' ((1 / 10^12 : ℝ) * T * p) (R.coeff m) 0) ∧
      ∃ (H : Fin 6 → Family M p k) (R' : Family M p k),
        (∀ i, let F := separate T (E i ^ (10 * J) * transfer (Q i))
              F = E i ^ (3 * J) * H i ∧ Bounds d d (2 * T * p) F ∧
                Bounds d d (2 * T * p) (H i)) ∧
        C Λ ^ (N * T) * (B - A) - ((∑ i, E i ^ (3 * J) * H i) + R') ∈ Ideal.map C 𝔞 ∧
        ∀ z', (∀ l, eval z' (DigitLabel.equation M k l) = 0) →
          ∀ I : Idx k →₀ ℕ, I.degree ≤ J → ∀ m,
            congruent z' ((1 / 10^12 : ℝ) * T * p)
              (((bind₁ (fun i => (z' i : Family M p k) + X i) R').coeff I).coeff m) 0 := by
  intro N L Y chart Λ Pₐ B' Pᵦ Φₐ A B₀ B E e J d 𝔞 ε ε' sharp
  obtain ⟨hΛ, hva, hne, hpre, hΦ, _, hB', hN, Q, R, hid, hR, hQ, hr⟩ :=
    BinomialTail.amplifiedTail b T hv hz heq hp ha hd
  have hvA : ε' A = ε Φₐ := (valueSpecialize M p T z).2 Φₐ
  have hA : Bounds (T * L) (T * L) (2 * T * p) A := weightBudget ht (transferBounds hΦ)
  have hB₀ : Bounds (T * L) (T * L) (2 * T * p) B₀ := weightBudget ht (transferBounds hB')
  obtain ⟨hE, hY⟩ := errorBounds M p k
  have hB : Bounds (T * L) (T * L + 100 * T) (2 * T * p) B := by
    unfold B
    rw [mul_comm _ B₀]
    simpa only [Nat.mul_zero, Nat.mul_one, add_zero] using hB₀.mul (hY.pow (100 * T))
  have htail : Λ ^ (N * T) * (Pᵦ ^ T - Φₐ) - ((∑ i, e i ^ (10 * J) * Q i) + R) ∈ 𝔞 := by
    simpa only [e, WittDigits.pullTerm] using hid
  refine ⟨hΛ, hvA.trans hva, fun h => hne (hvA.symm.trans h), hA, hB₀, hB,
    fun _ _ _ h => separateTransferSupport h, fun _ _ _ h => separateTransferSupport h,
    hN, Q, R, htail, hR, ?_, hr, ?_⟩
  · intro i
    simpa only [e, WittDigits.pullTerm] using hQ i
  choose H hH hF hh using fun i => thirdList ht (hE i) (hQ i).1
  have hsep (P : Poly M p k) (z' : Idx k → ℤ) :
      Vanishing T z' (separate T (transfer P) - C P) := by
    simpa only [specializeTransfer] using separateJet T z' (transfer P)
  have hb (z' : Idx k → ℤ) : Vanishing T z' (B - C (Pᵦ ^ T)) := by
    have eq : Pᵦ ^ T = Y 0 ^ (100 * T) * B' ^ T := hpre
    unfold B
    rw [eq, map_mul, map_pow, ← mul_sub _ B₀ (C (B' ^ T)), mul_comm _ (B₀ - _)]
    exact (hsep (B' ^ T) z').mul _
  have hu (i : Fin 6) (z' : Idx k → ℤ) :
      Vanishing T z' (E i ^ (3 * J) * H i - C (e i ^ (10 * J) * Q i)) := by
    have hi : separate T (E i ^ (10 * J) * transfer (Q i)) = E i ^ (3 * J) * H i := hH i
    rw [← hi]
    simpa only [E, e, map_mul, map_pow, specializeError, specializeTransfer] using
      separateJet T z' (E i ^ (10 * J) * transfer (Q i))
  obtain ⟨R', hid', hr'⟩ := collect (A := A) (B := B) (U := fun i => E i ^ (3 * J) * H i)
    htail hr (fun z' _ => hsep Φₐ z') (fun z' _ => hb z') (fun i z' _ => hu i z')
  rw [map_pow] at hid'
  refine ⟨H, R', fun i => ⟨hH i, ?_, ?_⟩, hid', fun z' hz' => vanishingIff.mp (hr' z' hz')⟩
  · unfold d
    rw [Nat.add_assoc L k]
    exact hF i
  · unfold d
    rw [Nat.add_assoc L k]
    exact hh i

end SmaleB.JetSeparation
