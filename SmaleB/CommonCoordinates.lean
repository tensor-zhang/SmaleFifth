import SmaleB.LocalizedRows

/-!
# Common integral coordinates for Zhang–Xuan v3, §8.2

Keep repeated summands until collecting the outer polynomials. The power of the
table denominator clears the numerators before applying any jet functional.
-/

set_option autoImplicit false

noncomputable section
namespace SmaleB.CommonCoordinates

section Sums

variable {R : Type*} [CommRing R] {ι : Type*} {V : ι → R} {δ : ι → ℕ}
  {F G : R} {d e m q r : ℕ} {H K : ℝ}

/-- §3.5, Lemma 3.3, p. 15. An integral expansion with a bound on each
degree and on the sum of absolute coefficients, allowing repetitions. -/
def Rep (V : ι → R) (δ : ι → ℕ) (F : R) (d : ℕ) (H : ℝ) : Prop :=
  ∃ (α : Type) (S : Finset α) (i : α → ι) (w : α → ℤ),
    F = ∑ a ∈ S, (w a : R) * V (i a) ∧ (∀ a ∈ S, δ (i a) ≤ d) ∧
    ∑ a ∈ S, |(w a : ℝ)| ≤ H

/-- Keep the expansion while increasing either allowance. -/
lemma Rep.mono (h : Rep V δ F d H) (hd : d ≤ e) (hH : H ≤ K) : Rep V δ F e K := by
  obtain ⟨α, S, i, w, hf, hi, hw⟩ := h
  exact ⟨α, S, i, w, hf, fun a ha => (hi a ha).trans hd, hw.trans hH⟩

/-- The one-term expansion has weight one. -/
lemma Rep.single (V : ι → R) (δ : ι → ℕ) (j : ι) : Rep V δ (V j) (δ j) 1 := by
  exact ⟨Unit, {()}, fun _ => j, fun _ => 1, by simp⟩

/-- Scale every coefficient and factor its absolute multiplier out of the sum. -/
lemma Rep.scale (h : Rep V δ F d H) (c : ℤ) : Rep V δ ((c : R) * F) d (|(c : ℝ)| * H) := by
  obtain ⟨α, S, i, w, rfl, hi, hw⟩ := h
  refine ⟨α, S, i, fun a => c * w a, ?_, hi, ?_⟩
  · simp only [Finset.mul_sum, Int.cast_mul, mul_assoc]
  · simp only [Int.cast_mul, abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)

/-- Disjoint union adds both the expansions and their mass bounds. -/
lemma Rep.add (h : Rep V δ F d H) (g : Rep V δ G d K) : Rep V δ (F + G) d (H + K) := by
  obtain ⟨α, S, i, w, rfl, hi, hw⟩ := h
  obtain ⟨β, T, j, u, rfl, hj, hu⟩ := g
  refine ⟨α ⊕ β, S.disjSum T, Sum.elim i j, Sum.elim w u, ?_, ?_, ?_⟩
  · rw [Finset.sum_disjSum]
    rfl
  · rintro (a | b) ha
    · exact hi a (by simpa using ha)
    · exact hj b (by simpa using ha)
  · rw [Finset.sum_disjSum]
    exact add_le_add hw hu

/-- The empty expansion works even for an empty family. Insert the other terms one at a time. -/
lemma repSum {α : Type*} (S : Finset α) (f : α → R) (h : α → ℝ)
    (hf : ∀ a ∈ S, Rep V δ (f a) d (h a)) :
    Rep V δ (∑ a ∈ S, f a) d (∑ a ∈ S, h a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Empty, ∅, Empty.elim, Empty.elim, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- §3.5, Lemma 3.3, p. 15. The bound for multiplication is uniform
in the starting index. Track the denominator exponent separately. -/
def Acts (V : ι → R) (δ : ι → ℕ) (m : ℕ) (F : R) (q d : ℕ) (H : ℝ) : Prop :=
  0 ≤ H ∧ ∀ i, Rep V δ ((m : R) ^ q * F * V i) (δ i + d) H

/-- Enlarge degree and mass at the same denominator. -/
lemma Acts.mono (h : Acts V δ m F q d H) (hd : d ≤ e) (hH : H ≤ K) :
    Acts V δ m F q e K :=
  ⟨h.1.trans hH, fun i => (h.2 i).mono (Nat.add_le_add_left hd _) hH⟩

/-- Pad the denominator by an integral power, leaving degrees unchanged. -/
lemma Acts.pad (h : Acts V δ m F q d H) (hr : q ≤ r) :
    Acts V δ m F r d ((m : ℝ) ^ (r - q) * H) := by
  refine ⟨mul_nonneg (by positivity) h.1, fun i => ?_⟩
  have hs := (h.2 i).scale ((m : ℤ) ^ (r - q))
  rw [Int.cast_pow, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
      abs_of_nonneg (by positivity), ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr] at hs
  exact hs

/-- §3.5, Lemma 3.3, p. 15. Apply a multiplication table termwise,
using nonnegativity to multiply the coefficient bounds. -/
lemma Acts.applyRep (h : Acts V δ m F q d H) (g : Rep V δ G e K) :
    Rep V δ ((m : R) ^ q * F * G) (e + d) (K * H) := by
  obtain ⟨α, S, i, w, rfl, hi, hw⟩ := g
  rw [Finset.mul_sum]
  refine (repSum S _ (fun a => |(w a : ℝ)| * H) ?_).mono le_rfl ?_
  · intro a ha
    rw [mul_left_comm]
    exact ((h.2 (i a)).scale (w a)).mono (Nat.add_le_add_right (hi a ha) d) le_rfl
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw h.1

/-- Multiplication by one uses no table entries. -/
lemma actsOne (V : ι → R) (δ : ι → ℕ) (m : ℕ) : Acts V δ m 1 0 0 1 := by
  exact ⟨zero_le_one, fun i => by simpa using Rep.single V δ i⟩

/-- Compose two actions and combine the denominator powers. -/
lemma Acts.mul (h : Acts V δ m F q d H) (g : Acts V δ m G r e K) :
    Acts V δ m (F * G) (q + r) (d + e) (H * K) := by
  refine ⟨mul_nonneg h.1 g.1, fun i => ?_⟩
  rw [pow_add, ← add_assoc, show (m : R) ^ q * m ^ r * (F * G) * V i =
    (m : R) ^ r * G * ((m : R) ^ q * F * V i) by ac_rfl]
  exact g.applyRep (h.2 i)

/-- Iterate multiplication, starting with the empty power. -/
lemma Acts.pow (h : Acts V δ m F q d H) (n : ℕ) :
    Acts V δ m (F ^ n) (n * q) (n * d) (H ^ n) := by
  induction n with
  | zero => simpa using actsOne V δ m
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul h

/-- §3.5, Lemma 3.3. Add the two exponents over the product and multiply the bounds. -/
lemma actsProd {α : Type*} (S : Finset α) (f : α → R) (p l : α → ℕ) (h : α → ℝ)
    (hf : ∀ a ∈ S, Acts V δ m (f a) (p a) (l a) (h a)) :
    Acts V δ m (∏ a ∈ S, f a) (∑ a ∈ S, p a) (∑ a ∈ S, l a) (∏ a ∈ S, h a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using actsOne V δ m
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (by simp)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Sum integral multiples only after the denominator exponents agree. -/
lemma actsWeighted {α : Type*} (S : Finset α) (w : α → ℤ) (f : α → R)
    (hf : ∀ a ∈ S, Acts V δ m (f a) q d H) (hH : 0 ≤ H)
    (hw : ∑ a ∈ S, |(w a : ℝ)| ≤ K) :
    Acts V δ m (∑ a ∈ S, (w a : R) * f a) q d (K * H) := by
  refine ⟨mul_nonneg ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hw) hH, fun i => ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (repSum S _ (fun a => |(w a : ℝ)| * H) ?_).mono le_rfl ?_
  · intro a ha
    rw [mul_left_comm, mul_assoc]
    exact ((hf a ha).2 i).scale (w a)
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hw hH

/-- The sign in a difference has absolute value one. -/
lemma Acts.sub (h : Acts V δ m F q d H) (g : Acts V δ m G q d K) :
    Acts V δ m (F - G) q d (H + K) := by
  refine ⟨add_nonneg h.1 g.1, fun i => ?_⟩
  rw [mul_sub, sub_mul]
  simpa [sub_eq_add_neg] using (h.2 i).add ((g.2 i).scale (-1))

end Sums

open MvPolynomial
open ConeBasis (degree)
open TargetHeights (tableBound baseBounds controlledExpansion shiftStandard)
open RowExpansion (Key Row order kind)
open LocalizedRows (atom projected chart numerator functional Matches)
open IntegralTargets (scale target rowIndex columnIndex)

variable {M : Model} {U : M.Table} {P : ℝ} {c : PointOnCurve} {a b k t : ℕ}

/-- Zhang–Xuan v3, §3.3, p. 13 and §3.5, Lemma 3.3, p. 15.
Use one table entry for the two generators, then shift both pencil powers. -/
lemma standardAct (h : M.liftBounds P) (hu : M.tables U P) (v : M.StdIndex) :
    Acts (M.standard U) (degree U) U.den (M.standard U v) 1 (degree U v) (tableBound M P) := by
  refine ⟨zero_le_one.trans (baseBounds hu).2.2.2, fun w => ?_⟩
  have hn := hu.2.1 v.2.2
  have hm := hu.2.1 w.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := id hu
  obtain ⟨u, he, hd, hs⟩ := controlledExpansion h hu (hn.2.1.mul hm.2.1)
    (by omega) (by rw [map_mul]; exact hp _ _)
  let i := v.1 + w.1
  let j := v.2.1 + w.2.1
  refine ⟨M.StdIndex, u.support, fun x => (i + x.1, j + x.2.1, x.2.2), u, ?_, ?_, hs⟩
  · calc
      _ = M.pencil 0 ^ i * M.pencil 1 ^ j *
          ((U.den : M.R) * M.classOf (U.u v.2.2 * U.u w.2.2)) := by
        rw [map_mul, pow_one]
        simp only [i, j, pow_add, Model.standard]
        ac_rfl
      _ = _ := by
        rw [he, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_left_comm, (shiftStandard U i j x).1]
  · intro x hx
    rw [(shiftStandard U i j x).2, hd x hx]
    unfold degree i j
    omega

/-- Zhang–Xuan v3, §3.5, Lemma 3.3, p. 15. Iterate from the unit
in degree zero, including the case of no factors. -/
theorem standardProduct (h : M.liftBounds P) (hu : M.tables U P) (r : ℕ)
    (v : Fin r → M.StdIndex) :
    Rep (M.standard U) (degree U) ((U.den : M.R) ^ r * ∏ i, M.standard U (v i))
      (∑ i, degree U (v i)) (tableBound M P ^ r) := by
  obtain ⟨ν, hν, hd⟩ := RowCounts.unitIndex hu
  have hone : Rep (M.standard U) (degree U) 1 0 1 := by
    have he : M.standard U (0, 0, ν) = 1 := by simp [Model.standard, hν]
    simpa only [he, degree, hd, Nat.zero_add] using
      Rep.single (M.standard U) (degree U) (0, 0, ν)
  have hp := actsProd Finset.univ (fun i => M.standard U (v i)) (fun _ => 1)
    (fun i => degree U (v i)) (fun _ => tableBound M P) (fun i _ => standardAct h hu (v i))
  simpa using hp.applyRep hone

/-- Zhang–Xuan v3, §3.3, p. 13 and §3.5, p. 15. Use one coordinate
table for a cone variable and a second table for multiplication. -/
lemma variableAct (h : M.liftBounds P) (hu : M.tables U P) (j : M.Index) :
    Acts (M.standard U) (degree U) U.den (M.classOf (X j)) 2 1 (tableBound M P ^ 2) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := id hu
  obtain ⟨u, he, hd, hs⟩ := controlledExpansion h hu (isHomogeneous_X _ j) (by decide) (hc j)
  have ha := actsWeighted u.support u (M.standard U)
    (fun i hi => (standardAct h hu i).mono (hd i hi).le le_rfl)
    (zero_le_one.trans (baseBounds hu).2.2.2) hs
  rw [Finsupp.sum] at he
  rw [← he] at ha
  rw [sq]
  refine ⟨ha.1, fun i => ?_⟩
  simpa only [pow_one, sq, mul_assoc] using ha.2 i

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Inner" M:max => MvPolynomial (Fin 2) (Model.R M)
local notation "Outer" M:max k:max => MvPolynomial (Idx k) (Inner M)
local notation "costP" c:max a:max => (((PointOnCurve.size c : ℝ) + 2) ^ (a : ℕ))
local notation "powerZ" a:max k:max => (max a 4 + Nat.clog 2 (k + 3))

/-- Zhang–Xuan v3, §8.2, (8.6), p. 29. A base independent of the lift height. -/
def budget (s a k : ℕ) : ℝ := Real.exp (100 * ((s : ℝ) + 2) ^ powerZ a k)

/-- Zhang–Xuan v3, §3.5, pp. 14–15 and §8.2, p. 29. Bound the two table
costs, projection, Bézout constant and all four-variable derivative masses. -/
lemma budgetBounds (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) :
    let L := budget c.size a k
    3 ≤ L ∧ (k : ℝ) + 1 ≤ L ∧ (U.den : ℝ) ≤ L ∧ tableBound M (costP c a) ≤ L ∧
    M.D * costP c a ≤ L ∧ (M.c : ℝ) ≤ L ∧
    ((M.D : ℝ) + 1) ^ 4 * M.D * Real.exp (costP c a) ≤ L := by
  intro L
  let Z := costP c (powerZ a k)
  obtain ⟨h₁, _, hp, hd, hb⟩ := TargetHeights.denseCost hv
  have hx : (2 : ℝ) ≤ (c.size : ℝ) + 2 := by simp
  have hz : costP c (max a 4) ≤ Z := pow_le_pow_right₀ (by linarith : 1 ≤ (c.size : ℝ) + 2)
    (Nat.le_add_right _ _)
  have hk : (k : ℝ) + 3 ≤ Z := by
    have h : k + 3 ≤ (c.size + 2) ^ powerZ a k :=
      (Nat.le_pow_clog (by decide : 1 < 2) (k + 3)).trans
        ((Nat.pow_le_pow_left (by omega : 2 ≤ c.size + 2) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
    unfold Z
    exact_mod_cast h
  have hz₁ := h₁.trans hz
  have hpz := hp.trans hz
  have hdz := hd.trans hz
  have hex : Z + 1 ≤ L :=
    (Real.add_one_le_exp Z).trans (Real.exp_le_exp.mpr (by linarith only [hz₁] : Z ≤ 100 * Z))
  have hD : (M.D : ℝ) + 1 ≤ Real.exp Z :=
    (add_le_add_left hdz _).trans (Real.add_one_le_exp Z)
  have hd' : (M.D : ℝ) ≤ Real.exp Z := by linarith only [hD]
  have hp' : costP c a ≤ Real.exp Z := by linarith only [hpz, Real.add_one_le_exp Z]
  obtain ⟨_, _, _, _, _, _, _, _, hm, hl, _⟩ := hu
  refine ⟨by linarith only [hk, hex, Nat.cast_nonneg (α := ℝ) k],
    by linarith only [hk, hex], ?_, ?_, ?_, ?_, ?_⟩
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast hm : (0 : ℝ) < U.den)).mp
    exact hl.trans (by change _ ≤ 100 * Z; linarith only [hpz, hz₁])
  · apply Real.exp_le_exp.mpr
    change _ ≤ 100 * Z
    linarith only [hb, hz, hz₁]
  · refine (mul_le_mul hd' hp' (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by change _ ≤ 100 * Z; linarith only [hz₁])
  · apply (Real.log_le_iff_le_exp (by exact_mod_cast hv.integral.1 : (0 : ℝ) < M.c)).mp
    exact hv.integral.2.2.1.trans (by change _ ≤ 100 * Z; linarith only [hpz, hz₁])
  · refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hD 4) hd' (by positivity) (by positivity))
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change _ ≤ 100 * Z
    push_cast
    linarith only [hpz, hz₁]

-- Share the existing quotient ring instance across both polynomial layers.
local instance coneCommRing (M : Model) : CommRing M.R := inferInstance

variable {q d e d' e' n : ℕ} {H L : ℝ} {F G : Outer M k}

/-- Zhang–Xuan v3, §7.1, p. 26 and §8.2, p. 29. The two monomial maps
are additive. Transfer the entire expansion without changing either exponent. -/
lemma liftAct {g : M.R} (h : Acts (M.standard U) (degree U) U.den g q d H) (k : ℕ) :
    Acts (atom U (k := k) 1) (order U) U.den (C (C g)) q d H := by
  refine ⟨h.1, fun s => ?_⟩
  obtain ⟨α, S, i, w, he, hi, hw⟩ := h.2 s.2.2
  refine ⟨α, S, fun a => (s.1, s.2.1, i a), w, ?_, ?_, hw⟩
  · let φ : M.R →+ Outer M k :=
      (monomial s.1).toAddMonoidHom.comp (monomial s.2.1).toAddMonoidHom
    have hφ := congrArg φ he
    rw [map_sum] at hφ
    simp only [← zsmul_eq_mul, map_zsmul] at hφ
    rw [← map_natCast (C : Inner M →+* Outer M k),
      ← map_natCast (C : M.R →+* Inner M), ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    simp only [atom, one_mul, C_mul_monomial, ← zsmul_eq_mul]
    exact hφ
  · intro a ha
    simp only [order]
    have := hi a ha
    omega

/-- Zhang–Xuan v3, §7.1, p. 26. Multiplication by an ordinary letter
increments only its own block and costs no table entry. -/
lemma ordinaryAct (U : M.Table) (k : ℕ) :
    (∀ i : Idx k, Acts (atom U 1) (order U) U.den (X i) 0 1 1) ∧
    (∀ j : Fin 2, Acts (atom U (k := k) 1) (order U) U.den (C (X j)) 0 1 1) := by
  constructor
  · intro i
    refine ⟨zero_le_one, fun s => ?_⟩
    let v : Key M k := (Finsupp.single i 1 + s.1, s.2)
    have he : X i * atom U 1 s = atom U 1 v := by
      simp only [atom, X, monomial_mul_monomial, one_mul, v]
    rw [pow_zero, one_mul, he]
    exact (Rep.single _ _ v).mono (by simp [order, v]; omega) le_rfl
  · intro j
    refine ⟨zero_le_one, fun s => ?_⟩
    let v : Key M k := (s.1, Finsupp.single j 1 + s.2.1, s.2.2)
    have he : C (X j) * atom U 1 s = atom U 1 v := by
      simp only [atom, X, C_mul_monomial, monomial_mul_monomial, one_mul, v]
    rw [pow_zero, one_mul, he]
    exact (Rep.single _ _ v).mono (by simp [order, v]; omega) le_rfl

/-- Zhang–Xuan v3, §8.2, (8.6), p. 29. Reserve two powers of the table
denominator per degree and keep a separate exponent for sums. -/
def Cost (U : M.Table) (L : ℝ) (F : Outer M k) (d e : ℕ) : Prop :=
  Acts (atom U 1) (order U) U.den F (2 * d) d (L ^ (3 * d + e))

/-- Raise the common exponent first, then enlarge the degree and mass. -/
lemma Cost.mono (h : Cost U L F d e) (hl : 1 ≤ L) (hm : (U.den : ℝ) ≤ L)
    (hd : d ≤ d') (he : e ≤ e') : Cost U L F d' e' := by
  unfold Cost at *
  refine (h.pad (Nat.mul_le_mul_left 2 hd)).mono hd ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hl (by omega)

/-- Products add degree and the separate exponent for additions. -/
lemma Cost.mul (h : Cost U L F d e) (g : Cost U L G d' e') :
    Cost U L (F * G) (d + d') (e + e') := by
  unfold Cost at *
  rw [Nat.mul_add 2 d d', show 3 * (d + d') + (e + e') = 3 * d + e + (3 * d' + e') by omega,
    pow_add L]
  exact h.mul g

/-- Powers scale both parameters, also at exponent zero. -/
lemma Cost.pow (h : Cost U L F d e) (r : ℕ) : Cost U L (F ^ r) (r * d) (r * e) := by
  unfold Cost at *
  have hp := h.pow r
  rw [← pow_mul, show (3 * d + e) * r = 3 * (r * d) + r * e by ring,
    show r * (2 * d) = 2 * (r * d) by ring] at hp
  exact hp

/-- A difference uses one extra power of a base at least two. -/
lemma Cost.sub (h : Cost U L F d e) (g : Cost U L G d e) (hl : 2 ≤ L) :
    Cost U L (F - G) d (e + 1) := by
  unfold Cost at *
  refine (h.sub g).mono le_rfl ?_
  rw [← add_assoc, pow_succ, ← mul_two]
  exact mul_le_mul_of_nonneg_left hl h.1

/-- A sum with weight mass at most L uses one power of L. -/
lemma costWeighted {α : Type*} (hl : 1 ≤ L) (S : Finset α) (w : α → ℤ)
    (f : α → Outer M k) (hf : ∀ i ∈ S, Cost U L (f i) d 0)
    (hw : ∑ i ∈ S, |(w i : ℝ)| ≤ L) :
    Cost U L (∑ i ∈ S, (w i : Outer M k) * f i) d 1 := by
  unfold Cost at *
  rw [pow_succ', ← Nat.add_zero (3 * d)]
  exact actsWeighted S w f hf (by positivity) hw

/-- §3.5, (3.4), p. 14. Charge a small integral scalar once. -/
lemma costScalar (U : M.Table) (k : ℕ) (hl : 1 ≤ L) (w : ℤ) (hw : |(w : ℝ)| ≤ L) :
    Cost U L (w : Outer M k) 0 1 := by
  have h : Cost U L (1 : Outer M k) 0 0 := by
    simpa [Cost] using actsOne (atom U (k := k) 1) (order U) U.den
  simpa using costWeighted hl {()} (fun _ => w) (fun _ => (1 : Outer M k))
    (fun _ _ => h) (by simpa using hw)

/-- §7.1, p. 26 and §8.2, p. 29. Pad each ordinary variable to two powers of m. -/
lemma costOrdinary (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) :
    (∀ i : Idx k, Cost U (budget c.size a k) (X i) 1 0) ∧
    (∀ j : Fin 2, Cost U (budget c.size a k) (C (X j) : Outer M k) 1 0) := by
  obtain ⟨hL, _, hm, _⟩ := budgetBounds hv hu k
  have aux (g : Outer M k) (h : Acts (atom U 1) (order U) U.den g 0 1 1) :
      Cost U (budget c.size a k) g 1 0 := by
    refine (h.pad (Nat.zero_le (2 * 1))).mono le_rfl ?_
    rw [mul_one, Nat.sub_zero]
    exact (pow_le_pow_left₀ (by positivity) hm _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  exact ⟨fun i => aux _ ((ordinaryAct U k).1 i), fun j => aux _ ((ordinaryAct U k).2 j)⟩

/-- Zhang–Xuan v3, §3.3, p. 13 and §5, p. 20. Project the full cone
variables with the given small integers before evaluating at any point. -/
lemma costProjected (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) (i : Fin 4) :
    Cost U (budget c.size a k) (C (C (projected M i)) : Outer M k) 1 0 := by
  obtain ⟨hL, _, _, hb, hp, _⟩ := budgetBounds hv hu k
  have hw : ∑ j, |(M.proj i j : ℝ)| ≤ budget c.size a k := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => hv.bounds.2.2.1 i j).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (show 5 * (M.g - 1) ≤ M.D by unfold Model.D; omega)) (by positivity)).trans hp
  simp only [projected, Model.project, map_sum, map_mul, map_intCast]
  refine (actsWeighted Finset.univ (M.proj i) (fun j => (C (C (M.classOf (X j))) : Outer M k))
    (fun j _ => liftAct (variableAct hv.bounds hu j) k) (sq_nonneg _) hw).mono le_rfl ?_
  change _ ≤ budget c.size a k ^ (2 + 1)
  rw [pow_succ' (budget c.size a k) 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (baseBounds hu).2.2.2) hb 2) (by linarith : 0 ≤ budget c.size a k)

/-- §8.2, (8.6), p. 29. Multiply the powers on the support, then
pad the resulting denominator once to the requested degree. -/
lemma costMonomial {σ : Type} (hl : 1 ≤ L) (hm : (U.den : ℝ) ≤ L) (g : σ → Outer M k)
    (hg : ∀ i, Cost U L (g i) 1 0) (w : σ →₀ ℕ) (hw : w.degree ≤ d) :
    Cost U L (∏ i ∈ w.support, g i ^ w i) d 0 := by
  have hp (i : σ) : Acts (atom U 1) (order U) U.den (g i ^ w i)
      (2 * w i) (w i) (L ^ (3 * w i)) := by
    simpa [Cost] using (hg i).pow (w i)
  have h := actsProd w.support (fun i => g i ^ w i) (fun i => 2 * w i) w
    (fun i => L ^ (3 * w i)) (fun i _ => hp i)
  rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hc : Cost U L (∏ i ∈ w.support, g i ^ w i) w.degree 0 := h
  exact hc.mono hl hm hw le_rfl

/-- §8.2, p. 29. Sum absolute integer coefficients on the actual support. -/
def mass {σ : Type} (W : MvPolynomial σ ℤ) : ℝ :=
  ∑ I ∈ W.support, |(W.coeff I : ℝ)|

/-- §5, p. 20 and §8.2, p. 29. Evaluate an integral polynomial as a
weighted sum of monomials at a uniform denominator. -/
lemma costEval {σ : Type} (hl : 1 ≤ L) (hm : (U.den : ℝ) ≤ L) (g : σ → Outer M k)
    (hg : ∀ i, Cost U L (g i) 1 0) (Q : MvPolynomial σ ℤ)
    (hd : Q.totalDegree ≤ d) (hw : mass Q ≤ L) :
    Cost U L (SixStep.ev g Q) d 1 := by
  have he : SixStep.ev g Q = ∑ w ∈ Q.support, (Q.coeff w : Outer M k) *
      ∏ i ∈ w.support, g i ^ w i := eval₂_eq (Int.castRingHom (Outer M k)) g Q
  rw [he]
  exact costWeighted hl Q.support (fun w => Q.coeff w)
    (fun w => ∏ i ∈ w.support, g i ^ w i)
    (fun w h => costMonomial hl hm g hg w ((le_totalDegree h).trans hd)) hw

/-- Zhang–Xuan v3, §5, p. 20 and §8.2, p. 29. A supported derivative
coefficient comes from a nonzero shifted coefficient. Its multiplier is
bounded by the original degree, and there are four variables. -/
lemma partialMass (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ)
    (i : Fin 2) (j : Fin 4) :
    (pderiv j (M.eqn i)).totalDegree ≤ M.D ∧ mass (pderiv j (M.eqn i)) ≤ budget c.size a k := by
  let Q := pderiv j (M.eqn i)
  have hf := (hv.localEquations.1 i).1.totalDegree_le
  have hd : Q.totalDegree ≤ M.D := (SixStep.partialDegree _ _).trans hf
  have hs : Q.support ⊆ ResponseLift.orders 4 M.D :=
    fun _ hw => ResponseLift.memOrders.mpr ((le_totalDegree hw).trans hd)
  have hc : (Q.support.card : ℝ) ≤ ((M.D : ℝ) + 1) ^ 4 := by
    exact_mod_cast (Finset.card_le_card hs).trans (ResponseLift.cardOrders 4 M.D)
  refine ⟨hd, ?_⟩
  change (∑ w ∈ Q.support, |(Q.coeff w : ℝ)|) ≤ _
  calc
    _ ≤ ∑ _w ∈ Q.support, M.D * Real.exp (costP c a) := by
      apply Finset.sum_le_sum
      intro w hw
      have he : Q.coeff w = (M.eqn i).coeff (w + Finsupp.single j 1) * (↑(w j) + 1) :=
        coeff_pderiv _ _
      have hn := mem_support_iff.mp hw
      rw [he] at hn
      have hne := left_ne_zero_of_mul hn
      have hdeg := (le_totalDegree (mem_support_iff.mpr hne)).trans hf
      have hj : w j + 1 ≤ M.D := by
        simpa using (Finsupp.le_degree j _).trans hdeg
      have hb := (Real.log_le_iff_le_exp
        (abs_pos.mpr (by exact_mod_cast hne : ((M.eqn i).coeff (w + Finsupp.single j 1) : ℝ) ≠ 0))).mp
        ((hv.localEquations.1 i).2.2.1 _)
      rw [he, Int.cast_mul, abs_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(w j) + 1), mul_comm]
      exact mul_le_mul (by exact_mod_cast hj) hb (abs_nonneg _) (by positivity)
    _ = (Q.support.card : ℝ) * (M.D * Real.exp (costP c a)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (Real.exp_pos _).le).trans (budgetBounds hv hu k).2.2.2.2.2.2

/-- Zhang–Xuan v3, §5, p. 20 and §8.2, (8.6), p. 29. Evaluate the
four derivatives after projection, form the minor and multiply by y₀. -/
theorem chartCost (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) :
    Cost U (budget c.size a k) (C (C (chart M)) : Outer M k) (2 * M.D + 1) 3 := by
  obtain ⟨hL, _, hm, _⟩ := budgetBounds hv hu k
  let g := fun j => (C (C (projected M j)) : Outer M k)
  have hd (i : Fin 2) (j : Fin 4) :
      Cost U (budget c.size a k) (SixStep.ev g (pderiv j (M.eqn i))) M.D 1 := by
    obtain ⟨hdeg, hmass⟩ := partialMass hv hu k i j
    exact costEval (by linarith) hm g (costProjected hv hu k) _ hdeg hmass
  have hminor := ((hd 0 2).mul (hd 1 3)).sub ((hd 0 3).mul (hd 1 2)) (by linarith)
  have he : (C (C (SixStep.ev (projected M) M.minor)) : Outer M k) = SixStep.ev g M.minor :=
    SixStep.evMap (R := M.R) (S := Outer M k) (C.comp C) (projected M) M.minor
  rw [chart, map_mul, map_mul, mul_comm, he]
  simp only [Model.minor, map_sub, map_mul, two_mul]
  exact hminor.mul (costProjected hv hu k 0)

/-- Zhang–Xuan v3, (6.2), p. 22. Each digit contributes one term of
degree at most k+1. The last three inputs are single label variables. -/
lemma inputCost (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) (j : Fin 7) :
    Cost U (budget c.size a k)
      (SixStep.ev (fun i => (X i : Outer M k)) (DigitLabel.input k j)) (k + 1) 1 := by
  obtain ⟨hL, hk, hm, _⟩ := budgetBounds hv hu k
  have hl : 1 ≤ budget c.size a k := by linarith
  have hx := (costOrdinary hv hu k).1
  let extra := fun u : Fin 4 => (X (DigitLabel.index k (.inr u)) : Outer M k)
  have hE (u : Fin 4) : Cost U (budget c.size a k) (extra u) (k + 1) 1 :=
    (hx _).mono hl hm (by omega) (by decide)
  have hV (i : Fin 4) :
      Cost U (budget c.size a k)
        (∑ r : Fin (k + 1), X (DigitLabel.index k (.inl (i, r))) * extra 0 ^ r.val) (k + 1) 1 := by
    have hw : ∑ _r : Fin (k + 1), |((1 : ℤ) : ℝ)| ≤ budget c.size a k := by simpa using hk
    have ht (r : Fin (k + 1)) :
        Cost U (budget c.size a k)
          (X (DigitLabel.index k (.inl (i, r))) * extra 0 ^ r.val) (k + 1) 0 := by
      refine ((hx _).mul ((hx _).pow r.val)).mono hl hm ?_ ?_
      · rw [Nat.mul_one]; omega
      · simp
    simpa only [Int.cast_one, one_mul] using costWeighted hl Finset.univ (fun _ => 1)
      (fun r : Fin (k + 1) => X (DigitLabel.index k (.inl (i, r))) * extra 0 ^ r.val)
      (fun r _ => ht r) hw
  let φ := SixStep.ev (fun i => (X i : Outer M k))
  have he (i : Idx k) : φ (X i) = X i := eval₂Hom_X' _ _ _
  let y := fun u : Fin 4 => (X (DigitLabel.index k (.inr u)) : MvPolynomial (Idx k) ℤ)
  have hd (i : Fin 4) : Cost U (budget c.size a k)
      (φ (∑ r : Fin (k + 1), X (DigitLabel.index k (.inl (i, r))) * y 0 ^ r.val)) (k + 1) 1 := by
    simp only [map_sum, map_mul, map_pow, y, he]
    exact hV i
  have hy (u : Fin 4) : Cost U (budget c.size a k) (φ (y u)) (k + 1) 1 := by
    unfold y
    rw [he]
    exact hE u
  fin_cases j
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3
  · exact hy 1
  · exact hy 2
  · exact hy 3

/-- Zhang–Xuan v3, (6.10), p. 24 and §8.2, p. 29. The two terms
bⱼ yⱼ¹⁰⁰ use the inner variables. Budget both subtractions in the last error. -/
theorem errorCost (hv : M.Valid c a) (hu : M.tables U (costP c a)) (k : ℕ) (i : Fin 6) :
    Cost U (budget c.size a k) (LocalizedRows.error M k i) (k + 101) 3 := by
  obtain ⟨hL, _, hm, _, _, hc, _⟩ := budgetBounds hv hu k
  have hl : 1 ≤ budget c.size a k := by linarith
  have hl' : 2 ≤ budget c.size a k := by linarith
  have hx := (costOrdinary hv hu k).2
  have hy := costProjected hv hu k
  have hi := inputCost hv hu k
  unfold LocalizedRows.error
  dsimp only
  split
  · rename_i h
    have hu' := (hi (i.castLE (by decide))).mono hl hm (show k + 1 ≤ k + 101 by omega) le_rfl
    exact (hu'.sub ((hy ⟨i.val, h⟩).mono hl hm (by omega) (by decide)) hl').mono
      hl hm le_rfl (by decide)
  · split
    · exact (hi 4).mono hl hm (by omega) (by decide)
    · have hconst : Cost U (budget c.size a k) (M.c : Outer M k) 0 1 := by
        simpa using costScalar U k hl (M.c : ℤ) (by simpa using hc)
      have h₀ := hconst.mono hl hm (Nat.zero_le (k + 101)) le_rfl
      have h₁ := h₀.sub (((hx 0).mul ((hy 0).pow 100)).mono hl hm (by omega) (by decide)) hl'
      exact h₁.sub (((hx 1).mul ((hy 1).pow 100)).mono hl hm (by omega) (by decide)) hl'

local notation "listWidth" s:max b:max k:max =>
  (RowCost.width ((s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))) k)
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)
local notation "limit" s:max b:max k:max t:max => (RowCounts.cap s b k * t)

/-- Zhang–Xuan v3, §8.2, (8.6), p. 29. A single denominator for the three lists. -/
def denominator (U : M.Table) (n : ℕ) : ℕ := U.den ^ (2 * n)

/-- The common denominator is positive and preserves all primes away from m. -/
lemma denominatorSpec (hu : M.tables U P) (n : ℕ) :
    0 < denominator U n ∧ ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ U.den → ¬ ℓ ∣ denominator U n := by
  obtain ⟨_, _, _, _, _, _, _, _, hm, _⟩ := hu
  exact ⟨pow_pos hm _, fun _ hℓ h hdiv => h (hℓ.dvd_of_dvd_pow hdiv)⟩

/-- Zhang–Xuan v3, §7.1, (7.1), pp. 25–26. Both cost cutoffs in
hundredths imply the same bound on the total starting order. -/
lemma keyBound (hk : 1 ≤ k) {x : Key M k} (hn : n ≤ 22000 * t)
    (hx : x ∈ RowExpansion.costKeys U k n) : order U x ≤ 220 * k * t := by
  have h := ((RowExpansion.memCostKeys hk).mp hx).trans (Nat.mul_le_mul_left k hn)
  rw [show k * (22000 * t) = 100 * (220 * k * t) by ring] at h
  exact (RowExpansion.orderLeCost U hk x).trans (by omega)

/-- §7.1, p. 26. Pull the prefactor out through both monomial maps. -/
lemma atomFactor (U : M.Table) (g : M.R) (x : Key M k) :
    atom U g x = C (C g) * atom U 1 x := by
  simp only [atom, C_mul_monomial, one_mul]

/-- Zhang–Xuan v3, §8.2, (8.5)–(8.6), p. 29. Pad only the denominator,
preserving room for the original key. Scale by the target integer once. -/
lemma Cost.clear (h : Cost U L F d e) (hl : 1 ≤ L) (hm : (U.den : ℝ) ≤ L)
    (he : e ≤ 3 * d) (x : Key M k) (hn : order U x + d ≤ n) (l : ℕ) :
    Rep (atom U 1) (order U) ((denominator U n : Outer M k) * (l • (F * atom U 1 x)))
      n ((l : ℝ) * L ^ (6 * n)) := by
  unfold Cost at h
  have hp := (h.pad (show 2 * d ≤ 2 * n by omega)).2 x
  have hb : (U.den : ℝ) ^ (2 * n - 2 * d) * L ^ (3 * d + e) ≤ L ^ (6 * n) := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hl (by omega)
  have hs := (hp.mono hn hb).scale (l : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)] at hs
  rw [denominator, Nat.cast_pow, nsmul_eq_mul, mul_left_comm, ← mul_assoc _ F]
  exact hs

/-- Zhang–Xuan v3, §7.1, p. 26 and §8.2, (8.5)–(8.6), p. 29.
Expand only the prefactors. Use the same cap and scale on all three
unsigned lists, including t = 0. -/
theorem numeratorRep (hv : M.Valid c a) (hu : M.tables U (costP c a))
    (hk : 1 ≤ k) (b t : ℕ) (r : Row U k t (listWidth c.size b k)) :
    let n := limit c.size b k t
    let l := scale U (ord₀ t)
    Rep (atom U 1) (order U)
      ((denominator U n : Outer M k) * numerator U ((c.size + 2) ^ b) l r)
      n ((l : ℝ) * budget c.size a k ^ (6 * n)) := by
  intro n l
  obtain ⟨hL, _, hm, _⟩ := budgetBounds hv hu k
  have hl : 1 ≤ budget c.size a k := by linarith
  have hr := RowCounts.commonRoom hv b k t
  have hk₁ := Nat.mul_le_mul_right t (le_max_left (220 * k) (listWidth c.size b k))
  have hk₂ := Nat.mul_le_mul_right t (le_max_right (220 * k) (listWidth c.size b k))
  have hΛ := (chartCost hv hu k).pow ((c.size + 2) ^ b * t)
  rw [Nat.mul_comm _ (2 * M.D + 1), Nat.mul_comm _ 3] at hΛ
  have he := Nat.le_mul_of_pos_left ((c.size + 2) ^ b * t) (show 0 < 2 * M.D + 1 by omega)
  rcases r with s | s | ⟨i, s⟩
  · have hx := keyBound hk (t := t) (by omega) s.property
    rw [numerator, map_pow, map_pow]
    exact hΛ.clear hl hm (by omega) s.val (by unfold n; omega) l
  · have hx := keyBound hk (t := t) le_rfl s.property
    have hy := (costProjected hv hu k 0).pow (100 * t)
    rw [Nat.mul_one, Nat.mul_zero] at hy
    rw [numerator, atomFactor U (M.pencil 0 ^ (100 * t)), ← mul_assoc,
      map_pow, map_pow, map_pow, map_pow]
    exact (hΛ.mul hy).clear hl hm (by omega) s.val (by unfold n; omega) l
  · have hx := RowExpansion.memDegreeKeys.mp s.property
    have herr := (errorCost hv hu k i).pow (3 * (t / 10 ^ 12))
    rw [Nat.mul_comm _ (k + 101), Nat.mul_comm _ 3] at herr
    have hj := Nat.le_mul_of_pos_left (3 * (t / 10 ^ 12)) (show 0 < k + 101 by omega)
    rw [numerator]
    exact herr.clear hl hm (by omega) s.val (by unfold n; omega) l

local notation "Pair" M:max => ((Fin 2 →₀ ℕ) × Model.StdIndex M)
local notation "Labels" k:max => MvPolynomial (Idx k) ℤ

/-- Zhang–Xuan v3, §8.2, (8.5), p. 29. The b-monomial with its full
standard coefficient before dividing by the common chart power. -/
def inner (U : M.Table) (q : Pair M) : Inner M := monomial q.1 (M.standard U q.2)

/-- Each coefficient contributes at most the entire mass, including off support. -/
lemma massCoeff {σ : Type} (W : MvPolynomial σ ℤ) (I : σ →₀ ℕ) :
    0 ≤ mass W ∧ |(W.coeff I : ℝ)| ≤ mass W := by
  have hn : 0 ≤ mass W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨hn, ?_⟩
  by_cases h : W.coeff I = 0
  · simpa [h] using hn
  exact Finset.single_le_sum (f := fun i => |(W.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.mpr h)

/-- §8.2, (8.6), p. 29. Interchange the sum on the final support with
the original sum. A cancelled monomial contributes zero on that support. -/
lemma massSum {σ α : Type} (S : Finset α) (I : α → σ →₀ ℕ) (w : α → ℤ) :
    mass (∑ a ∈ S, monomial (I a) (w a)) ≤ ∑ a ∈ S, |(w a : ℝ)| := by
  classical
  let W := ∑ a ∈ S, monomial (I a) (w a)
  calc
    mass W ≤ ∑ i ∈ W.support, ∑ a ∈ S, |((monomial (I a) (w a)).coeff i : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _
      unfold W
      rw [coeff_sum, Int.cast_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro a _
      simp only [coeff_monomial, apply_ite Int.cast, Int.cast_zero, apply_ite abs, abs_zero,
        Finset.sum_ite_eq]
      split <;> simp

/-- The label degree is bounded on every fiber, even the empty fiber. -/
lemma outerDegree {σ α : Type} (S : Finset α) (I : α → σ →₀ ℕ) (w : α → ℤ)
    (hd : ∀ a ∈ S, (I a).degree ≤ n) :
    (∑ a ∈ S, monomial (I a) (w a)).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun a ha => (totalDegree_monomial_le _ _).trans (hd a ha)

/-- §8.2, (8.5), p. 29. Extend an integral label monomial and move
the inner polynomial into its coefficient. -/
lemma separateAtom (U : M.Table) (s : Key M k) (w : ℤ) :
    (w : Outer M k) * atom U 1 s =
      C (inner U s.2) * map (Int.castRingHom (Inner M)) (monomial s.1 w) := by
  have he : (w : Outer M k) = C (w : Inner M) := by simp
  rw [atom, one_mul, he, C_mul_monomial, map_monomial, C_mul_monomial, mul_comm (inner U s.2)]
  rfl

/-- Zhang–Xuan v3, §8.2, (8.5)–(8.6), p. 29. Collect by the pair (β,v).
Use the same partition for the identity and for the total mass bound. -/
theorem Rep.collect (h : Rep (atom U 1) (order U) F n H) :
    ∃ W : Pair M → Labels k,
      F = ∑ q ∈ RowCounts.coordinates U n,
        C (inner U q) * map (Int.castRingHom (Inner M)) (W q) ∧
      (∀ q, (W q).totalDegree ≤ n) ∧
      ∑ q ∈ RowCounts.coordinates U n, mass (W q) ≤ H := by
  classical
  obtain ⟨α, S, i, w, hf, hi, hw⟩ := h
  let I := fun a => (i a).1
  let f := fun a => (i a).2
  let fiber := fun q => S.filter (fun a => f a = q)
  have hd (a : α) (ha : a ∈ S) : (I a).degree ≤ n := by
    have hx := hi a ha
    unfold order at hx
    unfold I
    omega
  have hm (a : α) (ha : a ∈ S) : f a ∈ RowCounts.coordinates U n := by
    have hx := hi a ha
    unfold order at hx
    unfold f
    apply RowCounts.memCoordinates.mpr
    rw [Nat.add_assoc] at hx
    exact (Nat.le_add_left _ _).trans hx
  refine ⟨fun q => ∑ a ∈ fiber q, monomial (I a) (w a), ?_, ?_, ?_⟩
  · rw [hf, ← Finset.sum_fiberwise_of_maps_to hm (fun a => (w a : Outer M k) * atom U 1 (i a))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [separateAtom, ← (Finset.mem_filter.mp ha).2]
  · intro q
    exact outerDegree (fiber q) I w fun a ha => hd a (Finset.mem_filter.mp ha).1
  · refine (Finset.sum_le_sum fun q _ => massSum (fiber q) I w).trans ?_
    exact (Finset.sum_fiberwise_of_maps_to hm (fun a => |(w a : ℝ)|)).le.trans hw

/-- Zhang–Xuan v3, §8.2, (8.6), p. 29. Combine the cap and budget
exponents with ten more powers to absorb the numerical constants. -/
def heightPower (a b k : ℕ) : ℕ :=
  RowCounts.widthPower b k + 3 + powerZ a k + 10

local notation "logLimit" s:max a:max b:max k:max t:max =>
  ((t : ℝ) * (((s : ℝ) + 2) ^ heightPower a b k + Real.log ((t : ℝ) + 2)))

/-- Zhang–Xuan v3, §7.1, (7.2), p. 26 and §8.2, (8.6), p. 29.
Charge the factorial scale only once, and absorb 601 into x¹⁰ at x ≥ 2. -/
lemma logBounds (hv : M.Valid c a) (hu : M.tables U (costP c a)) (b k t : ℕ) :
    let n := limit c.size b k t
    let H := (scale U (ord₀ t) : ℝ) * budget c.size a k ^ (6 * n)
    let V := logLimit c.size a b k t
    1 ≤ (denominator U n : ℝ) ∧ 1 ≤ H ∧
      Real.log (denominator U n) ≤ V ∧ Real.log H ≤ V := by
  intro n H V
  obtain ⟨hL, _, hm, _⟩ := budgetBounds hv hu k
  have hl : 1 ≤ budget c.size a k := by linarith
  obtain ⟨hl₀, hs⟩ := IntegralTargets.targetScale hu t
  have hs₁ : (1 : ℝ) ≤ scale U (ord₀ t) := by exact_mod_cast hl₀
  have hd : (1 : ℝ) ≤ denominator U n := by exact_mod_cast (denominatorSpec hu n).1
  have hh : (denominator U n : ℝ) ≤ H := by
    rw [denominator, Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) hm _).trans ?_
    exact (pow_le_pow_right₀ hl (by omega : 2 * n ≤ 6 * n)).trans
      (le_mul_of_one_le_left (by positivity) hs₁)
  suffices h : Real.log H ≤ V from
    ⟨hd, hd.trans hh, (Real.log_le_log (by linarith only [hd]) hh).trans h, h⟩
  let x := (c.size : ℝ) + 2
  let Z := x ^ powerZ a k
  let A := (RowCounts.cap c.size b k : ℝ)
  have hx : 2 ≤ x := by simp [x]
  have hx₁ : 1 ≤ x := by linarith
  have ha : A = x ^ (RowCounts.widthPower b k + 3) := by
    simp only [A, RowCounts.cap, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, x]
  have ha₁ : 1 ≤ A := ha.symm ▸ one_le_pow₀ hx₁
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hp : costP c a ≤ A * Z :=
    (pow_le_pow_right₀ hx₁ (show a ≤ powerZ a k by omega)).trans (le_mul_of_one_le_left hz ha₁)
  have h₁₀ : 601 ≤ x ^ 10 :=
    (by norm_num : (601 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hx _)
  have hbig : costP c a + 600 * A * Z ≤ x ^ heightPower a b k := calc
    _ ≤ 601 * (A * Z) := by linarith only [hp]
    _ ≤ x ^ 10 * (A * Z) := mul_le_mul_of_nonneg_right h₁₀ (by positivity)
    _ = _ := by rw [heightPower, pow_add, pow_add, ← ha, mul_comm]
  have hn : (n : ℝ) = A * t := Nat.cast_mul _ _
  have hlog : Real.log (budget c.size a k) = 100 * Z := Real.log_exp _
  unfold H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog,
    Nat.cast_mul, Nat.cast_ofNat, hn]
  calc
    _ ≤ (t : ℝ) * (costP c a + Real.log ((t : ℝ) + 2)) +
        6 * (A * t) * (100 * Z) := add_le_add_left hs _
    _ = (t : ℝ) * (costP c a + 600 * A * Z + Real.log ((t : ℝ) + 2)) := by ring
    _ ≤ V := mul_le_mul_of_nonneg_left (add_le_add_left hbig _) (Nat.cast_nonneg _)

local notation "RowNo" U:max k:max t:max w:max => Fin (Fintype.card (Row U k t w))

/-- Zhang–Xuan v3, §8.2, (8.5)–(8.6), p. 29. The same row enumeration,
index set, denominator and family of integral polynomials give both the
identities and the bounds. No target label is needed. -/
def Expansion (U : M.Table) (s a b k t : ℕ)
    (W : RowNo U k t (listWidth s b k) → Pair M → Labels k) : Prop :=
  let n := limit s b k t
  let V := logLimit s a b k t
  0 < denominator U n ∧ Real.log (denominator U n) ≤ V ∧
  (∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ U.den → ¬ ℓ ∣ denominator U n) ∧
  ∀ i, (denominator U n : Outer M k) *
      numerator U ((s + 2) ^ b) (scale U (ord₀ t)) (rowIndex U k t (listWidth s b k) i) =
        ∑ q ∈ RowCounts.coordinates U n, C (inner U q) * map (Int.castRingHom (Inner M)) (W i q) ∧
    (∀ q, (W i q).totalDegree ≤ n) ∧
    Real.log (max 1 (∑ q ∈ RowCounts.coordinates U n, mass (W i q))) ≤ V

/-- Zhang–Xuan v3, §8.2, (8.5)–(8.6), p. 29. Collect the actual
numerators for every row at one denominator, before choosing any column. -/
theorem commonExpansion (hv : M.Valid c a) (hu : M.tables U (costP c a))
    (hk : 1 ≤ k) (b t : ℕ) :
    ∃ W, Expansion U c.size a b k t W := by
  let n := limit c.size b k t
  let r := rowIndex U k t (listWidth c.size b k)
  have hex (i : RowNo U k t (listWidth c.size b k)) :=
    (numeratorRep hv hu hk b t (r i)).collect
  choose W he hd hm using hex
  obtain ⟨hpos, hprime⟩ := denominatorSpec hu n
  obtain ⟨_, hH, hden, hlog⟩ := logBounds hv hu b k t
  refine ⟨W, hpos, hden, hprime, fun i => ⟨he i, hd i, ?_⟩⟩
  exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le hH (hm i))).trans hlog

/-- §8.2, (8.6), p. 29. Bound a single coefficient by the full
nonnegative row sum before taking logarithms. -/
lemma Expansion.coefficientHeight
    {s : ℕ} {W : RowNo U k t (listWidth s b k) → Pair M → Labels k}
    (h : Expansion U s a b k t W) (i : RowNo U k t (listWidth s b k)) (q : Pair M)
    (hq : q ∈ RowCounts.coordinates U (limit s b k t)) (I : Idx k →₀ ℕ) :
    Real.log (max 1 |((W i q).coeff I : ℝ)|) ≤ logLimit s a b k t := by
  have hm := (massCoeff (W i q) I).2.trans
    (Finset.single_le_sum (f := fun p => mass (W i p)) (fun p _ => (massCoeff (W i p) I).1) hq)
  exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max le_rfl hm)).trans (h.2.2.2 i).2.2

/-- Zhang–Xuan v3, §§8.1–8.2, pp. 28–30, (8.5)–(8.8). One family works
simultaneously for all rows and columns. Keep the signs +, −, − inside
the integral response and retain M₀ on the rational matrix difference. -/
theorem signedExpansion (hv : M.Valid c a) (hu : M.tables U (costP c a))
    (hk : 1 ≤ k) (b t : ℕ) {z : Idx k → ℤ}
    (hm : Matches hv.bounds U z t ((c.size + 2) ^ b) (listWidth c.size b k)) :
    let n := limit c.size b k t
    let A := target hv.bounds U z t (listWidth c.size b k)
    ∃ W, Expansion U c.size a b k t W ∧
      (∀ i, ∀ q ∈ RowCounts.coordinates U n, ∀ I,
        Real.log (max 1 |((W i q).coeff I : ℝ)|) ≤ logLimit c.size a b k t) ∧
      ∀ (i : Fin A.r) (j : Fin A.d),
        let r := rowIndex U k t (listWidth c.size b k) i
        let δ := columnIndex k t j
        (denominator U n : ℚ) * ((A.S₁ i j : ℚ) - A.S₂ i j) =
          ∑ q ∈ RowCounts.coordinates U n,
            functional hv.bounds U ((c.size + 2) ^ b * t) δ.val.2.1 δ.val.2.2 (inner U q) *
              (((if kind r = 0 then 1 else -1) *
                (ResponseLift.shift z (W i q)).coeff δ.val.1 : ℤ) : ℚ) := by
  intro n A
  obtain ⟨W, hw⟩ := commonExpansion hv hu hk b t
  exact ⟨W, hw, hw.coefficientHeight, LocalizedRows.signedCoordinates hm (denominator U n)
    (RowCounts.coordinates U n) (inner U) W (fun i => (hw.2.2.2 i).1)⟩

end SmaleB.CommonCoordinates
