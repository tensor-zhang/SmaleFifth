import SmaleB.Arithmetic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Polynomial left inverses for translated Witt jets

Zhang–Xuan v3, §2.1, Definition 2.1 and §9, Proposition 9.1.
The ordinary monomials in (9.1) already index the matrix columns. After
inverting the constant matrix, each remaining factor of the error raises
the Witt weight by at least one.
-/

noncomputable section

namespace SmaleB.TargetJet

open MvPolynomial WittJet

variable {f p d r : ℕ} {a b k : ℕ} {Q R : Scalar f p}

/-- §2.1. Each coordinate contributes additively to the Witt weight. -/
theorem weightAdd (p : ℕ) (e e' : (Fin f × Fin 2) →₀ ℕ) :
    weight p (e + e') = weight p e + weight p e' := by
  unfold weight
  simp only [Finsupp.sum_fintype _ (fun (i : Fin f × Fin 2) n => n * p ^ i.2.val) (by simp),
    Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Definition 2.1. All monomials of the increment polynomial have weight at least `n`. -/
def OrderAtLeast (n : ℕ) (Q : Scalar f p) : Prop :=
  ∀ e ∈ Q.support, n ≤ weight p e

/-- §9. A nonconstant monomial has a positive contribution on its nonempty support. -/
theorem orderOne (hp : p.Prime) (hQ : constantCoeff Q = 0) : OrderAtLeast 1 Q := by
  intro e he
  have hne : e ≠ 0 := by
    rintro rfl
    exact mem_support_iff.mp he ((constantCoeff_eq Q).symm.trans hQ)
  exact Finset.sum_pos (fun i hi =>
    Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      (pow_pos hp.pos i.2.val)) (Finsupp.support_nonempty_iff.mpr hne)

/-- Definition 2.1. Summing cannot create monomials below the common lower bound. -/
theorem orderSum {ι : Type*} {s : Finset ι} {P : ι → Scalar f p}
    (h : ∀ i ∈ s, OrderAtLeast k (P i)) : OrderAtLeast k (∑ i ∈ s, P i) := by
  intro e he
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (support_sum he)
  exact h i hi e hei

/-- §9. The order of a product is at least the sum of the orders. -/
theorem orderMul (hQ : OrderAtLeast a Q) (hR : OrderAtLeast b R) :
    OrderAtLeast (a + b) (Q * R) := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [weightAdd]
  exact Nat.add_le_add (hQ x hx) (hR y hy)

/-- Definition 2.1 includes the endpoint, so the first allowed weight is the floor plus one. -/
theorem jetCriterion {u : ℝ} (hu : 0 ≤ u) (z : Fin f → ℤ) (Q R : Scalar f p) :
    congruent z u Q R ↔ OrderAtLeast (⌊u⌋₊ + 1) (bind₁ (translateVar p z) (Q - R)) := by
  constructor
  · intro h e he
    exact Nat.lt_of_not_ge fun hw => mem_support_iff.mp he (h e ((Nat.le_floor_iff hu).mp hw))
  · intro h e he
    by_contra hne
    exact Nat.not_lt_of_ge ((Nat.le_floor_iff hu).mpr he) (h e (mem_support_iff.mpr hne))

/-- §2.1. Every monomial of a finite sum occurs in some summand. -/
theorem degreeSum {ι : Type*} {s : Finset ι} {P : ι → Scalar f p}
    (h : ∀ i ∈ s, degreeLE (P i) k) : degreeLE (∑ i ∈ s, P i) k := by
  intro e he
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (support_sum he)
  exact h i hi e hei

/-- §2.1. Add the two bounds on the supported exponents of a product. -/
theorem degreeMul (hQ : degreeLE Q a) (hR : degreeLE R b) :
    degreeLE (Q * R) (a + b) := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [weightAdd]
  exact Nat.add_le_add (hQ x hx) (hR y hy)

/-- Definition 2.1. Retain precisely the increment coefficients through weight `k`. -/
theorem truncate (Q : Scalar f p) (k : ℕ) :
    ∃ V : Scalar f p, degreeLE V k ∧ OrderAtLeast (k + 1) (V - Q) := by
  let V : Scalar f p := AddMonoidAlgebra.ofCoeff (Q.coeff.filter fun e => weight p e ≤ k)
  have hv (e) : V.coeff e = if weight p e ≤ k then Q.coeff e else 0 :=
    Finsupp.filter_apply _ _ _
  refine ⟨V, ?_, ?_⟩
  · intro e he
    by_contra h
    exact mem_support_iff.mp he (by simp [hv, h])
  · intro e he
    apply Nat.lt_of_not_ge
    intro h
    exact mem_support_iff.mp he (by simp [AddMonoidAlgebra.coeff_sub, hv, h])

/-- §2.1, inverse Witt translation. Recover the first increment before evaluating
the carry in the second slot. The divisions precede reduction modulo `p`. -/
def inverseVar (p : ℕ) (z : Fin f → ℤ) (v : Fin f × Fin 2) : Scalar f p :=
  let a := z v.1
  let u : Scalar f p := C (a : ZMod p)
  let y : Scalar f p := X (v.1, 0) - u
  if v.2 = 0 then y else
    X (v.1, 1) - C (((a - a ^ p) / (p : ℤ) : ℤ) : ZMod p) +
      ∑ j ∈ Finset.Ico 1 p, C ((p.choose j / p : ℕ) : ZMod p) * u ^ (p - j) * y ^ j

/-- §2.1. On the first slot the constant cancels. On the second slot the
two carry sums then have identical arguments and opposite signs. -/
theorem translateInverse (z : Fin f → ℤ) (Q : Scalar f p) :
    bind₁ (translateVar p z) (bind₁ (inverseVar p z) Q) = Q := by
  have h : (fun v => bind₁ (translateVar p z) (inverseVar p z v)) = X := by
    funext ⟨i, j⟩
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simp [inverseVar, translateVar]
    · simp [inverseVar, translateVar]
      abel
  rw [bind₁_bind₁, h, bind₁_X_left]
  rfl

/-- A constant can contribute only at the zero exponent. -/
theorem degreeConst (c : ZMod p) : degreeLE (C c : Scalar f p) 0 := by
  intro e he
  have h : 0 = e := by
    by_contra hn
    exact mem_support_iff.mp he (by simp [coeff_C, hn])
  subst e
  simp [weight]

/-- In a power the same weight bound contributes once per factor. -/
theorem degreePow (hQ : degreeLE Q a) (n : ℕ) : degreeLE (Q ^ n) (n * a) := by
  induction n with
  | zero => simpa using degreeConst (f := f) (1 : ZMod p)
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using degreeMul ih hQ

/-- §9, before (9.1). The recovered first increment has degree at most one,
so each mixed term of exponent `j < p` fits in the second slot's budget. -/
theorem inverseVarDegree (p : ℕ) (z : Fin f → ℤ) (v : Fin f × Fin 2) :
    degreeLE (inverseVar p z v) (p ^ v.2.val) := by
  have hslot (w : Fin f × Fin 2) (c : ZMod p) :
      degreeLE (X w - C c : Scalar f p) (p ^ w.2.val) := by
    rw [sub_eq_add_neg, ← map_neg]
    intro e he
    rcases Finset.mem_union.mp (support_add he) with hx | hc
    · have h : Finsupp.single w 1 = e := by
        by_contra hn
        exact mem_support_iff.mp hx (by simp [coeff_X, hn])
      subst e
      simp [weight]
    · exact (degreeConst (-c) e hc).trans (Nat.zero_le _)
  obtain ⟨i, j⟩ := v
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact hslot (i, 0) _
  · let u : Scalar f p := C (z i : ZMod p)
    let y : Scalar f p := X (i, 0) - u
    have hy : degreeLE y 1 := by
      simpa only [Fin.val_zero, pow_zero] using hslot (i, 0) (z i : ZMod p)
    have hmix : degreeLE
        (∑ j ∈ Finset.Ico 1 p, C ((p.choose j / p : ℕ) : ZMod p) * u ^ (p - j) * y ^ j) p := by
      apply degreeSum
      intro j hj
      have ht := degreeMul
        (degreeMul (degreeConst ((p.choose j / p : ℕ) : ZMod p))
          (degreePow (degreeConst (f := f) (z i : ZMod p)) (p - j))) (degreePow hy j)
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at ht
      exact fun e he => (ht e he).trans (Finset.mem_Ico.mp hj).2.le
    simp only [inverseVar, one_ne_zero, ↓reduceIte]
    intro e he
    rcases Finset.mem_union.mp (support_add he) with hs | hm
    · exact hslot (i, 1) _ e hs
    · simpa using hmix e hm

/-- §9. After inverse translation, each monomial costs at most the sum of
the weights of its slots counted with multiplicity. -/
theorem inverseDegree (z : Fin f → ℤ) (hQ : degreeLE Q k) :
    degreeLE (bind₁ (inverseVar p z) Q) k := by
  rw [Q.as_sum, map_sum]
  apply degreeSum
  intro e he
  rw [bind₁_monomial]
  have hprod (s : Finset (Fin f × Fin 2)) :
      degreeLE (∏ v ∈ s, inverseVar p z v ^ e v) (∑ v ∈ s, e v * p ^ v.2.val) := by
    induction s using Finset.induction_on with
    | empty => simpa using degreeConst (f := f) (1 : ZMod p)
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv]
      exact degreeMul (degreePow (inverseVarDegree p z v) (e v)) ih
  have hm := degreeMul (degreeConst (Q.coeff e)) (hprod e.support)
  rw [Nat.zero_add] at hm
  exact fun m h => (hm m h).trans (hQ e he)

/-- §9, construction preceding (9.1). Truncate in the increments first,
then undo translation to obtain a bounded representative in the original slots. -/
theorem liftJet (z : Fin f → ℤ) (Q : Scalar f p) (k : ℕ) :
    ∃ B : Scalar f p, degreeLE B k ∧
      OrderAtLeast (k + 1) (bind₁ (translateVar p z) B - Q) := by
  obtain ⟨V, hdeg, herr⟩ := truncate Q k
  refine ⟨bind₁ (inverseVar p z) V, inverseDegree z hdeg, ?_⟩
  rwa [translateInverse]

/-- §9. Entrywise orders add in a matrix product, even with an empty middle index. -/
theorem matrixOrderMul {ι κ τ : Type*} [Fintype κ]
    {A : Matrix ι κ (Scalar f p)} {B : Matrix κ τ (Scalar f p)}
    (hA : ∀ i j, OrderAtLeast a (A i j)) (hB : ∀ i j, OrderAtLeast b (B i j)) :
    ∀ i j, OrderAtLeast (a + b) ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  exact orderSum fun l _ => orderMul (hA i l) (hB l j)

/-- §9, geometric series preceding (9.1), in matrix form. The constant left
inverse removes the ordinary action. Each power of the remaining error
gains one Witt weight, and telescoping uses multiplication on the right. -/
theorem seriesInverse (hp : p.Prime) (A : Matrix (Fin d) (Fin d) (Scalar f p))
    (L : Matrix (Fin d) (Fin d) (ZMod p)) (hL : L * A.map constantCoeff = 1) (m : ℕ) :
    ∃ U : Matrix (Fin d) (Fin d) (Scalar f p),
      ∀ i j, OrderAtLeast m ((U * A - 1) i j) := by
  let D := 1 - L.map C * A
  have hC : (L.map (C : ZMod p →+* Scalar f p)).map constantCoeff = L := by
    ext i j
    exact constantCoeff_C _ _
  have hD : D.map constantCoeff = 0 := by
    change constantCoeff.mapMatrix (1 - L.map C * A) = 0
    rw [map_sub, map_one, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      hC, hL, sub_self]
  have hpos (i j) : OrderAtLeast 1 (D i j) := by
    apply orderOne hp
    change D.map constantCoeff i j = 0
    rw [hD, Matrix.zero_apply]
  have hpow (n : ℕ) : ∀ i j, OrderAtLeast n ((D ^ n) i j) := by
    induction n with
    | zero => exact fun _ _ _ _ => Nat.zero_le _
    | succ n ih =>
      rw [pow_succ]
      exact matrixOrderMul ih hpos
  refine ⟨(∑ n ∈ Finset.range m, D ^ n) * L.map C, ?_⟩
  have hprod : L.map C * A = 1 - D := (sub_sub_cancel _ _).symm
  rw [Matrix.mul_assoc, hprod, geom_sum_mul_neg, sub_right_comm, sub_self, zero_sub]
  intro i j
  rw [Matrix.neg_apply, ← mul_neg_one]
  exact orderMul (b := 0) (hpow m i j) (fun _ _ => Nat.zero_le _)

/-- §9. Choose bounded representatives for the series entries at one
target. Their errors still have order at least `k + 1` after multiplication by `A`. -/
theorem boundedInverse (hp : p.Prime) (A : Matrix (Fin d) (Fin d) (Scalar f p))
    (L : Matrix (Fin d) (Fin d) (ZMod p)) (hL : L * A.map constantCoeff = 1)
    (z : Fin f → ℤ) (k : ℕ) :
    ∃ B : Matrix (Fin d) (Fin d) (Scalar f p),
      (∀ i j, degreeLE (B i j) k) ∧
      ∀ i j, OrderAtLeast (k + 1) ((B.map (bind₁ (translateVar p z)) * A - 1) i j) := by
  obtain ⟨U, hU⟩ := seriesInverse hp A L hL (k + 1)
  choose V hdeg herror using fun i j => liftJet z (U i j) k
  let B := Matrix.of V
  let T := B.map (bind₁ (translateVar p z))
  have hdiff : ∀ i j, OrderAtLeast (k + 1) ((T - U) i j) := herror
  have hA : ∀ i j, OrderAtLeast 0 (A i j) := fun _ _ _ _ => Nat.zero_le _
  refine ⟨B, hdeg, ?_⟩
  change ∀ i j, OrderAtLeast (k + 1) ((T * A - 1) i j)
  rw [show T * A - 1 = (T - U) * A + (U * A - 1) by
    rw [Matrix.sub_mul, sub_add_sub_cancel]]
  intro i j e he
  rw [Matrix.add_apply] at he
  exact (Finset.mem_union.mp (support_add he)).elim
    (matrixOrderMul hdiff hA i j e) (hU i j e)

/-- §9, signed responses after (9.1). At any center, each new output is
a linear combination of the old outputs, all of which vanish through `u`. -/
theorem preserveColumn {u : ℝ} (hu : 0 ≤ u) (B : Matrix (Fin d) (Fin d) (Scalar f p))
    (W : Matrix (Fin d) (Fin r) (Scalar f p)) (z : Fin f → ℤ) (x : Fin r → ℤ)
    (h : ∀ i, congruent z u (∑ j, W i j * C (x j : ZMod p)) 0) :
    ∀ i, congruent z u (∑ j, (B * W) i j * C (x j : ZMod p)) 0 := by
  let v : Fin r → Scalar f p := fun j => C (x j : ZMod p)
  change ∀ i, congruent z u ((B * W).mulVec v i) 0
  rw [← Matrix.mulVec_mulVec]
  intro i
  rw [jetCriterion hu, sub_zero]
  change OrderAtLeast (⌊u⌋₊ + 1) (bind₁ (translateVar p z) (∑ j, B i j * W.mulVec v j))
  rw [map_sum]
  apply orderSum
  intro j _
  have hj := (jetCriterion hu z _ _).mp (h j)
  rw [sub_zero] at hj
  rw [map_mul, mul_comm]
  exact orderMul (b := 0) hj (fun _ _ => Nat.zero_le _)

/-- Zhang–Xuan v3, §9, Proposition 9.1, equation (9.1). Multiply the
original rows on the left by one bounded lift at the target. This adds
at most `⌊u⌋₊` to their degree and preserves all common response vanishings. -/
theorem normalizeRows (hp : p.Prime) {u : ℝ} (hu : 0 ≤ u) (N : ℕ)
    (z₀ : Fin f → ℤ) (S : Matrix (Fin r) (Fin d) ℤ)
    (W : Matrix (Fin d) (Fin r) (Scalar f p)) (hW : ∀ i j, degreeLE (W i j) N)
    (L : Matrix (Fin d) (Fin d) (ZMod p))
    (hL : L * Matrix.of (fun i j =>
      (bind₁ (translateVar p z₀) (∑ ν, W i ν * C (S ν j : ZMod p))).coeff 0) = 1) :
    ∃ G : Matrix (Fin d) (Fin r) (Scalar f p),
      (∀ i j, degreeLE (G i j) (N + ⌊u⌋₊)) ∧ tests G S z₀ u 1 ∧
      ∀ (z : Fin f → ℤ) (x : Fin r → ℤ),
        (∀ i, congruent z u (∑ ν, W i ν * C (x ν : ZMod p)) 0) →
        ∀ i, congruent z u (∑ ν, G i ν * C (x ν : ZMod p)) 0 := by
  let M : Matrix (Fin r) (Fin d) (Scalar f p) := S.map fun s => C (s : ZMod p)
  let τ := (bind₁ (translateVar p z₀)).toRingHom
  let A := (W * M).map τ
  have hentry (U : Matrix (Fin d) (Fin r) (Scalar f p)) (i j : Fin d) :
      (U * M) i j = ∑ ν, U i ν * C (S ν j : ZMod p) := Matrix.mul_apply
  have hconst : L * A.map constantCoeff = 1 := by
    have heq : A.map constantCoeff = Matrix.of (fun i j =>
        (bind₁ (translateVar p z₀) (∑ ν, W i ν * C (S ν j : ZMod p))).coeff 0) := by
      ext i j
      unfold A
      rw [Matrix.map_apply, constantCoeff_eq, Matrix.map_apply, hentry]
      rfl
    rw [heq]
    exact hL
  obtain ⟨B, hdeg, hid⟩ := boundedInverse hp A L hconst z₀ ⌊u⌋₊
  refine ⟨B * W, ?_, ?_, preserveColumn hu B W⟩
  · intro i j
    rw [Matrix.mul_apply, Nat.add_comm N]
    exact degreeSum fun l _ => degreeMul (hdeg i l) (hW l j)
  · intro i j
    rw [jetCriterion hu, ← hentry, ← Matrix.sub_apply]
    change OrderAtLeast (⌊u⌋₊ + 1) (τ.mapMatrix (B * W * M - 1) i j)
    rw [Matrix.mul_assoc, map_sub, map_one, map_mul]
    exact hid i j

end SmaleB.TargetJet
