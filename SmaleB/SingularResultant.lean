import SmaleB.Definitions
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Effective elimination at a singular point (Zhang–Xuan v3, §6) -/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Elimination

open Polynomial

open MvPolynomial in
/-- The two entries of any supported exponent lie in the degree triangle. -/
private theorem triangle {F : Equation} {a : Fin 2 →₀ ℕ} (ha : F.coeff a ≠ 0) :
    a 0 + a 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] using
    le_totalDegree (mem_support_iff.mpr ha)

open MvPolynomial in
/-- Zhang–Xuan v3, (1.1), p. 3. Count the first row, then take a single summand. -/
theorem denseBounds (F : Equation) :
    F.totalDegree + 1 ≤ denseSize F ∧ ∀ a, (F.coeff a).natAbs ≤ 2 ^ denseSize F := by
  let cost (i j : ℕ) := 1 + Nat.clog 2 (1 + (F.coeff (exponent i j)).natAbs)
  have row (i : ℕ) (hi : i ≤ F.totalDegree) :
      ∑ j ∈ Finset.range (F.totalDegree + 1 - i), cost i j ≤ denseSize F := by
    unfold denseSize
    exact Finset.single_le_sum
      (f := fun k => ∑ j ∈ Finset.range (F.totalDegree + 1 - k), cost k j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  constructor
  · refine le_trans ?_ (row 0 (Nat.zero_le _))
    simpa using Finset.sum_le_sum (s := Finset.range (F.totalDegree + 1))
      (f := fun _ => 1) (g := cost 0) (fun j _ => Nat.le_add_right _ _)
  · intro a
    by_cases ha : F.coeff a = 0
    · simp [ha]
    have h := triangle ha
    have eq : exponent (a 0) (a 1) = a := by
      ext i
      fin_cases i <;> simp [exponent]
    have hc : cost (a 0) (a 1) ≤ denseSize F :=
      le_trans (Finset.single_le_sum (f := cost (a 0)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))) (row (a 0) (by omega))
    unfold cost at hc
    rw [eq] at hc
    exact (Nat.le_add_left _ 1).trans
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ((Nat.le_add_left _ 1).trans hc))

/-- Zhang–Xuan v3, §6, p. 22. Absorb the factorial and the convolution factors. -/
theorem detBudget {D s N : ℕ} (hD : D + 1 ≤ s) (hN : N ≤ 2 * D) :
    N.factorial * ((D + 1) ^ 2 * 2 ^ s) ^ N ≤ 2 ^ (10 * D * s) ∧
    2 ^ (10 * D * s) ≤ 2 ^ (10 * s ^ 2) := by
  have hd : D + 1 ≤ 2 ^ D := Nat.lt_two_pow_self
  have hn : N ≤ 2 ^ (D + 1) := by rw [pow_succ]; omega
  constructor
  · calc
      _ ≤ (2 ^ (D + 1)) ^ N * ((2 ^ D) ^ 2 * 2 ^ s) ^ N :=
        Nat.mul_le_mul ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left hn _))
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)) _)
      _ = 2 ^ ((D + 1 + D * 2 + s) * N) := by
        rw [← mul_pow, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
        ring
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        exact (Nat.mul_le_mul (show D + 1 + D * 2 + s ≤ 5 * s by omega) hN).trans
          (by ring_nf; exact le_rfl)
  · apply Nat.pow_le_pow_right (by decide)
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- Zhang–Xuan v3, §6, p. 22. Strip powers of X and transfer the two
divisibilities from the fraction field to the actual reduced numerator and denominator. -/
theorem rationalRootBound {R : ℤ[X]} {q : ℚ} {B : ℕ} (hR : R ≠ 0)
    (hB : ∀ j, (R.coeff j).natAbs ≤ B) (hq : aeval q R = 0) :
    max q.num.natAbs q.den ≤ B := by
  by_cases h : q = 0
  · subst q
    have hpos := (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hR)).trans_le
      (hB R.natDegree)
    simpa using Nat.succ_le_of_lt hpos
  induction R using (measure (fun P : ℤ[X] => P.natDegree)).wf.induction with
  | h R ih =>
    by_cases hc : R.coeff 0 = 0
    · have e : R.divX * X = R := by simpa [hc] using R.divX_mul_X_add
      have hn : R.divX ≠ 0 := fun hz => hR (by rw [← e, hz, zero_mul])
      have hd : R.divX.natDegree < R.natDegree :=
        (Nat.lt_succ_self _).trans_eq ((natDegree_mul_X hn).symm.trans (congrArg natDegree e))
      refine ih R.divX hd hn (fun j => by rw [coeff_divX]; exact hB _) ?_
      rw [← e, map_mul, aeval_X] at hq
      exact (mul_eq_zero.mp hq).resolve_right h
    · let a := IsFractionRing.num ℤ q
      let b : ℤ := IsFractionRing.den ℤ q
      have hb : b ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ q).property
      have he : Rat.divInt a b = q := by
        rw [← Rat.intCast_div_eq_divInt]
        exact IsFractionRing.mk'_num_den' ℤ q
      have hn : q.num ∣ a := he ▸ Rat.num_dvd a hb
      have hd : (q.den : ℤ) ∣ b := he ▸ Rat.den_dvd a b
      refine max_le ((Int.natAbs_le_of_dvd_ne_zero
        (hn.trans (num_dvd_of_is_root hq)) hc).trans (hB 0)) ?_
      simpa using (Int.natAbs_le_of_dvd_ne_zero
        (hd.trans (den_dvd_of_is_root hq)) (leadingCoeff_ne_zero.mpr hR)).trans (hB R.natDegree)

/-- Convolution with one entry uses at most D + 1 nonzero terms in every degree. -/
private theorem coeffMulBound {Q P : ℤ[X]} {D B L : ℕ} (hd : Q.natDegree ≤ D)
    (hq : ∀ i, (Q.coeff i).natAbs ≤ B) (hp : ∀ i, (P.coeff i).natAbs ≤ L) (j : ℕ) :
    ((Q * P).coeff j).natAbs ≤ (D + 1) * B * L := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => Q.coeff i * P.coeff k)]
  have cut : Finset.range (min j D + 1) ⊆ Finset.range j.succ :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset cut (f := fun i => Q.coeff i * P.coeff (j - i)) (by
    intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), zero_mul])]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (min j D + 1), B * L := by
      apply Finset.sum_le_sum
      intro i _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hq i) (hp _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)

/-- Zhang–Xuan v3, §6, p. 22. Expand by permutations and bound each product
one convolution at a time, starting with the empty product. -/
theorem detBounds {N D B : ℕ} (A : Matrix (Fin N) (Fin N) ℤ[X])
    (hd : ∀ i k, (A i k).natDegree ≤ D)
    (hc : ∀ i k j, ((A i k).coeff j).natAbs ≤ B) :
    A.det.natDegree ≤ N * D ∧
    ∀ j, (A.det.coeff j).natAbs ≤ N.factorial * ((D + 1) * B) ^ N := by
  have product (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N)) :
      (∏ i ∈ s, A (σ i) i).natDegree ≤ s.card * D ∧
      ∀ j, ((∏ i ∈ s, A (σ i) i).coeff j).natAbs ≤ ((D + 1) * B) ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, natDegree_one, Finset.card_empty, zero_mul, le_refl,
        pow_zero, true_and]
      intro j
      rw [coeff_one]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul,
        add_comm _ D, pow_succ']
      exact ⟨natDegree_mul_le.trans (Nat.add_le_add (hd _ _) ih.1),
        coeffMulBound (hd _ _) (hc _ _) ih.2⟩
  have signed (σ : Equiv.Perm (Fin N)) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree ≤ N * D ∧
      ∀ j, ((Equiv.Perm.sign σ • ∏ i, A (σ i) i).coeff j).natAbs ≤ ((D + 1) * B) ^ N := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
      simpa [h, Units.smul_def] using product σ Finset.univ
  rw [Matrix.det_apply]
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun σ _ => (signed σ).1), fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simpa [Fintype.card_perm] using Finset.sum_le_sum
    (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) (fun σ _ => (signed σ).2 j)

open MvPolynomial in
/-- Zhang–Xuan v3, §6, p. 22. Differentiate a nonconstant monomial, and
use the strict degree drop after extension of scalars to exclude divisibility. -/
theorem partialBounds {F : Equation}
    (hirr : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F)) :
    ∃ i : Fin 2, pderiv i F ≠ 0 ∧ (pderiv i F).totalDegree < F.totalDegree ∧
      (∀ b, ((pderiv i F).coeff b).natAbs ≤ (F.totalDegree + 1) * 2 ^ denseSize F) ∧
      Prime (MvPolynomial.map (Int.castRingHom Qbar) F) ∧
      ¬ MvPolynomial.map (Int.castRingHom Qbar) F ∣
        MvPolynomial.map (Int.castRingHom Qbar) (pderiv i F) := by
  have hex : ∃ (a : Fin 2 →₀ ℕ) (i : Fin 2), F.coeff a ≠ 0 ∧ 0 < a i := by
    by_contra! h
    have he : F = MvPolynomial.C (F.coeff 0) := by
      ext a
      rw [MvPolynomial.coeff_C]
      split
      · next ha => rw [ha]
      · next ha =>
          by_contra hne
          exact ha (by ext i; exact (Nat.eq_zero_of_le_zero (h a i hne)).symm)
    rw [he, MvPolynomial.map_C] at hirr
    have hne : (Int.castRingHom Qbar) (F.coeff 0) ≠ 0 :=
      fun hz => hirr.ne_zero (by rw [hz, map_zero])
    exact hirr.not_isUnit ((isUnit_iff_ne_zero.mpr hne).map MvPolynomial.C)
  obtain ⟨a, i, ha, hi⟩ := hex
  have hn : pderiv i F ≠ 0 := by
    let b := a - Finsupp.single i 1
    have he : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hc : (pderiv i F).coeff b ≠ 0 := by
      rw [coeff_pderiv, he]
      exact mul_ne_zero ha (by positivity)
    exact fun h => hc (by rw [h]; rfl)
  have step (b : Fin 2 →₀ ℕ) (hb : F.coeff (b + Finsupp.single i 1) ≠ 0) :
      b 0 + b 1 + 1 ≤ F.totalDegree := by
    have ht := triangle hb
    fin_cases i <;> simp at ht <;> omega
  have hd : (pderiv i F).totalDegree < F.totalDegree := by
    have ht := triangle ha
    have hp : 0 < F.totalDegree := by fin_cases i <;> simp at hi <;> omega
    refine lt_of_le_of_lt (b := F.totalDegree - 1) ?_ (by omega)
    apply Finset.sup_le
    intro b hb
    have hc := mem_support_iff.mp hb
    rw [coeff_pderiv] at hc
    have hm := step b (left_ne_zero_of_mul hc)
    rw [Finsupp.sum_fintype b (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
    omega
  refine ⟨i, hn, hd, ?_, hirr.prime, ?_⟩
  · intro b
    rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
    by_cases hb : F.coeff (b + Finsupp.single i 1) = 0
    · simp [hb]
    refine Nat.mul_le_mul ?_ ((denseBounds F).2 _)
    have ht := step b hb
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
    fin_cases i <;> simp <;> omega
  · intro hdiv
    have inj : Function.Injective (Int.castRingHom Qbar) := Int.cast_injective
    have hg := (MvPolynomial.map_injective _ inj).ne hn
    rw [map_zero] at hg
    have hle := totalDegree_le_of_dvd_of_isDomain hdiv hg
    unfold totalDegree at hle
    simp only [MvPolynomial.support_map_of_injective _ inj] at hle
    exact hd.not_ge hle

/-- A vector in the Sylvester kernel would give a multiple of the prime
polynomial in its own strict degree range. Both components must vanish. -/
private theorem primeResultant {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]}
    (hf : Prime f) (hg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let b := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let c := degreeLT.basis R (f.natDegree + g.natDegree)
  let L := sylvesterMap f g le_rfl le_rfl
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨⟨A, B⟩, rfl⟩ := b.equivFun.surjective v
  have hz : L (A, B) = 0 := by
    apply c.equivFun.injective
    rw [map_zero, Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b]
    rw [show LinearMap.toMatrix b c L = sylvester f g f.natDegree g.natDegree from
      toMatrix_sylvesterMap' f g le_rfl le_rfl]
    exact he
  have eq : f * (B : R[X]) + g * (A : R[X]) = 0 := congrArg Subtype.val hz
  have hdiv : f ∣ g * (A : R[X]) := by
    rw [eq_neg_of_add_eq_zero_right eq]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ha : (A : R[X]) = 0 := by
    by_contra hn
    have hd := degree_le_of_dvd ((hf.dvd_or_dvd hdiv).resolve_left hg) hn
    rw [degree_eq_natDegree hf.ne_zero] at hd
    exact (mem_degreeLT.mp A.property).not_ge hd
  rw [ha, mul_zero, add_zero] at eq
  have hb := (mul_eq_zero.mp eq).resolve_left hf.ne_zero
  apply hv
  rw [show (A, B) = 0 from Prod.ext (Subtype.ext ha) (Subtype.ext hb), map_zero]

/-- Zhang–Xuan v3, §6, p. 22. The determinant is nonzero over the integers
because it remains nonzero after extending both polynomial rings to Qbar. -/
theorem resultantNeZero {f g : ℤ[X][X]}
    (hf : Prime (f.map (mapRingHom (Int.castRingHom Qbar))))
    (hg : ¬ f.map (mapRingHom (Int.castRingHom Qbar)) ∣
      g.map (mapRingHom (Int.castRingHom Qbar))) : resultant f g ≠ 0 := by
  have inj : Function.Injective (mapRingHom (Int.castRingHom Qbar)) :=
    Polynomial.map_injective _ Int.cast_injective
  have hn := primeResultant hf hg
  rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
    resultant_map_map] at hn
  exact fun hz => hn (by rw [hz, map_zero])

/-- If the outer polynomial is constant, vanishing gives an inner linear
factor, viewed as a constant polynomial in the outer variable. -/
private theorem constantFactor {f : ℤ[X][X]} {a b : ℚ} (hd : f.natDegree = 0)
    (he : eval₂ (aeval a).toRingHom b f = 0) :
    C (X - C (algebraMap ℚ Qbar a)) ∣ f.map (mapRingHom (Int.castRingHom Qbar)) := by
  rw [eq_C_of_natDegree_eq_zero hd, eval₂_C] at he
  rw [eq_C_of_natDegree_eq_zero hd, map_C, coe_mapRingHom]
  apply _root_.map_dvd
  apply dvd_iff_isRoot.mpr
  rw [IsRoot.def, eval_map]
  change aeval a (f.coeff 0) = 0 at he
  rw [aeval_def] at he
  have h := congrArg (algebraMap ℚ Qbar) he
  rw [hom_eval₂, map_zero (algebraMap ℚ Qbar)] at h
  rw [show Int.castRingHom Qbar = (algebraMap ℚ Qbar).comp (algebraMap ℤ ℚ)
    from Subsingleton.elim _ _]
  exact h

/-- Zhang–Xuan v3, §6, p. 22. Exclude the empty Sylvester matrix by the
common linear factor, then specialize the original resultant identity. -/
theorem resultantRoot {f g : ℤ[X][X]} {a b : ℚ}
    (hf : Prime (f.map (mapRingHom (Int.castRingHom Qbar))))
    (hg : ¬ f.map (mapRingHom (Int.castRingHom Qbar)) ∣
      g.map (mapRingHom (Int.castRingHom Qbar)))
    (hf₀ : eval₂ (aeval a).toRingHom b f = 0)
    (hg₀ : eval₂ (aeval a).toRingHom b g = 0) :
    aeval a (resultant f g) = 0 := by
  have h : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by
    by_contra! h
    obtain ⟨p, hp⟩ := constantFactor h.1 hf₀
    have hu : IsUnit p := (hf.irreducible.isUnit_or_isUnit hp).resolve_left
      (fun hunit => not_isUnit_X_sub_C _ (isUnit_C.mp hunit))
    apply hg
    rw [hp]
    exact (mul_dvd_mul (dvd_refl _) (show p ∣ 1 from hu.dvd)).trans (by
      rw [mul_one]
      exact constantFactor h.2 hg₀)
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl h
  have hz := congrArg (eval₂ (aeval a).toRingHom b) he
  rw [eval₂_add, eval₂_mul, eval₂_mul, hf₀, hg₀, zero_mul, zero_mul, zero_add, eval₂_C] at hz
  exact hz.symm

/-- Put the variable indexed by e 0 on the outside, retaining e 1 as the
variable of the coefficient ring. -/
private def splitVars (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  ((MvPolynomial.renameEquiv R e.symm).trans
    (MvPolynomial.finSuccEquiv R 1)).toRingEquiv.trans
    (mapEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv)

/-- The first generator is the eliminated variable. -/
private theorem splitOuter (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    splitVars R e (MvPolynomial.X (e 0)) = X := by
  simp [splitVars, MvPolynomial.finSuccEquiv_X_zero]

/-- The second generator becomes the inner polynomial variable. -/
private theorem splitInner (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    splitVars R e (MvPolynomial.X (e 1)) = C X := by
  have h : MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X 1) =
      C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  simp [splitVars, h, MvPolynomial.uniqueAlgEquiv_apply]

/-- On integral equations it suffices to compare maps on the two reordered generators. -/
private theorem eqnExt {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 2))
    {φ ψ : Equation →+* R}
    (hu : φ (MvPolynomial.X (e 0)) = ψ (MvPolynomial.X (e 0)))
    (ht : φ (MvPolynomial.X (e 1)) = ψ (MvPolynomial.X (e 1))) : φ = ψ := by
  apply MvPolynomial.ringHom_ext
  · exact RingHom.congr_fun
      (Subsingleton.elim (φ.comp MvPolynomial.C) (ψ.comp MvPolynomial.C))
  · intro i
    obtain ⟨j, rfl⟩ := e.surjective i
    fin_cases j
    · exact hu
    · exact ht

/-- Reordering and splitting the variables commutes with extending the coefficients. -/
private theorem splitMap (e : Equiv.Perm (Fin 2)) (F : Equation) :
    (splitVars ℤ e F).map (mapRingHom (Int.castRingHom Qbar)) =
      splitVars Qbar e (MvPolynomial.map (Int.castRingHom Qbar) F) := by
  let ι := Int.castRingHom Qbar
  suffices (mapRingHom (mapRingHom ι)).comp (splitVars ℤ e).toRingHom =
      (splitVars Qbar e).toRingHom.comp (MvPolynomial.map ι) from RingHom.congr_fun this F
  apply eqnExt e <;> simp [splitOuter, splitInner]

/-- Evaluation in the two univariate rings is evaluation at the original point. -/
private theorem splitEval (e : Equiv.Perm (Fin 2)) (P : Fin 2 → ℚ) (F : Equation) :
    eval₂ (aeval (P (e 1))).toRingHom (P (e 0)) (splitVars ℤ e F) =
      MvPolynomial.eval₂ (Int.castRingHom ℚ) P F := by
  suffices (eval₂RingHom (aeval (P (e 1))).toRingHom (P (e 0))).comp
      (splitVars ℤ e).toRingHom = MvPolynomial.eval₂Hom (Int.castRingHom ℚ) P from
    RingHom.congr_fun this F
  apply eqnExt e <;> simp [splitOuter, splitInner, coe_eval₂RingHom, MvPolynomial.eval₂Hom_X']

/-- The two successive coefficients specify the two exponents of the renamed monomial. -/
private theorem splitCoeff (e : Equiv.Perm (Fin 2)) (F : Equation) (k j : ℕ) :
    ((splitVars ℤ e F).coeff k).coeff j =
      (MvPolynomial.rename e.symm F).coeff (exponent k j) := by
  have he : Finsupp.cons k (Finsupp.single (default : Fin 1) j) = exponent k j := by
    ext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [exponent]
    · fin_cases l
      rw [Finsupp.cons_succ]
      simp [exponent]
  change (((MvPolynomial.finSuccEquiv ℤ 1 (MvPolynomial.rename e.symm F)).map
    (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom).coeff k).coeff j = _
  rw [coeff_map]
  change (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) _).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff, he]

/-- The total degree controls both univariate degrees, and splitting
does not enlarge any coefficient. -/
private theorem splitBounds (e : Equiv.Perm (Fin 2)) {F : Equation} {D B : ℕ}
    (hd : F.totalDegree ≤ D) (hb : ∀ a, (F.coeff a).natAbs ≤ B) :
    (splitVars ℤ e F).natDegree ≤ D ∧ ∀ k,
      ((splitVars ℤ e F).coeff k).natDegree ≤ D ∧
      ∀ j, (((splitVars ℤ e F).coeff k).coeff j).natAbs ≤ B := by
  have hz (k j : ℕ) (h : D < k + j) : ((splitVars ℤ e F).coeff k).coeff j = 0 := by
    rw [splitCoeff]
    by_contra hn
    have ht := (triangle hn).trans ((MvPolynomial.totalDegree_rename_le _ F).trans hd)
    exact h.not_ge (by simpa [exponent] using ht)
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext j
    rw [hz k j (by omega), coeff_zero]
  · intro k
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hz k j (by omega)), ?_⟩
    intro j
    rw [splitCoeff]
    let a := Finsupp.mapDomain e (exponent k j)
    have ha : Finsupp.mapDomain e.symm a = exponent k j := by
      ext i
      simp [a, Finsupp.mapDomain_equiv_apply]
    rw [← ha, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact hb a

/-- Each Sylvester column is a shift of the coefficient vector of one
of the inputs, padded with zeros. -/
private theorem sylvesterBounds {f g : ℤ[X][X]} {D B : ℕ}
    (hf : ∀ k, (f.coeff k).natDegree ≤ D ∧ ∀ j, ((f.coeff k).coeff j).natAbs ≤ B)
    (hg : ∀ k, (g.coeff k).natDegree ≤ D ∧ ∀ j, ((g.coeff k).coeff j).natAbs ≤ B)
    (i k : Fin (f.natDegree + g.natDegree)) :
    (sylvester f g f.natDegree g.natDegree i k).natDegree ≤ D ∧
      ∀ j, ((sylvester f g f.natDegree g.natDegree i k).coeff j).natAbs ≤ B := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · exact hg _
    · simp
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact hf _
    · simp

/-- Zhang–Xuan v3, §6, p. 22. Eliminate the other variable by the integral
Sylvester determinant, keeping the degree and both absolute coefficient estimates. -/
theorem coordinateResultant {F G : Equation} {P : Fin 2 → ℚ}
    (hF : MvPolynomial.eval₂ (Int.castRingHom ℚ) P F = 0)
    (hG : MvPolynomial.eval₂ (Int.castRingHom ℚ) P G = 0)
    (hp : Prime (MvPolynomial.map (Int.castRingHom Qbar) F))
    (hnd : ¬ MvPolynomial.map (Int.castRingHom Qbar) F ∣
      MvPolynomial.map (Int.castRingHom Qbar) G)
    (hd : G.totalDegree ≤ F.totalDegree)
    (hc : ∀ a, (G.coeff a).natAbs ≤ (F.totalDegree + 1) * 2 ^ denseSize F)
    (i : Fin 2) :
    ∃ R : ℤ[X], R ≠ 0 ∧ aeval (P i) R = 0 ∧ R.natDegree ≤ 2 * F.totalDegree ^ 2 ∧
      ∀ j, (R.coeff j).natAbs ≤ 2 ^ (10 * F.totalDegree * denseSize F) ∧
        (R.coeff j).natAbs ≤ 2 ^ (10 * denseSize F ^ 2) := by
  let e := Equiv.swap i (1 : Fin 2)
  let f := splitVars ℤ e F
  let g := splitVars ℤ e G
  let ι := mapRingHom (Int.castRingHom Qbar)
  have hf : Prime (f.map ι) := by
    rw [splitMap]
    exact (MulEquiv.prime_iff _).mpr hp
  have hg : ¬ f.map ι ∣ g.map ι := by
    rw [splitMap, splitMap]
    intro h
    apply hnd
    simpa using _root_.map_dvd (splitVars Qbar e).symm h
  refine ⟨resultant f g, resultantNeZero hf hg, ?_, ?_⟩
  · have he : e 1 = i := Equiv.swap_apply_right _ _
    rw [← he]
    exact resultantRoot (b := P (e 0)) hf hg
      ((splitEval e P F).trans hF) ((splitEval e P G).trans hG)
  · obtain ⟨hs, hb⟩ := denseBounds F
    have hcf (a) : (F.coeff a).natAbs ≤ (F.totalDegree + 1) * 2 ^ denseSize F :=
      (hb a).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    obtain ⟨hm, hfb⟩ := splitBounds e le_rfl hcf
    obtain ⟨hn, hgb⟩ := splitBounds e hd hc
    have hN : f.natDegree + g.natDegree ≤ 2 * F.totalDegree := by
      rw [two_mul]
      exact Nat.add_le_add hm hn
    have entries := sylvesterBounds hfb hgb
    obtain ⟨hdeg, hcoeff⟩ := detBounds (sylvester f g f.natDegree g.natDegree)
      (fun r k => (entries r k).1) (fun r k => (entries r k).2)
    rw [← mul_assoc (F.totalDegree + 1), ← pow_two] at hcoeff
    obtain ⟨hbudget, hsize⟩ := detBudget hs hN
    refine ⟨hdeg.trans ?_, fun j => ?_⟩
    · rw [pow_two, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hN
    · have hj := (hcoeff j).trans hbudget
      exact ⟨hj, hj.trans hsize⟩

/-- Zhang–Xuan v3, §6, p. 22. Fix a single nonzero partial for both
coordinates and take logarithms of the reduced rational root estimates. -/
theorem singularCoordinateHeight (d : PointOnCurve) (hs : d.Singular) :
    ∀ i : Fin 2, rationalHeight (d.P i) ≤ 10 * (d.size : ℝ) ^ 2 := by
  obtain ⟨k, _, hd, hb, hp, hnd⟩ := partialBounds d.irreducible
  intro i
  obtain ⟨R, hn, hr, _, hc⟩ :=
    coordinateResultant d.onCurve (hs k) hp hnd hd.le hb i
  have hmax : max (d.P i).num.natAbs (d.P i).den ≤ 2 ^ (10 * d.size ^ 2) :=
    rationalRootBound hn (fun j => (hc j).2) hr
  have hpos : 0 < max (d.P i).num.natAbs (d.P i).den :=
    (d.P i).den_pos.trans_le (le_max_right _ _)
  unfold rationalHeight
  calc
    _ ≤ Real.log ((2 : ℝ) ^ (10 * d.size ^ 2)) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmax)
    _ = (10 * (d.size : ℝ) ^ 2) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      rfl
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num))

end SmaleB.Elimination
