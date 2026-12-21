import SmaleB.Paper.Amplification
import SmaleB.Paper.Geometry
import Mathlib.NumberTheory.PrimesCongruentOne

/-! §9, Proposition 9.1. Ordinary jets at the target are evaluated by
(3.5). A separate Witt congruence is imposed on each surviving coefficient.
The three equalities (9.1) precede the two coefficient extractions. -/
noncomputable section
namespace SmaleB.Paper.Term

open MvPolynomial Filter WittJet
open IntegralTargets (rowIndex columnIndex)
open ConeBasis (residuePoly Good)

variable {π : Profile} {a b p : ℕ} (x : Term π a b)
abbrev Vectors (p : ℕ) := Fin x.A.d → x.Ordinary p
abbrev Test (p : ℕ) := Matrix (Fin x.A.d) (Fin x.A.r) (x.Scalar p)
abbrev Tau (p : ℕ) := MvPolynomial (Fin 2) (x.Scalar p)
abbrev BTau (p : ℕ) := MvPolynomial (Fin 2) (x.Tau p)

/-- Send the full cone generators to their Taylor expansions (3.5)
reduced at p. This uses D₀ after D₁ and never assumes commutation. -/
def ordinarySubst (p : ℕ) [Fact p.Prime] : Errors.Ordinary x.M → x.BTau p
  | .inl i => C (MvPolynomial.map C
      (residuePoly p (ConeTaylor.jet x.hv.bounds x.U x.j (x.M.classOf (X i)))))
  | .inr i => X i + (x.M.b i : x.BTau p)

abbrev JetPoly (p : ℕ) := MvPolynomial (Labels π.k) (x.BTau p)

/-- Ordinary expansion before the two independent cutoffs. -/
def expandOrd (p : ℕ) [Fact p.Prime] (F : x.Ordinary p) : x.JetPoly p :=
  let Y := eval₂Hom (C.comp C) (x.ordinarySubst p)
  eval₂Hom (C.comp Y) (fun i : Labels π.k => X i + C (x.z i : x.BTau p)) F

def entryAt (p : ℕ) (G : x.JetPoly p) (j : Fin x.A.d) : x.Scalar p :=
  let δ := x.col j
  ((G.coeff δ.1).coeff δ.2.1).coeff δ.2.2

/-- [v^α w^γ τ^η] of the target expansion. The remaining variable is Witt. -/
def read (p : ℕ) [Fact p.Prime] (F : x.Ordinary p) (j : Fin x.A.d) : x.Scalar p :=
  x.entryAt p (x.expandOrd p F) j

/-- Coordinates for mδ / Ψa on pp. 30–31. The Witt variable is kept
untranslated here, as congruent below performs the translation at z*. -/
def geometric [Fact p.Prime] (g : x.Products p) (δ : Fin x.A.d) : x.JetPoly p :=
  let c := x.atTarget p g.A
  let inc := fun r : ZMod p => (C (C (C (C r))) : x.JetPoly p)
  let m := monomial (x.col δ).1 (monomial (x.col δ).2.1
    (monomial (x.col δ).2.2 (1 : x.Scalar p)))
  -- 1 − Ψa / c equals −Nₐ / c.
  let ratio : x.JetPoly p := 1 + x.expandOrd p g.A * inc (-(c⁻¹))
  m * inc c⁻¹ * ∑ i ∈ Finset.range (⌊x.u p⌋₊ + x.j + 1), ratio ^ i

def SameJet (p : ℕ) (F G : x.JetPoly p) : Prop :=
  ∀ j, congruent x.z (x.u p) (x.entryAt p F j) (x.entryAt p G j)

/-- Representatives in the ordinary pencil coordinates, not all cone
variables. The spanning monomials have joint degree ≤ j₀. -/
def Pencil (p : ℕ) (V : x.Ordinary p) : Prop :=
  ∃ c : Fin x.A.d → x.Scalar p,
    (∀ j, degreeLE (c j) ⌊x.u p⌋₊) ∧
    V = ∑ j, C (C (c j)) * RowCost.column x.M p (x.col j).1 (x.col j).2.1 (x.col j).2.2

/-- Vδ Ψa = mδ in the product of the two truncated rings on p. 30. -/
def Inverse [Fact p.Prime] (g : x.Products p) (V : x.Vectors p) : Prop :=
  ∀ δ, x.Pencil p (V δ) ∧ ∀ j, congruent x.z (x.u p) (x.read p (V δ * g.A) j)
    (if δ = j then 1 else 0)

/-- The third block includes the minus sign from (9.1). Common factors
Y₀^(100T) and Eᵢ^(3J)/Λ^(NT) are factored out in Blocks. -/
def Formula91 [Fact p.Prime] (g : x.Products p) (V : x.Vectors p) (G : x.Test p) : Prop :=
  ∀ δ, RowExpansion.Blocks x.U x.t x.w x.L
    (fun r => G δ ((rowIndex x.U π.k x.t x.w).symm r))
    (V δ * g.A) (V δ * g.B) (fun i => V δ * g.H i)

def Sharp (G : x.Test p) : Prop :=
  ∀ i j, degreeLE (G i j) (2 * x.t * p + ⌊x.u p⌋₊)

open ConeTaylor ConeBasis RowExpansion

/-- A single finite exclusion for all generator jets through the fixed order. -/
private def JetsGood (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ i : x.M.Index, let J := jet x.hv.bounds x.U x.j (x.M.classOf (X i))
    RedPoly J (residuePoly p J)

/-- The excluded denominators depend only on the given table and term. -/
private theorem eventuallyJets :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], x.JetsGood p := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ i : x.M.Index, ∀ [Fact p.Prime],
      let J := jet x.hv.bounds x.U x.j (x.M.classOf (X i))
      RedPoly J (residuePoly p J) := eventually_all.mpr fun _ => eventuallyPoly _
  filter_upwards [h] with p hp
  intro _ i
  exact hp i

/-- Taylor substitution in the cone coordinates alone, before the Witt inclusion. -/
private def coneJet (p : ℕ) [Fact p.Prime] :=
  eval₂Hom C (fun i : x.M.Index => residuePoly p (jet x.hv.bounds x.U x.j (x.M.classOf (X i))))

/-- Ordered coefficients reduce through the fixed cutoff, by convolution on products. -/
private theorem integralJet [Fact p.Prime] (hp : x.JetsGood p) (F : MvPolynomial x.M.Index ℤ)
    (η : Fin 2 →₀ ℕ) (hη : η.degree ≤ x.j) :
    Red (coefficient x.hv.bounds x.U η (x.M.classOf (MvPolynomial.map (Int.castRingHom ℚ) F)))
      ((x.coneJet p (MvPolynomial.map (Int.castRingHom (ZMod p)) F)).coeff η) := by
  induction F using MvPolynomial.induction_on generalizing η with
  | C n =>
    rw [map_C, map_C, coneJet, eval₂Hom_C, coeff_C]
    change Red (coefficient _ _ _ (algebraMap ℚ x.M.R (n : ℚ))) _
    simp only [coefficientScalar, eq_comm (a := η)]
    split
    · exact redInt (p := p) n
    · simpa using redInt (p := p) 0
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (hf η hη).add (hg η hη)
  | mul_X f i hf =>
    simp only [map_mul, map_X, coefficientProduct, coeff_mul]
    apply redSum
    intro uv huv
    have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add] at h
    refine (hf uv.1 (by omega)).mul ?_
    have hi := hp i uv.2
    rw [jetCoeff, ite_eq_left (show uv.2.degree ≤ x.j by omega)] at hi
    simp only [coneJet, eval₂Hom_X']
    exact hi

/-- A rational polynomial with a specified reduction can be expanded on its
original support. In particular this works for every fixed standard lift. -/
private theorem reducedJet [Fact p.Prime] (hp : x.JetsGood p)
    {F : x.M.Poly} {G : MvPolynomial x.M.Index (ZMod p)} (hr : RedPoly F G)
    (η : Fin 2 →₀ ℕ) (hη : η.degree ≤ x.j) :
    Red (coefficient x.hv.bounds x.U η (x.M.classOf F)) ((x.coneJet p G).coeff η) := by
  have he : G = ∑ m ∈ F.support, monomial m (G.coeff m) := by
    refine G.as_sum.trans (Finset.sum_subset (RedVec.eq hr).2 ?_)
    intro m _ hm
    rw [Finsupp.notMem_support_iff.mp hm, map_zero]
  rw [F.as_sum, he, map_sum, map_sum, map_sum, coeff_sum]
  apply redSum
  intro m _
  have hm := x.integralJet hp (monomial m 1) η hη
  simp only [map_monomial, map_one] at hm
  have hc (R : Type) [CommRing R] (r : R) :
      (monomial m r : MvPolynomial x.M.Index R) = C r * monomial m 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hc ℚ, hc (ZMod p), C_mul', map_smul, map_smul, smul_eq_mul, map_mul, coneJet, eval₂Hom_C,
    coeff_C_mul]
  exact (hr m).mul hm

/-- In the target expansion a cone polynomial contributes only Taylor increments. -/
private theorem expandCone [Fact p.Prime] (G : MvPolynomial x.M.Index (ZMod p)) :
    x.expandOrd p (coneMap x.M p π.k G) = C (C (MvPolynomial.map C (x.coneJet p G))) := by
  induction G using MvPolynomial.induction_on with
  | C n => simp [coneMap, includeWitt, expandOrd, coneJet]
  | add f g hf hg =>
    unfold expandOrd at *
    rw [map_add, map_add, hf, hg, map_add, map_add, map_add, map_add]
  | mul_X f i hf =>
    unfold expandOrd at *
    rw [map_mul, map_mul, hf]
    simp [coneMap, ordinarySubst, coneJet]

/-- After extension the ideal is generated by exactly the original cone relations. -/
private theorem extendedSpan (p : ℕ) :
    extendedIdeal x.M p π.k = Ideal.span
      ((fun r => coneMap x.M p π.k (MvPolynomial.map (Int.castRingHom (ZMod p)) r)) ''
        (x.M.relations : Set _)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [extendedIdeal, Errors.coneIdeal, Ideal.map_span, Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    apply Ideal.subset_span
    refine ⟨f, hf, ?_⟩
    change eval₂ ((includeWitt x.M p π.k).comp C) (fun j => C (X (.inl j)))
      (MvPolynomial.map (Int.castRingHom (ZMod p)) f) =
      C (WittDigits.pull x.M p π.k (SixStep.ev (fun j => X (.inl j)) f))
    rw [eval₂_map, RingHom.ext_int (((includeWitt x.M p π.k).comp C).comp
      (Int.castRingHom (ZMod p))) (Int.castRingHom (x.Ordinary p)),
      SixStep.evMap, SixStep.evMap (R := WittDigits.Poly x.M p π.k) (S := x.Ordinary p) C]
    simp only [WittDigits.pull, map_X]
    rfl
  · rintro _ ⟨r, hr, rfl⟩
    exact coneRelation p π.k hr

/-- The τ exponent of every target column lies in the Taylor range. -/
private theorem colBound (j : Fin x.A.d) :
    (x.col j).1.degree + (x.col j).2.1.degree + (x.col j).2.2.degree ≤ x.j :=
  memColumns.mp (columnIndex π.k x.t j).property

/-- (3.5) kills the cone equations even with arbitrary polynomial multipliers,
since a retained convolution uses only retained Taylor coefficients. -/
private theorem readIdealZero [Fact p.Prime] (hp : x.JetsGood p) {F : x.Ordinary p}
    (hF : F ∈ extendedIdeal x.M p π.k) (j : Fin x.A.d) : x.read p F j = 0 := by
  rw [x.extendedSpan, Ideal.span] at hF
  suffices ∀ A, x.read p (A * F) j = 0 by simpa using this 1
  induction hF using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, hr, rfl⟩ := hf
    have hz : x.M.classOf (MvPolynomial.map (Int.castRingHom ℚ) r) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r, hr, rfl⟩)
    intro A
    have hmul (P Q : x.Ordinary p) :
        x.expandOrd p (P * Q) = x.expandOrd p P * x.expandOrd p Q := map_mul _ _ _
    rw [read, hmul, expandCone, entryAt]
    rw [mul_comm (x.expandOrd p A), coeff_C_mul, coeff_C_mul, coeff_mul]
    apply Finset.sum_eq_zero
    intro uv huv
    have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp huv)
    rw [map_add] at h
    have hj := x.colBound j
    have hred := (x.integralJet hp r uv.1 (by omega)).2
    rw [hz, map_zero, Rat.cast_zero] at hred
    rw [coeff_map, ← hred, map_zero, zero_mul]
  | zero => simp [read, entryAt, expandOrd]
  | add f g _ _ hf hg =>
    intro A
    rw [mul_add]
    simpa only [read, entryAt, expandOrd, map_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf A, hg A, zero_add] using congrArg₂ (· + ·) (hf A) (hg A)
  | smul c f _ hf =>
    intro A
    rw [smul_eq_mul, ← mul_assoc]
    exact hf _

/-- Expansion preserves products, prior to either truncation. -/
private theorem expandMul [Fact p.Prime] (P Q : x.Ordinary p) :
    x.expandOrd p (P * Q) = x.expandOrd p P * x.expandOrd p Q := map_mul _ _ _

/-- Taking one ordinary coefficient is linear over the untranslated Witt ring. -/
private theorem readScalar [Fact p.Prime] (c : x.Scalar p) (F : x.Ordinary p) (j : Fin x.A.d) :
    x.read p (includeWitt x.M p π.k c * F) j = c * x.read p F j := by
  simp only [read, entryAt, expandOrd, includeWitt, RingHom.comp_apply, map_mul,
    eval₂Hom_C, coeff_C_mul]

/-- Ordinary coefficient extraction commutes with finite row sums. -/
private theorem readSum [Fact p.Prime] {ι : Type} (s : Finset ι) (f : ι → x.Ordinary p)
    (j : Fin x.A.d) :
    x.read p (∑ i ∈ s, f i) j = ∑ i ∈ s, x.read p (f i) j := by
  simp only [read, entryAt, expandOrd, map_sum, coeff_sum]

/-- The label and b monomials expand by the same integral shifts as in §7. -/
private theorem expandOutside [Fact p.Prime] (I : Labels π.k →₀ ℕ) (B : Fin 2 →₀ ℕ) :
    x.expandOrd p (outside x.M p I B) =
      MvPolynomial.map (Int.castRingHom (x.BTau p)) (ResponseLift.shift x.z (monomial I 1)) *
      C (MvPolynomial.map (Int.castRingHom (x.Tau p)) (ResponseLift.shift x.M.b (monomial B 1))) := by
  simp only [outside, expandOrd, ResponseLift.shift, map_mul, eval₂Hom_C, RingHom.comp_apply,
    map_pow, eval₂Hom_X', ordinarySubst, monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype B (fun i n => (X i : MvPolynomial (Fin 2) ℤ) ^ n) (by simp),
    Fin.prod_univ_two]
  simp only [Finsupp.prod, map_prod, map_pow, eval₂Hom_X', bind₁_X_right, map_add,
    map_C, map_X, Int.coe_castRingHom, map_intCast]
  simp only [add_comm (X _), ← map_add]

/-- (7.2) on an arbitrary cone lift. The two integer translation kernels multiply
the reduced Taylor coefficient, with no Witt translation in this calculation. -/
private theorem readOutside [Fact p.Prime] (I : Labels π.k →₀ ℕ) (B : Fin 2 →₀ ℕ)
    (G : MvPolynomial x.M.Index (ZMod p)) (j : Fin x.A.d) :
    x.read p (outside x.M p I B * coneMap x.M p π.k G) j =
      C ((ResponseLift.kernel x.z I (x.col j).1 : ZMod p) *
        (ResponseLift.kernel x.M.b B (x.col j).2.1 : ZMod p) *
        (x.coneJet p G).coeff (x.col j).2.2) := by
  rw [read, expandMul, expandOutside, expandCone, entryAt]
  rw [mul_assoc, mul_comm _ (C _ * C _), ← map_mul, coeff_C_mul, coeff_map]
  simp only [eq_intCast, ResponseLift.kernel, map_mul, map_intCast]
  have ic {R σ : Type} [CommRing R] (n : ℤ) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
      ((n : MvPolynomial σ R) * P).coeff m = (n : R) * P.coeff m := by
    rw [← map_intCast (C : R →+* MvPolynomial σ R), coeff_C_mul]
  rw [mul_comm _ (C _), mul_comm (_ * _) _, ic, coeff_C_mul, coeff_map, Int.coe_castRingHom, ic,
    mul_comm (MvPolynomial.map C _), ic, coeff_map, mul_assoc]

/-- Joint reduction of the two ordinary kernels and the Taylor coefficient. -/
private theorem readReduced [Fact p.Prime] (hp : x.JetsGood p)
    (I : Labels π.k →₀ ℕ) (B : Fin 2 →₀ ℕ)
    {F : x.M.Poly} {G : MvPolynomial x.M.Index (ZMod p)} (hr : RedPoly F G)
    (j : Fin x.A.d) :
    ∃ z : ZMod p, Red (ordinary x.z x.M.b I B (columnIndex π.k x.t j) *
      coefficient x.hv.bounds x.U (x.col j).2.2 (x.M.classOf F)) z ∧
      x.read p (outside x.M p I B * coneMap x.M p π.k G) j = C z := by
  have hj := x.colBound j
  exact ⟨_, ((redInt (p := p) _).mul (redInt _)).mul
    (x.reducedJet hp hr (x.col j).2.2 (by omega)), x.readOutside I B G j⟩

/-- (7.2), p. 26. Reduce the exact scaled integer identity on a first-list row. -/
private theorem readFirst [Fact p.Prime] (hp : x.JetsGood p) (hg : Good x.hu p)
    (s : ↥(costKeys x.U π.k (9997 * x.t))) (j : Fin x.A.d) :
    x.read p (includeWitt x.M p π.k (C (x.L : ZMod p)) * term x.U p s.val) j =
      C (x.A.S₁ ((rowIndex x.U π.k x.t x.w).symm (.inl s)) j : ZMod p) := by
  rw [readScalar]
  obtain ⟨z, hz, he⟩ := x.readReduced hp s.val.1 s.val.2.1 (standardRed hg.1 s.val.2.2) j
  rw [term, he, ← map_mul]
  have h := (IntegralTargets.targetEntries x.hv.bounds x.hu x.z x.t x.w
    ((rowIndex x.U π.k x.t x.w).symm (.inl s)) j).1
  rw [Equiv.apply_symm_apply] at h
  simp only [first, Matrix.of_apply, rowEntry, one_mul] at h
  rw [classStandard] at hz
  have hL : Red (x.L : ℚ) (x.L : ZMod p) := by simpa using redInt (p := p) (x.L : ℤ)
  have hc := (hL.mul hz).2
  rw [← h] at hc
  simpa only [Rat.cast_intCast] using congrArg (C : ZMod p →+* x.Scalar p) hc.symm

section Jets
open TargetJet

/-- The constant in all four groups of increments, including translated Witt slots. -/
private def origin (p : ℕ) : x.JetPoly p →+* ZMod p :=
  (constantCoeff.comp (bind₁ (translateVar p x.z)).toRingHom).comp
    (constantCoeff.comp (constantCoeff.comp constantCoeff))

/-- §9, p. 30. The Taylor constant of a full generator is its given lift at the target. -/
private theorem originExpand [Fact p.Prime] (hp : x.JetsGood p) (F : x.Ordinary p) :
    x.origin p (x.expandOrd p F) = x.atTarget p F := by
  have h (i : x.M.Index) :
      constantCoeff (residuePoly p (jet x.hv.bounds x.U x.j (x.M.classOf (X i)))) =
        (x.M.Y i : ZMod p) := by
    have hi := (hp i 0).2
    rw [jetCoeff, ite_eq_left (by simp), coefficientFormula] at hi
    simpa [constantCoeff_eq, atClass] using hi.symm
  have hy : (constantCoeff.comp (bind₁ (translateVar p x.z)).toRingHom).comp
      ((constantCoeff.comp constantCoeff).comp
        (eval₂Hom (C.comp C) (x.ordinarySubst p))) = WittDigits.value x.M p x.z := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [WittDigits.value]
    · rintro (i|i)
      · simp [ordinarySubst, WittDigits.value, h]
      · simp [ordinarySubst, WittDigits.value]
  let Y := eval₂Hom (C.comp C) (x.ordinarySubst p)
  suffices (x.origin p).comp (eval₂Hom (C.comp Y)
      (fun i : Labels π.k => X i + C (x.z i : x.BTau p))) = x.atTarget p by
    exact DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [origin, atTarget, RingHom.comp_apply, eval₂Hom_C, constantCoeff_C]
    exact DFunLike.congr_fun hy c
  · intro i
    simp [origin, atTarget]

/-- The Witt coefficient at an arbitrary triple, after translation. -/
private def piece (F : x.JetPoly p) (I : Labels π.k →₀ ℕ) (B η : Fin 2 →₀ ℕ) :=
  bind₁ (translateVar p x.z) (((F.coeff I).coeff B).coeff η)

/-- A surviving product term splits along all four antidiagonals. -/
private theorem pieceMul {F G : x.JetPoly p} {I : Labels π.k →₀ ℕ} {B η : Fin 2 →₀ ℕ}
    {e : Labels π.k × Fin 2 →₀ ℕ} (he : e ∈ (x.piece (F * G) I B η).support) :
    ∃ i i' b b' d d' r s, r ∈ (x.piece F i b d).support ∧ s ∈ (x.piece G i' b' d').support ∧
      i + i' = I ∧ b + b' = B ∧ d + d' = η ∧ r + s = e := by
  unfold piece at he
  rw [coeff_mul, coeff_sum, coeff_sum, map_sum] at he
  obtain ⟨⟨i,i'⟩, hi, he⟩ := Finset.mem_biUnion.mp (support_sum he)
  dsimp only at he
  rw [coeff_mul, coeff_sum, map_sum] at he
  obtain ⟨⟨b,b'⟩, hb, he⟩ := Finset.mem_biUnion.mp (support_sum he)
  dsimp only at he
  rw [coeff_mul, map_sum] at he
  obtain ⟨⟨d,d'⟩, hd, he⟩ := Finset.mem_biUnion.mp (support_sum he)
  dsimp only at he
  rw [map_mul] at he
  obtain ⟨r,hr,s,hs,hrs⟩ := Finset.mem_add.mp (support_mul _ _ he)
  exact ⟨_,_,_,_,_,_,_,_,hr,hs, Finset.mem_antidiagonal.mp hi,
    Finset.mem_antidiagonal.mp hb, Finset.mem_antidiagonal.mp hd, hrs⟩

/-- Every factor with zero joint constant raises ordinary degree plus weight by one. -/
private theorem piecePower [Fact p.Prime] {R : x.JetPoly p} (h : x.origin p R = 0)
    (m : x.JetPoly p) (n : ℕ) (I : Labels π.k →₀ ℕ) (B η : Fin 2 →₀ ℕ)
    (e : Labels π.k × Fin 2 →₀ ℕ) (he : e ∈ (x.piece (m * R ^ n) I B η).support) :
    n ≤ I.degree + B.degree + η.degree + weight p e := by
  induction n generalizing I B η e with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [pow_succ, ← mul_assoc] at he
    obtain ⟨i,i',b,b',d,d',r,s,hr,hs,rfl,rfl,rfl,rfl⟩ := x.pieceMul he
    have hn := ih i b d r hr
    rw [map_add, map_add, map_add, weightAdd]
    by_cases hx : i'.degree + b'.degree + d'.degree = 0
    · simp only [Nat.add_eq_zero_iff, Finsupp.degree_eq_zero_iff] at hx
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
      have h0 : constantCoeff (x.piece R 0 0 0) = 0 := by
        simp only [origin, RingHom.comp_apply, constantCoeff_eq] at h
        exact h
      have := orderOne (Fact.out : p.Prime) h0 s hs
      omega
    · omega

/-- Only the column indexed by the same exponent triple reads one. -/
private theorem readUnit (p : ℕ) (δ j : Fin x.A.d) :
    x.entryAt p (monomial (x.col δ).1 (monomial (x.col δ).2.1
      (monomial (x.col δ).2.2 1))) j = if δ = j then 1 else 0 := by
  by_cases h : δ = j
  · subst δ
    simp [entryAt]
  rw [ite_eq_right h, entryAt, coeff_monomial]
  split
  · rw [coeff_monomial]
    split
    · rw [coeff_monomial, ite_eq_right]
      intro hh
      apply h
      apply (columnIndex π.k x.t).injective
      exact Subtype.ext (Prod.ext (by assumption) (Prod.ext (by assumption) hh))
    · simp
  · simp

/-- Each increment has strictly positive weight or ordinary degree.
Consequently Nₐ^(floor(u)+j₀+1) vanishes in the product quotient. -/
theorem geometricIdentity :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : x.Products p, x.Separated g →
      ∀ δ j, congruent x.z (x.u p)
        (x.entryAt p (x.geometric g δ * x.expandOrd p g.A) j) (if δ = j then 1 else 0) := by
  -- Zhang–Xuan §9, pp. 30–31. Only the fixed generator jets need reduction.
  filter_upwards [x.eventuallyJets] with p hp
  intro _ g hs δ j
  let _ : CommRing (x.BTau p) := inferInstance
  let _ : CommRing (x.JetPoly p) := inferInstance
  let c := x.atTarget p g.A
  let inc : ZMod p →+* x.JetPoly p := C.comp (C.comp (C.comp C))
  let m : x.JetPoly p := monomial (x.col δ).1 (monomial (x.col δ).2.1
    (monomial (x.col δ).2.2 1))
  let A := x.expandOrd p g.A
  let R := 1 + A * inc (-(c⁻¹))
  let n := ⌊x.u p⌋₊ + x.j + 1
  have hr : x.origin p R = 0 := by
    have hc : c ≠ 0 := hs.nonzero
    have he (z : ZMod p) : x.origin p (inc z) = z := by simp [origin, inc]
    rw [show R = 1 + A * inc (-(c⁻¹)) from rfl, map_add, map_one, map_mul, he,
      show x.origin p A = c from x.originExpand hp _, mul_neg, mul_inv_cancel₀ hc,
      add_neg_cancel]
  have prod : x.geometric g δ * A = m - m * R ^ n := by
    have ht : inc c⁻¹ * A = 1 - R := by
      unfold R
      rw [map_neg]
      ring
    change m * inc c⁻¹ * (∑ i ∈ Finset.range n, R ^ i) * A = _
    rw [mul_assoc m, mul_assoc m, mul_comm (inc _), mul_assoc _ (inc _), ht,
      geom_sum_mul_neg, mul_sub, mul_one]
  change congruent _ _ (x.entryAt p (x.geometric g δ * A) j) _
  rw [prod, ← x.readUnit p δ j]
  intro e he
  have hz : (x.piece (m * R ^ n) (x.col j).1 (x.col j).2.1 (x.col j).2.2).coeff e = 0 := by
    by_contra hn
    have hi := x.piecePower hr m n _ _ _ e (mem_support_iff.mpr hn)
    have hj := x.colBound j
    have hw : weight p e ≤ ⌊x.u p⌋₊ := Nat.le_floor he
    unfold n at hi
    omega
  change (bind₁ _ (x.entryAt p (m - m * R ^ n) j - x.entryAt p m j)).coeff e = 0
  simp only [entryAt, coeff_sub, sub_right_comm _ _ ((m.coeff _).coeff _ |>.coeff _),
    sub_self, zero_sub, map_neg, coeff_neg, neg_eq_zero]
  exact hz

end Jets

open TargetJet

/-- A retained triple has a column number, even when the triple came from convolution. -/
private theorem colSurj (i : Labels π.k →₀ ℕ) (b d : Fin 2 →₀ ℕ)
    (h : i.degree + b.degree + d.degree ≤ x.j) : ∃ j, x.col j = (i,b,d) := by
  obtain ⟨j, hj⟩ := (columnIndex π.k x.t).surjective ⟨(i,b,d), memColumns.mpr h⟩
  exact ⟨j, congrArg Subtype.val hj⟩

/-- In a convolution, a retained term can only use a retained term from each
factor. This works separately for the Witt and ordinary cutoffs. -/
private theorem sameMul {F G : x.JetPoly p} (h : x.SameJet p F G) (A : x.JetPoly p) :
    x.SameJet p (F * A) (G * A) := by
  let _ : CommRing (x.BTau p) := inferInstance
  let _ : CommRing (x.JetPoly p) := inferInstance
  intro j e he
  have hsub (P Q : x.JetPoly p) : x.entryAt p P j - x.entryAt p Q j =
      x.entryAt p (P - Q) j := by simp only [entryAt, coeff_sub]
  rw [hsub, ← sub_mul]
  by_contra hn
  change (x.piece ((F-G)*A) (x.col j).1 (x.col j).2.1 (x.col j).2.2).coeff e ≠ 0 at hn
  obtain ⟨i,i',b,b',d,d',r,s,hr,_,hi,hb,hd,rfl⟩ := x.pieceMul (mem_support_iff.mpr hn)
  have hj := x.colBound j
  rw [← hi, ← hb, ← hd, map_add, map_add, map_add] at hj
  obtain ⟨l, hl⟩ := x.colSurj i b d (by omega)
  rw [weightAdd, Nat.cast_add] at he
  have hz := h l r (by exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) he)
  simp only [entryAt, hl, ← coeff_sub] at hz
  exact mem_support_iff.mp hr hz

/-- Read the pencil columns via their integral projection polynomials. -/
private theorem readPencil [Fact p.Prime] (hp : x.JetsGood p) (i j : Fin x.A.d) :
    ∃ z : ZMod p, Red (pencilEntry x.hv.bounds x.U 1 x.z x.M.b
      (columnIndex π.k x.t i) (columnIndex π.k x.t j)) z ∧
    x.read p (RowCost.column x.M p (x.col i).1 (x.col i).2.1 (x.col i).2.2) j = C z := by
  let η := (x.col i).2.2
  let P := pencilForm x.M 0 ^ η 0 * pencilForm x.M 1 ^ η 1
  obtain ⟨z,hz,he⟩ := x.readReduced hp (x.col i).1 (x.col i).2.1 (redPolyInt P) j
  have hc : x.M.classOf (MvPolynomial.map (Int.castRingHom ℚ) P) =
      x.M.pencil 0 ^ η 0 * x.M.pencil 1 ^ η 1 := by
    simp only [P, Model.pencil, pencilForm, Model.project, map_mul, map_pow, map_sum,
      map_intCast, map_X]
  rw [hc] at hz
  refine ⟨z, by rw [pencilEntry, one_mul]; exact hz, ?_⟩
  refine Eq.trans (congrArg (fun F => x.read p F j) ?_) he
  simp only [P, η, pencilForm, Model.project, map_mul, map_pow, map_sum, map_intCast,
    map_X, coneMap, eval₂Hom_X', outside, RowCost.column, mul_assoc]
  rfl

/-- §9, p. 31. Use the square pencil matrix from §7 with prefactor one.
Its rank proof already performs the degree-by-degree lifting of (3.5).
Fix its rational inverse before excluding any primes. -/
private theorem pencilLeft :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ L : Fin x.A.d → Fin x.A.d → ZMod p,
      ∀ i j, (∑ l, C (L i l) *
        x.read p (RowCost.column x.M p (x.col l).1 (x.col l).2.1 (x.col l).2.2) j) =
          if i = j then 1 else 0 := by
  let e := columnIndex π.k x.t
  let A : Matrix ↥(columns π.k x.j) ↥(columns π.k x.j) ℚ :=
    Matrix.of (pencilEntry x.hv.bounds x.U 1 x.z x.M.b)
  have hA : LinearIndependent ℚ A.col :=
    pencilRank x.hv.bounds x.hu (g := 1) (by simp) x.z x.M.b x.j
  have hinv := Matrix.nonsing_inv_mul A
    ((Matrix.isUnit_iff_isUnit_det A).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hA))
  have hL : ∀ᶠ p : ℕ in atTop, ∀ i l : Fin x.A.d, ∀ [Fact p.Prime],
      Red (A⁻¹ (e i) (e l)) (A⁻¹ (e i) (e l) : ZMod p) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventuallyRed _
  filter_upwards [x.eventuallyJets, hL] with p hp hl
  intro _
  refine ⟨fun i l => (A⁻¹ (e i) (e l) : ZMod p), ?_⟩
  intro i j
  choose z hz he using fun l => x.readPencil hp l j
  have hr : Red (∑ l, A⁻¹ (e i) (e l) * A (e l) (e j))
      (∑ l, (A⁻¹ (e i) (e l) : ZMod p) * z l) :=
    redSum fun l _ => (hl i l).mul (hz l)
  rw [e.sum_comp (fun l => A⁻¹ (e i) l * A l (e j)), ← Matrix.mul_apply, hinv,
    Matrix.one_apply] at hr
  simp only [show e i = e j ↔ i = j from e.injective.eq_iff] at hr
  have h := congrArg (C : ZMod p →+* x.Scalar p) hr.2.symm
  simp only [he]
  by_cases hij : i = j <;> simp only [hij, map_sum, map_mul, Rat.cast_zero, Rat.cast_one,
    map_zero, map_one, ↓reduceIte] at h ⊢ <;> exact h

/-- Lift the displayed finite sum using inverse Witt translation and the
ordinary pencil surjection. The representative has the two separate bounds. -/
theorem liftGeometric (ht : TaylorFacts x.hv x.U x.hu) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : x.Products p, x.Separated g →
      ∀ δ, ∃ V, x.Pencil p V ∧ x.SameJet p (x.expandOrd p V) (x.geometric g δ) ∧
        x.SameJet p (x.expandOrd p (V * g.A)) (x.geometric g δ * x.expandOrd p g.A) := by
  -- Zhang–Xuan §9, p. 31. The fixed rational pencil matrix is already
  -- invertible by (3.5) via pencilRank, which derives the Taylor facts it
  -- uses directly from x.hu. The bundled version is redundant here.
  let _ := ht
  filter_upwards [x.pencilLeft] with p hp
  intro _ g _ δ
  obtain ⟨L,hL⟩ := hp
  let F := x.geometric g δ
  let h := ⌊x.u p⌋₊
  choose B hd he using fun i => liftJet x.z
    (bind₁ (translateVar p x.z) (x.entryAt p F i)) h
  let c : Fin x.A.d → x.Scalar p := fun l => ∑ i, B i * C (L i l)
  let P := fun l => RowCost.column x.M p (x.col l).1 (x.col l).2.1 (x.col l).2.2
  let V := ∑ l, includeWitt x.M p π.k (c l) * P l
  have hv : x.Pencil p V := by
    refine ⟨c, fun l => degreeSum fun i _ => ?_, rfl⟩
    exact degreeMul (hd i) (degreeConst (L i l))
  have hr (j : Fin x.A.d) : x.read p V j = B j := by
    unfold V
    rw [readSum]
    simp only [readScalar, c, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, P, hL, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hs : x.SameJet p (x.expandOrd p V) F := by
    intro j
    change congruent _ _ (x.read p V j) _
    rw [hr, jetCriterion (show 0 ≤ x.u p by unfold u; positivity), map_sub]
    exact he j
  exact ⟨V, hv, hs, by rw [expandMul]; exact x.sameMul hs _⟩

theorem productInverse (ht : TaylorFacts x.hv x.U x.hu) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ g : x.Products p, x.Separated g →
      ∃ V, x.Inverse g V := by
  filter_upwards [x.geometricIdentity, x.liftGeometric ht] with p hi hl
  intro hp g hs
  choose V hv _ hm using hl g hs
  refine ⟨V, fun δ => ⟨hv δ, ?_⟩⟩
  intro j e he
  have h₁ := hm δ j e he
  have h₂ := hi g hs δ j e he
  unfold read
  simp only [map_sub, coeff_sub, sub_eq_zero] at h₁ h₂ ⊢
  exact h₁.trans h₂

section Lists
open RowCost JetSeparation RowExpansion

/-- §9, (9.1). Cancel in the polynomial domain before passing to the cone
quotient. The unit test on Λ detects the first projection when T is positive. -/
private theorem secondBounds [Fact p.Prime] {g : x.Products p} (hs : x.Separated g) :
    Bounds x.cap x.cap (2 * x.t * p) g.B := by
  have hn : x.factor p ≠ 0 := by
    by_cases ht : x.t = 0
    · simp [factor, secondFactor, ht]
    have hN : 0 < x.N * x.t := Nat.mul_pos (by unfold N; positivity) (Nat.pos_of_ne_zero ht)
    have h := hs.denUnit
    unfold den denominator at h
    rw [SixStep.substEq, LocalChart.lambda, map_mul, SixStep.substY, map_mul, map_mul] at h
    have hy : WittDigits.pull x.M p π.k (Errors.coneCoord x.M p 0) =
        x.M.project (fun j => (X (.inl j) : WittDigits.Poly x.M p π.k)) 0 := by
      simp [WittDigits.pull, Errors.coneCoord, Model.project]
    rw [hy] at h
    apply pow_ne_zero
    intro he
    exact h (by rw [he, zero_mul, zero_pow hN.ne', map_zero])
  obtain ⟨Q, hQ, hb⟩ := hs.second.quotient (dvd_mul_right (x.factor p) g.B)
  rw [mul_left_cancel₀ hn hQ]
  have h : x.t * x.Lbig + 100 * x.t ≤ x.cap := by
    unfold cap
    rw [Nat.mul_add, Nat.mul_add, mul_comm 100]
    omega
  exact hb.mono (by omega) h le_rfl

/-- The two outer constant maps add no ordinary exponents to a Witt coefficient. -/
private theorem pencilBound {V : x.Ordinary p} (hv : x.Pencil p V) :
    Joint x.j ⌊x.u p⌋₊ V := by
  obtain ⟨c, hc, rfl⟩ := hv
  apply jointSum
  intro i _
  have hw : Joint 0 ⌊x.u p⌋₊ (C (C (c i)) : x.Ordinary p) := by
    intro I m e he
    unfold Occurs at he
    rw [coeff_C] at he
    split at he
    · rw [coeff_C] at he
      split at he
      · subst I m
        exact ⟨by simp, hc i e (mem_support_iff.mpr he)⟩
      · simp at he
    · simp at he
  have hj := memColumns.mp (columnIndex π.k x.t i).property
  exact (hw.mul (columnBound x.M p hj)).mono (zero_add _).le (add_zero _).le

/-- Lemma 7.1 charges ordinary cost only, even with nonconstant Witt coefficients. -/
private theorem pencilCost {V F : x.Ordinary p} {n n' : ℕ}
    (hv : Joint x.j ⌊x.u p⌋₊ V) (hf : Fits n F) (hn : n + 11000 * x.j ≤ n') :
    Fits n' (V * F) := by
  have hk : 1 ≤ π.k := (by decide : 1 ≤ 10^8).trans π.klarge.le
  intro I m e he
  obtain ⟨i, i', u, v, r, s, h₁, h₂, rfl, rfl, rfl⟩ := occursMul he
  have hu := (scaledSpec hk i u).2.2.trans (Nat.mul_le_mul_left _ (hv i u r h₁).1)
  rw [scaledAdd, Nat.mul_add 100]
  calc
    _ ≤ 100 * (110 * π.k * x.j) + π.k * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hu) (hf i' v s h₂)
    _ = π.k * (n + 11000 * x.j) := by ring
    _ ≤ _ := Nat.mul_le_mul_left π.k hn

/-- (9.1), p. 31. Collect all eight numerators at a common, independent weight.
The factored powers can then be restored without dividing in the cone quotient. -/
private theorem weightedEntries [Fact p.Prime] (hg : Good x.hu p)
    (hl : (x.L : ZMod p) ≠ 0) {F G : x.Ordinary p} {H : Fin 6 → x.Ordinary p} {w : ℕ}
    (hf : Fits (9997 * x.t) F) (hg' : Fits (22000 * x.t) G)
    (hF : Joint (x.w * x.t) w F) (hG : Joint (x.w * x.t) w G)
    (hH : ∀ i, Joint (x.w * x.t) w (H i)) :
    let a := entry hg x.t x.w x.L F G H
    Blocks x.U x.t x.w x.L a F G H ∧ ∀ r, degreeLE (a r) w := by
  intro a
  have hk : 1 ≤ π.k := (by decide : 1 ≤ 10^8).trans π.klarge.le
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine (blockEq hg hl 1 (costSupport hg x.hv.bounds hk hf)).trans ?_
    rw [map_one, map_one, one_mul]
  · refine (blockEq hg hl 1 (costSupport hg x.hv.bounds hk hg')).trans ?_
    rw [map_one, map_one, one_mul]
  · intro i
    refine (blockEq hg hl (-1) (jointSupport hg x.hv.bounds hk (hH i)).1).trans ?_
    rw [map_neg C, map_one, map_neg (includeWitt x.M p π.k), map_one]
    exact congrArg (quotient x.M p π.k) (by ring)
  · rintro (r | r | ⟨i, r⟩)
    · exact normalizedDegree hg x.hv.bounds hk hF x.L 1 r.val
    · exact normalizedDegree hg x.hv.bounds hk hG x.L 1 r.val
    · exact normalizedDegree hg x.hv.bounds hk (hH i) x.L (-1) r.val

/-- Expand the same Vδ in all three lists by Lemma 7.1. -/
theorem formula91 [Fact p.Prime] (hg : Good x.hu p) (hl : (x.L : ZMod p) ≠ 0)
    {g : x.Products p} (hs : x.Separated g) (hc : x.Costs g)
    {V : x.Vectors p} (hi : x.Inverse g V) :
    ∃ G : x.Test p, x.Sharp G ∧ x.Formula91 g V G := by
  -- Zhang–Xuan §9, (9.1), p. 31. Work on the numerators so each of
  -- the six error powers can be restored with its own coefficient.
  -- This only needs the forward implication to the localized identity.
  let row := fun δ => entry hg x.t x.w x.L (V δ * g.A) (V δ * g.B)
    (fun i => V δ * g.H i)
  have hrow (δ : Fin x.A.d) :
      Blocks x.U x.t x.w x.L (row δ) (V δ * g.A) (V δ * g.B) (fun i => V δ * g.H i) ∧
      ∀ r, degreeLE (row δ r) (2 * x.t * p + ⌊x.u p⌋₊) := by
    have hv := x.pencilBound (hi δ).1
    have joint {F : x.Ordinary p} (hF : Bounds x.cap x.cap (2 * x.t * p) F) :
        Joint (x.w * x.t) (2 * x.t * p + ⌊x.u p⌋₊) (V δ * F) := by
      apply (hv.mul (jointOfBounds hF)).mono
      · rw [show x.w * x.t = x.t + 2 * x.cap by
          change RowCost.width x.Lbig π.k * x.t = _
          unfold RowCost.width cap
          ring]
        unfold j
        omega
      · exact (add_comm _ _).le
    have hj : 11000 * x.j ≤ x.t := by unfold j; omega
    have ha : x.t * x.Lbig ≤ x.cap := Nat.mul_le_mul_left _ (by omega)
    exact x.weightedEntries hg hl (x.pencilCost hv hc.1 (by omega))
      (x.pencilCost hv hc.2 (by omega)) (joint (hs.first.mono ha ha le_rfl))
      (joint (x.secondBounds hs)) (fun i => joint (hs.quotient i))
  let r := rowIndex x.U π.k x.t x.w
  refine ⟨Matrix.of fun δ ν => row δ (r ν), fun δ ν => (hrow δ).2 (r ν), ?_⟩
  intro δ
  change Blocks _ _ _ _ (fun i => row δ (r (r.symm i))) _ _ _
  simp only [Equiv.apply_symm_apply]
  exact (hrow δ).1

end Lists

/-- (7.2) and (9.1) identify target columns with coefficient extraction
on the first block. Reduction at p is needed only for the fixed data. -/
theorem targetRead :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ (g : x.Products p) (V : x.Vectors p)
      (G : x.Test p), x.Formula91 g V G → ∀ δ j,
        (∑ ν, G δ ν * C (x.A.S₁ ν j : ZMod p)) = x.read p (V δ * g.A) j := by
  -- Zhang–Xuan §9, p. 31. Read the first block modulo the cone relations.
  filter_upwards [x.eventuallyJets, eventuallyGood x.hu] with p hp hg
  intro _ g V G hf δ j
  let r := rowIndex x.U π.k x.t x.w
  have hb := (hf δ).1
  have hz := x.readIdealZero hp (Ideal.Quotient.eq.mp hb) j
  have sub (F H : x.Ordinary p) (he : x.read p (F - H) j = 0) :
      x.read p F j = x.read p H j := by
    have add (A B : x.Ordinary p) : x.read p (A+B) j = x.read p A j + x.read p B j := by
      simp only [read, entryAt, expandOrd, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [← sub_add_cancel F H, add, he, zero_add]
  refine Eq.trans ?_ (sub _ _ hz)
  refine (r.symm.sum_comp (fun ν => G δ ν * C (x.A.S₁ ν j : ZMod p))).symm.trans ?_
  rw [Fintype.sum_sum_type, block, readSum]
  have hzero (s) : x.A.S₁ (r.symm (.inr s)) j = 0 := by
    have h := (IntegralTargets.targetEntries x.hv.bounds x.hu x.z x.t x.w
      (r.symm (.inr s)) j).1
    simpa [r, first] using h
  simp only [hzero, Int.cast_zero, map_zero, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, readScalar, x.readFirst hp hg s]

section Auxiliary

-- Ring operations pass through three polynomial rings over the cone quotient.
set_option maxRecDepth 4096

/-- A partial reduction between rings. Uniqueness allows transfer of an
equality without a ring homomorphism from the whole rational algebra. -/
private structure Reduction (R S : Type) [CommRing R] [CommRing S] where
  rel : R → S → Prop
  integer : ∀ n : ℤ, rel n n
  add : ∀ {u v y z}, rel u y → rel v z → rel (u+v) (y+z)
  mul : ∀ {u v y z}, rel u y → rel v z → rel (u*v) (y*z)
  unique : ∀ {u y z}, rel u y → rel u z → y = z

namespace Reduction
variable {R S : Type} [CommRing R] [CommRing S] (r : Reduction R S)

/-- Zero reduces to zero. -/
private theorem zero : r.rel 0 0 := by simpa using r.integer 0

/-- Natural-number scales reduce without exceptional primes. -/
private theorem nat (n : ℕ) : r.rel n n := by simpa using r.integer n

/-- Subtract by multiplying by the integer minus one. -/
private theorem sub {u v y z} (h : r.rel u y) (g : r.rel v z) :
    r.rel (u-v) (y-z) := by
  simpa [sub_eq_add_neg] using r.add h (r.mul (r.integer (-1)) g)

/-- Compatibility with arbitrary powers. -/
private theorem pow {u y} (h : r.rel u y) (n : ℕ) : r.rel (u^n) (y^n) := by
  induction n with
  | zero => simpa using r.integer 1
  | succ n ih => rw [pow_succ, pow_succ]; exact r.mul ih h

/-- Reduce finite combinations over the original common index set. -/
private theorem sum {ι : Type} {s : Finset ι} {f : ι → R} {g : ι → S}
    (h : ∀ i ∈ s, r.rel (f i) (g i)) : r.rel (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact r.add (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Apply an integral polynomial to related inputs, including the chart minor. -/
private theorem ev {σ : Type} {f : σ → R} {g : σ → S} (h : ∀ i, r.rel (f i) (g i))
    (P : MvPolynomial σ ℤ) : r.rel (SixStep.ev f P) (SixStep.ev g P) := by
  change r.rel (eval₂Hom (Int.castRingHom R) f P) (eval₂Hom (Int.castRingHom S) g P)
  induction P using MvPolynomial.induction_on with
  | C n => rw [eval₂Hom_C, eval₂Hom_C]; exact r.integer n
  | add _ _ ih jh => rw [map_add, map_add]; exact r.add ih jh
  | mul_X _ i ih =>
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X']
    exact r.mul ih (h i)

/-- Coefficientwise reduction survives adjoining a block of variables. -/
private def poly (σ : Type) : Reduction (MvPolynomial σ R) (MvPolynomial σ S) where
  rel F G := ∀ m, r.rel (F.coeff m) (G.coeff m)
  integer n m := by
    classical
    rw [← map_intCast (C : R →+* MvPolynomial σ R),
      ← map_intCast (C : S →+* MvPolynomial σ S), coeff_C, coeff_C]
    split
    · exact r.integer _
    · exact r.zero
  add h g m := by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact r.add (h m) (g m)
  mul h g m := by
    classical
    rw [coeff_mul, coeff_mul]
    exact r.sum fun i _ => r.mul (h i.1) (g i.2)
  unique h g := by ext m; exact r.unique (h m) (g m)

/-- Adjoin a single coefficient at the same exponent in each ring. -/
private theorem mono {σ : Type} (m : σ →₀ ℕ) {u y} (h : r.rel u y) :
    (r.poly σ).rel (monomial m u) (monomial m y) := by
  classical
  intro d
  rw [coeff_monomial, coeff_monomial]
  split
  · exact h
  · exact r.zero

/-- Inclusion into a new polynomial block. -/
private theorem const {σ : Type} {u y} (h : r.rel u y) :
    (r.poly σ).rel (C u) (C y) := r.mono 0 h

/-- Variable in a new polynomial block. -/
private theorem var {σ : Type} (i : σ) : (r.poly σ).rel (X i) (X i) :=
  r.mono _ (by simpa using r.integer 1)

end Reduction

/-- At a good prime, reducing a cone class by any pair of related lifts gives
a unique answer. Use the actual basis coordinates of §3.5 to prove uniqueness. -/
private def reduceClass [Fact p.Prime] (hg : Good x.hu p) : Reduction x.M.R (RingP x.M p) where
  rel u y := ∃ F G, RedPoly F G ∧ x.M.classOf F = u ∧ classP x.M p G = y
  integer n := by
    refine ⟨_, _, redPolyInt (n : MvPolynomial x.M.Index ℤ), ?_, ?_⟩ <;> simp
  add := by
    rintro _ _ _ _ ⟨F,G,h,rfl,rfl⟩ ⟨F',G',h',rfl,rfl⟩
    exact ⟨_, _, h.add h', map_add _ _ _, map_add _ _ _⟩
  mul := by
    rintro _ _ _ _ ⟨F,G,h,rfl,rfl⟩ ⟨F',G',h',rfl,rfl⟩
    exact ⟨_, _, h.mul h', map_mul _ _ _, map_mul _ _ _⟩
  unique := by
    rintro _ _ _ ⟨F,G,h,rfl,rfl⟩ ⟨F',G',h',he,rfl⟩
    apply (basisP hg).repr.injective
    rw [reprP, reprP, (readRed hg h).eq.1, (readRed hg h').eq.1, he]

/-- Numerators have the b block inside the label block, as in (8.5). -/
private abbrev Outer (k : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (Labels k) (MvPolynomial (Fin 2) R)

/-- Reduce the two ordinary blocks without involving Witt variables. -/
private def reduceOuter [Fact p.Prime] (hg : Good x.hu p) :=
  ((x.reduceClass hg).poly (Fin 2)).poly (Labels π.k)

/-- The two polynomial lifts of a standard basis vector are related. -/
private theorem reduceStandard [Fact p.Prime] (hg : Good x.hu p) (v : x.M.StdIndex) :
    (x.reduceClass hg).rel (x.M.standard x.U v) (standardP x.U p v) :=
  ⟨_, _, standardRed hg.1 v, classStandard _ _, rfl⟩

open LocalizedRows (projected chart numerator)

/-- Put Witt variables outside the reduced ordinary ring so the coefficient
of any translated Witt increment can be taken before using (8.5). -/
private abbrev Packed (p : ℕ) := MvPolynomial (Labels π.k × Fin 2) (Outer π.k (RingP x.M p))

/-- Reduce cone generators to their classes, retaining both b variables. -/
private def packY (p : ℕ) : WittDigits.Poly x.M p π.k →+* x.Packed p :=
  eval₂Hom (MvPolynomial.map (algebraMap (ZMod p) (Outer π.k (RingP x.M p))))
    (Sum.elim (fun i => C (C (C (classP x.M p (X i))))) (fun i => C (C (X i))))

/-- Adjoin the label variables unchanged. -/
private def pack (p : ℕ) : x.Ordinary p →+* x.Packed p :=
  eval₂Hom (x.packY p) (fun i => C (X i))

/-- The constant inclusion of Witt polynomials maps their coefficients only. -/
private theorem packWitt (W : x.Scalar p) :
    x.pack p (includeWitt x.M p π.k W) =
      MvPolynomial.map (algebraMap (ZMod p) (Outer π.k (RingP x.M p))) W := by
  simp [pack, includeWitt, packY]

/-- A cone polynomial becomes its class in the coefficient ring. -/
private theorem packCone (G : MvPolynomial x.M.Index (ZMod p)) :
    x.pack p (coneMap x.M p π.k G) = C (C (C (classP x.M p G))) := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    let _ : CommRing (RingP x.M p) := inferInstance
    let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
    let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
    let _ : CommRing (x.Packed p) := inferInstance
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
    simp only [map_intCast]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add, map_add, map_add]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, ih]
    simp [pack, packY, coneMap]

/-- The extended ideal maps to zero without needing the converse. -/
private theorem packIdeal {F : x.Ordinary p} (hf : F ∈ extendedIdeal x.M p π.k) :
    x.pack p F = 0 := by
  suffices extendedIdeal x.M p π.k ≤ RingHom.ker (x.pack p) from this hf
  rw [x.extendedSpan]
  apply Ideal.span_le.mpr
  rintro _ ⟨r, hr, rfl⟩
  have h : classP x.M p (MvPolynomial.map (Int.castRingHom (ZMod p)) r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r,hr,rfl⟩)
  rw [SetLike.mem_coe, RingHom.mem_ker, packCone, h, map_zero, map_zero, map_zero]

/-- The projection in the reduced cone. -/
private def projP (p : ℕ) (i : Fin 4) :=
  x.M.project (fun j => classP x.M p (X j)) i

/-- The integral projection matrix applies to the same generators. -/
private theorem reduceProj [Fact p.Prime] (hg : Good x.hu p) (i : Fin 4) :
    (x.reduceClass hg).rel (projected x.M i) (x.projP p i) := by
  unfold projected projP Model.project
  apply (x.reduceClass hg).sum
  intro j _
  apply (x.reduceClass hg).mul ((x.reduceClass hg).integer _)
  exact ⟨_,_,by simpa using redPolyInt (p := p) (X j : MvPolynomial x.M.Index ℤ),rfl,rfl⟩

/-- Pack a projected linear form from the polynomial ring. -/
private theorem packProj (p : ℕ) (i : Fin 4) :
    x.packY p (x.M.project (fun j => (X (.inl j) : WittDigits.Poly x.M p π.k)) i) =
      C (C (C (x.projP p i))) := by
  simp only [projP, Model.project, map_sum, map_mul, map_intCast]
  apply Finset.sum_congr rfl
  intro j _
  rw [packY, eval₂Hom_X']
  rfl

/-- The cleared power uses the same polynomial chart as the rational numerator. -/
private theorem packDen (p : ℕ) [Fact p.Prime] :
    x.pack p (x.den p) = C (C (C ((x.projP p 0 *
      SixStep.ev (x.projP p) x.M.minor) ^ (x.N * x.t)))) := by
  have h (i : Fin 4) : x.packY p (WittDigits.pull x.M p π.k
      (SixStep.φ x.M p (LocalChart.Y x.M p i))) = C (C (C (x.projP p i))) := by
    rw [SixStep.substY]
    simpa [WittDigits.pull, Errors.coneCoord, Model.project] using x.packProj p i
  rw [den, denominator, SixStep.substEq, LocalChart.lambda, map_pow, pack, eval₂Hom_C,
    map_mul, map_mul, map_mul, h, LocalChart.liftFour]
  change (_ * x.packY p (WittDigits.pull x.M p π.k (SixStep.φ x.M p
    (SixStep.ev (LocalChart.Y x.M p) x.M.minor)))) ^ _ = _
  rw [SixStep.evMap, SixStep.evMap, SixStep.evMap (R := WittDigits.Poly x.M p π.k)
    (S := x.Packed p) (x.packY p)]
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  simp only [h, map_pow, map_mul, SixStep.evMap]

/-- The six integral errors reduce with the same indexing as (6.10). -/
private theorem reduceError [Fact p.Prime] (hg : Good x.hu p) (i : Fin 6) :
    ∃ E, (x.reduceOuter hg).rel (LocalizedRows.error x.M π.k i) E ∧
      x.pack p (JetSeparation.error x.M p π.k i) = C E := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  let r := x.reduceClass hg
  let s := r.poly (Fin 2)
  let t := x.reduceOuter hg
  have hy (i : Fin 4) : t.rel (C (C (projected x.M i))) (C (C (x.projP p i))) :=
    s.const (r.const (x.reduceProj hg i))
  have hb (i : Fin 2) : t.rel (C (X i)) (C (X i)) := s.const (r.var i)
  have hin (j : Fin 7) : t.rel (SixStep.ev X (DigitLabel.input π.k j))
      (SixStep.ev X (DigitLabel.input π.k j)) := t.ev (s.var) _
  unfold LocalizedRows.error JetSeparation.error
  dsimp only
  split
  next hi =>
    refine ⟨_, t.sub (hin _) (hy _), ?_⟩
    rw [map_sub, SixStep.evMap (R := x.Ordinary p) (S := x.Packed p) (x.pack p),
      map_sub, SixStep.evMap (R := Outer π.k (RingP x.M p)) (S := x.Packed p) C]
    simp only [pack, eval₂Hom_X', eval₂Hom_C, packProj]
  next hi =>
    split
    · refine ⟨_, hin 4, ?_⟩
      change x.pack p (X _) = C (SixStep.ev X (X (DigitLabel.index π.k (.inr 1))))
      simp [pack, SixStep.ev]
    · refine ⟨_, t.sub (t.sub (t.nat x.M.c) (t.mul (hb 0) (t.pow (hy 0) 100)))
        (t.mul (hb 1) (t.pow (hy 1) 100)), ?_⟩
      simp only [pack, eval₂Hom_C, map_sub, map_mul, map_natCast, map_pow, packProj]
      simp [packY]

/-- The b powers in a row are exactly the inner monomial of the reduced atom. -/
private theorem packTerm [Fact p.Prime] (s : Key x.M π.k) :
    x.pack p (term x.U p s) = C (monomial s.1 (monomial s.2.1 (standardP x.U p s.2.2))) := by
  rw [term, map_mul, packCone, outside]
  have hb (i : Fin 2) : x.packY p (X (.inr i)) = C (C (X i)) := by simp [packY]
  have hl : x.pack p (monomial s.1 1) = C (monomial s.1 1) := by
    simp only [monomial_eq, Finsupp.prod, pack, map_prod, map_pow, map_mul, map_one, eval₂Hom_X']
  rw [map_mul, hl, pack, eval₂Hom_C, map_mul, map_pow, map_pow, hb, hb]
  simp only [monomial_eq, Finsupp.prod_fintype s.2.1
    (fun i n => (X i : MvPolynomial (Fin 2) (RingP x.M p)) ^ n) (by simp), Fin.prod_univ_two,
    map_one, one_mul, map_mul, map_pow, standardP]
  ring

/-- §§7–8. The rational numerator and the packed cleared row reduce together,
including the full scale, the second prefactor, and each error power. -/
private theorem reduceRow [Fact p.Prime] (hg : Good x.hu p) (l : Row x.U π.k x.t x.w) :
    ∃ P, (x.reduceOuter hg).rel (numerator x.U x.N x.L l) P ∧
      x.pack p (clearedRow x.U p π.k x.t x.N x.w x.L l) = C P := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  let r := x.reduceClass hg
  let s := r.poly (Fin 2)
  let t := x.reduceOuter hg
  have hat (g y) (h : r.rel g y) (v : Key x.M π.k) :
      t.rel (LocalizedRows.atom x.U g v)
        (monomial v.1 (monomial v.2.1 (y * standardP x.U p v.2.2))) :=
    s.mono _ (r.mono _ (r.mul h (x.reduceStandard hg _)))
  have ht (v : Key x.M π.k) : t.rel (LocalizedRows.atom x.U 1 v)
      (monomial v.1 (monomial v.2.1 (standardP x.U p v.2.2))) := by
    simpa only [one_mul] using hat 1 1 (by simpa using r.integer 1) v
  have hd : t.rel (C (C (chart x.M ^ (x.N * x.t))))
      (C (C ((x.projP p 0 * SixStep.ev (x.projP p) x.M.minor) ^ (x.N * x.t)))) :=
    s.const (r.const (r.pow (r.mul (x.reduceProj hg 0) (r.ev (x.reduceProj hg) _)) _))
  have hL : x.pack p (includeWitt x.M p π.k (C (x.L : ZMod p))) = (x.L : x.Packed p) := by
    simp only [map_natCast]
  rcases l with l | l | ⟨i,l⟩
  · rw [numerator, nsmul_eq_mul, clearedRow]
    refine ⟨_,t.mul (t.nat _) (t.mul hd (ht l.val)),?_⟩
    rw [map_mul, map_mul, x.packDen p, hL, packTerm, map_mul C, map_natCast, map_mul C]
    ring
  · rw [numerator, nsmul_eq_mul, clearedRow]
    refine ⟨_,t.mul (t.nat _) (t.mul hd
      (hat _ _ (r.pow (x.reduceProj hg 0) (100 * x.t)) l.val)),?_⟩
    have hf : x.pack p (secondFactor x.M p π.k x.t) = C (C (C (x.projP p 0 ^ (100*x.t)))) := by
      rw [secondFactor, map_pow, pack, eval₂Hom_C, packProj, map_pow, map_pow, map_pow]
    rw [map_mul, map_mul, map_mul, x.packDen p, hf, hL, packTerm]
    rw [← C_mul_monomial, ← C_mul_monomial]
    simp only [map_mul, map_natCast]
    ring
  · obtain ⟨E,hE,he⟩ := x.reduceError hg i
    rw [numerator, nsmul_eq_mul, clearedRow]
    refine ⟨_, t.mul (t.nat _) (t.mul (t.pow hE _) (ht l.val)), ?_⟩
    rw [map_mul, map_mul, map_pow, he, hL, packTerm, map_mul C, map_natCast, map_mul C,
      map_pow]
    ring

open RowReduction (coordIndex sumCoordinates)
open LocalizedRows (shiftMap shiftIntegral)

/-- The fixed common basis with the very same numbering after reduction. -/
private def vec (p : ℕ) [Fact p.Prime] (l : x.Index) :=
  let q := (coordIndex x.U x.nBasis l).val
  monomial q.1 (standardP x.U p q.2)

/-- §8, (8.5). Transfer the given common expansion to the good fiber.
There is no division by M₀ in this direction. -/
private theorem packCommon [Fact p.Prime] (hg : Good x.hu p) {D : x.Coords} (hd : x.Common D)
    (i : Fin x.A.r) :
    (x.M₀ : x.Packed p) * x.pack p (clearedRow x.U p π.k x.t x.N x.w x.L
      (rowIndex x.U π.k x.t x.w i)) =
    C (∑ l : x.Index, C (x.vec p l) *
      MvPolynomial.map (Int.castRingHom (MvPolynomial (Fin 2) (RingP x.M p)))
        (D i (coordIndex x.U x.nBasis l).val)) := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  let s := (x.reduceClass hg).poly (Fin 2)
  let t := x.reduceOuter hg
  obtain ⟨P,hP,he⟩ := x.reduceRow hg (rowIndex x.U π.k x.t x.w i)
  rw [he, ← map_natCast (C : Outer π.k (RingP x.M p) →+* x.Packed p), ← map_mul]
  apply congrArg C
  have h := t.mul (t.nat x.M₀) hP
  have hc := (hd.expansion.2.2.2 i).1
  rw [sumCoordinates] at hc
  rw [hc] at h
  apply t.unique h
  apply t.sum
  intro l _
  refine t.mul (s.const ((x.reduceClass hg).mono _ (x.reduceStandard hg _))) ?_
  intro m
  rw [coeff_map, coeff_map]
  exact s.integer _

/-- Translate after passing to the cone quotient. Each Witt increment is
mapped with its coefficients in the reduced ordinary ring. -/
private def shiftPacked (p : ℕ) (z : Labels π.k → ℤ) : x.Packed p →+* x.Packed p :=
  eval₂Hom (C.comp (shiftMap (RingHom.id _) z))
    (fun i => MvPolynomial.map (algebraMap (ZMod p) (Outer π.k (RingP x.M p)))
      (translateVar p z i))

/-- Translating a Witt scalar is independent of the common basis. -/
private theorem shiftWitt (z : Labels π.k → ℤ) (W : x.Scalar p) :
    let f := MvPolynomial.map (σ := Labels π.k × Fin 2)
      (algebraMap (ZMod p) (Outer π.k (RingP x.M p)))
    x.shiftPacked p z (f W) = f (bind₁ (translateVar p z) W) := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  intro f
  induction W using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective c
    simp only [map_intCast]
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, ih, map_mul (bind₁ _), bind₁_X_right, map_mul f]
    simp only [f, map_X, shiftPacked, eval₂Hom_X']

/-- The two translations commute with taking cone classes. -/
private theorem packShift (z : Labels π.k → ℤ) (F : x.Ordinary p) :
    x.pack p (JetSeparation.shift x.M p z F) = x.shiftPacked p z (x.pack p F) := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  have hy (P : WittDigits.Poly x.M p π.k) : x.packY p
      (MvPolynomial.map (bind₁ (translateVar p z)).toRingHom P) =
        x.shiftPacked p z (x.packY p P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [map_C, packY, eval₂Hom_C, eval₂Hom_C]
      exact (x.shiftWitt z c).symm
    | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
    | mul_X _ i ih =>
      rw [map_mul, map_mul, ih, map_X, map_mul (x.packY p), map_mul (x.shiftPacked p z)]
      cases i <;> simp [packY, shiftPacked, shiftMap]
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [JetSeparation.shift, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, bind₁_C_right, map_C, pack, eval₂Hom_C]
    exact hy c
  | add _ _ ih jh => rw [map_add, map_add, ih, jh, map_add, map_add]
  | mul_X _ i ih =>
    rw [map_mul, map_mul, ih, map_mul (x.pack p), map_mul (x.shiftPacked p z)]
    have h : JetSeparation.shift x.M p z (X i) = (z i : x.Ordinary p) + X i := by
      simp [JetSeparation.shift]
    rw [h, map_add, map_intCast]
    simp only [pack, eval₂Hom_X', shiftPacked, eval₂Hom_C, RingHom.comp_apply, shiftMap,
      map_add, map_intCast]

/-- Taking one Witt coefficient after adjoining the ordinary variables
only uses that same Witt coefficient from each ordinary monomial. -/
private theorem packYCoeff (P : WittDigits.Poly x.M p π.k) (e : Labels π.k × Fin 2 →₀ ℕ)
    (h : ∀ m, ((P.coeff m).coeff e) = 0) : (x.packY p P).coeff e = 0 := by
  let y : Errors.Ordinary x.M → Outer π.k (RingP x.M p) :=
    Sum.elim (fun i => C (C (classP x.M p (X i)))) (fun i => C (X i))
  have hy : x.packY p = eval₂Hom (MvPolynomial.map (algebraMap (ZMod p)
      (Outer π.k (RingP x.M p)))) (fun i => C (y i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [packY]
    · rintro (_|_) <;> simp [packY,y]
  rw [P.as_sum, map_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [hy, eval₂Hom_monomial, mul_comm (MvPolynomial.map _ _)]
  simp only [Finsupp.prod, ← map_pow, ← map_prod, coeff_C_mul, coeff_map, h, map_zero, mul_zero]

/-- Packing a coefficient in the label variables introduces no new labels. -/
private theorem packYConst (P : WittDigits.Poly x.M p π.k) (e : Labels π.k × Fin 2 →₀ ℕ) :
    ∃ q : MvPolynomial (Fin 2) (RingP x.M p), (x.packY p P).coeff e = C q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [packY, eval₂Hom_C, coeff_map]
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (c.coeff e)
    refine ⟨n, ?_⟩
    let _ : CommRing (RingP x.M p) := inferInstance
    let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
    let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
    let _ : CommRing (x.Packed p) := inferInstance
    rw [← hn, map_intCast, map_intCast]
  | add _ _ ih jh =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := jh
    exact ⟨q+r, by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hr, map_add]⟩
  | mul_X _ i ih =>
    obtain ⟨q,hq⟩ := ih
    have hy : ∃ y : MvPolynomial (Fin 2) (RingP x.M p), x.packY p (X i) = C (C y) := by
      cases i <;> simp only [packY, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr] <;> exact ⟨_,rfl⟩
    obtain ⟨y,hy⟩ := hy
    exact ⟨y*q, by rw [map_mul, hy, mul_comm _ (C _), coeff_C_mul, hq, map_mul]⟩

/-- The remainder of (6.9) still vanishes on the full rectangle after
taking cone classes and changing the order of variables. -/
private theorem packVanish {z : Labels π.k → ℤ} {F : x.Ordinary p}
    (hf : JetSeparation.Vanishing x.t z F) {I : Labels π.k →₀ ℕ} (hi : I.degree ≤ x.J)
    {e : Labels π.k × Fin 2 →₀ ℕ} (he : (weight p e : ℝ) ≤ x.u p) :
    (((x.shiftPacked p z (x.pack p F)).coeff e).coeff I) = 0 := by
  rw [← packShift]
  have h : ∀ m, (((JetSeparation.shift x.M p z F).coeff I).coeff m).coeff e = 0 := by
    intro m
    have hz := JetSeparation.vanishingIff.mp hf I hi m e he
    rw [sub_zero] at hz
    simp only [JetSeparation.shift, RingHom.comp_apply, coeff_map]
    exact hz
  generalize JetSeparation.shift x.M p z F = P at *
  have hm (J : Labels π.k →₀ ℕ) (c : WittDigits.Poly x.M p π.k) :
      x.pack p (monomial J c) = C (monomial J 1) * x.packY p c := by
    rw [pack, eval₂Hom_monomial, monomial_eq]
    simp only [Finsupp.prod, map_one, one_mul, map_prod, map_pow]
    rw [mul_comm]
  rw [P.as_sum, map_sum, coeff_sum, coeff_sum]
  apply Finset.sum_eq_zero
  intro J _
  rw [hm, coeff_C_mul]
  by_cases hj : J = I
  · rw [hj, packYCoeff _ _ _ h, mul_zero]
    rfl
  obtain ⟨q,hq⟩ := x.packYConst (P.coeff J) e
  rw [hq, mul_comm _ (C _), C_mul_monomial, coeff_monomial, ite_eq_right hj]

/-- Extract the scalar of a single basis term of (8.5), keeping the row sign
as an integer until applying the response formula (8.8). -/
private theorem packedPair [Fact p.Prime] (W : x.Scalar p) (v : MvPolynomial (Fin 2) (RingP x.M p))
    (P : MvPolynomial (Labels π.k) ℤ) (n : ℤ) (z : Labels π.k → ℤ)
    (I : Labels π.k →₀ ℕ) (e : Labels π.k × Fin 2 →₀ ℕ) :
    (((x.shiftPacked p z ((n : x.Packed p) * x.pack p (includeWitt x.M p π.k W) *
      C (C v * MvPolynomial.map
        (Int.castRingHom (MvPolynomial (Fin 2) (RingP x.M p))) P))).coeff e).coeff I) =
      ((bind₁ (translateVar p z) (W * C ((n * (ResponseLift.shift z P).coeff I : ℤ) : ZMod p))).coeff e)
        • v := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  let R := MvPolynomial (Fin 2) (RingP x.M p)
  let f := algebraMap (ZMod p) (Outer π.k (RingP x.M p))
  have hC (Q : Outer π.k (RingP x.M p)) :
      x.shiftPacked p z (C Q) = C (shiftMap (RingHom.id R) z Q) := by
    rw [shiftPacked, eval₂Hom_C, RingHom.comp_apply]
  have hc (a : ZMod p) : f a = C (algebraMap (ZMod p) R a) := by
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective a
    rw [map_intCast, map_intCast, map_intCast]
  rw [packWitt, map_mul, map_mul, shiftWitt, hC, map_mul, shiftIntegral,
    show shiftMap (RingHom.id R) z (C v) = C v by simp [shiftMap]]
  rw [mul_comm _ (C _), coeff_C_mul, map_intCast,
    ← map_intCast (C : Outer π.k (RingP x.M p) →+* x.Packed p), coeff_C_mul, coeff_map]
  rw [hc, ← map_intCast (C : R →+* Outer π.k (RingP x.M p)), ← map_mul,
    mul_comm _ (C _), coeff_C_mul, coeff_C_mul, coeff_map]
  rw [map_mul (bind₁ _), bind₁_C_right, mul_comm _ (C _), coeff_C_mul, Algebra.smul_def]
  simp only [Int.cast_mul, Int.coe_castRingHom, map_mul, map_intCast]
  ring

/-- Linearity in the full common coordinate set with the exact row numbering. -/
private theorem packedResponse [Fact p.Prime] (hg : Good x.hu p) {D : x.Coords} (hd : x.Common D)
    (W : Fin x.A.r → x.Scalar p) (z : Labels π.k → ℤ)
    (I : Labels π.k →₀ ℕ) (e : Labels π.k × Fin 2 →₀ ℕ) :
    let r := rowIndex x.U π.k x.t x.w
    (((x.shiftPacked p z ((x.M₀ : x.Packed p) * x.pack p
      (signed x.U x.t x.N x.w x.L (fun i => W (r.symm i))))).coeff e).coeff I) =
      ∑ l : x.Index, ((bind₁ (translateVar p z)
        (∑ i, W i * C ((x.system D).response z I l i : ZMod p))).coeff e) • x.vec p l := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  intro r
  let s (i : Fin x.A.r) : ℤ := if kind (r i) = 0 then 1 else -1
  have hs (i : Fin x.A.r) :
      x.pack p (if kind (r i) = 0 then 1 else -1) = (s i : x.Packed p) := by
    unfold s
    split <;> simp
  rw [signed, ← r.sum_comp, map_sum, Finset.mul_sum, map_sum, coeff_sum, coeff_sum]
  simp only [map_sum, coeff_sum, Finset.sum_smul]
  rw [Finset.sum_comm (γ := x.Index)]
  apply Finset.sum_congr rfl
  intro i _
  rw [r.symm_apply_apply, map_mul (x.pack p), map_mul (x.pack p), hs i,
    mul_left_comm (x.M₀ : x.Packed p), x.packCommon hg hd i, map_sum C, Finset.mul_sum,
    map_sum, coeff_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact x.packedPair (W i) (x.vec p l) (D i (coordIndex x.U x.nBasis l).val) (s i) z I e

/-- Extract first the b coefficient, then the corresponding coordinate of
the reduced standard basis. This proves independence for the whole common list. -/
private theorem vecIndependent [Fact p.Prime] (hg : Good x.hu p)
    (c : x.Index → ZMod p) (hc : ∑ l, c l • x.vec p l = 0) (l : x.Index) :
    c l = 0 := by
  let q := fun i : x.Index => (coordIndex x.U x.nBasis i).val
  have he := congrArg (fun P : MvPolynomial (Fin 2) (RingP x.M p) =>
    (basisP hg).repr (P.coeff (q l).1) (q l).2) hc
  rw [coeff_sum, map_sum, Finset.sum_apply', Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at he
  · change (basisP hg).repr ((c l • monomial (q l).1 (standardP x.U p (q l).2)).coeff (q l).1)
        (q l).2 = (basisP hg).repr ((0 : MvPolynomial (Fin 2) (RingP x.M p)).coeff (q l).1)
          (q l).2 at he
    rw [smul_monomial, coeff_monomial, ite_eq_left rfl, ← basisP_apply hg,
      map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at he
    simpa using he
  · intro i _ hi
    have hne : q i ≠ q l := fun h => hi ((coordIndex x.U x.nBasis).injective (Subtype.ext h))
    change (basisP hg).repr ((c i • monomial (q i).1 (standardP x.U p (q i).2)).coeff (q l).1)
      (q l).2 = 0
    rw [smul_monomial, coeff_monomial]
    split
    next h =>
      have h' : (q i).2 ≠ (q l).2 := fun h' => hne (Prod.ext h h')
      rw [← basisP_apply hg, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne h'.symm, smul_zero]
    · simp

/-- Clear (6.9) and multiply by the given representative. The third-list
minus sign cancels the response sign before passing to the quotient. -/
private theorem signedVanish [Fact p.Prime] {g : x.Products p} {V : x.Vectors p}
    {G : x.Test p} (hs : x.Separated g) (hf : x.Formula91 g V G)
    {z : Labels π.k → ℤ} (hz : ∀ i, eval z (DigitLabel.equation x.M π.k i) = 0)
    {I : Labels π.k →₀ ℕ} (hi : I.degree ≤ x.J) {e : Labels π.k × Fin 2 →₀ ℕ}
    (he : (weight p e : ℝ) ≤ x.u p) (δ : Fin x.A.d) :
    let r := rowIndex x.U π.k x.t x.w
    (((x.shiftPacked p z ((x.M₀ : x.Packed p) * x.pack p
      (signed x.U x.t x.N x.w x.L (fun i => G δ (r.symm i))))).coeff e).coeff I) = 0 := by
  let _ : CommRing (RingP x.M p) := inferInstance
  let _ : CommRing (MvPolynomial (Fin 2) (RingP x.M p)) := inferInstance
  let _ : CommRing (Outer π.k (RingP x.M p)) := inferInstance
  let _ : CommRing (x.Packed p) := inferInstance
  intro r
  obtain ⟨hprod,hrem⟩ := RowCost.signedProduct
    (U := fun i => JetSeparation.error x.M p π.k i ^ (3*x.J) * g.H i) hs.identity (V δ)
  have h := x.packIdeal (signedEq (N := x.N) (R := V δ * g.rem) (hf δ)
    (by simpa only [mul_left_comm (V δ)] using hprod))
  rw [map_add, add_eq_zero_iff_eq_neg] at h
  have hv := x.packVanish (hrem x.t z (hs.vanishes z hz)) hi he
  rw [h, map_mul, map_natCast, map_neg, mul_neg, coeff_neg, coeff_neg,
    ← map_natCast (C : Outer π.k (RingP x.M p) →+* x.Packed p), coeff_C_mul,
    ← map_natCast (C : MvPolynomial (Fin 2) (RingP x.M p) →+* Outer π.k (RingP x.M p)),
    coeff_C_mul, hv, mul_zero, neg_zero]

/-- §9, p. 31. Reduce the fixed expansion in the basis (8.5), then
apply (6.9) through the two independent cutoffs at each allowed centre. -/
theorem auxiliaryRead {D : x.Coords} (hd : x.Common D) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∀ (g : x.Products p) (V : x.Vectors p)
      (G : x.Test p), x.Separated g → x.Formula91 g V G →
      ∀ z, (x.system D).Allowed z → ∀ y ∈ (x.system D).responses x.t z, ∀ δ,
        congruent z (x.u p) (∑ ν, G δ ν * C (y ν : ZMod p)) 0 := by
  filter_upwards [eventuallyGood x.hu] with p hg
  intro _ g V G hs hf z hz y hy δ e he
  obtain ⟨I,l,hi,rfl⟩ := hy
  have h := x.packedResponse hg hd (G δ) z I e
  have hv := x.signedVanish hs hf (z := z) hz (I := I) hi he δ
  rw [sub_zero]
  exact x.vecIndependent hg _ (h.symm.trans hv) l

end Auxiliary

/-- Sharp form of Proposition 9.1 for exactly the given matrices.
2Tp+⌊ρTp⌋ is the integral degree cutoff for (2+ρ)Tp. -/
def Certificate91 (I : Helpers x.A) (p : ℕ) : Prop :=
  ∃ G : x.Test p, x.Sharp G ∧ tests G x.A.S₁ x.z (x.u p) 1 ∧
    ∀ i, tests G (I.D i) (I.z i) (x.u p) 0

/-- Linearity on integral columns of (8.8), for each surviving Witt coefficient. -/
private def coordinate (R : Rows) (p : ℕ) (row : Fin R.A.r → WittJet.Scalar R.A.f p)
    (z : Fin R.A.f → ℤ) (e : (Fin R.A.f × Fin 2) →₀ ℕ) : (Fin R.A.r → ℤ) →+ ZMod p where
  toFun y := (bind₁ (translateVar p z) (∑ ν, row ν * C (y ν : ZMod p))).coeff e
  map_zero' := by simp
  map_add' y v := by simp [mul_add, Finset.sum_add_distrib]

theorem proposition91 {D : x.Coords} (hd : x.Common D) {I : Helpers x.A}
    (hlift : (x.system D).SharedLift x.t I) (h : Errors.Available x.M x.N) :
    ∀ᶠ p : ℕ in atTop, p.Prime → p % 4 = 1 → x.Certificate91 I p := by
  have hL : 0 < x.L := IntegralTargets.scalePos x.hu _
  filter_upwards [x.products h, x.productInverse (lemma33 x.hv x.U x.hu), x.targetRead,
    x.auxiliaryRead hd, ConeBasis.eventuallyGood x.hu, eventually_gt_atTop x.L]
    with p hprod hinv hread hzero hgood hgt
  intro hp _
  let : Fact p.Prime := ⟨hp⟩
  have hl : (x.L : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hL hgt
  obtain ⟨g, hs, hc⟩ := hprod
  obtain ⟨V, hi⟩ := hinv g hs
  obtain ⟨G, hsharp, he⟩ := x.formula91 hgood hl hs hc hi
  refine ⟨G, hsharp, ?_, ?_⟩
  · intro δ j
    rw [hread g V G he δ j, Matrix.one_apply]
    exact (hi δ).2 j
  · intro i δ j e he'
    rw [Matrix.zero_apply, sub_zero]
    let L := coordinate (x.system D) p (G δ) (I.z i) e
    change L (fun ν => I.D i ν j) = 0
    obtain ⟨hz, hcol⟩ := hlift i
    refine Submodule.span_induction (p := fun y _ => L y = 0) ?_ ?_ ?_ ?_ (hcol j)
    · intro y hy
      have hv := hzero g V G hs he _ hz y hy δ e he'
      rw [sub_zero] at hv
      exact hv
    · exact map_zero L
    · intro y v _ _ hy hv
      rw [map_add, hy, hv, add_zero]
    · intro n y _ hy
      rw [map_zsmul, hy, smul_zero]

/-- Forget the sharp bound only at the interface to (6.1). -/
theorem conditionIV (C : ℕ) (I : Helpers x.A)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → p % 4 = 1 → x.Certificate91 I p) :
    ArbitraryCertificates (x.level C) x.A I := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  intro M
  obtain ⟨p, hp, hp', hp4⟩ := Nat.exists_prime_gt_modEq_one (k := 4) (max M n) (by decide)
  obtain ⟨G, hd, ht, hz⟩ := hn p ((le_max_right _ _).trans hp'.le) hp hp4
  refine ⟨p, (le_max_left _ _).trans_lt hp', hp, hp4, G, ?_, ht, hz⟩
  have hfloor : ⌊x.u p⌋₊ ≤ x.t * p := by
    have hu : 0 ≤ x.u p := by unfold u; positivity
    apply Nat.cast_le (α := ℝ) |>.mp
    refine (Nat.floor_le hu).trans ?_
    unfold u
    rw [mul_assoc, Nat.cast_mul]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  intro i j e he
  exact (hd i j e he).trans (by change _ ≤ 10 * x.t * p; rw [Nat.mul_assoc, Nat.mul_assoc]; omega)

end SmaleB.Paper.Term
