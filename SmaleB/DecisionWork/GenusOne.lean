import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import SmaleB.Decision.LowGenus
import SmaleB.Decision.Cubic
import SmaleB.Decision.HeightTools
import SmaleB.Decision.GenusOneChart
import SmaleB.DecisionWork.GenusZero
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Zhang–Xuan v3, §10.3–10.4. Genus one

The list is specified independently of a model or an input point. Short
descriptions range over all admissible number fields. A point-dependent
extension is used only in the coverage proof. The finite set is sorted by
a fixed order. SmaleB.DecisionWork.Cost proves the time bound.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
namespace GenusOne
open MvPolynomial

abbrev Point := Fin 2 → ℤ

def budget (f : Equation) (k : ℕ) : ℕ := (denseSize f + 2) ^ k

/-- A polynomial bit bound on a denominator and all conjugates after clearing it. -/
def small {K : Type} [Field K] (b : ℕ) (u : K) : Prop :=
  ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ b ∧ IsIntegral ℤ ((D : K) * u) ∧
    ∀ σ : K →+* ℂ, ‖σ ((D : K) * u)‖ ≤ (2 : ℝ) ^ b

structure Model where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  A : MvPolynomial (Fin 2) K
  B : MvPolynomial (Fin 2) K
  a : K
  b : K
  c : K

attribute [instance] Model.field Model.nf

def Model.value (M : Model) (P : Point) : M.K :=
  eval (fun i => (P i : M.K)) M.A / eval (fun i => (P i : M.K)) M.B

def Model.integralPair (M : Model) (x y : M.K) : Prop :=
  IsIntegral ℤ x ∧ IsIntegral ℤ y ∧ y ^ 2 = x ^ 3 + M.a*x^2 + M.b*x + M.c

/-- Equation (10.2) after clearing denominators. Nonconstancy excludes a whole
component of a fibre. Each nonexceptional smooth integral point lifts. -/
structure Good (f : Equation) (b : ℕ) (M : Model) : Prop where
  degree : Module.finrank ℚ M.K ≤ f.totalDegree
  discr : (NumberField.discr M.K).natAbs ≤ 2 ^ b
  forms : ∀ H ∈ [M.A, M.B], H.totalDegree ≤ 3 * (f.totalDegree - 2) ∧
    ∀ m, small b (H.coeff m)
  coeffs : ∀ z ∈ [M.a, M.b, M.c], IsIntegral ℤ z ∧ small b z
  separable : M.a^2*M.b^2 - 4*M.b^3 - 4*M.a^3*M.c - 27*M.c^2 + 18*M.a*M.b*M.c ≠ 0
  denominator : ¬ MvPolynomial.map (Int.castRingHom M.K) f ∣ M.B
  nonconstant : ∀ z : M.K, ¬ MvPolynomial.map (Int.castRingHom M.K) f ∣ M.A - C z * M.B
  atPoint : ∀ P : Point, eval P f = 0 → ¬ SingularAt f P →
    eval (fun i => (P i : M.K)) M.B ≠ 0 → ∃ y, M.integralPair (M.value P) y

section CubicModel

/-- The depressed cubic has a double root even when both invariants vanish. -/
private theorem doubleRootParameter {L : Type} [Field L] [CharZero L] (p q : L)
    (h : 4 * p ^ 3 = q ^ 2) : ∃ w : L, w ^ 2 = p ∧ 2 * w ^ 3 = q := by
  by_cases hp : p = 0
  · subst p
    have hq : q = 0 := by simpa using h.symm
    exact ⟨0, by norm_num, by simp [hq]⟩
  let w := q / (2 * p)
  have hw : w ^ 2 = p := by
    unfold w
    rw [div_pow, ← h]
    field_simp
    ring
  refine ⟨w, hw, ?_⟩
  rw [pow_succ, hw]
  rw [← mul_assoc, show w = q / (2*p) from rfl, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hp)]

/-- Vanishing of the discriminant factors the monic cubic over its coefficient field. -/
private theorem singularCubicFactors {L : Type} [Field L] [CharZero L] (a b c : L)
    (hd : a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c = 0) :
    ∃ r s : L, ∀ {F : Type} [Field F] [CharZero F] (i : L →+* F) (X : F),
      X^3 + i a*X^2 + i b*X + i c = (X-i r)^2 * (X-i s) := by
  let p := a^2 - 3*b
  let q := 2*a^3 - 9*a*b + 27*c
  have hpq : 4*p^3 = q^2 := by
    unfold p q
    linear_combination 27 * hd
  obtain ⟨w, hw, hq⟩ := doubleRootParameter p q hpq
  refine ⟨(w-a)/3, (-2*w-a)/3, ?_⟩
  intro F _ _ i X
  calc
    _ = ((3*X+i a)^3 - 3*i p*(3*X+i a) + i q) / 27 := by
      unfold p q
      simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
      ring
    _ = _ := by
      rw [← hw, ← hq]
      simp only [map_sub, map_mul, map_pow, map_ofNat, map_div₀, map_neg]
      ring

/-- A repeated root gives the rational parameter y/(x-r) and both inverse formulas. -/
private theorem cubicDiscriminant_ne (M : CurveModel) (hg : M.genus = 1)
    (x y : M.K) (hx : Transcendental Qbar x)
    (hgen : IntermediateField.adjoin Qbar {x,y} = ⊤) (a b c : Qbar)
    (he : y^2 = x^3 + algebraMap Qbar M.K a*x^2 + algebraMap Qbar M.K b*x +
      algebraMap Qbar M.K c) :
    a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0 := by
  intro hd
  obtain ⟨r,s,h⟩ := singularCubicFactors a b c hd
  let i := algebraMap Qbar M.K
  have : CharZero M.K := charZero_of_injective_algebraMap i.injective
  have hf : y^2 = (x-i r)^2 * (x-i s) := he.trans (h i x)
  have hr : x - i r ≠ 0 := sub_ne_zero.mpr fun e =>
    hx (e.symm ▸ isAlgebraic_algebraMap (A := M.K) r)
  let t := y / (x - i r)
  have hxt : x = t^2 + i s := by
    unfold t
    rw [div_pow, hf, mul_div_cancel_left₀ _ (pow_ne_zero _ hr), sub_add_cancel]
  have hyt : y = t * (x - i r) := (div_mul_cancel₀ _ hr).symm
  have ht : Transcendental Qbar t := by
    intro ht
    apply hx
    rw [hxt]
    exact (ht.pow 2).add (isAlgebraic_algebraMap _)
  have htgen : IntermediateField.adjoin Qbar {t} = ⊤ := by
    let T := IntermediateField.adjoin Qbar {t}
    have ht' := IntermediateField.mem_adjoin_simple_self Qbar t
    have hx' : x ∈ T := hxt.symm ▸ T.add_mem (pow_mem ht' 2) (T.algebraMap_mem s)
    have hy' : y ∈ T := hyt.symm ▸ T.mul_mem ht' (T.sub_mem hx' (T.algebraMap_mem r))
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_le_iff]
    exact Set.insert_subset hx' (Set.singleton_subset_iff.mpr hy')
  exact Nat.one_ne_zero (hg.symm.trans (rationalGenusZero M t ht htgen))

/-- In a quadratic function field, any element outside the base generates the extension. -/
private theorem quadraticGenerators {F : Type} [Field F] [Algebra Qbar F] (u v : F)
    (hu : Module.finrank (IntermediateField.adjoin Qbar {u}) F = 2)
    (hv : v ∉ IntermediateField.adjoin Qbar {u}) :
    IntermediateField.adjoin Qbar {u,v} = ⊤ := by
  let U := IntermediateField.adjoin Qbar {u}
  have : IsSimpleOrder (IntermediateField U F) :=
    IntermediateField.isSimpleOrder_of_finrank_prime U F (hu.symm ▸ Nat.prime_two)
  rw [← IntermediateField.adjoin_simple_adjoin_simple]
  rcases eq_bot_or_eq_top (IntermediateField.adjoin U {v}) with h | h
  · have hm := IntermediateField.mem_adjoin_simple_self U v
    rw [h, IntermediateField.mem_bot] at hm
    obtain ⟨w, rfl⟩ := hm
    exact (hv w.property).elim
  · rw [h, IntermediateField.restrictScalars_top]

/-- Completing the square on the six sections gives (10.2) over any field of characteristic zero. -/
private theorem completeCubicSquare {F : Type} [Field F] [CharZero F]
    (u v c₃ c₂ c₁ c₀ b₁ b₀ : F)
    (he : v^2 = c₃*u^3 + c₂*u^2 + c₁*u + c₀ + (b₁*u+b₀)*v) :
    (c₃*(v-(b₁*u+b₀)/2))^2 = (c₃*u)^3 + (c₂+b₁^2/4)*(c₃*u)^2 +
      c₃*(c₁+b₁*b₀/2)*(c₃*u) + c₃^2*(c₀+b₀^2/4) := by
  linear_combination c₃^2 * he

/-- The coordinate change is invertible over the constants and preserves transcendence. -/
private theorem completedGenerators {F : Type} [Field F] [Algebra Qbar F]
    (u v : F) (hu : Transcendental Qbar u) (huv : IntermediateField.adjoin Qbar {u,v} = ⊤)
    (c₃ b₁ b₀ : Qbar) (hc : c₃ ≠ 0) :
    let i := algebraMap Qbar F
    let x := i c₃ * u
    let y := i c₃ * (v - (i b₁*u+i b₀)/2)
    Transcendental Qbar x ∧ IntermediateField.adjoin Qbar {x,y} = ⊤ := by
  intro i x y
  have hc' : i c₃ ≠ 0 := map_ne_zero_iff i i.injective |>.mpr hc
  have hux : u = x / i c₃ := (mul_div_cancel_left₀ u hc').symm
  have hvy : v = y / i c₃ + (i b₁*u+i b₀)/2 := by
    unfold y
    rw [mul_div_cancel_left₀ _ hc', sub_add_cancel]
  constructor
  · intro hx
    apply hu
    rw [hux, div_eq_mul_inv]
    exact hx.mul (IsAlgebraic.inv_iff.mpr (isAlgebraic_algebraMap _))
  · let T := IntermediateField.adjoin Qbar {x,y}
    have hx : x ∈ T := IntermediateField.mem_adjoin_of_mem _ (by simp)
    have hy : y ∈ T := IntermediateField.mem_adjoin_of_mem _ (by simp)
    have hu' : u ∈ T := by rw [hux]; exact T.div_mem hx (T.algebraMap_mem _)
    have hv' : v ∈ T := by
      rw [hvy]
      exact T.add_mem (T.div_mem hy (T.algebraMap_mem _))
        (T.div_mem (T.add_mem (T.mul_mem (T.algebraMap_mem _) hu') (T.algebraMap_mem _))
          (by simp))
    apply top_unique
    rw [← huv, IntermediateField.adjoin_le_iff]
    exact Set.insert_subset hu' (Set.singleton_subset_iff.mpr hv')

/-- Equation (10.2), including separability in the field of definition of the six-term relation. -/
private theorem cubicFromSections {K : Type} [Field K] (σ : K →+* Qbar)
    (M : CurveModel) (hg : M.genus = 1) (u v : M.K)
    (hu : Transcendental Qbar u) (hdeg : Module.finrank (IntermediateField.adjoin Qbar {u}) M.K = 2)
    (hv : v ∉ IntermediateField.adjoin Qbar {u})
    (c₃ c₂ c₁ c₀ b₁ b₀ : K) (hc : c₃ ≠ 0)
    (he : let i := (algebraMap Qbar M.K).comp σ
          v^2 = i c₃*u^3 + i c₂*u^2 + i c₁*u + i c₀ + (i b₁*u+i b₀)*v) :
    let i := (algebraMap Qbar M.K).comp σ
    let x := i c₃*u
    let y := i c₃*(v-(i b₁*u+i b₀)/2)
    let a := c₂+b₁^2/4
    let b := c₃*(c₁+b₁*b₀/2)
    let c := c₃^2*(c₀+b₀^2/4)
    Transcendental Qbar x ∧ y^2 = x^3 + i a*x^2 + i b*x + i c ∧
      a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0 := by
  intro i x y a b c
  have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
  obtain ⟨hx,hgen⟩ := completedGenerators u v hu (quadraticGenerators u v hdeg hv)
    (σ c₃) (σ b₁) (σ b₀) ((map_ne_zero_iff σ σ.injective).mpr hc)
  have hxy : y^2 = x^3 + i a*x^2 + i b*x + i c := by
    unfold a b c
    simp only [map_add, map_mul, map_pow, map_div₀, map_ofNat]
    exact completeCubicSquare u v (i c₃) (i c₂) (i c₁) (i c₀) (i b₁) (i b₀) he
  refine ⟨hx,hxy,fun hd => cubicDiscriminant_ne M hg x y hx hgen (σ a) (σ b) (σ c) hxy ?_⟩
  simpa only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero] using congrArg σ hd

/-- Integral scaling of the two coordinates has weights two and three. -/
private theorem scaleCubicEquation {K : Type} [Field K] (D x y a b c : K)
    (he : y^2 = x^3 + a*x^2 + b*x + c) :
    (D^3*y)^2 = (D^2*x)^3 + (D^2*a)*(D^2*x)^2 + (D^4*b)*(D^2*x) + D^6*c := by
  rw [mul_pow, he]
  ring

/-- The discriminant has weight twelve under the integral change of variables. -/
private theorem scaleCubicDiscriminant {K : Type} [Field K] (D a b c : K) (hD : D ≠ 0)
    (hd : a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0) :
    (D^2*a)^2*(D^4*b)^2 - 4*(D^4*b)^3 - 4*(D^2*a)^3*(D^6*c) - 27*(D^6*c)^2 +
      18*(D^2*a)*(D^4*b)*(D^6*c) ≠ 0 := by
  convert mul_ne_zero (pow_ne_zero 12 hD) hd using 1
  ring

/-- An identity of plane forms over the number field holds at every zero of the input.
The kernel calculation is made after extension to the algebraic closure. -/
private theorem planeSpecialization {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    {K : Type} [Field K] (σ : K →+* Qbar) (P : Point) (hP : eval P f = 0)
    (H : MvPolynomial (Fin 2) K)
    (hH : eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s] H = 0) :
    eval (fun i => (P i : K)) H = 0 := by
  have hm : MvPolynomial.map σ H ∈ RingHom.ker (aeval (R := Qbar) ![r,s]) := by
    rw [RingHom.mem_ker, aeval_def, eval₂_map]
    exact hH
  rw [chartKernel hi M r s hr hf, Ideal.mem_span_singleton] at hm
  let e := eval (fun i => (P i : Qbar))
  have hz : e (MvPolynomial.map (Int.castRingHom Qbar) f) = 0 := by
    have he : e.comp (MvPolynomial.map (Int.castRingHom Qbar)) =
        (Int.castRingHom Qbar).comp (eval P) := by
      apply MvPolynomial.ringHom_ext <;> intro j <;> simp [e]
    rw [← RingHom.comp_apply, he, RingHom.comp_apply, hP, map_zero]
  have he : e.comp (MvPolynomial.map σ) = σ.comp (eval (fun i => (P i : K))) := by
    apply MvPolynomial.ringHom_ext <;> intro j <;> simp [e]
  apply σ.injective
  rw [map_zero, ← RingHom.comp_apply, ← he, RingHom.comp_apply]
  obtain ⟨G,hG⟩ := hm
  rw [hG, map_mul, hz, zero_mul]

/-- Testing divisibility at the generic point proves both fibre conditions of `Good`. -/
private theorem properCubicFibres {f : Equation} (M : CurveModel) (r s : M.K)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    {K : Type} [Field K] (σ : K →+* Qbar) (A B : MvPolynomial (Fin 2) K)
    (h : let e := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
         e B ≠ 0 ∧ Transcendental Qbar (e A / e B)) :
    ¬ MvPolynomial.map (Int.castRingHom K) f ∣ B ∧
    ∀ z : K, ¬ MvPolynomial.map (Int.castRingHom K) f ∣ A - C z * B := by
  let i := (algebraMap Qbar M.K).comp σ
  let e := eval₂Hom i ![r,s]
  have hz : e (MvPolynomial.map (Int.castRingHom K) f) = 0 := by
    rw [eval₂Hom_map_hom, Subsingleton.elim (i.comp (Int.castRingHom K)) (Int.castRingHom M.K)]
    exact hf
  constructor
  · rintro ⟨q,hq⟩
    apply h.1
    change e B = 0
    rw [hq, map_mul, hz, zero_mul]
  · rintro z ⟨q,hq⟩
    have he := congrArg e hq
    rw [map_sub, map_mul, map_mul, hz, zero_mul, sub_eq_zero] at he
    apply h.2
    change IsAlgebraic Qbar (e A / e B)
    rw [he, mul_div_cancel_right₀ _ h.1, eval₂Hom_C]
    exact isAlgebraic_algebraMap (σ z)

/-- Clearing a monic polynomial relation at a quotient commutes with specialization. -/
private theorem specializeMonic {R F K : Type} [CommRing R] [Field F] [Field K]
    (φ : R →+* F) (ψ : R →+* K) (h : ∀ r, φ r = 0 → ψ r = 0)
    (A B : R) (hB : φ B ≠ 0) (hB' : ψ B ≠ 0)
    (p : Polynomial R) (hp : p.Monic) (he : p.eval₂ φ (φ A / φ B) = 0) :
    p.eval₂ ψ (ψ A / ψ B) = 0 := by
  have hd {L : Type} [Field L] (i : R →+* L) (hi : i B ≠ 0) :
      i ((p.scaleRoots B).eval A) = i B ^ (p.map i).natDegree * p.eval₂ i (i A / i B) := by
    rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, Polynomial.map_scaleRoots _ _ _
      (by rw [hp.leadingCoeff, map_one]; exact one_ne_zero), Polynomial.eval₂_eq_eval_map,
      ← Polynomial.scaleRoots_eval_mul, mul_div_cancel₀ _ hi]
  have hz := h ((p.scaleRoots B).eval A) (by rw [hd φ hB, he, mul_zero])
  rw [hd ψ hB'] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hB')

/-- Scaling a root of a monic polynomial by a common denominator makes it integral. -/
private theorem integralScaledRoot {K : Type} [Field K] [NumberField K]
    (D : ℕ) (p : Polynomial K) (hp : p.Monic)
    (hD : ∀ n, IsIntegral ℤ ((D : K) * p.coeff n)) (x : K) (he : p.eval x = 0) :
    IsIntegral ℤ ((D : K) * x) := by
  let i := algebraMap (NumberField.RingOfIntegers K) K
  have hl : p.scaleRoots (D : K) ∈ Polynomial.lifts i := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_scaleRoots]
    suffices H : IsIntegral ℤ (p.coeff n * (D : K) ^ (p.natDegree-n)) from ⟨⟨_, H⟩, rfl⟩
    rcases lt_trichotomy n p.natDegree with h | rfl | h
    · rw [show p.natDegree - n = p.natDegree - n - 1 + 1 by omega, pow_succ', ← mul_assoc,
        mul_comm (p.coeff n)]
      exact (hD n).mul ((isIntegral_natCast D).pow _)
    · rw [Polynomial.coeff_natDegree, hp.leadingCoeff, Nat.sub_self, pow_zero, one_mul]
      exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact isIntegral_zero
  obtain ⟨q,hq⟩ := (Polynomial.mem_lifts _).mp hl
  apply isIntegral_trans (A := NumberField.RingOfIntegers K)
  refine ⟨q, ?_, ?_⟩
  · rw [NumberField.RingOfIntegers.coe_injective.monic_map_iff, hq,
      Polynomial.monic_scaleRoots_iff]
    exact hp
  · change q.eval₂ i _ = _
    rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.scaleRoots_eval_mul, he, mul_zero]

/-- A monic projection relation with bounded denominators gives an integral value of Dx. -/
private theorem integralFromProjection {K F : Type} [Field K] [NumberField K] [Field F]
    (φ : MvPolynomial (Fin 2) K →+* F) (ψ : MvPolynomial (Fin 2) K →+* K)
    (h : ∀ H, φ H = 0 → ψ H = 0) (hψ : ∀ a, ψ (C a) = a)
    (A B T : MvPolynomial (Fin 2) K) (hB : φ B ≠ 0) (hB' : ψ B ≠ 0)
    (ht : IsIntegral ℤ (ψ T)) (D : ℕ) (p : Polynomial (Polynomial K)) (hp : p.Monic)
    (hD : ∀ n j, IsIntegral ℤ ((D : K) * (p.coeff n).coeff j))
    (he : p.eval₂ (Polynomial.eval₂RingHom (φ.comp C) (φ T)) (φ A / φ B) = 0) :
    IsIntegral ℤ ((D : K) * (ψ A / ψ B)) := by
  let g := Polynomial.eval₂RingHom C T
  have hφg : φ.comp g = Polynomial.eval₂RingHom (φ.comp C) (φ T) := by
    apply Polynomial.ringHom_ext
    · intro a
      change φ (Polynomial.eval₂ C T (Polynomial.C a)) = Polynomial.eval₂ _ _ _
      rw [Polynomial.eval₂_C, Polynomial.eval₂_C, RingHom.comp_apply]
    · change φ (Polynomial.eval₂ C T Polynomial.X) = Polynomial.eval₂ _ _ _
      rw [Polynomial.eval₂_X, Polynomial.eval₂_X]
  have hψg : ψ.comp g = Polynomial.evalRingHom (ψ T) := by
    apply Polynomial.ringHom_ext
    · intro a
      change ψ (Polynomial.eval₂ C T (Polynomial.C a)) = Polynomial.eval _ _
      rw [Polynomial.eval₂_C, Polynomial.eval_C, hψ]
    · change ψ (Polynomial.eval₂ C T Polynomial.X) = Polynomial.eval _ _
      rw [Polynomial.eval₂_X, Polynomial.eval_X]
  have hx := specializeMonic φ ψ h A B hB hB' (p.map g) (hp.map g)
    (by rw [Polynomial.eval₂_map, hφg]; exact he)
  rw [Polynomial.eval₂_map, hψg, Polynomial.eval₂_eq_eval_map] at hx
  refine integralScaledRoot D _ (hp.map _) ?_ _ hx
  intro n
  rw [Polynomial.coeff_map]
  change IsIntegral ℤ ((D : K) * (p.coeff n).eval (ψ T))
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply IsIntegral.sum
  intro j _
  rw [← mul_assoc]
  exact (hD n j).mul (ht.pow j)

/-- Clear the common plane denominator before specializing the cubic equation. -/
private theorem specializeCubic {K F : Type} [Field K] [Field F]
    (φ : MvPolynomial (Fin 2) K →+* F) (ψ : MvPolynomial (Fin 2) K →+* K)
    (h : ∀ H, φ H = 0 → ψ H = 0) (hψ : ∀ a, ψ (C a) = a)
    (A Y B : MvPolynomial (Fin 2) K) (hB : φ B ≠ 0) (hB' : ψ B ≠ 0)
    (a b c : K)
    (he : (φ Y / φ B)^2 = (φ A / φ B)^3 + φ (C a)*(φ A / φ B)^2 +
      φ (C b)*(φ A / φ B) + φ (C c)) :
    (ψ Y / ψ B)^2 = (ψ A / ψ B)^3 + a*(ψ A / ψ B)^2 + b*(ψ A / ψ B) + c := by
  let H := Y^2*B - (A^3 + C a*A^2*B + C b*A*B^2 + C c*B^3)
  have hz : φ H = 0 := by
    unfold H
    simp only [map_sub, map_add, map_mul, map_pow, sub_eq_zero]
    field_simp at he
    linear_combination he
  have hz' := h H hz
  unfold H at hz'
  simp only [map_sub, map_add, map_mul, map_pow, hψ, sub_eq_zero] at hz'
  field_simp
  linear_combination hz'

/-- The projection and cubic relations suffice for both integral coordinates at each point. -/
private theorem integralCubicSpecialization {K F : Type} [Field K] [NumberField K] [Field F]
    (φ : MvPolynomial (Fin 2) K →+* F) (ψ : MvPolynomial (Fin 2) K →+* K)
    (h : ∀ H, φ H = 0 → ψ H = 0) (hψ : ∀ a, ψ (C a) = a)
    (A Y B T : MvPolynomial (Fin 2) K) (hB : φ B ≠ 0) (hB' : ψ B ≠ 0)
    (ht : IsIntegral ℤ (ψ T)) (D : ℕ) (p : Polynomial (Polynomial K)) (hp : p.Monic)
    (hD : ∀ n j, IsIntegral ℤ ((D : K) * (p.coeff n).coeff j))
    (he : p.eval₂ (Polynomial.eval₂RingHom (φ.comp C) (φ T)) (φ A / φ B) = 0)
    (a b c : K) (ha : IsIntegral ℤ ((D : K)^2*a)) (hb : IsIntegral ℤ ((D : K)^4*b))
    (hc : IsIntegral ℤ ((D : K)^6*c))
    (hxy : (φ Y / φ B)^2 = (φ A / φ B)^3 + φ (C a)*(φ A / φ B)^2 +
      φ (C b)*(φ A / φ B) + φ (C c)) :
    let x := ψ (C ((D : K)^2) * A) / ψ B
    let y := (D : K)^3 * (ψ Y / ψ B)
    IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      y^2 = x^3 + ((D : K)^2*a)*x^2 + ((D : K)^4*b)*x + (D : K)^6*c := by
  intro x y
  have hx : x = (D : K)^2 * (ψ A / ψ B) := by
    unfold x
    rw [map_mul, hψ, mul_div_assoc]
  have hi : IsIntegral ℤ x := by
    rw [hx, pow_two, mul_assoc]
    exact (isIntegral_natCast D).mul (integralFromProjection φ ψ h hψ A B T hB hB' ht D p hp hD he)
  have hy := scaleCubicEquation (D : K) _ _ _ _ _
    (specializeCubic φ ψ h hψ A Y B hB hB' a b c hxy)
  rw [← hx] at hy
  refine ⟨hi, IsIntegral.of_pow (n := 2) (by decide) ?_, hy⟩
  rw [hy]
  exact (((hi.pow 3).add (ha.mul (hi.pow 2))).add (hb.mul hi)).add hc

/-- The first n coefficients in a uniformizer detect divisibility by its nth power. -/
private theorem jetDivisibility {T : Type} [CommRing T] [IsLocalRing T] [Algebra Qbar T]
    (π : T) (hm : Ideal.span {π} = IsLocalRing.maximalIdeal T)
    (e : T →ₐ[Qbar] PowerSeries Qbar) (he : e π = PowerSeries.X)
    (hu : ∀ a, IsUnit (e a) ↔ IsUnit a) (n : ℕ) (x : T)
    (hx : ∀ j < n, PowerSeries.coeff j (e x) = 0) : π^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h : x ∈ IsLocalRing.maximalIdeal T := by
      change ¬ IsUnit x
      rw [← hu, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hx 0 (by omega)]
      simp
    rw [← hm, Ideal.mem_span_singleton] at h
    obtain ⟨y,rfl⟩ := h
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply ih
    intro j hj
    simpa only [map_mul, he, PowerSeries.coeff_succ_X_mul] using hx (j+1) (by omega)

/-- A free polynomial module whose reduction at zero is detected by n jets has rank at most n. -/
private theorem rankBoundByJets {A : Type} [CommRing A] [Algebra (Polynomial Qbar) A]
    [Module.Finite (Polynomial Qbar) A] [Module.Free (Polynomial Qbar) A]
    (e : A →+* PowerSeries Qbar)
    (hc : ∀ c : Qbar, e (algebraMap (Polynomial Qbar) A (Polynomial.C c)) =
      algebraMap Qbar (PowerSeries Qbar) c) (n : ℕ)
    (hd : ∀ x, (∀ j < n, PowerSeries.coeff j (e x) = 0) →
      ∃ y : A, x = (Polynomial.X : Polynomial Qbar) • y) :
    Module.finrank (Polynomial Qbar) A ≤ n := by
  let d := Module.finrank (Polynomial Qbar) A
  let b := Module.finBasis (Polynomial Qbar) A
  let L : (Fin d → Qbar) →ₗ[Qbar] (Fin n → Qbar) :=
    { toFun := fun c j => ∑ i, c i * PowerSeries.coeff j.val (e (b i))
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro c hz
    let x := b.equivFun.symm (fun i => Polynomial.C (c i))
    have hex : e x = ∑ i, c i • e (b i) := by
      unfold x
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, map_mul, hc, Algebra.smul_def]
    obtain ⟨y,hy⟩ := hd x (fun j hj => by
      rw [hex, map_sum]
      simpa only [map_smul, smul_eq_mul] using
        (show (∑ i, c i * PowerSeries.coeff j (e (b i))) = 0 from congrFun hz ⟨j,hj⟩))
    have h := congrArg b.equivFun hy
    rw [show x = _ from rfl, LinearEquiv.apply_symm_apply, map_smul] at h
    ext i
    have hi : Polynomial.C (c i) = Polynomial.X * b.equivFun y i := congrFun h i
    simpa using congrArg Polynomial.constantCoeff hi
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj

/-- A function regular off q with pole bounded by n has degree at most n.
Reduce an integral basis for the reciprocal parameter modulo that parameter. -/
private theorem singlePoleDegree (M : CurveModel) (hg : M.genus = 1) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (u : M.K) (hu : Transcendental Qbar u)
    (hoff : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) u)
    (n : ℕ) (hn : IsLocalization.IsInteger (M.X.presheaf.stalk q)
      (algebraMap _ M.K π ^ n * u)) :
    Module.finrank (IntermediateField.adjoin Qbar {u}) M.K ≤ n := by
  let T := M.X.presheaf.stalk q
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  have := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian M.π
  have hnon : ¬ IsUnit π := show π ∈ IsLocalRing.maximalIdeal T by
    rw [← hm]; exact Ideal.mem_span_singleton_self _
  have hq := (stalkJetCriterion M q ⟨π,hπ,hnon⟩).1
  obtain ⟨e,_,he,he'⟩ := branchExpansion π hπ hm (closedPointScalar M q hq)
  let t := u⁻¹
  have ht : Transcendental Qbar t := fun h => hu (IsAlgebraic.inv_iff.mp h)
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have huq : q ∈ parameterOpen M t := by
    have hv := parameterOpen_cover M t
    have h : q ∈ parameterOpen M t ⊔ parameterOpen M t⁻¹ := by rw [hv]; trivial
    rcases h with h|h
    · exact h
    have hglob : ∀ x : M.X, IsLocalization.IsInteger (M.X.presheaf.stalk x) u := by
      intro x
      by_cases hx : x = q
      · subst x
        rw [show t⁻¹ = u from inv_inv _] at h
        exact h
      · exact hoff x hx
    obtain ⟨c,hc⟩ := pencilConstant M (by omega) t u
      ((pencilRing_iff _ _ _).mpr (fun x _ => hglob x))
      ((pencilRing_iff _ _ _).mpr (fun x _ => hglob x))
    exact (hu (hc ▸ isAlgebraic_algebraMap c)).elim
  have heq : IntermediateField.adjoin Qbar {u} = IntermediateField.adjoin Qbar {t} := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    · simpa [t] using (IntermediateField.adjoin Qbar {t}).inv_mem
        (IntermediateField.mem_adjoin_simple_self Qbar t)
    · exact (IntermediateField.adjoin Qbar {u}).inv_mem (IntermediateField.mem_adjoin_simple_self Qbar u)
  let R := Polynomial Qbar
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  let _ := paramAlgebra t
  let A := parameterRing t
  obtain ⟨s,hs,hfin⟩ := curveParameter M
  have hf := parameterFiniteOfTranscendental s t hs hfin ht
  have := paramFraction t ht
  have : IsScalarTower R (IntermediateField.adjoin Qbar {t}) M.K :=
    IsScalarTower.of_algebraMap_eq fun p => (paramAlgebra_eval t p).symm
  have : Module.IsTorsionFree R M.K :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr (transcendental_iff_injective.mp ht)
  have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
  obtain ⟨hfinA,hfree,_,_⟩ := parameterClosure t ht hf
  have hreg (a : A) := (pencilRing_iff M t _).mp ((parameterOpen_sections M t _).mpr a.property)
  obtain ⟨i,hi⟩ := factorThroughEmbedding (algebraMap A M.K) (algebraMap T M.K)
    (IsFractionRing.injective T M.K) (fun a => hreg a q huq)
  rw [heq, ← IsIntegralClosure.rank R (IntermediateField.adjoin Qbar {t}) M.K A]
  apply rankBoundByJets (e.toRingHom.comp i) _ n
  · intro a ha
    obtain ⟨b,hb⟩ := jetDivisibility π hm e he he' n (i a) ha
    have hdiv : u * a.val ∈ A := by
      rw [← parameterOpen_sections, ← pencilRing, pencilRing_iff]
      intro x hx
      by_cases heq : x = q
      · subst x
        obtain ⟨v,hv⟩ := hn
        refine ⟨v*b, ?_⟩
        change algebraMap T M.K (v*b) = u * algebraMap A M.K a
        rw [map_mul, hv, ← hi, hb, map_mul, map_pow]
        ring
      · obtain ⟨v,hv⟩ := hoff x heq
        obtain ⟨w,hw⟩ := hreg a x hx
        exact ⟨v*w, by rw [map_mul, hv, hw]⟩
    refine ⟨⟨_,hdiv⟩,Subtype.ext ?_⟩
    change a.val = Polynomial.aeval t (Polynomial.X : R) * (u * a.val)
    rw [Polynomial.aeval_X]
    exact (inv_mul_cancel_left₀ (show u ≠ 0 from fun h => ht₀ (by simp [t,h])) _).symm
  · intro c
    have h : i (algebraMap R A (Polynomial.C c)) = algebraMap Qbar T c := by
      apply IsFractionRing.injective T M.K
      rw [hi, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact Polynomial.aeval_C _ _
    rw [RingHom.comp_apply, h]
    exact e.commutes c

/-- The order of a nonzero polynomial in a double zero is even. -/
private theorem evenPolynomialOrder {T : Type} [CommRing T] [IsLocalRing T] [Algebra Qbar T]
    (π z : T) (hπ : ¬ IsUnit π) (hz : IsUnit z) (p : Polynomial Qbar) (hp : p ≠ 0) :
    ∃ (n : ℕ) (a : T), IsUnit a ∧ Polynomial.aeval (π^2*z) p = π^(2*n)*a := by
  obtain ⟨r,hr,hr'⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  simp only [map_zero, sub_zero, Polynomial.X_dvd_iff] at hr hr'
  let e := IsLocalRing.residue T
  have he : e π = 0 := (IsLocalRing.residue_eq_zero_iff π).mpr hπ
  have hunit : IsUnit (Polynomial.aeval (π^2*z) r) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    let f := IsScalarTower.toAlgHom Qbar T (IsLocalRing.ResidueField T)
    change f (Polynomial.aeval (π^2*z) r) ≠ 0
    rw [← Polynomial.aeval_algHom_apply, map_mul, map_pow, show f π = 0 from he,
      zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, Polynomial.aeval_def,
      Polynomial.eval₂_at_zero]
    exact (map_ne_zero_iff _ (algebraMap Qbar _).injective).mpr hr'
  refine ⟨p.rootMultiplicity 0, z^(p.rootMultiplicity 0)*Polynomial.aeval (π^2*z) r,
    (hz.pow _).mul hunit, ?_⟩
  conv => lhs; rw [hr]
  rw [map_mul, map_pow, Polynomial.aeval_X, mul_pow, pow_mul, mul_assoc]

/-- Two expressions as a power of a nonunit times a unit have the same exponent. -/
private theorem equalPoleExponents {T : Type} [CommRing T] [IsDomain T]
    {π a b : T} (hπ : π ≠ 0) (hn : ¬ IsUnit π) (ha : IsUnit a) (hb : IsUnit b)
    {m n : ℕ} (h : π^m*a = π^n*b) : m = n := by
  have hle {i j : ℕ} {v w : T} (hv : IsUnit v) (he : π^i*v = π^j*w) : j ≤ i := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hlt
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc] at he
    exact hn (isUnit_of_mul_isUnit_left ((mul_left_cancel₀ (pow_ne_zero i hπ) he) ▸ hv))
  exact le_antisymm (hle hb h.symm) (hle ha h)

/-- The odd pole of v excludes membership in the field of the double-pole function u. -/
private theorem oddPoleNotRational (M : CurveModel) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0) (hn : ¬ IsUnit π) (u v : M.K)
    (hu : ∃ a : M.X.presheaf.stalk q, IsUnit a ∧
      algebraMap _ M.K π ^ 2 * u = algebraMap _ M.K a)
    (hv : ∃ b : M.X.presheaf.stalk q, IsUnit b ∧
      algebraMap _ M.K π ^ 3 * v = algebraMap _ M.K b) :
    v ∉ IntermediateField.adjoin Qbar {u} := by
  let T := M.X.presheaf.stalk q
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  let i := IsScalarTower.toAlgHom Qbar T M.K
  have hi : Function.Injective i := IsFractionRing.injective T M.K
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := hu
  obtain ⟨b,hb,hv'⟩ := hv
  have hπ' : i π ≠ 0 := (map_ne_zero_iff _ hi).mpr hπ
  have ha' : i (a : T) ≠ 0 := (a.isUnit.map i).ne_zero
  have hv₀ : v ≠ 0 := by
    intro h
    apply (hb.map i).ne_zero
    rw [← show i π ^ 3 * v = i b from hv', h, mul_zero]
  have ht : u⁻¹ = i (π^2 * (↑a⁻¹ : T)) := by
    change i π ^ 2 * u = i ↑a at ha
    rw [map_mul, map_pow, show i (↑a⁻¹ : T) = (i ↑a)⁻¹ by
      apply mul_left_cancel₀ ha'
      rw [← map_mul, Units.mul_inv, map_one, mul_inv_cancel₀ ha'], ← ha,
      mul_inv_rev, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ'), mul_one]
  intro hvu
  have hle : IntermediateField.adjoin Qbar {u} ≤ IntermediateField.adjoin Qbar {u⁻¹} := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    simpa using (IntermediateField.adjoin Qbar {u⁻¹}).inv_mem
      (IntermediateField.mem_adjoin_simple_self Qbar u⁻¹)
  obtain ⟨p,r,hpr⟩ := (IntermediateField.mem_adjoin_simple_iff Qbar v).mp (hle hvu)
  have hp : p ≠ 0 := by rintro rfl; simp [hv₀] at hpr
  have hr : r ≠ 0 := by rintro rfl; simp [hv₀] at hpr
  have hr' : Polynomial.aeval u⁻¹ r ≠ 0 := by
    intro h
    rw [h, div_zero] at hpr
    exact hv₀ hpr
  obtain ⟨m,d,hd,hd'⟩ := evenPolynomialOrder π _ hn (a⁻¹).isUnit p hp
  obtain ⟨n,e,he,he'⟩ := evenPolynomialOrder π _ hn (a⁻¹).isUnit r hr
  replace hpr := (eq_div_iff hr').mp hpr
  rw [ht, Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, hd', he'] at hpr
  have heq : π^(2*n)*(b*e) = π^(3+2*m)*d := by
    apply hi
    rw [pow_add, mul_assoc (π^3), map_mul, map_mul, map_mul, ← show i π ^ 3 * v = i b from hv',
      ← hpr, map_mul, map_pow i π 3]
    ring
  have := equalPoleExponents hπ hn (hb.mul he) hd heq
  omega

/-- Positive genus rules out a single simple pole by the degree bound. -/
private theorem singlePoleDegreeLower (M : CurveModel) (hg : M.genus = 1)
    (u : M.K) (hu : Transcendental Qbar u) :
    2 ≤ Module.finrank (IntermediateField.adjoin Qbar {u}) M.K := by
  obtain ⟨s,hs,hfin⟩ := curveParameter M
  have := parameterFiniteOfTranscendental s u hs hfin hu
  have hpos := Module.finrank_pos (R := IntermediateField.adjoin Qbar {u}) (M := M.K)
  by_contra h
  have he : Module.finrank (IntermediateField.adjoin Qbar {u}) M.K = 1 := by omega
  exact Nat.one_ne_zero (hg.symm.trans (rationalGenusZero M u hu
    (IntermediateField.finrank_eq_one_iff_eq_top.mp he)))

/-- A nonzero leading coefficient at a positive pole order implies transcendence. -/
private theorem transcendentalOfPole (M : CurveModel) (q : M.X)
    (π : M.X.presheaf.stalk q) (hn : ¬ IsUnit π) (u : M.K) (n : ℕ)
    (hu : ∃ a : M.X.presheaf.stalk q, IsUnit a ∧
      algebraMap _ M.K π ^ (n+1) * u = algebraMap _ M.K a) :
    Transcendental Qbar u := by
  let T := M.X.presheaf.stalk q
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  intro h
  obtain ⟨c,hc⟩ := (isAlgebraic_iff_isIntegral.mp h).mem_range_algebraMap_of_minpoly_splits
    (K := Qbar) (IsAlgClosed.splits _)
  obtain ⟨a,ha,he⟩ := hu
  rw [← hc, IsScalarTower.algebraMap_apply Qbar T M.K, ← map_pow, ← map_mul] at he
  have hu' := IsFractionRing.injective T M.K he
  rw [← hu', pow_succ', mul_assoc] at ha
  exact hn (isUnit_of_mul_isUnit_left ha)

/-- One common denominator of size b costs at most six extra copies of b under scaling. -/
private theorem smallScaledCoefficient {K : Type} [Field K] {b D : ℕ} (hD : D ≤ 2^b)
    (n : ℕ) (hn : n ≤ 6) {x : K} (hx : small b x) :
    small (7*b) ((D : K)^n*x) := by
  obtain ⟨m,hm,hm',hi,hσ⟩ := hx
  have hb : b ≤ 7*b := by omega
  refine ⟨m,hm,hm'.trans (Nat.pow_le_pow_right (by decide) hb),?_,?_⟩
  · rw [mul_left_comm]
    exact ((isIntegral_natCast D).pow _).mul hi
  · intro σ
    have hD' : (D : ℝ) ≤ 2^b := by exact_mod_cast hD
    rw [mul_left_comm, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ ((2 : ℝ)^b)^n * 2^b := by gcongr; exact hσ σ
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

/-- The scaled coefficients have both required bounds, including integrality. -/
private theorem scaledCoefficient {K : Type} [Field K] {b D : ℕ} (hD : D ≤ 2^b)
    (n : ℕ) (hn : n+1 ≤ 6) {x : K} (hx : IsIntegral ℤ ((D : K)*x) ∧ small b x) :
    IsIntegral ℤ ((D : K)^(n+1)*x) ∧ small (7*b) ((D : K)^(n+1)*x) := by
  refine ⟨?_, smallScaledCoefficient hD _ hn hx.2⟩
  rw [pow_succ, mul_assoc]
  exact ((isIntegral_natCast D).pow _).mul hx.1

/-- A fixed increase in the budget exponent absorbs the weights of the change of variables. -/
private theorem scaledBudget (f : Equation) (k : ℕ) : 7 * budget f k ≤ budget f (k+3) := by
  unfold budget
  rw [pow_add, mul_comm 7]
  apply Nat.mul_le_mul_left
  exact (show 7 ≤ 2^3 by decide).trans (Nat.pow_le_pow_left (by omega) _)

/-- Assemble all eight fields of `Good` from the unscaled plane presentation. -/
private theorem goodScaledCubic {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar) (k : ℕ)
    (hk : Module.finrank ℚ K ≤ f.totalDegree)
    (hdisc : (NumberField.discr K).natAbs ≤ 2 ^ budget f k)
    (A Y B : MvPolynomial (Fin 2) K) (a b c : K)
    (hforms : ∀ H ∈ [A,B], H.totalDegree ≤ 3 * (f.totalDegree - 2) ∧
      ∀ m, small (budget f k) (H.coeff m))
    (D : ℕ) (hD : 0 < D) (hsize : D ≤ 2 ^ budget f k)
    (hcoeff : ∀ z ∈ [a,b,c], IsIntegral ℤ ((D : K)*z) ∧ small (budget f k) z)
    (hsep : a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0)
    (j : ℤ) (p : Polynomial (Polynomial K)) (hp : p.Monic)
    (hclear : ∀ n l, IsIntegral ℤ ((D : K) * (p.coeff n).coeff l))
    (h : let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
         let T := X 0 + C (j : K) * X 1
         let x := φ A / φ B
         φ B ≠ 0 ∧ Transcendental Qbar x ∧
           (φ Y / φ B)^2 = x^3 + φ (C a)*x^2 + φ (C b)*x + φ (C c) ∧
           p.eval₂ (Polynomial.eval₂RingHom (φ.comp C) (φ T)) x = 0) :
    ∃ N, Good f (budget f (k+3)) N := by
  let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
  let T : MvPolynomial (Fin 2) K := X 0 + C (j : K) * X 1
  let A' := C ((D : K)^2)*A
  have hD' : (D : K) ≠ 0 := by exact_mod_cast hD.ne'
  obtain ⟨hB,hx,hxy,he⟩ := h
  have hx' : Transcendental Qbar (φ A' / φ B) := by
    have hz : φ (C ((D : K)^2)) ≠ 0 := by
      rw [eval₂Hom_C]
      exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (pow_ne_zero _ hD')
    intro h'
    apply hx
    change IsAlgebraic Qbar (φ A / φ B)
    unfold A' at h'
    rw [map_mul, mul_div_assoc] at h'
    rw [← mul_div_cancel_left₀ (φ A / φ B) hz, div_eq_mul_inv]
    apply h'.mul
    rw [IsAlgebraic.inv_iff, eval₂Hom_C]
    exact isAlgebraic_algebraMap (σ ((D : K)^2))
  obtain ⟨hden,hnc⟩ := properCubicFibres M r s hf σ A' B ⟨hB,hx'⟩
  have ha := scaledCoefficient hsize 1 (by decide) (hcoeff a (by simp))
  have hb := scaledCoefficient hsize 3 (by decide) (hcoeff b (by simp))
  have hc := scaledCoefficient hsize 5 (by decide) (hcoeff c (by simp))
  have hm {z : K} (hz : small (7 * budget f k) z) : small (budget f (k+3)) z := by
    obtain ⟨d,hd,hb,hi,hs⟩ := hz
    exact ⟨d,hd,hb.trans (Nat.pow_le_pow_right (by decide) (scaledBudget f k)),hi,
      fun τ => (hs τ).trans (pow_le_pow_right₀ (by norm_num) (scaledBudget f k))⟩
  refine ⟨⟨K,A',B,(D : K)^2*a,(D : K)^4*b,(D : K)^6*c⟩,hk,
    hdisc.trans (Nat.pow_le_pow_right (by decide) (by have := scaledBudget f k; omega)),
    ?_,?_,scaleCubicDiscriminant _ _ _ _ hD' hsep,hden,hnc,?_⟩
  · change ∀ H ∈ [A',B], _
    intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with hH | hH <;> subst H
    · obtain ⟨hd,hs⟩ := hforms A (by simp)
      refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hd),fun m => ?_⟩
      unfold A'
      rw [coeff_C_mul]
      exact hm (smallScaledCoefficient hsize 2 (by decide) (hs m))
    · obtain ⟨hd,hs⟩ := hforms B (by simp)
      refine ⟨hd,fun m => hm ?_⟩
      simpa using smallScaledCoefficient hsize 0 (by decide) (hs m)
  · change ∀ z ∈ [(D : K)^2*a,(D : K)^4*b,(D : K)^6*c], _
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨ha.1,hm ha.2⟩
    · exact ⟨hb.1,hm hb.2⟩
    · exact ⟨hc.1,hm hc.2⟩
  · intro P hP _ hB'
    let ψ := eval (fun i => (P i : K))
    have ht : IsIntegral ℤ (ψ T) := by
      simp only [ψ,T,map_add,map_mul,eval_X,eval_C]
      exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul (isIntegral_intCast _))
    exact ⟨_,integralCubicSpecialization φ ψ (planeSpecialization hi M r s hr hf σ P hP)
      (fun _ => eval_C _) A Y B T hB hB' ht D p hp hclear he a b c ha.1 hb.1 hc.1 hxy⟩

/-- A function with at most a simple pole at q is constant in genus one. -/
private theorem simplePoleConstant (M : CurveModel) (hg : M.genus = 1) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (u : M.K) (hoff : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) u)
    (hn : IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π * u)) :
    ∃ c : Qbar, algebraMap Qbar M.K c = u := by
  by_cases h : IsAlgebraic Qbar u
  · exact (isAlgebraic_iff_isIntegral.mp h).mem_range_algebraMap_of_minpoly_splits
      (K := Qbar) (IsAlgClosed.splits _)
  have h₁ := singlePoleDegree M hg q π hπ hm u h hoff 1 (by rwa [pow_one])
  have h₂ := singlePoleDegreeLower M hg u h
  omega

/-- A germ of order one is a separating parameter, and q is off its reciprocal chart. -/
private theorem uniformizerParameter (M : CurveModel) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0) (hn : ¬ IsUnit π) :
    let t := algebraMap _ M.K π
    Transcendental Qbar t ∧ q ∉ parameterOpen M t⁻¹ := by
  intro t
  let T := M.X.presheaf.stalk q
  have hi := IsFractionRing.injective T M.K
  have ht : t ≠ 0 := (map_ne_zero_iff _ hi).mpr hπ
  have h := transcendentalOfPole M q π hn t⁻¹ 0
    ⟨1,isUnit_one,by rw [map_one, pow_one]; exact mul_inv_cancel₀ ht⟩
  refine ⟨fun ha => h (IsAlgebraic.inv_iff.mpr ha), ?_⟩
  rintro ⟨a,ha⟩
  apply hn
  apply IsUnit.of_mul_eq_one a
  apply hi
  rw [map_mul, ha, map_one]
  exact mul_inv_cancel₀ ht

/-- A simple principal part supported at q spans the one-dimensional obstruction space. -/
private theorem poleClassSpans (M : CurveModel) (hg : M.genus = 1) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (t : M.K) (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (htπ : algebraMap _ M.K π = t)
    (a : pencilRing M t) (ha : t⁻¹ * a.val ∉ pencilRing M t)
    (hoff : ∀ x ∈ parameterOpen M t, x ≠ q →
      IsLocalization.IsInteger (M.X.presheaf.stalk x) (t⁻¹ * a.val)) :
    ∀ w : parameterQuotient M t, ∃ c : Qbar, c • pencilBoundary M t 1 a = w := by
  have hfin := parameterQuotient_finite M t ht hf
  obtain ⟨E,_⟩ := parameterClassAnnihilator_iff M t ht hf
  have hdim : Module.finrank Qbar (parameterQuotient M t) = 1 := by
    rw [← Subspace.dual_finrank_eq, ← E.finrank_eq]
    exact hg
  suffices hne : pencilBoundary M t 1 a ≠ 0 from (finrank_eq_one_iff_of_nonzero' _ hne).mp hdim
  intro hz
  rw [pencilBoundary_zero_iff, pow_one] at hz
  obtain ⟨y,hy,z,hz,hzy⟩ := Submodule.mem_sup.mp hz
  have hq : q ∈ parameterOpen M t := ⟨π,htπ⟩
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hsub : z = t⁻¹*a.val - y := by rw [← hzy,add_sub_cancel_left]
  have hreg (x : M.X) (hx : x ≠ q) : IsLocalization.IsInteger (M.X.presheaf.stalk x) z := by
    have h : x ∈ parameterOpen M t ⊔ parameterOpen M t⁻¹ := by rw [parameterOpen_cover]; trivial
    rcases h with h|h
    · rw [hsub]
      exact (algebraMap (M.X.presheaf.stalk x) M.K).range.sub_mem (hoff x h hx)
        ((pencilRing_iff M t _).mp hy x h)
    · exact (pencilRing_iff M t⁻¹ _).mp hz x h
  have hsimple : IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π * z) := by
    rw [htπ, hsub, mul_sub, mul_inv_cancel_left₀ ht₀]
    exact (algebraMap (M.X.presheaf.stalk q) M.K).range.sub_mem
      ((pencilRing_iff _ _ _).mp a.property q hq)
      (IsLocalization.isInteger_mul ⟨π,htπ⟩ ((pencilRing_iff _ _ _).mp hy q hq))
  obtain ⟨c,hc⟩ := simplePoleConstant M hg q π hπ hm z hreg hsimple
  apply ha
  rw [← hzy, ← hc]
  exact (pencilRing M t).add_mem hy (by
    simpa only [Algebra.smul_def,mul_one] using (pencilRing M t).smul_mem c (pencilRing_basic M t).1)

/-- The single-point Riemann–Roch construction in genus one. Correct the nth
power of a local simple pole by a multiple of that pole and a regular chart function. -/
private theorem genusOnePole (M : CurveModel) (hg : M.genus = 1) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q)) (n : ℕ) :
    ∃ u : M.K, (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) u) ∧
      ∃ z : M.X.presheaf.stalk q, IsUnit z ∧ algebraMap _ M.K π ^ (n+2) * u = algebraMap _ M.K z := by
  let T := M.X.presheaf.stalk q
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  let t := algebraMap T M.K π
  have hn : ¬ IsUnit π := show π ∈ IsLocalRing.maximalIdeal T by
    rw [← hm]; exact Ideal.mem_span_singleton_self _
  obtain ⟨ht,_⟩ := uniformizerParameter M q π hπ hn
  change Transcendental Qbar t at ht
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hq : q ∈ parameterOpen M t := ⟨π,rfl⟩
  obtain ⟨s,hs,hfin⟩ := curveParameter M
  have hf := parameterFiniteOfTranscendental s t hs hfin ht
  obtain ⟨a,ha,hoff,_⟩ := parameterPole M t ht hf q π hn rfl
  rw [← parameterOpen_sections] at ha
  have hareg := (parameterOpen_sections M t _).mpr a.property
  obtain ⟨v,hv⟩ := (pencilRing_iff _ _ _).mp hareg q hq
  have hv' : IsUnit v := by
    by_contra h
    have hmem : v ∈ Ideal.span {π} := by rw [hm]; exact h
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hmem
    apply ha
    rw [← pencilRing, pencilRing_iff]
    intro x hx
    by_cases heq : x = q
    · subst x
      refine ⟨w,?_⟩
      rw [← hv, map_mul]
      exact (inv_mul_cancel_left₀ ht₀ _).symm
    · exact hoff x hx heq
  let w : pencilRing M t := ⟨a.val^(n+2), (parameterOpen_sections M t _).mpr
    (pow_mem a.property _)⟩
  obtain ⟨c,hc⟩ := poleClassSpans M hg q π hπ hm t ht hf rfl ⟨a.val,hareg⟩ ha hoff
    (pencilBoundary M t (n+2) w)
  have hz : t⁻¹^(n+2)*a.val^(n+2) - c • (t⁻¹*a.val) ∈ pencilRing M t ⊔ pencilRing M t⁻¹ := by
    have hzero := sub_eq_zero.mpr hc.symm
    unfold pencilBoundary at hzero
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_smul, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
    change t⁻¹^(n+2)*a.val^(n+2) - c • (t⁻¹^1*a.val) ∈ pencilRing M t ⊔ pencilRing M t⁻¹ at hzero
    rwa [pow_one] at hzero
  obtain ⟨y,hy,u,hu,h⟩ := Submodule.mem_sup.mp hz
  have hu' : u = (t⁻¹*a.val)^(n+2) - c • (t⁻¹*a.val) - y := by
    rw [mul_pow,← h,add_sub_cancel_left]
  refine ⟨u,?_,?_⟩
  · intro x hx
    have hcov : x ∈ parameterOpen M t ⊔ parameterOpen M t⁻¹ := by rw [parameterOpen_cover]; trivial
    rcases hcov with hcov|hcov
    · let _ := stalkConstants M x
      have := stalkConstants_tower M x
      let R := M.X.presheaf.stalk x
      let S := (algebraMap R M.K).range
      have hb : t⁻¹*a.val ∈ S := hoff x hcov hx
      have hc' : algebraMap Qbar M.K c ∈ S :=
        ⟨_,(IsScalarTower.algebraMap_apply Qbar R M.K c).symm⟩
      rw [hu', Algebra.smul_def]
      exact S.sub_mem (S.sub_mem (pow_mem hb _) (S.mul_mem hc' hb))
        ((pencilRing_iff _ _ _).mp hy x hcov)
    · exact (pencilRing_iff _ _ _).mp hu x hcov
  · obtain ⟨d,hd⟩ := (pencilRing_iff _ _ _).mp hy q hq
    refine ⟨v^(n+2) - algebraMap Qbar T c * π^(n+1)*v - π^(n+2)*d, ?_, ?_⟩
    · rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
      have hπ' : IsLocalRing.residue T π = 0 := (IsLocalRing.residue_eq_zero_iff π).mpr hn
      have hv₀ : IsLocalRing.residue T v ≠ 0 := (hv'.map _).ne_zero
      dsimp only [T] at hπ' hv₀
      simp [hπ', hv₀]
    · rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        ← IsScalarTower.algebraMap_apply, hv, hd, hu', Algebra.smul_def]
      change t^(n+2) * _ = _ - _ * t^(n+1) * _ - t^(n+2) * _
      rw [mul_sub, mul_sub, mul_pow, ← mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ht₀), one_mul, pow_succ t (n+1)]
      field_simp

/-- Cancel one leading Laurent coefficient against a function of exact order n+1. -/
private theorem lowerPoleOrder (M : CurveModel) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (n : ℕ) (x y : M.K) (a b : M.X.presheaf.stalk q) (hb : IsUnit b)
    (hx : algebraMap _ M.K π ^ (n+1) * x = algebraMap _ M.K a)
    (hy : algebraMap _ M.K π ^ (n+1) * y = algebraMap _ M.K b) :
    ∃ (c : Qbar) (d : M.X.presheaf.stalk q),
      algebraMap _ M.K π ^ n * (x - algebraMap Qbar M.K c * y) = algebraMap _ M.K d ∧
      (IsUnit a → c ≠ 0) := by
  let T := M.X.presheaf.stalk q
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  have hn : ¬ IsUnit π := show π ∈ IsLocalRing.maximalIdeal T by
    rw [← hm]; exact Ideal.mem_span_singleton_self _
  have hq := (stalkJetCriterion M q ⟨π,hπ,hn⟩).1
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨c,hc⟩ := closedPointScalar M q hq (a * ↑v⁻¹)
  have hs := Ideal.mul_mem_right (↑v : T) _ hc
  rw [sub_mul, mul_assoc, Units.inv_mul, mul_one, ← hm, Ideal.mem_span_singleton] at hs
  obtain ⟨d,hd⟩ := hs
  refine ⟨c,d,?_,?_⟩
  · have he := congrArg (algebraMap T M.K) hd
    rw [map_sub, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, ← hx, ← hy] at he
    apply mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective T M.K)).mpr hπ)
    linear_combination he
  · intro ha h
    rw [h, map_zero, zero_mul, sub_zero] at hd
    exact hn (isUnit_of_mul_isUnit_left (hd ▸ ha))

/-- In the six distinct pole orders 0,2,3,4,5,6, expansion of v² has nonzero u³ term. -/
private theorem sixSectionRelation (M : CurveModel) (hg : M.genus = 1) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (u v : M.K)
    (hou : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) u)
    (hov : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) v)
    (hu : ∃ a : M.X.presheaf.stalk q, IsUnit a ∧
      algebraMap _ M.K π ^ 2 * u = algebraMap _ M.K a)
    (hv : ∃ b : M.X.presheaf.stalk q, IsUnit b ∧
      algebraMap _ M.K π ^ 3 * v = algebraMap _ M.K b) :
    ∃ c₃ c₂ c₁ c₀ b₁ b₀ : Qbar, let i := algebraMap Qbar M.K
      c₃ ≠ 0 ∧ v^2 = i c₃*u^3 + i c₂*u^2 + i c₁*u + i c₀ + (i b₁*u+i b₀)*v := by
  obtain ⟨a,ha,hu'⟩ := hu
  obtain ⟨b,hb,hv'⟩ := hv
  let i := algebraMap Qbar M.K
  obtain ⟨c₃,d₅,h₅,hc⟩ := lowerPoleOrder M q π hπ hm 5 (v^2) (u^3) (b^2) (a^3) (ha.pow 3)
    (by rw [map_pow, ← hv']; ring) (by rw [map_pow, ← hu']; ring)
  let w₅ := v^2 - i c₃*u^3
  obtain ⟨b₁,d₄,h₄,_⟩ := lowerPoleOrder M q π hπ hm 4 w₅ (u*v) d₅ (a*b) (ha.mul hb)
    h₅ (by rw [map_mul, ← hu', ← hv']; ring)
  let w₄ := w₅ - i b₁*(u*v)
  obtain ⟨c₂,d₃,h₃,_⟩ := lowerPoleOrder M q π hπ hm 3 w₄ (u^2) d₄ (a^2) (ha.pow 2)
    h₄ (by rw [map_pow, ← hu']; ring)
  let w₃ := w₄ - i c₂*u^2
  obtain ⟨b₀,d₂,h₂,_⟩ := lowerPoleOrder M q π hπ hm 2 w₃ v d₃ b hb h₃ hv'
  let w₂ := w₃ - i b₀*v
  obtain ⟨c₁,d₁,h₁,_⟩ := lowerPoleOrder M q π hπ hm 1 w₂ u d₂ a ha h₂ hu'
  rw [pow_one] at h₁
  have hoff (x : M.X) (hx : x ≠ q) :
      IsLocalization.IsInteger (M.X.presheaf.stalk x) (w₂ - i c₁*u) := by
    let R := M.X.presheaf.stalk x
    let _ := stalkConstants M x
    have := stalkConstants_tower M x
    let S := (algebraMap R M.K).range
    have hs (c : Qbar) : i c ∈ S := ⟨_,(IsScalarTower.algebraMap_apply Qbar R M.K c).symm⟩
    have hx' : u ∈ S := hou x hx
    have hy' : v ∈ S := hov x hx
    exact S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem
      (S.sub_mem (pow_mem hy' 2) (S.mul_mem (hs _) (pow_mem hx' 3)))
        (S.mul_mem (hs _) (S.mul_mem hx' hy'))) (S.mul_mem (hs _) (pow_mem hx' 2)))
          (S.mul_mem (hs _) hy')) (S.mul_mem (hs _) hx')
  obtain ⟨c₀,h₀⟩ := simplePoleConstant M hg q π hπ hm _ hoff ⟨d₁,h₁.symm⟩
  refine ⟨c₃,c₂,c₁,c₀,b₁,b₀,hc (hb.pow 2),?_⟩
  rw [h₀]
  unfold w₂ w₃ w₄ w₅ i
  ring

/-- A pole of the transcendental plane coordinate gives a branch over infinity. -/
private theorem branchAtInfinity (M : CurveModel) (hg : M.genus = 1)
    (r : M.K) (hr : Transcendental Qbar r) :
    ∃ (q : M.X) (π : M.X.presheaf.stalk q),
      ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) r ∧
      π ≠ 0 ∧ Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q) := by
  have h : ∃ q : M.X, ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) r := by
    by_contra! h
    obtain ⟨c,hc⟩ := pencilConstant M (by omega) r r
      ((pencilRing_iff _ _ _).mpr fun x _ => h x) ((pencilRing_iff _ _ _).mpr fun x _ => h x)
    exact hr (hc ▸ isAlgebraic_algebraMap c)
  obtain ⟨q,hq⟩ := h
  have hv : q ∈ parameterOpen M r ⊔ parameterOpen M r⁻¹ := by rw [parameterOpen_cover]; trivial
  obtain ⟨z,hz⟩ := Or.resolve_left hv hq
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he,map_zero,eq_comm,inv_eq_zero] at hz
    exact hr (hz ▸ isAlgebraic_zero)
  have hnu : ¬ IsUnit z := by
    rintro ⟨w,rfl⟩
    apply hq
    refine ⟨↑w⁻¹,?_⟩
    apply mul_left_cancel₀ (inv_ne_zero (show r ≠ 0 from fun h => hr (h ▸ isAlgebraic_zero)))
    rw [inv_mul_cancel₀ (show r ≠ 0 from fun h => hr (h ▸ isAlgebraic_zero)),
      ← hz, ← map_mul, Units.mul_inv, map_one]
  obtain ⟨_,⟨π,h₁,h₂⟩,he⟩ := stalkJetCriterion M q ⟨z,hz₀,hnu⟩
  exact ⟨q,π,hq,fun h => h₂ (by rw [h]; exact Ideal.zero_mem _),(he π).mp ⟨h₁,h₂⟩⟩

/-- Regularity away from the chosen pole makes x integral over the projection line. -/
private theorem projectionMonic (M : CurveModel) (q : M.X) (t x : M.K)
    (ht : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t)
    (hx : ∀ y : M.X, y ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk y) x) :
    ∃ p : Polynomial (Polynomial Qbar), p.Monic ∧
      p.eval₂ (Polynomial.aeval t).toRingHom x = 0 := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  have h : x ∈ pencilRing M t := (pencilRing_iff _ _ _).mpr
    (fun y hy => hx y (fun he => ht (he ▸ hy)))
  exact (parameterOpen_sections M t _).mp h

/-- A coefficient projection onto the smaller field that preserves one chosen nonzero
coefficient. The correction vanishes on the smaller field. -/
private theorem coefficientProjection {K : Type} [Field K] (σ : K →+* Qbar)
    (c : Qbar) (hc : c ≠ 0) :
    ∃ L : Qbar →+ K, L 1 = 1 ∧ L c ≠ 0 ∧ ∀ a x, L (σ a * x) = a * L x := by
  let _ := σ.toAlgebra
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K Qbar)
    (LinearMap.ker_eq_bot.mpr σ.injective)
  have hg' (a : K) : g (σ a) = a := LinearMap.congr_fun hg a
  have h1 : g 1 = 1 := by simpa using hg' 1
  have hs (a : K) (x : Qbar) : g (σ a * x) = a * g x := g.map_smul a x
  by_cases h : g c = 0
  · let L : Qbar →+ K :=
      { toFun := fun x => g x + g ((x - σ (g x))/c)
        map_zero' := by simp
        map_add' := by
          intro x y
          rw [map_add, map_add, add_sub_add_comm, add_div, map_add]
          ring }
    refine ⟨L,?_,?_,?_⟩
    · change g 1 + g ((1-σ (g 1))/c) = 1
      simp [h1]
    · change g c + g ((c-σ (g c))/c) ≠ 0
      simp [h,div_self hc,h1]
    · intro a x
      change g (σ a*x) + g ((σ a*x-σ (g (σ a*x)))/c) = a*(g x + g ((x-σ (g x))/c))
      rw [hs, map_mul, ← mul_sub, mul_div_assoc, hs, mul_add]
  · exact ⟨g.toAddMonoidHom,h1,h,hs⟩

/-- Apply a linear projection coefficientwise to plane forms. It commutes with
multiplication by a form over the base field, in particular by the input equation. -/
private theorem projectPlaneForms {K : Type} [Field K] (σ : K →+* Qbar)
    (L : Qbar →+ K) (hs : ∀ a x, L (σ a * x) = a * L x) :
    ∃ P : MvPolynomial (Fin 2) Qbar →+ MvPolynomial (Fin 2) K,
      (∀ H G, P (MvPolynomial.map σ H * G) = H * P G) ∧
      ∀ c H, P (C c * MvPolynomial.map σ H) = C (L c) * H := by
  classical
  let f (H : MvPolynomial (Fin 2) Qbar) := ∑ m ∈ H.support, monomial m (L (H.coeff m))
  have hf (H : MvPolynomial (Fin 2) Qbar) (m) : (f H).coeff m = L (H.coeff m) := by
    by_cases h : m ∈ H.support
    · simp [f, coeff_monomial, h]
    · have h' : H.coeff m = 0 := not_not.mp (mt mem_support_iff.mpr h)
      simp [f, coeff_monomial, h, h']
  let P : MvPolynomial (Fin 2) Qbar →+ MvPolynomial (Fin 2) K :=
    { toFun := f
      map_zero' := by ext; simp [hf]
      map_add' := by intros; ext; simp [hf] }
  refine ⟨P,?_,?_⟩
  · intro H G
    change f _ = H * f G
    ext m
    simp only [hf, coeff_mul, map_sum, coeff_map, hs]
  · intro c H
    change f _ = _
    ext m
    rw [hf, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm c, hs, mul_comm]

/-- Descend a plane identity modulo f by applying the coefficient projection to the quotient. -/
private theorem projectPlaneIdentity {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    {K : Type} [Field K] (σ : K →+* Qbar)
    (P : MvPolynomial (Fin 2) Qbar →+ MvPolynomial (Fin 2) K)
    (hP : ∀ H G, P (MvPolynomial.map σ H * G) = H * P G)
    (H : MvPolynomial (Fin 2) Qbar)
    (he : eval₂Hom (algebraMap Qbar M.K) ![r,s] H = 0) :
    eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s] (P H) = 0 := by
  have hm : H ∈ RingHom.ker (aeval (R := Qbar) ![r,s]) := he
  rw [chartKernel hi M r s hr hf, Ideal.mem_span_singleton] at hm
  obtain ⟨G,hG⟩ := hm
  have hmap : MvPolynomial.map (Int.castRingHom Qbar) f =
      MvPolynomial.map σ (MvPolynomial.map (Int.castRingHom K) f) := by
    rw [map_map, Subsingleton.elim (σ.comp (Int.castRingHom K)) (Int.castRingHom Qbar)]
  rw [hG,hmap,hP,map_mul,eval₂Hom_map_hom,Subsingleton.elim
    (((algebraMap Qbar M.K).comp σ).comp (Int.castRingHom K)) (Int.castRingHom M.K)]
  change eval₂ _ _ f * _ = 0
  rw [hf,zero_mul]

/-- Clear F₀³ before projecting. This gives the six coefficients in the field of the forms. -/
private theorem descendSixSections {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    {K : Type} [Field K] (σ : K →+* Qbar)
    (F₀ F₁ F₂ : MvPolynomial (Fin 2) K) (u v : M.K)
    (h : let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
         φ F₀ ≠ 0 ∧ u = φ F₁ / φ F₀ ∧ v = φ F₂ / φ F₀)
    (he : ∃ c₃ c₂ c₁ c₀ b₁ b₀ : Qbar, let i := algebraMap Qbar M.K
      c₃ ≠ 0 ∧ v^2 = i c₃*u^3 + i c₂*u^2 + i c₁*u + i c₀ + (i b₁*u+i b₀)*v) :
    ∃ c₃ c₂ c₁ c₀ b₁ b₀ : K, let i := (algebraMap Qbar M.K).comp σ
      c₃ ≠ 0 ∧ v^2 = i c₃*u^3 + i c₂*u^2 + i c₁*u + i c₀ + (i b₁*u+i b₀)*v := by
  obtain ⟨c₃,c₂,c₁,c₀,b₁,b₀,hc,he⟩ := he
  obtain ⟨L,h1,hne,hs⟩ := coefficientProjection σ c₃ hc
  obtain ⟨P,hP,hPC⟩ := projectPlaneForms σ L hs
  let e := eval₂Hom (algebraMap Qbar M.K) ![r,s]
  let i := (algebraMap Qbar M.K).comp σ
  let φ := eval₂Hom i ![r,s]
  let m := MvPolynomial.map (σ := Fin 2) σ
  let H := C (1 : Qbar) * m (F₂^2*F₀) - (C c₃*m (F₁^3) + C c₂*m (F₁^2*F₀) +
    C c₁*m (F₁*F₀^2) + C c₀*m (F₀^3) + C b₁*m (F₁*F₂*F₀) + C b₀*m (F₂*F₀^2))
  have h₀ : φ F₀ ≠ 0 := h.1
  have hu : φ F₁ = u * φ F₀ := ((eq_div_iff h₀).mp h.2.1).symm
  have hv : φ F₂ = v * φ F₀ := ((eq_div_iff h₀).mp h.2.2).symm
  have hH : e H = 0 := by
    have hm (G) : e (m G) = φ G := eval₂Hom_map_hom _ _ _ _
    have hC (z : Qbar) : e (C z) = algebraMap Qbar M.K z := eval₂Hom_C _ _ _
    unfold H
    simp only [map_sub, map_add, map_mul, map_pow, hC, hm, map_one, hu, hv]
    linear_combination (φ F₀)^3 * he
  have hz : φ (P H) = 0 := projectPlaneIdentity hi M r s hr hf σ P hP H hH
  refine ⟨L c₃,L c₂,L c₁,L c₀,L b₁,L b₀,hne,?_⟩
  have hc' (z : K) : φ (C z) = i z := eval₂Hom_C _ _ _
  unfold H m at hz
  simp only [map_sub P, map_add P, hPC, h1] at hz
  simp only [map_sub, map_add, map_mul, map_pow, hc', map_one, hu, hv] at hz
  apply mul_left_cancel₀ (pow_ne_zero 3 h₀)
  change _ = _ * (i _ * _ + i _ * _ + i _ * _ + i _ + (i _ * _ + i _)*v)
  linear_combination hz

/-- The geometric projection equation descends by integrality of Qbar[T] over K[T]. -/
private theorem projectionIntegralOverField (M : CurveModel) (q : M.X)
    {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar) (t x : M.K)
    (ht : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t)
    (hx : ∀ y : M.X, y ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk y) x) :
    ∃ p : Polynomial (Polynomial K), p.Monic ∧ Irreducible p ∧
      p.eval₂ (Polynomial.eval₂RingHom ((algebraMap Qbar M.K).comp σ) t) x = 0 := by
  let i := (algebraMap Qbar M.K).comp σ
  let g := Polynomial.eval₂RingHom i t
  let _ := (Polynomial.mapRingHom σ).toAlgebra
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  let _ := g.toAlgebra
  have : IsScalarTower (Polynomial K) (Polynomial Qbar) M.K := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    change Polynomial.eval₂ i t p = Polynomial.eval₂ (algebraMap Qbar M.K) t (p.map σ)
    rw [Polynomial.eval₂_map]
  have : Algebra.IsIntegral (Polynomial K) (Polynomial Qbar) := by
    constructor
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr => exact hp.add hr
    | monomial n c =>
      have hc : IsIntegral (Polynomial K) (Polynomial.C c) := by
        exact IsIntegral.map_of_comp_eq (algebraMap ℚ (Polynomial K)) Polynomial.C
          (Subsingleton.elim _ _) (Algebra.IsIntegral.isIntegral (R := ℚ) c)
      have hX : IsIntegral (Polynomial K) (Polynomial.X : Polynomial Qbar) := by
        have h : IsIntegral (Polynomial K) (algebraMap (Polynomial K) (Polynomial Qbar) Polynomial.X) :=
          isIntegral_algebraMap
        change IsIntegral (Polynomial K) (Polynomial.map σ Polynomial.X) at h
        rwa [Polynomial.map_X] at h
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact hc.mul (hX.pow n)
  have h : IsIntegral (Polynomial Qbar) x := projectionMonic M q t x ht hx
  have hi := isIntegral_trans (R := Polynomial K) _ h
  exact ⟨minpoly (Polynomial K) x, minpoly.monic hi, minpoly.irreducible hi, minpoly.aeval _ _⟩

/-- A polynomial number of short coefficients admits one polynomial-bit denominator. -/
private theorem commonCubicDenominator {K : Type} [Field K] (f : Equation) (k : ℕ)
    (S : Finset K) (hcard : S.card ≤ budget f k) (hs : ∀ x ∈ S, small (budget f k) x) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ budget f (k+k) ∧ ∀ z ∈ S, IsIntegral ℤ ((D : K)*z) := by
  classical
  choose d hd hsize hint _ using fun x : S => hs x x.property
  refine ⟨∏ x : S, d x,Finset.prod_pos (fun x _ => hd x),?_,?_⟩
  · calc
      _ ≤ (2 ^ budget f k) ^ (Finset.univ : Finset S).card :=
        Finset.prod_le_pow_card _ _ _ (fun x _ => hsize x)
      _ ≤ _ := by
        rw [Finset.card_univ, Fintype.card_coe, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        unfold budget
        rw [pow_add]
        exact Nat.mul_le_mul_left _ hcard
  · intro z hz
    let x : S := ⟨z,hz⟩
    rw [← Finset.prod_erase_mul _ d (Finset.mem_univ x), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hint x)

/-- Enlarge both size bounds when the common denominator budget is used. -/
private theorem enlargeCubicBudget {K : Type} [Field K] {b b' : ℕ} {z : K} (h : b ≤ b')
    (hz : small b z) : small b' z := by
  obtain ⟨d,hd,hb,hi,hs⟩ := hz
  exact ⟨d,hd,hb.trans (Nat.pow_le_pow_right (by decide) h),hi,
    fun τ => (hs τ).trans (pow_le_pow_right₀ (by norm_num) h)⟩

/-- The degree-two triangle gives a quadratic relation with nonzero top part. -/
private theorem conicRelation (M : CurveModel) (r s : M.K) (f : Equation)
    (hd : f.totalDegree = 2) (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) :
    ∃ a b c d e g : Qbar, let i := algebraMap Qbar M.K
      (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      i a*r^2 + i b*r*s + i c*s^2 + i d*r + i e*s + i g = 0 := by
  have restore (m : Fin 2 →₀ ℕ) : exponent (m 0) (m 1) = m := by
    ext k
    fin_cases k <;> simp [exponent]
  have bound (m) (h : m ∈ f.support) : m 0 + m 1 ≤ 2 := by
    simpa [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two, hd]
      using le_totalDegree h
  have hsum : eval₂ (Int.castRingHom M.K) ![r,s] f =
      ∑ k ∈ Finset.range 3, ∑ j ∈ Finset.range (3-k),
        (f.coeff (exponent k j) : M.K)*r^k*s^j := by
    rw [MvPolynomial.eval₂_eq', Finset.sum_sigma']
    refine Finset.sum_of_injOn (fun m => ⟨m 0, m 1⟩) ?_ ?_ ?_ ?_
    · intro a _ b _ h
      simpa only [restore] using congrArg (fun p : Σ _ : ℕ, ℕ => exponent p.1 p.2) h
    · intro m hm
      have := bound m hm
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k,j⟩ _ h
      have hz : f.coeff (exponent k j) = 0 := notMem_support_iff.mp
        (fun hm => h ⟨exponent k j, hm, by simp [exponent]⟩)
      simp [hz]
    · intro m _
      simp [restore, Fin.prod_univ_two, mul_assoc]
  refine ⟨f.coeff (exponent 2 0),f.coeff (exponent 1 1),f.coeff (exponent 0 2),
    f.coeff (exponent 1 0),f.coeff (exponent 0 1),f.coeff (exponent 0 0),?_,?_⟩
  · by_contra! h
    simp only [Int.cast_eq_zero] at h
    have hlow : f.totalDegree ≤ 1 := by
      apply Finset.sup_le
      intro m hm
      have hb := bound m hm
      have hn := mem_support_iff.mp hm
      have ha : ¬ (m 0 = 2 ∧ m 1 = 0) ∧ ¬ (m 0 = 1 ∧ m 1 = 1) ∧ ¬ (m 0 = 0 ∧ m 1 = 2) := by
        rw [← restore m] at hn
        exact ⟨fun h' => hn (by rw [h'.1,h'.2,h.1]),fun h' => hn (by rw [h'.1,h'.2,h.2.1]),
          fun h' => hn (by rw [h'.1,h'.2,h.2.2])⟩
      rw [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two]
      omega
    omega
  · rw [hsum] at hf
    norm_num [Finset.sum_range_succ] at hf
    simp only [map_intCast]
    linear_combination hf

/-- A quadratic vanishing at a transcendental element has zero coefficients. -/
private theorem quadraticCoefficients (M : CurveModel) (t : M.K) (ht : Transcendental Qbar t)
    (a b c : Qbar) (h : let i := algebraMap Qbar M.K
      i a*t^2 + i b*t + i c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hp : Polynomial.C a * Polynomial.X^2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c = 0 := by
    apply transcendental_iff_injective.mp ht
    rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_C, map_zero]
    exact h
  have hc (i : ℕ) := congrArg (fun p : Polynomial Qbar => p.coeff i) hp
  refine ⟨?_,?_,?_⟩
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow] using hc 2
  · simpa [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow] using hc 1
  · simpa [Polynomial.coeff_add] using hc 0

/-- A linear equation over the parameter field recovers the other coordinate. -/
private theorem noLinearRecovery (M : CurveModel) (hg : M.genus = 1) (r s t : M.K)
    (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤) (ht : Transcendental Qbar t)
    (h : let T := IntermediateField.adjoin Qbar {t}
         r ∈ T ∧ s ∈ T) : False := by
  have he : IntermediateField.adjoin Qbar {t} = ⊤ := by
    apply top_unique
    rw [← hrs, IntermediateField.adjoin_le_iff]
    exact Set.insert_subset h.1 (Set.singleton_subset_iff.mpr h.2)
  exact Nat.one_ne_zero (hg.symm.trans (rationalGenusZero M t ht he))

/-- Project a conic along a direction on its quadratic part. The remaining equation
is linear in one coordinate, contradicting genus one. -/
private theorem genusOneDegree (M : CurveModel) (hg : M.genus = 1) (r s : M.K)
    (hr : Transcendental Qbar r) (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤)
    (f : Equation) (hd : 2 ≤ f.totalDegree) (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) :
    3 ≤ f.totalDegree := by
  by_contra h
  obtain ⟨a,b,c,d,e,g,hne,he⟩ := conicRelation M r s f (by omega) hf
  let i := algebraMap Qbar M.K
  let R := IntermediateField.adjoin Qbar {r}
  have hr' : r ∈ R := IntermediateField.mem_adjoin_simple_self _ _
  by_cases hc : c = 0
  · subst c
    have hlin : (i b*r+i e)*s = -(i a*r^2+i d*r+i g) := by
      rw [map_zero] at he
      unfold i
      linear_combination he
    by_cases hb : i b*r+i e = 0
    · rw [hb,zero_mul,eq_comm,neg_eq_zero] at hlin
      have ha := (quadraticCoefficients M r hr a d g hlin).1
      have hb' := (quadraticCoefficients M r hr 0 b e (by simpa using hb)).2.1
      simp [ha,hb'] at hne
    apply noLinearRecovery M hg r s r hrs hr
    refine ⟨hr',?_⟩
    have hs := (eq_div_iff hb).mpr ((mul_comm _ _).trans hlin)
    rw [hs]
    exact R.div_mem (R.neg_mem (R.add_mem (R.add_mem (R.mul_mem (R.algebraMap_mem _) (pow_mem hr' _))
      (R.mul_mem (R.algebraMap_mem _) hr')) (R.algebraMap_mem _)))
        (R.add_mem (R.mul_mem (R.algebraMap_mem _) hr') (R.algebraMap_mem _))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (b^2 - 4*c*a) (by decide : 0 < 2)
  let k := (z-b)/(2*c)
  have hk : a + b*k + c*k^2 = 0 := by
    unfold k
    field_simp
    linear_combination hz
  let t := s - i k*r
  have hs : s = t + i k*r := (sub_add_cancel _ _).symm
  have ht : Transcendental Qbar t := by
    intro ht
    obtain ⟨w,hw⟩ := (isAlgebraic_iff_isIntegral.mp ht).mem_range_algebraMap_of_minpoly_splits
      (K := Qbar) (IsAlgClosed.splits _)
    apply noLinearRecovery M hg r s r hrs hr
    refine ⟨hr',?_⟩
    rw [hs, ← hw]
    exact R.add_mem (R.algebraMap_mem _) (R.mul_mem (R.algebraMap_mem _) hr')
  let T := IntermediateField.adjoin Qbar {t}
  have ht' : t ∈ T := IntermediateField.mem_adjoin_simple_self _ _
  have hlin : (i (b+2*c*k)*t + i (d+e*k))*r = -(i c*t^2+i e*t+i g) := by
    have hk' := congrArg i hk
    rw [hs] at he
    simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at hk' ⊢
    unfold i at hk' ⊢
    linear_combination he - r^2 * hk'
  have hcoef : i (b+2*c*k)*t + i (d+e*k) ≠ 0 := by
    intro h
    rw [h,zero_mul,eq_comm,neg_eq_zero] at hlin
    exact hc (quadraticCoefficients M t ht c e g hlin).1
  have hrT : r ∈ T := by
    rw [(eq_div_iff hcoef).mpr ((mul_comm _ _).trans hlin)]
    exact T.div_mem (T.neg_mem (T.add_mem (T.add_mem (T.mul_mem (T.algebraMap_mem _) (pow_mem ht' _))
      (T.mul_mem (T.algebraMap_mem _) ht')) (T.algebraMap_mem _)))
        (T.add_mem (T.mul_mem (T.algebraMap_mem _) ht') (T.algebraMap_mem _))
  apply noLinearRecovery M hg r s t hrs ht
  refine ⟨hrT,?_⟩
  rw [hs]
  exact T.add_mem ht' (T.mul_mem (T.algebraMap_mem _) hrT)

/-- Each coefficient of the divided minimal polynomial is integral on the same chart. -/
private theorem dividedCoefficients (M : CurveModel) (t y : M.K)
    (ht : Transcendental Qbar t) (hy : y ∈ parameterRing t) (j : ℕ) :
    (minpolyDiv (IntermediateField.adjoin Qbar {t}) y).coeff j ∈ parameterRing t := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  let _ := paramAlgebra t
  have := paramFraction t ht
  have : IsScalarTower (Polynomial Qbar) (IntermediateField.adjoin Qbar {t}) M.K :=
    IsScalarTower.of_algebraMap_eq fun p => (paramAlgebra_eval t p).symm
  have hi : IsIntegral (Polynomial Qbar) y := hy
  have hle : Algebra.adjoin (Polynomial Qbar) {y} ≤ parameterRing t :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
  rw [← minpolyDiv_eq_of_isIntegrallyClosed (IntermediateField.adjoin Qbar {t}) hi]
  exact hle (coeff_minpolyDiv_mem_adjoin y j)

/-- The trace pairing with a nonzero regular differential removes two powers at infinity. -/
private theorem adjointTraceDegree (M : CurveModel) (hg : M.genus = 1)
    (t : M.K) (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K) :
    ∃ w : M.K, w ≠ 0 ∧ ∀ (a : M.K) (m : ℕ), a ∈ parameterRing t →
      t⁻¹^m*a ∈ parameterRing t⁻¹ →
      ∃ P : Polynomial Qbar, Polynomial.aeval t P = parameterTrace t (w*a) ∧
        (P ≠ 0 → P.natDegree + 2 ≤ m) := by
  have hdim : Module.finrank Qbar (affineRegularForms M) = 1 := by
    rw [← regularForms_eq_affine]; exact hg
  have hfin := Module.finite_of_finrank_pos (show 0 < Module.finrank Qbar (affineRegularForms M) by omega)
  have : Nontrivial (affineRegularForms M) :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank Qbar (affineRegularForms M) by omega)
  obtain ⟨ω,hω⟩ := exists_ne (0 : affineRegularForms M)
  obtain ⟨e,he⟩ := parameterDifferentialEquiv t ht hf
  obtain ⟨w,hw⟩ := e.surjective ω.val
  have hw₀ : w ≠ 0 := fun h => hω (Subtype.ext (by rw [← hw, h, map_zero]; rfl))
  obtain ⟨L,hL⟩ := parameterFormsRows M t ht hf
  refine ⟨w,hw₀,fun a m ha hb => ?_⟩
  let z : parameterRing t := ⟨a,ha⟩
  let P := (L ω).val z
  refine ⟨P, hL ω w (hw.symm.trans (he w)) z, fun hp => ?_⟩
  by_contra! h
  have hn : m ≤ P.natDegree+1 := by omega
  apply (Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [← Polynomial.coeff_natDegree]
  apply (parameterRows_iff M t ht hf _).mp (L ω).property z P.natDegree
  change t⁻¹^(P.natDegree+1)*a ∈ pencilRing M t⁻¹
  rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc, pencilRing_iff]
  intro q hq
  obtain ⟨v,hv⟩ := hq
  obtain ⟨u,hu⟩ := (pencilRing_iff _ _ _).mp ((parameterOpen_sections M t⁻¹ _).mpr hb) q ⟨v,hv⟩
  exact ⟨v^(P.natDegree+1-m)*u,by rw [map_mul, map_pow, hv, hu]⟩

/-- Collect the trace polynomials as the rows of a plane form in the degree triangle. -/
private theorem planeTraceRows (M : CurveModel) (t y : M.K) {d N : ℕ}
    (P : Fin d → Polynomial Qbar) (hd : ∀ j, P j ≠ 0 → (P j).natDegree+j.val ≤ N) :
    ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ N ∧
      aeval ![t,y] H = ∑ j, Polynomial.aeval t (P j) * y^j.val := by
  refine ⟨∑ j, Polynomial.aeval (X (0 : Fin 2)) (P j) * X 1 ^ j.val,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro j _
    by_cases hj : P j = 0
    · simp [hj]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X_pow]
    refine (Nat.add_le_add_right ?_ _).trans (hd j hj)
    rw [congrArg (Polynomial.aeval (X (0 : Fin 2))) (P j).as_sum_range_C_mul_X_pow, map_sum]
    apply totalDegree_finsetSum_le
    intro l hl
    rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    apply (totalDegree_mul _ _).trans
    rw [MvPolynomial.algebraMap_eq, totalDegree_C, totalDegree_X_pow, zero_add]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, ← Polynomial.aeval_algHom_apply, map_pow, aeval_X, aeval_X]
    rfl

/-- A pole of the projection at q clears the prescribed principal part on the reciprocal chart. -/
private theorem poleOnProjectionCharts (M : CurveModel) (t : M.K) (q : M.X)
    (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (hq : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t)
    (z : M.K) (n : ℕ)
    (hoff : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z)
    (hz : IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z)) :
    z ∈ parameterRing t ∧ t⁻¹^n*z ∈ parameterRing t⁻¹ := by
  constructor
  · exact (parameterOpen_sections M t _).mp ((pencilRing_iff _ _ _).mpr
      (fun x hx => hoff x (fun he => hq (he ▸ hx))))
  apply (parameterOpen_sections _ _ _).mp
  rw [← pencilRing, pencilRing_iff]
  rintro x ⟨a,ha⟩
  by_cases he : x = q
  · subst x
    have hn : ¬ IsUnit a := by
      rintro ⟨v,rfl⟩
      apply hq
      refine ⟨↑v⁻¹,?_⟩
      have ht : t ≠ 0 := fun h => hq ⟨0, (map_zero _).trans h.symm⟩
      apply mul_left_cancel₀ (inv_ne_zero ht)
      rw [inv_mul_cancel₀ ht, ← ha, ← map_mul, Units.mul_inv, map_one]
    have hm' : a ∈ Ideal.span {π} := by rw [hm]; exact hn
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hm'
    obtain ⟨c,hc⟩ := hz
    refine ⟨d^n*c,?_⟩
    rw [map_mul, map_pow, hc, ← ha, map_mul, mul_pow]
    ring
  · obtain ⟨c,hc⟩ := hoff x he
    exact ⟨a^n*c,by rw [map_mul, map_pow, ha, hc]⟩

/-- A common adjoint multiplier expresses sections with pole n by plane forms of degree
at most d-3+n. The two powers saved by the trace pairing give d-3 for the denominator. -/
private theorem singlePoleAdjoints (M : CurveModel) (hg : M.genus = 1) (t : M.K)
    (ht : Transcendental Qbar t) (pb : PowerBasis (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : pb.gen ∈ parameterRing t) (hy' : t⁻¹*pb.gen ∈ parameterRing t⁻¹)
    (q : M.X) (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (hq : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t) :
    ∃ W : M.K, W ≠ 0 ∧ ∀ (z : M.K) (n : ℕ),
      (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z) →
      IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z) →
      ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ pb.dim - 3 + n ∧
        aeval ![t,pb.gen] H = W*z := by
  let E := IntermediateField.adjoin Qbar {t}
  let D := minpolyDiv E pb.gen
  let h := Polynomial.aeval pb.gen (Polynomial.derivative (minpoly E pb.gen))
  have hf : Module.Finite E M.K := pb.finite
  have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
  have hne : h ≠ 0 := Polynomial.Separable.aeval_derivative_ne_zero
    (Algebra.IsSeparable.isSeparable E pb.gen) (minpoly.aeval _ _)
  obtain ⟨w,hw,htrace⟩ := adjointTraceDegree M hg t ht hf
  obtain ⟨ht',_⟩ := parameterInv t ht hf
  obtain ⟨_,hscale,_⟩ := parameterScaledOrder t pb.gen ht hf pb.adjoin_gen_eq_top
  have hdeg : D.natDegree+1 = pb.dim := (natDegree_minpolyDiv_succ pb.isIntegral_gen).trans
    pb.natDegree_minpoly
  refine ⟨w*h,mul_ne_zero hw hne,fun z n hoff hz => ?_⟩
  obtain ⟨hz₀,hz₁⟩ := poleOnProjectionCharts M t q π hm hq z n hoff hz
  have hp (j : Fin pb.dim) : ∃ P : Polynomial Qbar,
      Polynomial.aeval t P = parameterTrace t (w*z*D.coeff j.val) ∧
        (P ≠ 0 → P.natDegree+j.val ≤ pb.dim-3+n) := by
    have ha := dividedCoefficients M t pb.gen ht hy j.val
    have hb := dividedCoefficients M t⁻¹ _ ht' hy' j.val
    rw [hscale, Polynomial.coeff_scaleRoots] at hb
    have hfinite : z * D.coeff j.val ∈ parameterRing t := mul_mem hz₀ ha
    have hinf : t⁻¹^(n+(D.natDegree-j.val)) * (z * D.coeff j.val) ∈ parameterRing t⁻¹ := by
      rw [pow_add, mul_mul_mul_comm, mul_comm (t⁻¹ ^ (D.natDegree-j.val))]
      exact mul_mem hz₁ hb
    obtain ⟨P,hP,hd⟩ := htrace _ _ hfinite hinf
    refine ⟨P, by rw [mul_assoc w]; exact hP, fun hP' => ?_⟩
    have := hd hP'
    omega
  choose P hP hd using hp
  obtain ⟨H,hH,he⟩ := planeTraceRows M t pb.gen P hd
  refine ⟨H,hH,he.trans ?_⟩
  have hs := pb.basis.sum_repr (w*z*h)
  rw [mul_right_comm w h z, ← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hP, powerBasis_trace_coordinates pb (w*z) h hne rfl j, pb.coe_basis, Algebra.smul_def]
  rfl

/-- A linear substitution does not increase the total degree of a plane form. -/
private theorem planeSubstitutionDegree {A R : Type} [CommRing A] [CommRing R]
    (i : A →+* R) (H : MvPolynomial (Fin 2) A) (u v : MvPolynomial (Fin 2) R)
    (hu : u.totalDegree ≤ 1) (hv : v.totalDegree ≤ 1) :
    (eval₂Hom (C.comp i) ![u,v] H).totalDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply (totalDegree_mul _ _).trans
  refine le_trans (add_le_add ((totalDegree_pow u _).trans (Nat.mul_le_mul_left _ hu))
    ((totalDegree_pow v _).trans (Nat.mul_le_mul_left _ hv))) ?_
  simpa [Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two]
    using le_totalDegree hm

/-- Read the top diagonal by restricting to a line through the origin. -/
private theorem projectionDiagonal (f : Equation) (k : ℤ) (n : ℕ) :
    (eval₂Hom Polynomial.C ![Polynomial.C k * Polynomial.X, Polynomial.X] f).coeff n =
      ∑ m ∈ f.support with m 0 + m 1 = n, f.coeff m * k ^ m 0 := by
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, ← mul_assoc, ← mul_assoc, mul_assoc _ (Polynomial.X ^ _), ← pow_add,
    ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]

/-- Some direction [-j:1:0] with 0 ≤ j ≤ d misses the curve at infinity. -/
private theorem projectionDirection (f : Equation) (hne : f ≠ 0) :
    ∃ j : ℕ, j ≤ f.totalDegree ∧
      (eval₂Hom C ![X 0 + C (-(j : ℤ))*X 1,X 1] f : Equation).coeff
        (exponent 0 f.totalDegree) ≠ 0 := by
  let d := f.totalDegree
  let S := f.support.filter (fun m => m 0 + m 1 = d)
  let L : Polynomial ℤ := ∑ m ∈ S, Polynomial.monomial (m 0) (f.coeff m)
  have hd : L.natDegree ≤ d := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro m hm
    exact (Polynomial.natDegree_monomial_le _).trans
      ((Nat.le_add_right _ _).trans_eq (Finset.mem_filter.mp hm).2)
  have hL : L ≠ 0 := by
    obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hne)
      (fun m => m.sum fun _ k => k)
    have he' : m 0 + m 1 = d := by
      rw [← Fin.sum_univ_two m, ← Finsupp.sum_fintype m (fun _ k => k) (fun _ => rfl)]
      exact he.symm
    have hc : L.coeff (m 0) = f.coeff m := by
      unfold L
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m
        (Finset.mem_filter.mpr ⟨hm,he'⟩), Polynomial.coeff_monomial, ite_eq_left rfl]
      intro b hb hne'
      have hsum := (Finset.mem_filter.mp hb).2
      have h : b 0 ≠ m 0 := by
        intro h
        apply hne'
        ext i
        fin_cases i
        · exact h
        · change b 1 = m 1; omega
      rw [Polynomial.coeff_monomial, ite_eq_right h]
    exact fun h => mem_support_iff.mp hm (by rw [← hc,h,Polynomial.coeff_zero])
  have h : ∃ j : Fin (d+1), L.eval (-(j.val : ℤ)) ≠ 0 := by
    by_contra! h
    apply hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero L
      (f := fun j : Fin (d+1) => -(j.val : ℤ)) _ h
    · simpa using Nat.lt_succ_of_le hd
    · exact fun i j he => Fin.ext (Int.ofNat_injective (neg_injective he))
  obtain ⟨j,hj⟩ := h
  let g : Equation := eval₂Hom C ![X 0 + C (-(j.val : ℤ))*X 1,X 1] f
  let e := eval₂Hom Polynomial.C ![(0 : Polynomial ℤ), Polynomial.X]
  have hcoef : (e g).coeff d = g.coeff (exponent 0 d) := by
    have h0 := projectionDiagonal g 0 d
    rw [map_zero,zero_mul] at h0
    refine h0.trans ?_
    rw [Finset.sum_eq_single (exponent 0 d)]
    · simp [exponent]
    · intro m hm hne'
      have hs := (Finset.mem_filter.mp hm).2
      have hn : m 0 ≠ 0 := by
        intro h
        apply hne'
        ext i
        fin_cases i <;> simp [exponent,h,show m 1 = d by omega]
      rw [zero_pow hn,mul_zero]
    · intro hm
      by_contra hn
      exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr (left_ne_zero_of_mul hn),by simp [exponent]⟩)
  have he : e.comp (eval₂Hom C ![X 0 + C (-(j.val : ℤ))*X 1,X 1] : Equation →+* Equation) =
      eval₂Hom Polynomial.C ![Polynomial.C (-(j.val : ℤ))*Polynomial.X,Polynomial.X] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e]
    · intro i
      fin_cases i <;> simp [e,eval₂Hom_X']
  refine ⟨j.val,Nat.le_of_lt_succ j.isLt,?_⟩
  change g.coeff (exponent 0 d) ≠ 0
  rw [← hcoef, show e g = _ from RingHom.congr_fun he f,projectionDiagonal]
  simpa only [L,S,Polynomial.eval_finsetSum,Polynomial.eval_monomial] using hj

/-- Split the sheared equation vertically and divide by its constant leading coefficient. -/
private theorem projectionPolynomial (M : CurveModel) (r s : M.K) (f : Equation)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (j : ℕ) (hj : (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f : Equation).coeff
        (exponent 0 f.totalDegree) ≠ 0) :
    ∃ P : Polynomial (Polynomial Qbar), P.Monic ∧ P.natDegree = f.totalDegree ∧
      Polynomial.eval₂ (Polynomial.aeval (R := Qbar) (r+j*s)).toRingHom s P = 0 ∧
      ∀ i, (P.coeff i).natDegree ≤ P.natDegree - i := by
  let g : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
  let t := r + j*s
  let d := f.totalDegree
  let a : Qbar := g.coeff (exponent 0 d)
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hj
  have hg : g.totalDegree ≤ d := by
    apply planeSubstitutionDegree (RingHom.id ℤ) f _ _ _ (by simp)
    apply (totalDegree_add _ _).trans
    exact max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add]))
  let P := Polynomial.C (Polynomial.C a⁻¹) * verticalPolynomial g
  have hcoeff (i l : ℕ) :
      (P.coeff l).coeff i = a⁻¹ * (g.coeff (exponent i l) : Qbar) := by
    unfold P verticalPolynomial
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,verticalSplit_coeff,coeff_map]
    rfl
  have hz (i l : ℕ) (h : d < i+l) : (P.coeff l).coeff i = 0 := by
    rw [hcoeff]
    have hc : g.coeff (exponent i l) = 0 := by
      by_contra h'
      have hle := (le_totalDegree (mem_support_iff.mpr h')).trans hg
      rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hle
      exact h.not_ge (by simpa [exponent] using hle)
    rw [hc,Int.cast_zero,mul_zero]
  have htop : P.coeff d = 1 := by
    ext i
    rw [Polynomial.coeff_one]
    split
    · subst i
      rw [hcoeff]
      exact inv_mul_cancel₀ ha
    · exact hz _ _ (by omega)
  have hle : P.natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    ext i
    rw [hz i l (by omega),Polynomial.coeff_zero]
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact one_ne_zero)
  refine ⟨P,Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle htop,hd,?_,?_⟩
  · have he : (eval₂Hom (Int.castRingHom M.K) ![t,s]).comp
        (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] : Equation →+* Equation) =
        eval₂Hom (Int.castRingHom M.K) ![r,s] := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro l; fin_cases l <;> simp [t,eval₂Hom_X']
    have he' : eval₂ (Int.castRingHom M.K) ![t,s] g = 0 := (RingHom.congr_fun he f).trans hf
    unfold P
    rw [Polynomial.eval₂_mul,verticalEval,he',mul_zero]
  · intro i
    rw [hd]
    exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun l h => hz l i (by omega)

/-- A monic projection gives a power basis of dimension at most d, integral on both charts. -/
private theorem projectionPowerBasis (M : CurveModel) (t s : M.K) (ht : Transcendental Qbar t)
    (hgen : IntermediateField.adjoin Qbar {t,s} = ⊤) (P : Polynomial (Polynomial Qbar))
    (hm : P.Monic) (hz : Polynomial.eval₂ (Polynomial.aeval t).toRingHom s P = 0)
    (hd : ∀ i, (P.coeff i).natDegree ≤ P.natDegree - i) :
    ∃ pb : PowerBasis (IntermediateField.adjoin Qbar {t}) M.K, pb.gen = s ∧
      pb.dim ≤ P.natDegree ∧ s ∈ parameterRing t ∧ t⁻¹*s ∈ parameterRing t⁻¹ := by
  let E := IntermediateField.adjoin Qbar {t}
  let _ := paramAlgebra t
  let i := algebraMap (Polynomial Qbar) E
  have he : (algebraMap E M.K).comp i = (Polynomial.aeval t).toRingHom :=
    RingHom.ext fun p => paramAlgebra_eval t p
  have ha : Polynomial.aeval s (P.map i) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
    exact hz
  have hi : IsIntegral E s := ⟨_,hm.map i,ha⟩
  have hg : IntermediateField.adjoin E {s} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hgen
    apply top_unique
    intro x _
    exact (show x ∈ (IntermediateField.adjoin E {s}).restrictScalars Qbar by
      rw [hgen]; trivial)
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop hi hg,PowerBasis.ofAdjoinSimpleEqTop_gen ..,?_,
    ⟨_,hm,hz⟩,parameterReciprocalIntegral t s ht P hm hz hd⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_dim, ← hm.natDegree_map i]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd E s ha) (hm.map i).ne_zero

/-- A shear of the input coordinates is separating and generates with the second coordinate. -/
private theorem projectionCoordinates (M : CurveModel) (hg : M.genus = 1) (r s : M.K)
    (hr : Transcendental Qbar r) (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤) (j : ℕ) :
    Transcendental Qbar (r+j*s) ∧ IntermediateField.adjoin Qbar {r+j*s,s} = ⊤ := by
  have hs : Transcendental Qbar s := by
    intro h
    obtain ⟨c,hc⟩ := (isAlgebraic_iff_isIntegral.mp h).mem_range_algebraMap_of_minpoly_splits
      (K := Qbar) (IsAlgClosed.splits _)
    apply noLinearRecovery M hg r s r hrs hr
    exact ⟨IntermediateField.mem_adjoin_simple_self _ _,hc ▸
      (IntermediateField.adjoin Qbar {r}).algebraMap_mem c⟩
  have recover (T : IntermediateField Qbar M.K) (ht : r+j*s ∈ T) (hs' : s ∈ T) : r ∈ T := by
    simpa using T.sub_mem ht (T.mul_mem (T.natCast_mem j) hs')
  constructor
  · intro ht
    obtain ⟨c,hc⟩ := (isAlgebraic_iff_isIntegral.mp ht).mem_range_algebraMap_of_minpoly_splits
      (K := Qbar) (IsAlgClosed.splits _)
    have h := IntermediateField.mem_adjoin_simple_self Qbar s
    exact noLinearRecovery M hg r s s hrs hs
      ⟨recover _ (hc ▸ (IntermediateField.adjoin Qbar {s}).algebraMap_mem c) h,h⟩
  · let T := IntermediateField.adjoin Qbar {r+j*s,s}
    have ht : r+j*s ∈ T := IntermediateField.mem_adjoin_of_mem _ (by simp)
    have hs' : s ∈ T := IntermediateField.mem_adjoin_of_mem _ (by simp)
    apply top_unique
    rw [← hrs, IntermediateField.adjoin_le_iff]
    exact Set.insert_subset (recover T ht hs') (Set.singleton_subset_iff.mpr hs')

/-- Transport the trace numerators back to the original coordinates on the normalization. -/
private theorem planeAdjoints (M : CurveModel) (hg : M.genus = 1) (r s : M.K)
    (hr : Transcendental Qbar r) (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤)
    (f : Equation) (hi : AbsolutelyIrreducible f) (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (q : M.X) (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (hq : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) r) :
    ∃ (j : ℕ) (W : M.K), j ≤ f.totalDegree ∧
      (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f : Equation).coeff (exponent 0 f.totalDegree) ≠ 0 ∧
      ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) (r+j*s) ∧ W ≠ 0 ∧
      ∀ (z : M.K) (n : ℕ),
        (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z) →
        IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z) →
        ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ f.totalDegree - 3 + n ∧
          aeval ![r,s] H = W*z := by
  obtain ⟨j,hj,hdir⟩ := projectionDirection f (fun h => hi.ne_zero (by rw [h,map_zero]))
  let t := r+j*s
  obtain ⟨ht,hgen⟩ := projectionCoordinates M hg r s hr hrs j
  obtain ⟨P,hmon,hd,hz,hcoeff⟩ := projectionPolynomial M r s f hf j hdir
  obtain ⟨pb,hy,hd',hy₀,hy₁⟩ := projectionPowerBasis M t s ht hgen P hmon hz hcoeff
  have hqt : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t := by
    intro h
    have hs := (pencilRing_iff M t s).mp ((parameterOpen_sections M t _).mpr hy₀) q h
    let S := (algebraMap (M.X.presheaf.stalk q) M.K).range
    have h' : t - j*s ∈ S := S.sub_mem h (S.mul_mem ⟨j,map_natCast _ _⟩ hs)
    rw [show t - j*s = r by unfold t; ring] at h'
    exact hq h'
  obtain ⟨W,hW,hrow⟩ := singlePoleAdjoints M hg t ht pb (hy.symm ▸ hy₀) (by rw [hy]; exact hy₁)
    q π hm hqt
  refine ⟨j,W,hj,hdir,hqt,hW,fun z n hoff hzn => ?_⟩
  obtain ⟨H,hH,he⟩ := hrow z n hoff hzn
  let X' : MvPolynomial (Fin 2) Qbar := X 0 + C (j : Qbar)*X 1
  let g := eval₂Hom C ![X',X 1]
  refine ⟨g H,?_,?_⟩
  · have hx : X'.totalDegree ≤ 1 := (totalDegree_add _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])))
    rw [hd] at hd'
    exact (planeSubstitutionDegree (RingHom.id Qbar) H X' (X 1) hx (by simp)).trans
      (hH.trans (by omega))
  · have heq : (aeval (R := Qbar) ![r,s]).toRingHom.comp g =
        (aeval (R := Qbar) ![t,s]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [g]
      · intro l; fin_cases l <;> simp [g,X',t]
    rw [hy] at he
    exact (RingHom.congr_fun heq H).trans he

/-- Multiplication by the square of the degree d−3 adjoint puts all three functions
in the same tricanonical presentation without changing either quotient. -/
private theorem tricanonicalPlaneForms (M : CurveModel) (r s W u v : M.K) (hW : W ≠ 0)
    (d : ℕ) (hd : 3 ≤ d)
    (h₀ : ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ d-3 ∧ aeval ![r,s] H = W)
    (h₁ : ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ d-3+2 ∧ aeval ![r,s] H = W*u)
    (h₂ : ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ d-3+3 ∧ aeval ![r,s] H = W*v) :
    ∃ G₀ G₁ G₂ : MvPolynomial (Fin 2) Qbar, let φ := aeval ![r,s]
      (∀ H ∈ [G₀,G₁,G₂], H.totalDegree ≤ 3*(d-2)) ∧ φ G₀ ≠ 0 ∧
        φ G₁ / φ G₀ = u ∧ φ G₂ / φ G₀ = v := by
  obtain ⟨A,hA,eA⟩ := h₀
  obtain ⟨B,hB,eB⟩ := h₁
  obtain ⟨C',hC,eC⟩ := h₂
  refine ⟨A^3,A^2*B,A^2*C',?_,?_,?_,?_⟩
  · intro H hH
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
    rcases hH with h | h | h <;> subst H
    · exact (totalDegree_pow _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by have := totalDegree_pow A 2; omega)
    · exact (totalDegree_mul _ _).trans (by have := totalDegree_pow A 2; omega)
  · rw [map_pow,eA]
    exact pow_ne_zero _ hW
  · rw [map_mul,map_pow,map_pow,eA,eB]
    field_simp
  · rw [map_mul,map_pow,map_pow,eA,eC]
    field_simp

/-- The discriminant of an integral power basis is an integer square times the field discriminant. -/
private theorem powerBasisIndex {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) :
    ∃ m : ℤ, m ≠ 0 ∧ Algebra.discr ℚ pb.basis = (m : ℚ)^2 * (NumberField.discr K : ℚ) := by
  classical
  let b := NumberField.integralBasis K
  let e := pb.basis.indexEquiv b
  let v := pb.basis.reindex e
  have hint : IsIntegral ℤ (b.toMatrix v).det := by
    apply IsIntegral.det
    intro i j
    rw [Module.Basis.toMatrix_apply]
    have h : IsIntegral ℤ (v j) := by
      unfold v
      rw [Module.Basis.reindex_apply, pb.coe_basis]
      exact hi.pow _
    let x : NumberField.RingOfIntegers K := ⟨v j,h⟩
    change IsIntegral ℤ ((NumberField.integralBasis K).repr (algebraMap _ K x) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have he : Algebra.discr ℚ pb.basis = (m : ℚ)^2 * (NumberField.discr K : ℚ) := by
    have hv : Algebra.discr ℚ v = Algebra.discr ℚ pb.basis := by
      unfold v
      rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
    rw [← hv, ← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul,
      NumberField.coe_discr, ← hm]
    rfl
  exact ⟨m,fun h => Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [he,h]; norm_num),he⟩

/-- The product of conjugate differences bounds the field discriminant. -/
private theorem powerBasisDiscriminant {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) (b : ℕ) (hb : ∀ σ : K →+* ℂ, ‖σ pb.gen‖ ≤ (2 : ℝ)^b) :
    (NumberField.discr K).natAbs ≤ 2 ^ ((b+1)*2*pb.dim*pb.dim) := by
  classical
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  obtain ⟨m,hm,he⟩ := powerBasisIndex pb hi
  have h := Algebra.discr_powerBasis_eq_prod' ℚ ℂ pb e
  rw [he, map_mul, map_pow, map_intCast, map_intCast] at h
  have hdiff (i j : Fin pb.dim) : ‖e i pb.gen - e j pb.gen‖ ≤ (2 : ℝ)^(b+1) := by
    rw [pow_succ, mul_two]
    exact (norm_sub_le _ _).trans (add_le_add (hb (e i).toRingHom) (hb (e j).toRingHom))
  have hl : 1 ≤ ‖(m : ℂ)‖ ^ 2 := by
    rw [Complex.norm_intCast]
    apply one_le_pow₀
    exact_mod_cast Int.one_le_abs hm
  suffices hbound : ‖(NumberField.discr K : ℂ)‖ ≤ (2 : ℝ)^((b+1)*2*pb.dim*pb.dim) by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at hbound
    exact_mod_cast hbound
  refine (le_mul_of_one_le_left (norm_nonneg _) hl).trans ?_
  rw [← norm_pow, ← norm_mul, h, norm_prod, pow_mul, pow_mul, pow_mul]
  refine (Finset.prod_le_prod₀ (g := fun _ => (((2 : ℝ)^(b+1))^2)^pb.dim)
    (fun i _ => norm_nonneg _) ?_).trans (by simp)
  · intro i _
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => ((2 : ℝ)^(b+1))^2)
      (fun _ _ => norm_nonneg _) ?_).trans ?_
    · intro j _
      rw [norm_neg,norm_mul,sq]
      exact mul_le_mul (hdiff _ _) (hdiff _ _) (norm_nonneg _) (by positivity)
    · rw [Finset.prod_const]
      apply pow_le_pow_right₀ (one_le_pow₀ (one_le_pow₀ (by norm_num)))
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Avoid the pairwise embedding coincidences on the grid of side [K:ℚ]²+1. -/
private theorem separateCubicGenerators {K J : Type} [Field K] [NumberField K] [Fintype J]
    (a : J → K) (hs : ∀ σ τ : K →ₐ[ℚ] ℂ, (∀ i, σ (a i) = τ (a i)) → σ = τ) :
    ∃ c : J → ℕ, (∀ i, c i ≤ Module.finrank ℚ K ^ 2) ∧
      Function.Injective (fun σ : K →ₐ[ℚ] ℂ => σ (∑ i, (c i : K)*a i)) := by
  classical
  let n := Module.finrank ℚ K
  let E := K →ₐ[ℚ] ℂ
  let S := (Finset.univ : Finset (E × E)).filter (fun p => p.1 ≠ p.2)
  let F := fun p : E × E => ∑ i, C (p.1 (a i) - p.2 (a i)) * (X i : MvPolynomial J ℂ)
  let H := ∏ p ∈ S, F p
  have hH : H ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp h
    apply (Finset.mem_filter.mp hp).2
    apply hs
    intro i
    have hv := congrArg (eval (fun j => if j = i then (1 : ℂ) else 0)) h
    simpa [F, map_sum, mul_ite, sub_eq_zero] using hv
  have hd : H.totalDegree ≤ n^2 := by
    have hF (p) : (F p).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      exact fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
    apply (totalDegree_finsetProd S F).trans
    refine (Finset.sum_le_sum (fun p _ => hF p)).trans ?_
    simpa [E,n,AlgHom.card,sq] using Finset.card_le_univ S
  let T := (Finset.range (n^2+1)).image (Nat.cast : ℕ → ℂ)
  have hcard : T.card = n^2+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hex : ∃ z : J → ℂ, (∀ i, z i ∈ T) ∧ eval z H ≠ 0 := by
    by_contra! h
    exact hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => T)
      (fun i => (degreeOf_le_totalDegree H i).trans_lt (by rw [hcard]; omega)) h)
  obtain ⟨z,hz,he⟩ := hex
  choose c hc hcz using fun i => Finset.mem_image.mp (hz i)
  refine ⟨c,fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (hc i)),?_⟩
  intro σ τ h
  by_contra hne
  unfold H at he
  rw [map_prod] at he
  apply Finset.prod_ne_zero_iff.mp he (σ,τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩)
  change σ (∑ i, (c i : K)*a i) = τ (∑ i, (c i : K)*a i) at h
  simp only [map_sum,map_mul,map_natCast] at h
  simp only [F,map_sum,map_mul,eval_C,eval_X,← hcz,sub_mul,Finset.sum_sub_distrib]
  simpa only [mul_comm] using sub_eq_zero.mpr h

/-- A small separating set gives a short integral primitive element by clearing each
generator separately and taking a bounded linear combination. -/
private theorem shortCubicGenerator {K : Type} [Field K] [NumberField K]
    (S : Finset K) (b : ℕ) (hS : S.card ≤ b) (hn : Module.finrank ℚ K ≤ b)
    (hsmall : ∀ x ∈ S, small b x)
    (hsep : ∀ σ τ : K →ₐ[ℚ] ℂ, (∀ x ∈ S, σ x = τ x) → σ = τ) :
    ∃ pb : PowerBasis ℚ K, IsIntegral ℤ pb.gen ∧
      ∀ σ : K →+* ℂ, ‖σ pb.gen‖ ≤ (2 : ℝ)^(4*b) := by
  classical
  choose d hd _ hi hσ using fun x : S => hsmall x x.property
  let a (x : S) := (d x : K)*x.val
  have hs (σ τ : K →ₐ[ℚ] ℂ) (h : ∀ x, σ (a x) = τ (a x)) : σ = τ := by
    apply hsep
    intro z hz
    let x : S := ⟨z,hz⟩
    have he := h x
    unfold a at he
    rw [map_mul,map_mul,map_natCast,map_natCast] at he
    exact mul_left_cancel₀ (show (d x : ℂ) ≠ 0 by exact_mod_cast (hd x).ne') he
  obtain ⟨c,hc,h⟩ := separateCubicGenerators a hs
  let θ := ∑ x : S, (c x : K)*a x
  have ht := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) θ).mpr h
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ θ) ht,?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]
  refine ⟨IsIntegral.sum _ (fun x _ => (isIntegral_natCast _).mul (hi x)),fun σ => ?_⟩
  unfold θ
  rw [map_sum]
  have hbound (x : S) : ‖σ ((c x : K)*a x)‖ ≤ ((2 : ℝ)^b)^2 * 2^b := by
    rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast]
    have hc' := (hc x).trans (Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) 2)
    exact mul_le_mul (by exact_mod_cast hc') (hσ x σ) (norm_nonneg _) (by positivity)
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun x _ => hbound x)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hcard : (S.card : ℝ) ≤ 2^b := by exact_mod_cast hS.trans Nat.lt_two_pow_self.le
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add, show b + (b*2+b) = 4*b by omega]

/-- Absorb the generator, conjugate differences and degree into a uniform polynomial budget. -/
private theorem cubicFieldDiscriminant {K : Type} [Field K] [NumberField K]
    (f : Equation) (k : ℕ) (hdeg : Module.finrank ℚ K ≤ f.totalDegree)
    (S : Finset K) (hS : S.card ≤ budget f k) (hsmall : ∀ x ∈ S, small (budget f k) x)
    (hsep : ∀ σ τ : K →ₐ[ℚ] ℂ, (∀ x ∈ S, σ x = τ x) → σ = τ) :
    (NumberField.discr K).natAbs ≤ 2 ^ budget f ((k+1)*3+4) := by
  let b := budget f (k+1)
  have hb : budget f k ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hsize : denseSize f + 2 ≤ b := Nat.le_self_pow (by omega) _
  have hdeg' : Module.finrank ℚ K ≤ b := by
    have := (Elimination.denseBounds f).1
    omega
  obtain ⟨pb,hi,hσ⟩ := shortCubicGenerator S b (hS.trans hb) hdeg'
    (fun x hx => enlargeCubicBudget hb (hsmall x hx)) hsep
  apply (powerBasisDiscriminant pb hi (4*b) hσ).trans
  apply Nat.pow_le_pow_right (by decide)
  rw [← pb.finrank]
  calc
    _ ≤ (4*b+b)*2*b*b := by gcongr; omega
    _ = b^3*10 := by ring
    _ ≤ _ := by
      unfold budget
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul_left _ ((show 10 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left (by omega) _))

/-- A bound on the orbit of a tuple bounds the degree of the field of its entries.
Every embedding into the algebraic closure extends to a rational automorphism. -/
private theorem cubicOrbitDegree (S : Finset Qbar) (d : ℕ)
    (lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin d)
    (hlab : ∀ α β, lab α = lab β → ∀ x ∈ S, α x = β x) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (S : Set Qbar)) ≤ d := by
  classical
  let K := IntermediateField.adjoin ℚ (S : Set Qbar)
  let _ : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let lift (σ : K →ₐ[ℚ] Qbar) : Qbar ≃ₐ[ℚ] Qbar :=
    AlgEquiv.ofBijective (σ.liftNormal Qbar) (AlgHom.normal_bijective ℚ Qbar Qbar _)
  have hlift (σ : K →ₐ[ℚ] Qbar) (x : K) : lift σ x.val = σ x := σ.liftNormal_commutes Qbar x
  have hinj : Function.Injective (lab ∘ lift) := by
    intro σ τ h
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    rw [← hlift, ← hlift]
    exact hlab _ _ h x hx
  simpa only [AlgHom.card, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- Size bounds in the algebraic closure descend to an intermediate number field. -/
private theorem smallInCubicField (K : IntermediateField ℚ Qbar) (x : K) (b : ℕ)
    (h : small b x.val) : small b x := by
  obtain ⟨D,hD,hsize,hi,hσ⟩ := h
  refine ⟨D,hD,hsize,?_,fun σ => ?_⟩
  · apply (isIntegral_algebraMap_iff (R := ℤ) (B := Qbar)).mp
    rw [map_mul, map_natCast]
    exact hi
  · let _ := σ.toAlgebra
    let τ : Qbar →ₐ[K] ℂ := IsAlgClosed.lift
    have ht : τ x.val = σ x := τ.commutes x
    have h' := hσ τ.toRingHom
    rw [map_mul, map_natCast] at h' ⊢
    rw [← ht]
    exact h'

/-- The coefficients of the three plane forms themselves separate embeddings of
their field of definition. Their conjugates satisfy the original bounds. -/
private theorem cubicOrbitField (S : Finset Qbar) (b d : ℕ) (hS : S.card ≤ b)
    (hs : ∀ x ∈ S, small b x)
    (horbit : ∃ lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin d,
      ∀ α β, lab α = lab β → ∀ x ∈ S, α x = β x) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* Qbar),
      Module.finrank ℚ K ≤ d ∧ (∀ x ∈ S, x ∈ Set.range σ) ∧
      ∃ T : Finset K, T.card ≤ b ∧ (∀ x ∈ T, small b x) ∧
        ∀ α β : K →ₐ[ℚ] ℂ, (∀ x ∈ T, α x = β x) → α = β := by
  classical
  let K := IntermediateField.adjoin ℚ (S : Set Qbar)
  let _ : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let g : S → K := fun x => ⟨x,IntermediateField.mem_adjoin_of_mem _ x.property⟩
  obtain ⟨lab,hlab⟩ := horbit
  refine ⟨K, inferInstance, NumberField.of_module_finite ℚ K, K.val.toRingHom,
    cubicOrbitDegree S d lab hlab, fun x hx => ⟨g ⟨x,hx⟩,rfl⟩,Finset.univ.image g,?_,?_,?_⟩
  · exact Finset.card_image_le.trans (by simpa using hS)
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact smallInCubicField K (g y) b (hs y y.property)
  · intro α β h
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    exact h _ (Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩)

/-- The degree triangle is contained in a square of side three times the input size. -/
private theorem cubicCoeffCount (f : Equation) (G : MvPolynomial (Fin 2) Qbar)
    (hd : G.totalDegree ≤ 3*(f.totalDegree-2)) :
    G.coeffs.card ≤ (3*(denseSize f+2))^2 := by
  classical
  let n := 3*(denseSize f+2)
  have hlt : G.totalDegree < n := by
    have := (Elimination.denseBounds f).1
    unfold n
    omega
  refine (show G.coeffs.card ≤ G.support.card from Finset.card_image_le).trans ?_
  change G.support.card ≤ n^2
  rw [sq, ← Finset.card_range n, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun m => (m 0,m 1))
  · intro m hm
    have ht : m 0 + m 1 ≤ G.totalDegree := by
      simpa [Finsupp.sum_fintype m (fun _ i => i) (fun _ => rfl),Fin.sum_univ_two] using
        le_totalDegree hm
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show m 0 < n by omega),
      Finset.mem_range.mpr (show m 1 < n by omega)⟩
  · intro m _ l _ he
    ext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

/-- Multiply the linear factors of conjugate ratios after clearing each denominator.
Only the number of factors enters this bound, regardless of the field of the minors. -/
private theorem cubicMinorProduct (b : ℕ) (s : Multiset Qbar)
    (hs : ∀ x ∈ s, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^b ∧ ‖σ (x*q)‖ ≤ (2 : ℝ)^b) :
    ∃ D : Qbar, D ≠ 0 ∧ IsIntegral ℤ D ∧
      (∀ σ : Qbar →+* ℂ, ‖σ D‖ ≤ (2 : ℝ)^((b+1)*s.card)) ∧
      ∀ i, let c := (s.map (fun x => Polynomial.X - Polynomial.C x)).prod.coeff i * D
           IsIntegral ℤ c ∧ ∀ σ : Qbar →+* ℂ, ‖σ c‖ ≤ (2 : ℝ)^((b+1)*s.card) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1,one_ne_zero,isIntegral_one,by simp,?_⟩
    intro i
    simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,Polynomial.coeff_one]
    split <;> simp [isIntegral_one, isIntegral_zero]
  | @cons x s ih =>
    obtain ⟨q,hq,hqi,hxi,hσ⟩ := hs x (by simp)
    obtain ⟨D,hD,hDi,hDσ,hc⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    let P := (s.map (fun y => Polynomial.X - Polynomial.C y)).prod
    let L := (2 : ℝ)^((b+1)*s.card)
    have hpow : (2 : ℝ)^((b+1)*(x ::ₘ s).card) = L*2^b + L*2^b := by
      rw [Multiset.card_cons,mul_add,mul_one,pow_add,pow_succ]
      unfold L
      ring
    have hmul (z : Qbar) (hz : ∀ σ : Qbar →+* ℂ, ‖σ z‖ ≤ L)
        (w : Qbar) (hw : ∀ σ : Qbar →+* ℂ, ‖σ w‖ ≤ (2 : ℝ)^b) (σ : Qbar →+* ℂ) :
        ‖σ (z*w)‖ ≤ L*2^b := by
      rw [map_mul,norm_mul]
      exact mul_le_mul (hz σ) (hw σ) (norm_nonneg _) (by unfold L; positivity)
    have hqσ := fun σ => (hσ σ).1
    have hxσ := fun σ => (hσ σ).2
    refine ⟨D*q,mul_ne_zero hD hq,hDi.mul hqi,?_,?_⟩
    · intro σ
      rw [hpow]
      exact (hmul D hDσ q hqσ σ).trans (le_add_of_nonneg_right (by unfold L; positivity))
    intro i
    dsimp only
    rw [Multiset.map_cons,Multiset.prod_cons,sub_mul,Polynomial.coeff_sub,Polynomial.coeff_C_mul,
      mul_comm Polynomial.X]
    have hz : IsIntegral ℤ ((P*Polynomial.X).coeff i*D) ∧
        ∀ σ : Qbar →+* ℂ, ‖σ ((P*Polynomial.X).coeff i*D)‖ ≤ L := by
      cases i with
      | zero => simp [L,isIntegral_zero]
      | succ n => rw [Polynomial.coeff_mul_X]; exact hc n
    have he (a c : Qbar) : (a-x*c)*(D*q) = a*D*q - c*D*(x*q) := by ring
    rw [he]
    refine ⟨(hz.1.mul hqi).sub ((hc i).1.mul hxi),fun σ => ?_⟩
    rw [map_sub,hpow]
    exact (norm_sub_le _ _).trans
      (add_le_add (hmul _ hz.2 q hqσ σ) (hmul _ (hc i).2 (x*q) hxσ σ))

/-- Apply the rational minor estimate to the coefficients of the product over
the conjugates of x. This uses the degree of x, even for minors in a larger field. -/
private theorem cubicMinorMinpoly (x q : Qbar) (b : ℕ)
    (hq : q ≠ 0) (hi : IsIntegral ℤ q) (hx : IsIntegral ℤ (x*q))
    (hσ : ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^b ∧ ‖σ (x*q)‖ ≤ (2 : ℝ)^b) :
    ∀ i, let c := (minpoly ℚ x).coeff i
         max c.num.natAbs c.den ≤ 2^((b+1)*(minpoly ℚ x).natDegree) := by
  let p := minpoly ℚ x
  let P := p.map (algebraMap ℚ Qbar)
  have hm : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hsplit := IsAlgClosed.splits P
  have hcard : P.roots.card = p.natDegree :=
    hsplit.natDegree_eq_card_roots.symm.trans (Polynomial.natDegree_map _)
  have hconj (z) (hz : z ∈ P.roots) : ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧
      IsIntegral ℤ (z*q) ∧ ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^b ∧ ‖σ (z*q)‖ ≤ (2 : ℝ)^b := by
    have he : Polynomial.aeval z p = 0 := by
      rw [← Polynomial.eval_map_algebraMap]
      exact (Polynomial.mem_roots hm.ne_zero).mp hz
    obtain ⟨α,rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) he
    refine ⟨α q,(map_ne_zero_iff α α.injective).mpr hq,?_⟩
    rw [← map_mul]
    exact ⟨hi.map (α.restrictScalars ℤ),hx.map (α.restrictScalars ℤ),
      fun σ => hσ (σ.comp α.toAlgHom.toRingHom)⟩
  obtain ⟨D,hD,hDi,hDσ,hc⟩ := cubicMinorProduct b P.roots hconj
  rw [← hsplit.eq_prod_roots_of_monic hm,hcard] at hc
  rw [hcard] at hDσ
  intro i
  let c := p.coeff i
  have he : algebraMap ℚ Qbar c * D = P.coeff i * D := by
    unfold P
    rw [Polynomial.coeff_map]
  have h := rationalMinorHeight _ _ (hc i).1 hDi hD c he _ (fun σ => ⟨(hc i).2 σ,hDσ σ⟩)
  unfold rationalHeight at h
  have hpos : 0 < max c.num.natAbs c.den := c.den_pos.trans_le (le_max_right _ _)
  have h' := (Real.log_le_log_iff (by exact_mod_cast hpos) (by positivity)).mp h
  exact_mod_cast h'

/-- A root of a short monic rational polynomial has a common integer denominator
obtained from its coefficients. Cauchy's bound controls every embedding. -/
private theorem cubicRationalRoot (x : Qbar) (p : Polynomial ℚ) (hp : p.Monic)
    (he : Polynomial.aeval x p = 0) (b : ℕ)
    (h : ∀ i, max (p.coeff i).num.natAbs (p.coeff i).den ≤ 2^b) :
    small (b*(p.natDegree+1)+(b+1)) x := by
  let S := Finset.range (p.natDegree+1)
  let d := fun i => (p.coeff i).den
  let D := ∏ i ∈ S, d i
  have hd : D ≤ 2^(b*(p.natDegree+1)) := by
    rw [pow_mul,← Finset.card_range (p.natDegree+1)]
    exact Finset.prod_le_pow_card S d _ (fun i _ => (le_max_right _ _).trans (h i))
  refine ⟨D,Finset.prod_pos (fun i _ => Rat.den_pos _),
    hd.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_,?_⟩
  · let K := IntermediateField.adjoin ℚ {x}
    have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral x)
    have := NumberField.of_module_finite ℚ K
    let z : K := ⟨x,IntermediateField.mem_adjoin_simple_self _ _⟩
    have hz : (p.map (algebraMap ℚ K)).eval z = 0 := by
      rw [Polynomial.eval_map_algebraMap]
      apply (show Function.Injective (K.val : K →ₐ[ℚ] Qbar) from K.val.injective)
      rw [← Polynomial.aeval_algHom_apply,map_zero]
      exact he
    have hc (i) : IsIntegral ℤ ((D : K)*(p.map (algebraMap ℚ K)).coeff i) := by
      rw [Polynomial.coeff_map]
      by_cases hi : i ∈ S
      · have hq := congrArg (algebraMap ℚ K) (p.coeff i).den_mul_eq_num
        rw [map_mul,map_natCast,map_intCast] at hq
        unfold D
        rw [← Finset.prod_erase_mul _ d hi,Nat.cast_mul,mul_assoc]
        exact (isIntegral_natCast _).mul (hq.symm ▸ isIntegral_intCast _)
      · have hi' : p.natDegree < i := by simp [S] at hi; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi',map_zero,mul_zero]
        exact isIntegral_zero
    have hz' := integralScaledRoot D _ (hp.map _) hc z hz
    have hu := (isIntegral_algebraMap_iff (R := ℤ) (B := Qbar)).mpr hz'
    rw [map_mul,map_natCast] at hu
    exact hu
  · intro σ
    let P := p.map (algebraMap ℚ ℂ)
    have hm : P.Monic := hp.map _
    have hr : P.IsRoot (σ x) := by
      have hh := congrArg σ he
      rw [Polynomial.aeval_def,Polynomial.hom_eval₂, map_zero, Subsingleton.elim
        (σ.comp (algebraMap ℚ Qbar)) (algebraMap ℚ ℂ)] at hh
      rw [Polynomial.IsRoot.def,Polynomial.eval_map]
      exact hh
    have hb : P.cauchyBound ≤ (2 : NNReal)^b+1 := by
      rw [Polynomial.cauchyBound,hm.leadingCoeff,nnnorm_one,div_one]
      apply add_le_add_left
      apply Finset.sup_le
      intro i _
      apply NNReal.coe_le_coe.mp
      unfold P
      rw [coe_nnnorm,NNReal.coe_pow,Polynomial.coeff_map]
      have hq := congrArg (algebraMap ℚ ℂ) (p.coeff i).den_mul_eq_num
      rw [map_mul,map_natCast,map_intCast] at hq
      have hlo : 1 ≤ ‖((p.coeff i).den : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast (p.coeff i).den_pos
      refine (le_mul_of_one_le_left (norm_nonneg _) hlo).trans ?_
      rw [← norm_mul,hq,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast (le_max_left _ _).trans (h i)
    have hl := NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hm.ne_zero).le.trans hb)
    rw [coe_nnnorm,NNReal.coe_add,NNReal.coe_pow,NNReal.coe_one] at hl
    norm_num at hl
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,pow_add,pow_succ,mul_two]
    exact mul_le_mul (by exact_mod_cast hd)
      (hl.trans (add_le_add_right (one_le_pow₀ (by norm_num)) _)) (norm_nonneg _) (by positivity)

/-- For coefficients of orbit size at most d, the polynomial costs of passing
from an algebraic minor ratio to an integer denominator fit the same budget increase. -/
private theorem smallCubicMinor (f : Equation) (k : ℕ) (x : Qbar)
    (hd : (minpoly ℚ x).natDegree ≤ f.totalDegree)
    (h : ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f k ∧ ‖σ (x*q)‖ ≤ (2 : ℝ)^budget f k) :
    small (budget f (k+7)) x := by
  obtain ⟨q,hq,hi,hx,hσ⟩ := h
  refine enlargeCubicBudget ?_ (cubicRationalRoot x _ (minpoly.monic
    (Algebra.IsIntegral.isIntegral x)) (minpoly.aeval ℚ x) _ (cubicMinorMinpoly x q _ hq hi hx hσ))
  let n := (minpoly ℚ x).natDegree
  let N := denseSize f + 2
  let b := budget f k
  have hb : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have hN : 2 ≤ N := by unfold N; omega
  have hn : n+2 ≤ N := by
    have := (Elimination.denseBounds f).1
    unfold n N
    omega
  calc
    _ = (b+1)*n*(n+2)+1 := by unfold b n; ring
    _ ≤ (b+b)*N*N + b*N*N := by
      have h₁ : 1 ≤ b*N*N := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hb (by omega)) (by omega)
      gcongr
      omega
    _ = b*(N^2*3) := by ring
    _ ≤ b*(N^2*N^5) := by
      have := (show 3 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left hN 5)
      gcongr
    _ = budget f (k+7) := by unfold b budget N; rw [pow_add]; ring

/-- Descend a simultaneous orbit of three short forms, keeping the degree and
the discriminant bounds for the field generated by their coefficients. -/
private theorem cubicPlaneField (f : Equation) (k : ℕ) (G₀ G₁ G₂ : MvPolynomial (Fin 2) Qbar)
    (hdeg : ∀ G ∈ [G₀,G₁,G₂], G.totalDegree ≤ 3*(f.totalDegree-2))
    (hs : ∀ G ∈ [G₀,G₁,G₂], ∀ m, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧
      IsIntegral ℤ (G.coeff m*q) ∧ ∀ σ : Qbar →+* ℂ,
      ‖σ q‖ ≤ (2 : ℝ)^budget f k ∧ ‖σ (G.coeff m*q)‖ ≤ (2 : ℝ)^budget f k)
    (horbit : ∃ lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin f.totalDegree,
      ∀ α β, lab α = lab β → ∀ G ∈ [G₀,G₁,G₂], ∀ m, α (G.coeff m) = β (G.coeff m)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* Qbar),
      Module.finrank ℚ K ≤ f.totalDegree ∧
      (NumberField.discr K).natAbs ≤ 2 ^ budget f ((k+7+1)*3+4) ∧
      ∀ G ∈ [G₀,G₁,G₂], ∃ F : MvPolynomial (Fin 2) K, MvPolynomial.map σ F = G := by
  classical
  let S := G₀.coeffs ∪ G₁.coeffs ∪ G₂.coeffs
  have hmem (x) : x ∈ S ↔ ∃ G ∈ [G₀,G₁,G₂], x ∈ G.coeffs := by
    simp [S]
  have hcard : S.card ≤ budget f (k+7) := by
    let n := denseSize f+2
    have htwo : 2 ≤ n := by unfold n; omega
    have hbound : 27 ≤ n^5 := (show 27 ≤ 2^5 by decide).trans (Nat.pow_le_pow_left htwo 5)
    calc
      S.card ≤ G₀.coeffs.card + G₁.coeffs.card + G₂.coeffs.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ ≤ (3*n)^2 + (3*n)^2 + (3*n)^2 := Nat.add_le_add
        (Nat.add_le_add (cubicCoeffCount f _ (hdeg G₀ (by simp)))
          (cubicCoeffCount f _ (hdeg G₁ (by simp)))) (cubicCoeffCount f _ (hdeg G₂ (by simp)))
      _ = n^2 * 27 := by ring
      _ ≤ n^2 * n^5 := Nat.mul_le_mul_left _ hbound
      _ = n^7 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨lab,hlab⟩ := horbit
  have ho (α β) (h : lab α = lab β) (x) (hx : x ∈ S) : α x = β x := by
    obtain ⟨G,hG,hx⟩ := (hmem x).mp hx
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hx
    exact hlab α β h G hG m
  have hsmall (x) (hx : x ∈ S) : small (budget f (k+7)) x := by
    let L := IntermediateField.adjoin ℚ (S : Set Qbar)
    let _ : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
    let z : L := ⟨x,IntermediateField.mem_adjoin_of_mem _ hx⟩
    have hz : (minpoly ℚ x).natDegree ≤ f.totalDegree := by
      change (minpoly ℚ (algebraMap L Qbar z)).natDegree ≤ _
      rw [minpoly.algebraMap_eq (algebraMap L Qbar).injective]
      exact (minpoly.natDegree_le z).trans (cubicOrbitDegree S _ lab ho)
    apply smallCubicMinor f k x hz
    obtain ⟨G,hG,hx⟩ := (hmem x).mp hx
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hx
    exact hs G hG m
  obtain ⟨K,_,_,σ,hd,hr,T,hT,ht,hsep⟩ :=
    cubicOrbitField S _ _ hcard hsmall ⟨lab,ho⟩
  refine ⟨K,_,_,σ,hd,cubicFieldDiscriminant f (k+7) hd T hT ht hsep,?_⟩
  intro G hG
  apply mem_range_map_iff_coeffs_subset.mpr
  exact fun x hx => hr x ((hmem x).mpr ⟨G,hG,hx⟩)

/-- Cramer's rule for one free solution gives a ratio of bounded integral minors.
No rationality condition is imposed on the pivot entries. -/
private theorem cubicPivotMinor {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    (A : Matrix I J Qbar) (B L : ℝ)
    (hA : ∀ i j, IsIntegral ℤ (A i j) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (A i j)‖ ≤ B)
    (p : D → J) (hp : Function.Injective p) (hl : LinearIndependent Qbar (A.col ∘ p))
    (k : J) (hk : k ∉ Set.range p) (x : LinearMap.ker A.mulVecLin)
    [DecidableEq J] (hx : ∀ j ∉ Set.range p, x.val j = if j = k then 1 else 0)
    (hL : (Fintype.card D).factorial * B ^ Fintype.card D ≤ L) (i : D) :
    ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x.val (p i)*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ L ∧ ‖σ (x.val (p i)*q)‖ ≤ L := by
  classical
  let N := A.submatrix id p
  obtain ⟨r,hr⟩ := pivotRows N hl
  let U := N.submatrix r id
  let y : D → Qbar := fun d => -A (r d) k
  have he : U.mulVec (x.val ∘ p) = y := by
    have h := pivotProduct A p hp (x.val - Pi.single k 1) (by
      intro j hj
      rw [Pi.sub_apply,hx j hj,Pi.single_apply,sub_self])
    have hx₀ : A.mulVec x.val = 0 := x.property
    have hres : (x.val - Pi.single k 1) ∘ p = x.val ∘ p := by
      funext d
      have hne : p d ≠ k := fun h => hk ⟨d,h⟩
      simp [hne]
    rw [hres,Matrix.mulVec_sub,hx₀,Matrix.mulVec_single,zero_sub] at h
    funext d
    exact (congrFun h (r d)).trans (by change -(A (r d) k * 1) = _; rw [mul_one])
  have hd : x.val (p i)*U.det = (U.updateCol i y).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← he,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  obtain ⟨hu,hu'⟩ := minorBound U B (fun i j => hA _ _)
  obtain ⟨hw,hw'⟩ := minorBound (U.updateCol i y) B (by
    intro d j
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact ⟨(hA _ _).1.neg,fun σ => by
        unfold y
        rw [map_neg,norm_neg]
        exact (hA _ _).2 _⟩
    · exact hA _ _)
  refine ⟨U.det,hr,hu,?_⟩
  rw [hd]
  exact ⟨hw,fun σ => ⟨(hu' σ).trans hL,(hw' σ).trans hL⟩⟩

/-- The factorial and the product in the minor estimate cost two copies of the exponent. -/
private theorem cubicMinorCost (f : Equation) (k n : ℕ) (hn : n ≤ budget f k) :
    n.factorial * ((2 : ℝ)^budget f k)^n ≤ 2^budget f (k+k+1) := by
  let b := budget f k
  have h : n.factorial ≤ (2^b)^b := (Nat.factorial_le_pow n).trans
    ((Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) _).trans
      (Nat.pow_le_pow_right (by positivity) hn))
  calc
    _ ≤ ((2 : ℝ)^b)^b * (2^b)^b :=
      mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hn)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold b budget
      rw [← mul_two, ← pow_add,pow_succ]
      exact Nat.mul_le_mul_left _ (by omega)

/-- Choose a normalized kernel vector outside the lower pole space. The free
entries are zero or one, so invariance of the kernel under the stabilizer of the
branch suffices for simultaneous descent. -/
private theorem cubicKernelSection (f : Equation) (k : ℕ)
    (lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin f.totalDegree)
    (P : MvPolynomial (Fin 2) Qbar → Prop)
    (h : ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Qbar) (U : Submodule Qbar (Fin n → Qbar)),
      A.rank ≤ budget f k ∧
      (∀ i j, IsIntegral ℤ (A i j) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (A i j)‖ ≤ (2 : ℝ)^budget f k) ∧
      (∀ α β, lab α = lab β → ∀ x ∈ LinearMap.ker A.mulVecLin,
        β.symm ∘ α ∘ x ∈ LinearMap.ker A.mulVecLin) ∧
      ¬ LinearMap.ker A.mulVecLin ≤ U ∧
      ∀ x ∈ LinearMap.ker A.mulVecLin, x ∉ U →
        ∃ H, P H ∧ ∀ a, H.coeff a = 0 ∨ ∃ j, H.coeff a = x j) :
    ∃ H, P H ∧
      (∀ a, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (H.coeff a*q) ∧
        ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
          ‖σ (H.coeff a*q)‖ ≤ (2 : ℝ)^budget f (k+k+1)) ∧
      ∀ α β, lab α = lab β → ∀ a, α (H.coeff a) = β (H.coeff a) := by
  classical
  obtain ⟨m,n,A,U,hr,hA,hstable,hU,hget⟩ := h
  obtain ⟨D,p,hp,hs,hl⟩ := exists_linearIndependent' Qbar A.col
  let _ := Fintype.ofInjective p hp
  have heq : Fintype.card D = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols,← hs]
    exact linearIndependent_iff_card_eq_finrank_span.mp hl
  obtain ⟨e,he⟩ := freeCoordinates A p hp hl heq
  let J := {j // j ∉ Set.range p}
  let b := (Pi.basisFun Qbar J).map e.symm
  obtain ⟨u,hu⟩ : ∃ u, (b u).val ∉ U := by
    by_contra! h
    apply hU
    intro x hx
    let z : LinearMap.ker A.mulVecLin := ⟨x,hx⟩
    change z.val ∈ U
    rw [← b.sum_repr z]
    rw [Submodule.coe_sum]
    exact U.sum_mem (fun i _ => U.smul_mem _ (h i))
  let x := b u
  have hfree (i : J) : e x i = if i = u then 1 else 0 := by
    simp [x,b,Pi.basisFun_apply,Pi.single_apply]
  have hx (j) (hj : j ∉ Set.range p) : x.val j = if j = u.val then 1 else 0 := by
    have hh := hfree ⟨j,hj⟩
    rw [he] at hh
    exact hh.trans (if_congr Subtype.ext_iff rfl rfl)
  obtain ⟨H,hH,hc⟩ := hget x.val x.property hu
  refine ⟨H,hH,?_,?_⟩
  · have hone : 1 ≤ (2 : ℝ)^budget f (k+k+1) := one_le_pow₀ (by norm_num)
    intro a
    by_cases ha : H.coeff a = 0
    · refine ⟨1,one_ne_zero,isIntegral_one,?_⟩
      simp [ha,hone,isIntegral_zero]
    obtain ⟨j,hj⟩ := (hc a).resolve_left ha
    rw [hj]
    by_cases hmem : j ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hmem
      exact cubicPivotMinor A _ _ hA p hp hl u.val u.property x hx
        (cubicMinorCost f k _ (heq.trans_le hr)) i
    · have hju : j = u.val := by
        by_contra hne
        exact ha (by rw [hj,hx j hmem,ite_eq_right hne])
      rw [hx j hmem,ite_eq_left hju]
      exact ⟨1,one_ne_zero,isIntegral_one,by rw [one_mul]; exact isIntegral_one,
        fun σ => by simpa using hone⟩
  · intro α β hαβ a
    let y : LinearMap.ker A.mulVecLin :=
      ⟨β.symm ∘ α ∘ x.val,hstable α β hαβ _ x.property⟩
    have hy : y = x := by
      apply e.injective
      funext i
      rw [he]
      change β.symm (α (x.val i.val)) = e x i
      rw [← he,hfree]
      split <;> simp
    rcases hc a with h | ⟨j,hj⟩
    · rw [h,map_zero,map_zero]
    · rw [hj]
      exact β.symm_apply_eq.mp (congrFun (congrArg Subtype.val hy) j)

/-- Reduce possibly infinitely many branch conditions to independent rows. No
invariance of the selected rows is required, only equality of the kernels. -/
private theorem cubicIndependentTests {n : ℕ} (s : Set (Fin n → Qbar)) (H : ℝ)
    (hb : ∀ v ∈ s, ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ (d*v j) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (d*v j)‖ ≤ H) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) Qbar),
      (∀ i j, IsIntegral ℤ (A i j) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (A i j)‖ ≤ H) ∧
      ∀ x, x ∈ LinearMap.ker A.mulVecLin ↔ ∀ v ∈ s, v ⬝ᵥ x = 0 := by
  classical
  obtain ⟨t,ht,he,hl⟩ := exists_linearIndependent Qbar s
  have := hl.finite
  let _ := Fintype.ofFinite t
  let e := (Fintype.equivFin t).symm
  choose d hd hd' using fun i => hb (e i).val (ht (e i).property)
  let A : Matrix (Fin (Fintype.card t)) (Fin n) Qbar := Matrix.of fun i j => d i * (e i).val j
  refine ⟨_,A,hd',fun x => ?_⟩
  have hrow (i) : A.mulVec x i = (d i : Qbar)*((e i).val ⬝ᵥ x) := by
    change ((fun j => (d i : Qbar)*(e i).val j) ⬝ᵥ x) = _
    simp only [dotProduct,Finset.mul_sum,mul_assoc]
  constructor
  · intro h v hv
    have hmem : v ∈ Submodule.span Qbar t := he.symm ▸ Submodule.subset_span hv
    clear hv
    induction hmem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,hi⟩ := e.surjective ⟨v,hv⟩
      have hh : A.mulVec x i = 0 := congrFun h i
      rw [hrow,hi] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hd i)
    | zero => exact zero_dotProduct _
    | add v w _ _ hv hw => rw [add_dotProduct,hv,hw,zero_add]
    | smul a v _ hv => rw [smul_dotProduct,hv,smul_zero]
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    rw [Matrix.mulVecLin_apply,hrow,h _ (ht (e i).property),mul_zero]
    rfl

/-- Convert integer equations for the jet coefficients to a bounded matrix,
retaining the exact branch conditions for the point stabilizer. -/
private theorem cubicBranchMatrix (f : Equation) (l a : ℕ) (hla : 3*l+1 ≤ a)
    {n D : ℕ} (s : Set (ℕ × (Fin n → Fin D → PowerSeries Qbar)))
    (hn : n ≤ budget f l) (hD : D ≤ budget f l)
    (hb : ∀ v ∈ s, n*D*(v.1+1) ≤ budget f l ∧ ((v.1 : ℝ)+1)^D ≤ (2 : ℝ)^budget f l ∧
      ∀ j i k, k ≤ v.1 → ∃ q : Polynomial ℤ, q ≠ 0 ∧
        Polynomial.aeval (PowerSeries.coeff k (v.2 j i)) q = 0 ∧
        (∑ r ∈ Finset.range (q.natDegree+1), |(q.coeff r : ℝ)|) ≤ (2 : ℝ)^budget f l) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) Qbar),
      A.rank ≤ budget f a ∧
      (∀ i j, IsIntegral ℤ (A i j) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (A i j)‖ ≤ (2 : ℝ)^budget f a) ∧
      ∀ x, x ∈ LinearMap.ker A.mulVecLin ↔ ∀ v ∈ s, branchJet v.1 v.2 ⬝ᵥ x = 0 := by
  let b := budget f l
  have hc : b + b*b*D ≤ budget f a := by
    have h₁ : b ≤ b^3 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ b^3+b*b*b := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ hD)
      _ = b^3*2 := by ring
      _ ≤ budget f (3*l+1) := by
        unfold b budget
        rw [pow_succ _ (3*l),Nat.mul_comm 3 l,pow_mul]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hla
  let g := fun v : ℕ × (Fin n → Fin D → PowerSeries Qbar) => branchJet v.1 v.2
  have hrows : ∀ w ∈ g '' s, ∃ d : ℕ, d ≠ 0 ∧ ∀ j, IsIntegral ℤ (d*w j) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (d*w j)‖ ≤ (2 : ℝ)^budget f a := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨hr,hm,hp⟩ := hb v hv
    obtain ⟨d,hd,h⟩ := branchJetBound (R := b) v.1 v.2 _ (one_le_pow₀ (by norm_num))
      (by rw [Fintype.card_fin]; exact hr) hm hp
    refine ⟨d,hd,fun j => ⟨(h j).1,fun σ => ((h j).2 σ).trans ?_⟩⟩
    rw [← pow_mul,← pow_mul,← pow_add,← mul_assoc]
    exact pow_le_pow_right₀ (by norm_num) hc
  obtain ⟨m,A,hA,he⟩ := cubicIndependentTests _ _ hrows
  refine ⟨m,A,A.rank_le_card_width.trans ?_,hA,fun x => ?_⟩
  · rw [Fintype.card_fin]
    exact hn.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · rw [he]
    constructor
    · exact fun h v hv => h _ ⟨v,hv,rfl⟩
    · rintro h _ ⟨v,hv,rfl⟩
      exact h v hv

/-- A constant automorphism descends through the integral equation and acts on
the function field, fixing both affine coordinates. -/
private theorem cubicChartAction {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) (α : Qbar ≃ₐ[ℚ] Qbar) :
    ∃ ρ : M.K ≃+* M.K, ρ r = r ∧ ρ s = s ∧
      ∀ c, ρ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (α c) := by
  let I := Ideal.span {MvPolynomial.map (Int.castRingHom Qbar) f}
  have : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let A := MvPolynomial (Fin 2) Qbar ⧸ I
  obtain ⟨e,he⟩ := chartFractionField hi M r s hr hrs hf
  let g := MvPolynomial.mapEquiv (Fin 2) α.toRingEquiv
  have hg : I = Ideal.map g.toRingHom I := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton]
    change _ = Ideal.span {MvPolynomial.map α.toRingHom (MvPolynomial.map _ f)}
    rw [MvPolynomial.map_map,show α.toRingHom.comp (Int.castRingHom Qbar) = Int.castRingHom Qbar
      from Subsingleton.elim _ _]
  let u := Ideal.quotientEquiv I I g hg
  let v : FractionRing A ≃+* FractionRing A := IsFractionRing.ringEquivOfRingEquiv u
  let ρ := e.toRingEquiv.symm.trans (v.trans e.toRingEquiv)
  have h (p : MvPolynomial (Fin 2) Qbar) :
      ρ (aeval ![r,s] p) = aeval ![r,s] (MvPolynomial.map α.toRingHom p) := by
    rw [← he,← he]
    change e (v (e.symm (e _))) = _
    rw [e.symm_apply_apply]
    have hv (x : A) : v (algebraMap A (FractionRing A) x) =
        algebraMap A (FractionRing A) (u x) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    rw [hv,show u (Ideal.Quotient.mk I p) = Ideal.Quotient.mk I (g p) from
      Ideal.quotientEquiv_mk ..]
    rfl
  refine ⟨ρ,?_,?_,fun c => ?_⟩
  · simpa using h (X 0)
  · simpa using h (X 1)
  · simpa using h (C c)

/-- The coefficient action on formal series extends to fractions and fixes the
branch parameter. -/
private theorem cubicSeriesAction (α : Qbar ≃ₐ[ℚ] Qbar) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    ∃ g : FractionRing R ≃+* FractionRing R,
      (∀ p, g (ι p) = ι (PowerSeries.map α.toRingHom p)) ∧
      ∀ x, (∃ p, g x = ι p) ↔ ∃ p, x = ι p := by
  intro R ι
  have hinv (β : Qbar ≃ₐ[ℚ] Qbar) (p : R) :
      PowerSeries.map β.symm.toRingHom (PowerSeries.map β.toRingHom p) = p := by
    ext i
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map]
    exact β.symm_apply_apply _
  let e : R ≃+* R := {
    toFun := PowerSeries.map α.toRingHom
    invFun := PowerSeries.map α.symm.toRingHom
    left_inv := hinv α
    right_inv := hinv α.symm
    map_mul' := map_mul _
    map_add' := map_add _ }
  let g : FractionRing R ≃+* FractionRing R := IsFractionRing.ringEquivOfRingEquiv e
  have hg (p : R) : g (ι p) = ι (e p) := IsLocalization.ringEquivOfRingEquiv_eq _ _
  refine ⟨g,hg,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp⟩
    exact ⟨e.symm p,g.injective (by rw [hg,e.apply_symm_apply,hp])⟩
  · rintro ⟨p,rfl⟩
    exact ⟨_,hg p⟩

/-- Conjugating the branch embedding on both sides gives embeddings over the
reciprocal parameter field. Equal indices identify the transported valuation rings. -/
private theorem cubicBranchLabels (M : CurveModel) (q : M.X) (t : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (d : ℕ) (hd : Module.finrank (IntermediateField.adjoin Qbar {t}) M.K ≤ d)
    (hq : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t)
    (ρ : (Qbar ≃ₐ[ℚ] Qbar) → M.K ≃+* M.K)
    (hρ : ∀ α, ρ α t = t)
    (hc : ∀ α c, ρ α (algebraMap Qbar M.K c) = algebraMap Qbar M.K (α c)) :
    ∃ lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin d, ∀ α β, lab α = lab β → ∀ z : M.K,
      IsLocalization.IsInteger (M.X.presheaf.stalk q) ((ρ β).symm (ρ α z)) ↔
        IsLocalization.IsInteger (M.X.presheaf.stalk q) z := by
  classical
  let R := PowerSeries Qbar
  let F := FractionRing R
  let ι := algebraMap R F
  let E := IntermediateField.adjoin Qbar {t⁻¹}
  have hE : E = IntermediateField.adjoin Qbar {t} := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact (IntermediateField.adjoin Qbar {t}).inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
    · simpa using E.inv_mem (IntermediateField.mem_adjoin_simple_self Qbar t⁻¹)
  have hfin : Module.Finite E M.K := (parameterInv t ht hf).2
  have := curveStalkValuation M q
  obtain ⟨a,ha⟩ := (ValuationRing.isInteger_or_isInteger (M.X.presheaf.stalk q) t).resolve_left hq
  have ha₀ : a ≠ 0 := by
    intro e
    rw [e,map_zero,eq_comm,inv_eq_zero] at ha
    exact ht (ha ▸ isAlgebraic_zero)
  have ha' : ¬ IsUnit a := by
    rintro ⟨w,rfl⟩
    exact hq ⟨↑w⁻¹,by rw [map_units_inv,ha,inv_inv]⟩
  obtain ⟨φ,b,_,_,hφ,hm,_⟩ := branchStalkEmbedding M q t⁻¹ ⟨a,ha₀,ha',ha⟩
  let _ : Algebra E F := (φ.toRingHom.comp (algebraMap E M.K)).toAlgebra
  choose g hg hg' using cubicSeriesAction
  let ψ (α : Qbar ≃ₐ[ℚ] Qbar) := (g α).toRingHom.comp
    (φ.toRingHom.comp (ρ α).symm.toRingHom)
  have hfix (α) (x : M.K) (hx : x ∈ E) : ψ α x = φ x := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      change g α (φ ((ρ α).symm z)) = _
      rw [Set.mem_singleton_iff.mp hz,map_inv₀,show (ρ α).symm t = t from
        (ρ α).symm_apply_eq.mpr (hρ α).symm,hφ,hg,map_pow,PowerSeries.map_X]
    | algebraMap z =>
      have hconst : (ρ α).symm (algebraMap Qbar M.K z) =
          algebraMap Qbar M.K (α.symm z) := by
        rw [RingEquiv.symm_apply_eq,hc,α.apply_symm_apply]
      change g α (φ ((ρ α).symm _)) = _
      rw [hconst,φ.commutes,φ.commutes,IsScalarTower.algebraMap_apply Qbar R F,
        IsScalarTower.algebraMap_apply Qbar R F,hg]
      change ι (PowerSeries.map α.toRingHom (PowerSeries.C _)) = ι (PowerSeries.C _)
      rw [PowerSeries.map_C]
      exact congrArg (fun c => ι (PowerSeries.C c)) (α.apply_symm_apply z)
    | add x y _ _ h k => rw [map_add,map_add,h,k]
    | inv x _ h => rw [map_inv₀,map_inv₀,h]
    | mul x y _ _ h k => rw [map_mul,map_mul,h,k]
  let Ψ (α) : M.K →ₐ[E] F := { toRingHom := ψ α, commutes' := fun z => hfix α z.val z.property }
  have hb : Fintype.card (M.K →ₐ[E] F) ≤ d := by
    rw [← Nat.card_eq_fintype_card]
    apply (card_algHom_le_finrank E M.K F).trans
    rw [hE]
    exact hd
  let e := (Fintype.equivFin (M.K →ₐ[E] F)).toEmbedding.trans (Fin.castLEEmb hb)
  refine ⟨fun α => e (Ψ α),fun α β he z => ?_⟩
  have hh : g α (φ ((ρ α).symm (ρ α z))) = g β (φ ((ρ β).symm (ρ α z))) :=
    DFunLike.congr_fun (e.injective he) (ρ α z)
  rw [(ρ α).symm_apply_apply] at hh
  rw [hm,hm,← hg' β,← hh,hg' α]

/-- At a field stalk every rational function is regular. -/
private theorem cubicFieldStalk (M : CurveModel) (x : M.X)
    (hx : ¬ ∃ a : M.X.presheaf.stalk x, a ≠ 0 ∧ ¬ IsUnit a) (z : M.K) :
    IsLocalization.IsInteger (M.X.presheaf.stalk x) z := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (M.X.presheaf.stalk x) z
  have hu : IsUnit b := by
    by_contra h
    exact hx ⟨b,nonZeroDivisors.ne_zero hb,h⟩
  obtain ⟨u,rfl⟩ := hu
  exact ⟨a*↑u⁻¹,by rw [map_mul,map_units_inv,div_eq_mul_inv]⟩

/-- Pulling back a nonfield stalk under a semilinear automorphism gives a
valuation centered on the normalization. -/
private theorem cubicStalkCenter (M : CurveModel) (τ : M.K ≃+* M.K)
    (γ : Qbar ≃ₐ[ℚ] Qbar) (hc : ∀ c, τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c))
    (p : M.X) :
    ∃ x : M.X, ∀ z : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk x) z →
      IsLocalization.IsInteger (M.X.presheaf.stalk p) (τ z) := by
  let T := M.X.presheaf.stalk p
  let _ := stalkConstants M p
  have := stalkConstants_tower M p
  have := curveStalkValuation M p
  let V : ValuationSubring M.K := ⟨(algebraMap T M.K).range,
    fun z => ValuationRing.isInteger_or_isInteger T z⟩
  let U := V.comap τ.toRingHom
  have h (c : Qbar) : algebraMap Qbar M.K c ∈ U := by
    change IsLocalization.IsInteger T (τ (algebraMap Qbar M.K c))
    rw [hc]
    exact ⟨_,(IsScalarTower.algebraMap_apply Qbar T M.K _).symm⟩
  obtain ⟨x,_,hx⟩ := parameterCenter M 0 U h U.zero_mem
  refine ⟨x,?_⟩
  rintro z ⟨a,rfl⟩
  exact hx a

/-- A semilinear automorphism stabilizing the chosen stalk preserves all single
pole spaces. Pull back the uniformizer to control the order at the chosen point. -/
private theorem cubicPoleStable (M : CurveModel) (q : M.X) (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (τ : M.K ≃+* M.K) (γ : Qbar ≃ₐ[ℚ] Qbar)
    (hc : ∀ c, τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c))
    (hq : ∀ z : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk q) (τ z) ↔
      IsLocalization.IsInteger (M.X.presheaf.stalk q) z)
    (z : M.K) (i : ℕ)
    (hoff : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z)
    (hz : IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ i*z)) :
    (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) (τ z)) ∧
      IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ i*τ z) := by
  let T := M.X.presheaf.stalk q
  let ι := algebraMap T M.K
  constructor
  · intro p hp
    by_cases hn : ∃ a : M.X.presheaf.stalk p, a ≠ 0 ∧ ¬ IsUnit a
    · obtain ⟨x,hx⟩ := cubicStalkCenter M τ γ hc p
      apply hx z
      apply hoff
      rintro rfl
      have hs := specializes_of_stalk_le M p x fun b => by
        have h := hx (τ.symm (ι b)) ((hq _).mp (by rw [τ.apply_symm_apply]; exact ⟨b,rfl⟩))
        rwa [τ.apply_symm_apply] at h
      exact hp (Set.mem_singleton_iff.mp (hs.mem_closed (stalkJetCriterion M p hn).1 rfl)).symm
    · exact cubicFieldStalk M p hn _
  · obtain ⟨a,ha⟩ := (hq (τ.symm (ι π))).mp (by rw [τ.apply_symm_apply]; exact ⟨π,rfl⟩)
    have hτ : τ (ι a) = ι π := by change τ (algebraMap _ M.K a) = _; rw [ha,τ.apply_symm_apply]
    have ha' : a ∈ Ideal.span {π} := by
      rw [hm]
      rintro ⟨u,rfl⟩
      have hinv := (hq (ι ↑u⁻¹)).mpr ⟨_,rfl⟩
      obtain ⟨b,hb⟩ := hinv
      have hu : IsUnit π := IsUnit.of_mul_eq_one b (by
        apply IsFractionRing.injective T M.K
        rw [map_mul,hb,← hτ,← map_mul,← map_mul,u.mul_inv,map_one,map_one])
      exact (show ¬ IsUnit π from show π ∈ IsLocalRing.maximalIdeal T by
        rw [← hm]; exact Ideal.mem_span_singleton_self _) hu
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha'
    have hh := (hq _).mpr (IsLocalization.isInteger_mul
      (show IsLocalization.IsInteger T (ι b ^ i) from ⟨b^i,map_pow _ _ _⟩) hz)
    rw [show ι b ^ i * (ι π ^ i * z) = ι (π*b) ^ i * z by rw [map_mul,mul_pow]; ring,
      map_mul,map_pow,hτ] at hh
    exact hh

/-- A nonzero global differential on a genus-one curve generates every stalk
of the canonical sheaf. The nonfield case uses a nonunit as local parameter. -/
private theorem cubicCanonicalFrame (M : CurveModel) (hg : M.genus = 1)
    (δ : KaehlerDifferential Qbar M.K) (hδ : δ ≠ 0) (w : M.K) (hw : w ≠ 0)
    (hreg : w • δ ∈ M.regularForms) (p : M.X) :
    SmaleB.Model.localGenerator M p δ w := by
  let T := M.X.presheaf.stalk p
  let _ := stalkConstants M p
  have := stalkConstants_tower M p
  obtain ⟨f,hf⟩ := localFrameExists M δ hδ p
  have hwp : w • δ ∈ M.regularAt p := by
    rw [CurveModel.regularForms,Submodule.mem_iInf] at hreg
    exact hreg p
  obtain ⟨a,ha⟩ := (hf.2 _).mp hwp
  have he := smul_left_injective M.K hδ ha
  have hmul : ∃ b : T, algebraMap T M.K b * w = f := by
    by_cases hn : ∃ z : T, z ≠ 0 ∧ ¬ IsUnit z
    · obtain ⟨z,hz,hz'⟩ := hn
      obtain ⟨s,hs,hs'⟩ := curveParameter M
      have ht := (uniformizerParameter M p z hz hz').1
      obtain ⟨v,hv,hv'⟩ := canonicalValue M (by omega) _ ht
        (parameterFiniteOfTranscendental s _ hs hs' ht) p z hz' rfl δ f hf
      let ω : M.regularForms := ⟨_,hreg⟩
      have hω : ω ≠ 0 := fun e => hw (smul_left_injective M.K hδ
        ((congrArg Subtype.val e).trans (zero_smul M.K δ).symm))
      have hdim : Module.finrank Qbar M.regularForms = 1 := hg
      obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hω).mp hdim ⟨_,hv'⟩
      have hc' : c • (w • δ) = (algebraMap T M.K v * f) • δ := congrArg Subtype.val hc
      rw [← IsScalarTower.algebraMap_smul M.K c,smul_smul] at hc'
      have hvw := smul_left_injective M.K hδ hc'
      obtain ⟨u,rfl⟩ := hv
      refine ⟨↑u⁻¹ * algebraMap Qbar T c,?_⟩
      rw [map_mul,← IsScalarTower.algebraMap_apply,mul_assoc,hvw,← mul_assoc,← map_mul,
        u.inv_mul,map_one,one_mul]
    · obtain ⟨b,hb⟩ := cubicFieldStalk M p hn (f/w)
      exact ⟨b,by rw [hb,div_mul_cancel₀ _ hw]⟩
  obtain ⟨b,hb⟩ := hmul
  refine ⟨hw,fun η => ?_⟩
  rw [hf.2]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c*b,by rw [map_mul,mul_assoc,hb]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c*a,by rw [map_mul,mul_assoc,← he]⟩

/-- The monogenic trace dual tests the conductor by multiplying through by
the derivative. The normalization is a module over the plane order. -/
private theorem cubicConductorDual (M : CurveModel) (t y : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : y ∈ parameterRing t)
    (hgen : Algebra.adjoin (IntermediateField.adjoin Qbar {t}) {y} = ⊤) :
    letI := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
    let A := Algebra.adjoin (Polynomial Qbar) {y}
    let h := Polynomial.aeval y (Polynomial.derivative (minpoly (IntermediateField.adjoin Qbar {t}) y))
    h ≠ 0 ∧ ∀ z : M.K, (∀ b ∈ parameterRing t, z*b ∈ A) ↔ z/h ∈ parameterDual t := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  intro A h
  let E := IntermediateField.adjoin Qbar {t}
  let _ := paramAlgebra t
  have := paramFraction t ht
  have : IsScalarTower (Polynomial Qbar) E M.K :=
    IsScalarTower.of_algebraMap_eq fun p => (paramAlgebra_eval t p).symm
  have he : h = Polynomial.aeval y (Polynomial.derivative (minpoly (Polynomial Qbar) y)) := by
    change Polynomial.aeval y (Polynomial.derivative (minpoly E y)) = _
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' E (show IsIntegral (Polynomial Qbar) y from hy),
      Polynomial.derivative_map,Polynomial.aeval_map_algebraMap]
  have hd := parameterOrderTrace_iff t ht hf y hy hgen
  rw [← he] at hd
  have hle : A ≤ parameterRing t := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hy)
  refine ⟨hd.1,fun z => ⟨?_,?_⟩⟩
  · intro hz b
    have hh : h*(z/h*b.val) ∈ A := by
      rw [← mul_assoc,mul_div_cancel₀ _ hd.1]
      exact hz _ b.property
    simpa only [mul_one] using (hd.2 _).mpr hh 1 A.one_mem
  · intro hz b hb
    have hh : h*(z/h*b) ∈ A := (hd.2 _).mp fun c hc => by
      rw [mul_assoc]
      exact hz ⟨b*c,mul_mem hb (hle hc)⟩
    rwa [← mul_assoc,mul_div_cancel₀ _ hd.1] at hh

/-- The regular frame identifies the conductor on a parameter chart with
the principal ideal generated by the product of its coefficient and the different. -/
private theorem cubicConductor (M : CurveModel) (t y w : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : y ∈ parameterRing t)
    (hgen : Algebra.adjoin (IntermediateField.adjoin Qbar {t}) {y} = ⊤)
    (hframe : ∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w) :
    letI := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
    let A := Algebra.adjoin (Polynomial Qbar) {y}
    let h := Polynomial.aeval y (Polynomial.derivative (minpoly (IntermediateField.adjoin Qbar {t}) y))
    ∀ z : M.K, (∀ b ∈ parameterRing t, z*b ∈ A) ↔ z/(w*h) ∈ parameterRing t := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  intro A h z
  obtain ⟨e,he⟩ := parameterDifferentialEquiv t ht hf
  have hw : w ≠ 0 := (hframe (Classical.arbitrary M.X)).1
  rw [(cubicConductorDual M t y ht hf hy hgen).2,← parameterRegular_iff M t ht hf,
    ← parameterOpen_sections M,← pencilRing,pencilRing_iff]
  have H (p : M.X) :
      (z/h) • KaehlerDifferential.D Qbar M.K t ∈ M.regularAt p ↔
        IsLocalization.IsInteger (M.X.presheaf.stalk p) (z/(w*h)) := by
    rw [(hframe p).2]
    constructor
    · rintro ⟨a,ha⟩
      rw [← he,← he] at ha
      exact ⟨a,by rw [div_mul_eq_div_div_swap,e.injective ha,mul_div_cancel_right₀ _ hw]⟩
    · rintro ⟨a,ha⟩
      refine ⟨a,?_⟩
      rw [ha,div_mul_eq_div_div_swap,div_mul_cancel₀ _ hw]
  exact ⟨fun g p hp => (H p).mp (g ⟨p,hp⟩),fun g p => (H _).mpr (g _ p.property)⟩

/-- Coefficient automorphisms preserving the coordinates carry both the plane
order and its integral closure into themselves. -/
private theorem cubicOrderMap (M : CurveModel) (t y : M.K)
    (τ : M.K ≃+* M.K) (γ : Qbar ≃ₐ[ℚ] Qbar)
    (hc : ∀ c, τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c))
    (ht : τ t = t) (hy : τ y = y) :
    letI := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
    let A := Algebra.adjoin (Polynomial Qbar) {y}
    (∀ z ∈ A, τ z ∈ A) ∧ (∀ z ∈ parameterRing t, τ z ∈ parameterRing t) := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  intro A
  let g := Polynomial.mapRingHom γ.toRingHom
  have he : (algebraMap (Polynomial Qbar) M.K).comp g =
      τ.toRingHom.comp (algebraMap (Polynomial Qbar) M.K) := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.aeval t ((Polynomial.C c).map γ.toRingHom) =
        τ (Polynomial.aeval (R := Qbar) t (Polynomial.C c))
      rw [Polynomial.map_C,Polynomial.aeval_C,Polynomial.aeval_C,hc]
      rfl
    · change Polynomial.aeval t (Polynomial.X.map γ.toRingHom) =
        τ (Polynomial.aeval (R := Qbar) t Polynomial.X)
      rw [Polynomial.map_X,Polynomial.aeval_X,ht]
  refine ⟨?_,fun z hz => IsIntegral.map_of_comp_eq g τ.toRingHom he hz⟩
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.mp hz,hy]
    exact Algebra.subset_adjoin (Set.mem_singleton _)
  | algebraMap p =>
    have hh : τ (algebraMap (Polynomial Qbar) M.K p) =
        algebraMap (Polynomial Qbar) M.K (g p) := RingHom.congr_fun he.symm p
    rw [hh]
    exact A.algebraMap_mem _
  | add a b _ _ ha hb => rw [map_add]; exact A.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact A.mul_mem ha hb

/-- Transporting a generator of the conductor gives another element of the
same conductor, so their quotient is regular over the parameter line. -/
private theorem cubicConductorRatio (M : CurveModel) (t y w : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : y ∈ parameterRing t)
    (hgen : Algebra.adjoin (IntermediateField.adjoin Qbar {t}) {y} = ⊤)
    (hframe : ∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w)
    (τ : M.K ≃+* M.K) (γ : Qbar ≃ₐ[ℚ] Qbar)
    (hc : ∀ c, τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c))
    (hτ : τ t = t) (hτ' : τ y = y) :
    let h := Polynomial.aeval y (Polynomial.derivative (minpoly (IntermediateField.adjoin Qbar {t}) y))
    τ (w*h)/(w*h) ∈ parameterRing t := by
  intro h
  have he := cubicConductor M t y w ht hf hy hgen hframe
  have hw := (hframe (Classical.arbitrary M.X)).1
  have hh := (cubicConductorDual M t y ht hf hy hgen).1
  have hW : w*h ≠ 0 := mul_ne_zero hw hh
  have hmem := (he (w*h)).mpr (by rw [div_self hW]; exact one_mem _)
  have h₁ := (cubicOrderMap M t y τ γ hc hτ hτ').1
  have h₂ := (cubicOrderMap M t y τ.symm γ.symm (by
    intro c; rw [RingEquiv.symm_apply_eq,hc,γ.apply_symm_apply])
    (τ.symm_apply_eq.mpr hτ.symm) (τ.symm_apply_eq.mpr hτ'.symm)).2
  apply (he _).mp
  intro b hb
  have hu := h₁ _ (hmem _ (h₂ _ hb))
  rwa [map_mul,τ.apply_symm_apply] at hu

/-- On the reciprocal chart the horizontal differential contributes −t² and
the different contributes a power of 1/t. Both factors are fixed by conjugation. -/
private theorem cubicAdjointScalar (M : CurveModel) (hg : M.genus = 1) (t y w : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : y ∈ parameterRing t) (hy' : t⁻¹*y ∈ parameterRing t⁻¹)
    (hgen : Algebra.adjoin (IntermediateField.adjoin Qbar {t}) {y} = ⊤)
    (hframe : ∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w)
    (τ : M.K ≃+* M.K) (γ : Qbar ≃ₐ[ℚ] Qbar)
    (hc : ∀ c, τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c))
    (hτ : τ t = t) (hτ' : τ y = y) :
    let h := Polynomial.aeval y (Polynomial.derivative (minpoly (IntermediateField.adjoin Qbar {t}) y))
    ∃ c : Qbar, c ≠ 0 ∧ τ (w*h) = algebraMap Qbar M.K c * (w*h) := by
  intro h
  let E := IntermediateField.adjoin Qbar {t}
  let D := KaehlerDifferential.D Qbar M.K
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hw := (hframe (Classical.arbitrary M.X)).1
  have hh := (cubicConductorDual M t y ht hf hy hgen).1
  have hW : w*h ≠ 0 := mul_ne_zero hw hh
  obtain ⟨ht',hf'⟩ := parameterInv t ht hf
  obtain ⟨hgen',_,hscale⟩ := parameterScaledOrder t y ht hf hgen
  have hframe' (p : M.X) : SmaleB.Model.localGenerator M p (D t⁻¹) (-(t^2)*w) := by
    refine ⟨mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht₀)) hw,fun η => ?_⟩
    rw [(hframe p).2]
    apply exists_congr
    intro a
    rw [Derivation.leibniz_inv,smul_smul]
    field_simp
    rfl
  have h₀ := cubicConductorRatio M t y w ht hf hy hgen hframe τ γ hc hτ hτ'
  have h₁ := cubicConductorRatio M t⁻¹ (t⁻¹*y) _ ht' hf' hy' hgen' hframe' τ γ hc
    (by rw [map_inv₀,hτ]) (by rw [map_mul,map_inv₀,hτ,hτ'])
  rw [hscale] at h₁
  let u := -(t^2)*t⁻¹^(minpolyDiv E y).natDegree
  have hu : u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ht₀))
    (pow_ne_zero _ (inv_ne_zero ht₀))
  have he : τ u = u := by unfold u; rw [map_mul,map_neg,map_pow,map_pow,map_inv₀,hτ]
  change τ (-(t^2)*w*(t⁻¹^(minpolyDiv E y).natDegree*h)) /
    (-(t^2)*w*(t⁻¹^(minpolyDiv E y).natDegree*h)) ∈ parameterRing t⁻¹ at h₁
  rw [mul_mul_mul_comm (-(t^2)) w, map_mul, he, mul_div_mul_left _ _ hu] at h₁
  obtain ⟨c,hc'⟩ := pencilConstant M (by omega) t (τ (w*h)/(w*h))
    ((parameterOpen_sections _ _ _).mpr h₀) ((parameterOpen_sections _ _ _).mpr h₁)
  refine ⟨c,fun hzero => ?_,by rw [hc',div_mul_cancel₀ _ hW]⟩
  have hn := div_ne_zero ((map_ne_zero_iff τ τ.injective).mpr hW) hW
  exact hn (by rw [← hc',hzero,map_zero])

/-- The trace degree bound also certifies regularity on both charts.
Clearing on the overlap gives the affine trace functional on every section. -/
private theorem cubicTraceFrame (M : CurveModel) (hg : M.genus = 1)
    (t w : M.K) (ht : Transcendental Qbar t)
    (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K) (hw : w ≠ 0)
    (htrace : ∀ (a : M.K) (m : ℕ), a ∈ parameterRing t →
      t⁻¹^m*a ∈ parameterRing t⁻¹ →
      ∃ P : Polynomial Qbar, Polynomial.aeval t P = parameterTrace t (w*a) ∧
        (P ≠ 0 → P.natDegree + 2 ≤ m)) :
    ∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  obtain ⟨ht',hf'⟩ := parameterInv t ht hf
  have hw₀ : w ∈ parameterDual t := by
    intro a
    have h := (parameterOpen_sections M t _).mpr a.property
    have := infOpenNonempty M.X (parameterOpen M t⁻¹) (parameterOpen M t⁻¹⁻¹)
    obtain ⟨n,hn⟩ := (parameterOverlap_iff M t⁻¹ ht' hf' a.val).mp
      (regularImage_anti M.X M.π (inf_le_right.trans (by rw [inv_inv])) h)
    obtain ⟨P,hP,_⟩ := htrace a.val n a.property hn
    exact ⟨P,hP⟩
  obtain ⟨e,he⟩ := parameterTraceEquiv t ht hf
  let ω : parameterDual t := ⟨w,hw₀⟩
  have hw₁ : -(t^2)*w ∈ parameterDual t⁻¹ := by
    rw [← parameterInfinity_iff M t ht hf w (e ω) (he ω),parameterRows_iff]
    intro a n ha
    obtain ⟨P,hP,hd⟩ := htrace a.val (n+1) a.property ((parameterOpen_sections M t⁻¹ _).mp ha)
    have heq : e ω a = P := transcendental_iff_injective.mp ht ((he ω a).trans hP.symm)
    rw [heq]
    by_cases h : P = 0
    · rw [h,Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hd h; omega)
  obtain ⟨L,hL⟩ := parameterDifferentialEquiv t ht hf
  have hδ : KaehlerDifferential.D Qbar M.K t ≠ 0 := by
    simpa only [hL,one_smul] using (map_ne_zero_iff L L.injective).mpr one_ne_zero
  apply cubicCanonicalFrame M hg _ hδ w hw
  rw [regularForms_eq_affine,parameterGlobal_iff M t ht hf]
  exact ⟨hw₀,hw₁⟩

/-- Retain the differential in the trace construction. Its coefficient times
the derivative is the very same multiplier for all three pole bounds. -/
private theorem cubicFramedAdjoints (M : CurveModel) (hg : M.genus = 1) (t : M.K)
    (ht : Transcendental Qbar t) (pb : PowerBasis (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : pb.gen ∈ parameterRing t) (hy' : t⁻¹*pb.gen ∈ parameterRing t⁻¹)
    (q : M.X) (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (hq : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t) :
    let h := Polynomial.aeval pb.gen (Polynomial.derivative
      (minpoly (IntermediateField.adjoin Qbar {t}) pb.gen))
    ∃ w : M.K, (∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w) ∧
      ∀ (z : M.K) (n : ℕ),
      (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z) →
      IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z) →
      ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ pb.dim - 3 + n ∧
        aeval ![t,pb.gen] H = w*h*z := by
  intro h
  let E := IntermediateField.adjoin Qbar {t}
  let D := minpolyDiv E pb.gen
  have hf : Module.Finite E M.K := pb.finite
  have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
  have hne : h ≠ 0 := Polynomial.Separable.aeval_derivative_ne_zero
    (Algebra.IsSeparable.isSeparable E pb.gen) (minpoly.aeval _ _)
  obtain ⟨w,hw,htrace⟩ := adjointTraceDegree M hg t ht hf
  obtain ⟨ht',_⟩ := parameterInv t ht hf
  obtain ⟨_,hscale,_⟩ := parameterScaledOrder t pb.gen ht hf pb.adjoin_gen_eq_top
  have hdeg : D.natDegree+1 = pb.dim := (natDegree_minpolyDiv_succ pb.isIntegral_gen).trans
    pb.natDegree_minpoly
  refine ⟨w,cubicTraceFrame M hg t w ht hf hw htrace,fun z n hoff hz => ?_⟩
  obtain ⟨hz₀,hz₁⟩ := poleOnProjectionCharts M t q π hm hq z n hoff hz
  have hp (j : Fin pb.dim) : ∃ P : Polynomial Qbar,
      Polynomial.aeval t P = parameterTrace t (w*z*D.coeff j.val) ∧
        (P ≠ 0 → P.natDegree+j.val ≤ pb.dim-3+n) := by
    have ha := dividedCoefficients M t pb.gen ht hy j.val
    have hb := dividedCoefficients M t⁻¹ _ ht' hy' j.val
    rw [hscale, Polynomial.coeff_scaleRoots] at hb
    have hfinite : z * D.coeff j.val ∈ parameterRing t := mul_mem hz₀ ha
    have hinf : t⁻¹^(n+(D.natDegree-j.val)) * (z * D.coeff j.val) ∈ parameterRing t⁻¹ := by
      rw [pow_add, mul_mul_mul_comm, mul_comm (t⁻¹ ^ (D.natDegree-j.val))]
      exact mul_mem hz₁ hb
    obtain ⟨P,hP,hd⟩ := htrace _ _ hfinite hinf
    refine ⟨P, by rw [mul_assoc w]; exact hP, fun hP' => ?_⟩
    have := hd hP'
    omega
  choose P hP hd using hp
  obtain ⟨H,hH,he⟩ := planeTraceRows M t pb.gen P hd
  refine ⟨H,hH,he.trans ?_⟩
  have hs := pb.basis.sum_repr (w*z*h)
  rw [mul_right_comm w h z, ← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hP, powerBasis_trace_coordinates pb (w*z) h hne rfl j, pb.coe_basis, Algebra.smul_def]
  rfl

/-- Lifting the constant section and squaring it gives a common cubic
denominator in the original coordinates for every pole bound at most three. -/
private theorem cubicPlaneLift (M : CurveModel) (r s W : M.K) (j d : ℕ) (hd : 3 ≤ d)
    (q : M.X) (π : M.X.presheaf.stalk q)
    (hrow : ∀ (z : M.K) (n : ℕ),
      (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z) →
      IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z) →
      ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ d-3+n ∧ aeval ![r+j*s,s] H = W*z)
    (z : M.K) (n : ℕ) (hn : n ≤ 3)
    (hoff : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) z)
    (hzn : IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ n*z)) :
    ∃ H : MvPolynomial (Fin 2) Qbar, H.totalDegree ≤ 3*(d-2) ∧ aeval ![r,s] H = W^3*z := by
  let t := r+j*s
  obtain ⟨A,hA,eA⟩ := hrow 1 0 (fun _ _ => IsLocalization.isInteger_one) (by
    rw [pow_zero,one_mul]; exact IsLocalization.isInteger_one)
  obtain ⟨B,hB,eB⟩ := hrow z n hoff hzn
  let H := A^2*B
  let X' : MvPolynomial (Fin 2) Qbar := X 0 + C (j : Qbar)*X 1
  let g := eval₂Hom C ![X',X 1]
  refine ⟨g H,?_,?_⟩
  · have hx : X'.totalDegree ≤ 1 := (totalDegree_add _ _).trans
      (max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])))
    have hH := (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_pow A 2) hB)
    exact (planeSubstitutionDegree (RingHom.id Qbar) H X' (X 1) hx (by simp)).trans
      (hH.trans (by omega))
  · have heq : (aeval (R := Qbar) ![r,s]).toRingHom.comp g =
        (aeval (R := Qbar) ![t,s]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [g]
      · intro l; fin_cases l <;> simp [g,X',t]
    refine (RingHom.congr_fun heq H).trans ?_
    change aeval ![r+j*s,s] (A^2*B) = _
    rw [map_mul,map_pow,eA,eB]
    ring

/-- The same branch label works for every pole bound and every plane
numerator. Conjugation scales the quotient by a constant cube. -/
private theorem cubicStableSections {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (hg : M.genus = 1) (r s : M.K) (hr : Transcendental Qbar r)
    (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (q : M.X) (π : M.X.presheaf.stalk q)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (j : ℕ) (hqt : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) (r+j*s))
    (ht : Transcendental Qbar (r+j*s))
    (hfin : Module.Finite (IntermediateField.adjoin Qbar {r+j*s}) M.K)
    (hd : Module.finrank (IntermediateField.adjoin Qbar {r+j*s}) M.K ≤ f.totalDegree)
    (hy : s ∈ parameterRing (r+j*s)) (hy' : (r+j*s)⁻¹*s ∈ parameterRing (r+j*s)⁻¹)
    (hgen : Algebra.adjoin (IntermediateField.adjoin Qbar {r+j*s}) {s} = ⊤)
    (w : M.K) (hframe : ∀ p,
      SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K (r+j*s)) w) :
    let W := w * Polynomial.aeval s (Polynomial.derivative
      (minpoly (IntermediateField.adjoin Qbar {r+j*s}) s))
    let z := fun H : MvPolynomial (Fin 2) Qbar => aeval ![r,s] H / W^3
    let L := fun (i : ℕ) (a : M.K) =>
      (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) a) ∧
      IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ i*a)
    ∃ lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin f.totalDegree, ∀ α β, lab α = lab β →
      ∀ i H, L i (z H) → L i (z (MvPolynomial.map (α.trans β.symm).toRingHom H)) := by
  intro W z L
  choose ρ hr' hs' hc using cubicChartAction hi M r s hr hrs hf
  have ht' (α) : ρ α (r+j*s) = r+j*s := by rw [map_add,map_mul,map_natCast,hr',hs']
  obtain ⟨lab,hlab⟩ := cubicBranchLabels M q _ ht hfin _ hd hqt ρ ht' hc
  refine ⟨lab,fun α β he i H hH => ?_⟩
  let τ := (ρ α).trans (ρ β).symm
  let γ := α.trans β.symm
  have hγ (c : Qbar) : τ (algebraMap Qbar M.K c) = algebraMap Qbar M.K (γ c) := by
    change (ρ β).symm (ρ α _) = _
    rw [RingEquiv.symm_apply_eq,hc,hc,AlgEquiv.trans_apply,β.apply_symm_apply]
  have hτr : τ r = r := by
    rw [RingEquiv.trans_apply,hr',RingEquiv.symm_apply_eq,hr']
  have hτs : τ s = s := by
    rw [RingEquiv.trans_apply,hs',RingEquiv.symm_apply_eq,hs']
  obtain ⟨c,hc₀,hW⟩ := cubicAdjointScalar M hg _ _ _ ht hfin hy hy' hgen hframe τ γ hγ
    (by rw [map_add,map_mul,map_natCast,hτr,hτs]) hτs
  have hτH : τ (aeval ![r,s] H) = aeval ![r,s] (MvPolynomial.map γ.toRingHom H) := by
    change τ.toRingHom (eval₂Hom _ _ _) = eval₂Hom _ _ _
    rw [map_eval₂Hom,eval₂Hom_map_hom]
    exact eval₂Hom_congr (RingHom.ext hγ) (funext fun k => by fin_cases k; exact hτr; exact hτs) rfl
  have heq : z (MvPolynomial.map γ.toRingHom H) = algebraMap Qbar M.K (c^3) * τ (z H) := by
    change τ W = _ * W at hW
    unfold z
    rw [map_div₀,hτH,map_pow τ,hW,mul_pow (algebraMap Qbar M.K c) W,map_pow,
      div_mul_eq_div_div_swap _ ((algebraMap Qbar M.K c)^3)]
    exact (mul_div_cancel₀ _ (pow_ne_zero _ ((map_ne_zero_iff _
      (algebraMap Qbar M.K).injective).mpr hc₀))).symm
  have hreg (x : M.X) :
      IsLocalization.IsInteger (M.X.presheaf.stalk x) (algebraMap Qbar M.K (c^3)) := by
    let _ := stalkConstants M x
    have := stalkConstants_tower M x
    exact ⟨_,(IsScalarTower.algebraMap_apply Qbar (M.X.presheaf.stalk x) M.K _).symm⟩
  obtain ⟨h₁,h₂⟩ := cubicPoleStable M q π hm τ γ hγ (hlab α β he) (z H) i hH.1 hH.2
  rw [heq]
  refine ⟨fun x hx => IsLocalization.isInteger_mul (hreg x) (h₁ x hx),?_⟩
  rw [mul_left_comm]
  exact IsLocalization.isInteger_mul (hreg q) h₂

/-- Index the triangle of original monomials without repetitions, with a
quadratic column count. -/
private theorem cubicColumns (m : ℕ) :
    ∃ (n : ℕ) (E : Fin n → Fin 2 →₀ ℕ), n ≤ (m+1)^2 ∧ Function.Injective E ∧
      ∀ a, a ∈ Set.range E ↔ a 0 + a 1 ≤ m := by
  classical
  let T := ((Finset.range (m+1)) ×ˢ (Finset.range (m+1))).filter fun ij => ij.1 + ij.2 ≤ m
  let S := T.image fun ij => exponent ij.1 ij.2
  let e := (Fintype.equivFin S).symm
  refine ⟨_,fun i => (e i).val,?_,fun i j he => e.injective (Subtype.ext he),fun a => ?_⟩
  · rw [Fintype.card_coe,sq]
    exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
      (by rw [Finset.card_product,Finset.card_range]))
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨⟨u,v⟩,hu,h⟩ := Finset.mem_image.mp (e i).property
    change (e i).val 0 + (e i).val 1 ≤ m
    rw [← h]
    simpa [exponent] using (Finset.mem_filter.mp hu).2
  · intro ha
    have h : a ∈ S := Finset.mem_image.mpr ⟨(a 0,a 1),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp; omega),
        Finset.mem_range.mpr (by dsimp; omega)⟩,ha⟩,by
      ext i; fin_cases i <;> simp [exponent]⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨a,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩

/-- A coefficient vector is exactly a bounded-degree plane form. This
identification commutes with the coefficient action used on the matrix kernel. -/
private theorem cubicColumnForms {m n : ℕ} (E : Fin n → Fin 2 →₀ ℕ)
    (hi : Function.Injective E) (he : ∀ a, a ∈ Set.range E ↔ a 0 + a 1 ≤ m) :
    let H := fun x : Fin n → Qbar => ∑ i, monomial (E i) (x i)
    (∀ x, (H x).totalDegree ≤ m ∧ ∀ a, (H x).coeff a = 0 ∨ ∃ i, (H x).coeff a = x i) ∧
    (∀ F : MvPolynomial (Fin 2) Qbar, F.totalDegree ≤ m → ∃ x, H x = F) ∧
    ∀ (α β : Qbar ≃ₐ[ℚ] Qbar) x,
      H (β.symm ∘ α ∘ x) = MvPolynomial.map (α.trans β.symm).toRingHom (H x) := by
  classical
  intro H
  have hf (x : Fin n → Qbar) (i) : (H x).coeff (E i) = x i := by
    simp [H,coeff_monomial,hi.eq_iff]
  have hz (x : Fin n → Qbar) (a) (ha : a ∉ Set.range E) : (H x).coeff a = 0 := by
    unfold H
    rw [coeff_sum]
    exact Finset.sum_eq_zero (fun i _ => by rw [coeff_monomial,ite_eq_right (fun e => ha ⟨i,e⟩)])
  refine ⟨fun x => ⟨?_,fun a => ?_⟩,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    by_cases h : x i = 0
    · simp [h]
    rw [totalDegree_monomial _ h,Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl),
      Fin.sum_univ_two]
    exact (he _).mp ⟨i,rfl⟩
  · by_cases h : a ∈ Set.range E
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨i,hf x i⟩
    · exact .inl (hz _ _ h)
  · intro F hF
    refine ⟨fun i => F.coeff (E i),?_⟩
    ext a
    by_cases h : a ∈ Set.range E
    · obtain ⟨i,rfl⟩ := h
      exact hf _ _
    rw [hz _ _ h,eq_comm]
    by_contra ha
    apply h
    rw [he]
    have hl := (le_totalDegree (mem_support_iff.mpr ha)).trans hF
    rwa [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl),Fin.sum_univ_two] at hl
  · intro α β x
    unfold H
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_monomial]
    rfl

/-- The kernel of the leading coefficient at q is cut out by the maximal
ideal. For pole bound zero this discards forms vanishing at the generic point. -/
private theorem cubicLowerSpace (M : CurveModel) (r s W : M.K) (q : M.X)
    (π : M.X.presheaf.stalk q) (i : ℕ) {n : ℕ} (E : Fin n → Fin 2 →₀ ℕ) :
    let H := fun x : Fin n → Qbar => ∑ j, monomial (E j) (x j)
    let v := fun x => algebraMap _ M.K π ^ i * (aeval ![r,s] (H x) / W^3)
    ∃ U : Submodule Qbar (Fin n → Qbar), ∀ x, IsLocalization.IsInteger (M.X.presheaf.stalk q)
      (v x) → (x ∉ U ↔ ∃ a : M.X.presheaf.stalk q, IsUnit a ∧ v x = algebraMap _ M.K a) := by
  intro H v
  let T := M.X.presheaf.stalk q
  let m := IsLocalRing.maximalIdeal T
  let ι := algebraMap T M.K
  let _ := stalkConstants M q
  have := stalkConstants_tower M q
  have hadd (x y) : v (x+y) = v x + v y := by
    simp only [v,H,Pi.add_apply,map_add,Finset.sum_add_distrib,add_div,mul_add]
  have hsmul (c : Qbar) (x) : v (c • x) = ι (algebraMap Qbar T c) * v x := by
    simp only [v,H,Pi.smul_apply,map_smul,← Finset.smul_sum]
    rw [Algebra.smul_def]
    unfold ι
    rw [← IsScalarTower.algebraMap_apply]
    ring
  let U : Submodule Qbar (Fin n → Qbar) := {
    carrier := {x | ∃ a ∈ m, v x = ι a}
    zero_mem' := ⟨0,m.zero_mem,by simp [v,H]⟩
    add_mem' := by
      rintro x y ⟨a,ha,ea⟩ ⟨b,hb,eb⟩
      exact ⟨a+b,m.add_mem ha hb,by rw [hadd,ea,eb,map_add]⟩
    smul_mem' := by
      rintro c x ⟨a,ha,ea⟩
      exact ⟨_,m.mul_mem_left (algebraMap Qbar T c) ha,by rw [hsmul,ea,map_mul]⟩ }
  refine ⟨U,?_⟩
  rintro x ⟨a,ha⟩
  constructor
  · intro hx
    exact ⟨a,Classical.byContradiction fun h => hx ⟨a,h,ha.symm⟩,ha.symm⟩
  · rintro ⟨b,hb,eb⟩ ⟨c,hc,ec⟩
    have he := IsFractionRing.injective T M.K (eb.symm.trans ec)
    exact (show ¬ IsUnit c from hc) (he ▸ hb)

/-- Dividing by an independently chosen degree-zero section rescales an
exact pole by a nonzero constant and preserves regularity everywhere else. -/
private theorem cubicDivideSection (M : CurveModel) (hg : M.genus = 1)
    (q : M.X) (π : M.X.presheaf.stalk q) (B A W : M.K) (i : ℕ)
    (hB : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) (B/W^3))
    (hBq : ∃ a : M.X.presheaf.stalk q, IsUnit a ∧
      algebraMap _ M.K π ^ 0 * (B/W^3) = algebraMap _ M.K a)
    (hA : ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) (A/W^3))
    (hAq : ∃ a : M.X.presheaf.stalk q, IsUnit a ∧
      algebraMap _ M.K π ^ i * (A/W^3) = algebraMap _ M.K a) :
    B ≠ 0 ∧ (∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) (A/B)) ∧
      ∃ a : M.X.presheaf.stalk q, IsUnit a ∧ algebraMap _ M.K π ^ i * (A/B) = algebraMap _ M.K a := by
  obtain ⟨b,⟨u,rfl⟩,eb⟩ := hBq
  rw [pow_zero,one_mul] at eb
  have hn : B/W^3 ≠ 0 := eb.symm ▸ (u.isUnit.map (algebraMap _ M.K)).ne_zero
  have hW : W ≠ 0 := by rintro rfl; simp at hn
  have hreg (x : M.X) : IsLocalization.IsInteger (M.X.presheaf.stalk x) (B/W^3) := by
    by_cases h : x = q
    · subst x
      exact ⟨_,eb.symm⟩
    · exact hB x h
  obtain ⟨c,hc⟩ := pencilConstant M (by omega) W (B/W^3)
    ((pencilRing_iff _ _ _).mpr fun x _ => hreg x) ((pencilRing_iff _ _ _).mpr fun x _ => hreg x)
  have he : A/B = A/W^3 / (B/W^3) := (div_div_div_cancel_right₀ (pow_ne_zero 3 hW) A B).symm
  rw [he]
  refine ⟨fun h => hn (by rw [h,zero_div]),fun x hx => ?_,?_⟩
  · let _ := stalkConstants M x
    have := stalkConstants_tower M x
    rw [div_eq_mul_inv,← hc,← map_inv₀]
    exact IsLocalization.isInteger_mul (hA x hx)
      ⟨_,(IsScalarTower.algebraMap_apply Qbar (M.X.presheaf.stalk x) M.K _).symm⟩
  · obtain ⟨a,ha,ea⟩ := hAq
    refine ⟨a*↑u⁻¹,ha.mul u⁻¹.isUnit,?_⟩
    rw [← mul_div_assoc,ea,eb,map_mul,map_units_inv,div_eq_mul_inv]

/-- Once the jet tests describe the pole space, the trace lift gives a
nontrivial kernel modulo the lower space. The normalized minor construction
then gives an exact-order section with the common orbit bound. -/
private theorem cubicSelectSection (f : Equation) (k : ℕ)
    (M : CurveModel) (r s W : M.K) (q : M.X) (π : M.X.presheaf.stalk q) (i : ℕ)
    (lab : (Qbar ≃ₐ[ℚ] Qbar) → Fin f.totalDegree)
    {n m : ℕ} (E : Fin n → Fin 2 →₀ ℕ) (hi : Function.Injective E)
    (he : ∀ a, a ∈ Set.range E ↔ a 0 + a 1 ≤ 3*(f.totalDegree-2))
    (A : Matrix (Fin m) (Fin n) Qbar) (hr : A.rank ≤ budget f k)
    (hA : ∀ i j, IsIntegral ℤ (A i j) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (A i j)‖ ≤ (2 : ℝ)^budget f k) :
    let z := fun H : MvPolynomial (Fin 2) Qbar => aeval ![r,s] H / W^3
    let reg := fun H => ∀ x : M.X, x ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk x) (z H)
    let v := fun H => algebraMap _ M.K π ^ i * z H
    let L := fun H => reg H ∧ IsLocalization.IsInteger (M.X.presheaf.stalk q) (v H)
    let P := fun H : MvPolynomial (Fin 2) Qbar => H.totalDegree ≤ 3*(f.totalDegree-2) ∧ reg H ∧
      ∃ a : M.X.presheaf.stalk q, IsUnit a ∧ v H = algebraMap _ M.K a
    (∀ x, x ∈ LinearMap.ker A.mulVecLin ↔ L (∑ j, monomial (E j) (x j))) →
    (∀ α β, lab α = lab β → ∀ H, L H → L (MvPolynomial.map (α.trans β.symm).toRingHom H)) →
    (∃ G, P G) →
    ∃ H, P H ∧
      (∀ a, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (H.coeff a*q) ∧
        ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
          ‖σ (H.coeff a*q)‖ ≤ (2 : ℝ)^budget f (k+k+1)) ∧
      ∀ α β, lab α = lab β → ∀ a, α (H.coeff a) = β (H.coeff a) := by
  intro z reg v L P hker hstab hG
  obtain ⟨hform,hsurj,hmap⟩ := cubicColumnForms E hi he
  obtain ⟨U,hU⟩ := cubicLowerSpace M r s W q π i E
  apply cubicKernelSection f k lab P
  refine ⟨m,n,A,U,hr,hA,fun α β h x hx => ?_,?_,fun x hx hu => ?_⟩
  · exact (hker _).mpr ((congrArg L (hmap α β x)).mpr (hstab α β h _ ((hker _).mp hx)))
  · obtain ⟨G,hdeg,hreg,a,ha,ea⟩ := hG
    obtain ⟨x,rfl⟩ := hsurj G hdeg
    have hh := (hker x).mpr ⟨hreg,⟨a,ea.symm⟩⟩
    exact fun h => (hU x ⟨a,ea.symm⟩).mpr ⟨a,ha,ea⟩ (h hh)
  · obtain ⟨hr,hv⟩ := (hker x).mp hx
    exact ⟨_,⟨(hform x).1,hr,(hU x hv).mp hu⟩,(hform x).2⟩

/-- A primitive branch embedding sends a generator of the maximal ideal to
the formal parameter times a unit. Reflection of integrality rules out order zero. -/
private theorem cubicUniformizerImage (M : CurveModel) (q : M.X)
    (π : M.X.presheaf.stalk q) (hπ : π ≠ 0)
    (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar)) :
    let ι := algebraMap (PowerSeries Qbar) (FractionRing (PowerSeries Qbar))
    (∀ x : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk q) x ↔ ∃ v, φ x = ι v) →
    (∃ a : M.X.presheaf.stalk q, ∃ v, φ (algebraMap _ M.K a) = ι v ∧ v.order = 1) →
    ∃ U : PowerSeries Qbar, IsUnit U ∧ φ (algebraMap _ M.K π) = ι (PowerSeries.X * U) := by
  intro ι h horder
  let T := M.X.presheaf.stalk q
  let R := PowerSeries Qbar
  have hi := IsFractionRing.injective T M.K
  have hj := IsFractionRing.injective R (FractionRing R)
  obtain ⟨v,hv⟩ := (h _).mp (show IsLocalization.IsInteger T (algebraMap T M.K π) from ⟨π,rfl⟩)
  have hn : ¬ IsUnit v := by
    rintro ⟨u,rfl⟩
    obtain ⟨b,hb⟩ := (h (algebraMap T M.K π)⁻¹).mpr
      ⟨↑u⁻¹,by rw [map_inv₀,hv,map_units_inv]⟩
    have hπu : IsUnit π := IsUnit.of_mul_eq_one b (hi (by
      rw [map_mul,hb,mul_inv_cancel₀ ((map_ne_zero_iff _ hi).mpr hπ),map_one]))
    exact (show ¬ IsUnit π from show π ∈ IsLocalRing.maximalIdeal T by
      rw [← hm]; exact Ideal.mem_span_singleton_self _) hπu
  rw [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at hn
  obtain ⟨U,hU⟩ := PowerSeries.X_dvd_iff.mpr hn
  refine ⟨U,?_,hv.trans (congrArg ι hU)⟩
  obtain ⟨a,y,ha,hy⟩ := horder
  have hna : a ∈ Ideal.span {π} := by
    rw [hm]
    rintro ⟨u,rfl⟩
    obtain ⟨b,hb⟩ := (h _).mp (show IsLocalization.IsInteger T
      (algebraMap T M.K ↑u⁻¹) from ⟨_,rfl⟩)
    have huy : IsUnit y := IsUnit.of_mul_eq_one b (hj (by
      rw [map_mul,← ha,← hb,← map_mul,← map_mul,u.mul_inv,map_one,map_one,map_one]))
    exact zero_ne_one ((PowerSeries.order_zero_of_isUnit huy).symm.trans hy)
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hna
  obtain ⟨z,hz⟩ := (h _).mp (show IsLocalization.IsInteger T (algebraMap T M.K b) from ⟨_,rfl⟩)
  have hey : y = PowerSeries.X * (U*z) := hj (by
    rw [← ha,map_mul,map_mul,hv,hz,hU,← map_mul,mul_assoc])
  have hne := (PowerSeries.order_eq_nat.mp
    (show y.order = ↑(1 : ℕ) by simpa using hy)).1
  rw [hey,show PowerSeries.coeff 1 (PowerSeries.X * (U*z)) = PowerSeries.coeff 0 (U*z) by
    simp,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul] at hne
  exact PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hne))

/-- For a fixed branch, clear the differential and the common adjoint
denominator. The inequality also covers an empty range and a zero numerator. -/
private theorem cubicClearedJet (d b l e i : ℕ) (hd : 3 ≤ d)
    (A U V H P : PowerSeries Qbar) (hU : IsUnit U) (hV : IsUnit V) (hH : IsUnit H) (hP : IsUnit P)
    (a w h p : FractionRing (PowerSeries Qbar)) (hw : w ≠ 0) (hh : h ≠ 0) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    let Z := (PowerSeries.X : R)
    ι A = a * ι (Z^l) ^ (3*(d-2)) →
    w * ι (Z^(b-1)*U) = ι V * ι (Z^l)^2 →
    ι (Z^e*H) = h * ι (Z^l)^(d-1) →
    p = ι (Z^i*P) →
    ((∃ v, ι v = p*(a/(w*h)^3)) ↔
      ∀ k, k + 3*(b-1) + i < 3*e + 3*l → PowerSeries.coeff k A = 0) := by
  intro R ι Z ha hw' hh' hp
  simp only [add_assoc]
  apply branchIntegral_iff A (U^3*P) (H^3*V^3) ((hU.pow _).mul hP) ((hH.pow _).mul (hV.pow _))
  have hnum : Z^(3*(b-1)+i) * (U^3 * P) = (Z^(b-1)*U)^3 * (Z^i*P) := by
    rw [pow_add,mul_comm 3 (b-1),pow_mul,mul_pow]; ring
  have hden : Z^(3*e+3*l) * (H^3 * V^3) = (Z^e*H)^3 * V^3 * (Z^l)^3 := by
    rw [pow_add,mul_comm 3 e,mul_comm 3 l,pow_mul,pow_mul,mul_pow]; ring
  rw [mul_assoc A,hnum,hden,map_mul,ha,map_mul,map_pow ι (Z^(b-1)*U),← hp,
    map_mul ι _ ((Z^l)^3),map_mul ι _ (V^3),
    map_pow ι (Z^e*H),hh',map_pow ι V,map_pow ι (Z^l)]
  have he : ι (Z^(b-1)*U) = ι V * ι (Z^l)^2 / w := (eq_div_iff hw).mpr
    ((mul_comm _ w).trans hw')
  rw [he]
  have hpow : ι (Z^l)^(3*(d-2)) * (ι (Z^l)^2)^3 =
      (ι (Z^l)^(d-1))^3 * ι (Z^l)^3 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,show 3*(d-2)+2*3 = (d-1)*3+3 by omega]
  rw [div_pow,mul_pow,mul_pow,mul_pow]
  field_simp
  linear_combination (a * p * ι V ^ 3) * hpow

/-- Homogenize each original monomial to the same degree, allowing a common
nonzero scale on the three homogeneous coordinates. -/
private theorem cubicJetNumerator (M : CurveModel) (r s : M.K)
    (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar)) (m n l : ℕ)
    (E : Fin n → Fin 2 →₀ ℕ) (hE : ∀ j, E j 0 + E j 1 ≤ m)
    (u y t c : PowerSeries Qbar) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    ι u = φ r * ι t → ι y = φ s * ι t → t = c * PowerSeries.X^l →
    ∃ slots : Fin n → Fin m → R, (∀ j k, slots j k ∈ [u,y,t]) ∧
      ∀ x : Fin n → Qbar, ∃ A : R,
        ι A = φ (aeval ![r,s] (∑ j, monomial (E j) (x j))) * ι c ^ m * ι (PowerSeries.X^l)^m ∧
        ∀ k, branchJet k slots ⬝ᵥ x = PowerSeries.coeff k A := by
  intro R ι hu hy ht
  have slot (j : Fin n) : ∃ f : Fin m → R, (∀ k, f k ∈ [u,y,t]) ∧
      ∏ k, f k = u ^ E j 0 * (y ^ E j 1 * t ^ (m-E j 0-E j 1)) := by
    let a := E j 0
    let b := E j 1
    have he : m = a + (b + (m-a-b)) := by have := hE j; unfold a b; omega
    let f := Fin.append (fun _ : Fin a => u)
      (Fin.append (fun _ : Fin b => y) (fun _ : Fin (m-a-b) => t))
    refine ⟨fun k => f (Fin.cast he k),?_,?_⟩
    · intro k
      change f (Fin.cast he k) ∈ [u,y,t]
      generalize Fin.cast he k = i
      unfold f
      induction i using Fin.addCases with
      | left i => simp
      | right i =>
        induction i using Fin.addCases with
        | left i => simp
        | right i => simp
    · refine (Fintype.prod_equiv (finCongr he) _ f (fun _ => rfl)).trans ?_
      unfold f
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left,Fin.append_right]
      rw [Fin.prod_univ_add]
      simp [a,b]
  choose p hp he using slot
  refine ⟨p,hp,fun x => ⟨∑ j, (∏ k, p j k) * PowerSeries.C (x j),?_,fun k => ?_⟩⟩
  · rw [map_sum,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hc : ι (PowerSeries.C (x j)) = algebraMap Qbar (FractionRing R) (x j) :=
      (IsScalarTower.algebraMap_apply Qbar R (FractionRing R) _).symm
    have hm : E j 0 + E j 1 + (m-E j 0-E j 1) = m := by have := hE j; omega
    rw [he,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,hu,hy,hc,aeval_monomial,
      Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,map_mul,φ.commutes,map_mul,map_pow,map_pow]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [mul_pow,mul_pow]
    have hh : ι t ^ E j 0 * ι t ^ E j 1 * ι t ^ (m-E j 0-E j 1) =
        ι c ^ m * ι (PowerSeries.X^l)^m := by
      rw [← pow_add,← pow_add,hm,ht,map_mul,mul_pow]
    rw [mul_assoc _ (ι c ^ m),← hh]
    ring
  · simp only [dotProduct,branchJet,map_sum]
    exact Finset.sum_congr rfl fun j _ => (PowerSeries.coeff_mul_C ..).symm

/-- The two pullback formulas express the order of the differential
coefficient without differentiating a meromorphic Laurent series. -/
private theorem cubicBranchFrame (M : CurveModel) (p : M.X) (t w : M.K)
    (hframe : SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w)
    (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar))
    (b l : ℕ) (hb : 1 ≤ b) (u : PowerSeries Qbar) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    let Z := (PowerSeries.X : R)
    ι u = φ t * ι (Z^l) →
    ((l = 0 ∧ ∃ c : Qbar, u = PowerSeries.C c + Z^b) ∨ (l = b ∧ u = 1)) →
    (∀ x : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk p) x ↔ ∃ v, φ x = ι v) →
    (∃ a : M.X.presheaf.stalk p, ∃ v, φ (algebraMap _ M.K a) = ι v ∧ v.order = 1) →
    ∃ U V : R, IsUnit U ∧ IsUnit V ∧ φ w * ι (Z^(b-1)*U) = ι V * ι (Z^l)^2 := by
  intro R ι Z hu hl h h₁
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := branchDifferentialPull M φ
  obtain ⟨U,hU,he⟩ := branchHorizontal M φ t b l hb u hu hl D hD
  obtain ⟨V,hV,hv⟩ := branchFrameImage M p φ (fun a => (h _).mp ⟨a,rfl⟩) _ w hframe D hD
  refine ⟨U,V,hU,hv h₁,?_⟩
  rw [he,← hV,map_smul,Algebra.smul_def,mul_assoc]
  rfl

/-- The rows on one primitive branch cut out exactly the stated local
condition. A common unit in all slots multiplies the test by a unit power. -/
private theorem cubicLocalJets (M : CurveModel) (p : M.X) (r s t w h g : M.K)
    (hframe : SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K t) w) (hh : h ≠ 0)
    (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar))
    (d n b l e i : ℕ) (hd : 3 ≤ d) (hb : 1 ≤ b)
    (E : Fin n → Fin 2 →₀ ℕ) (hE : ∀ j, E j 0 + E j 1 ≤ 3*(d-2))
    (u x₀ x₁ x₂ c : PowerSeries Qbar) (hc : IsUnit c) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    let Z := (PowerSeries.X : R)
    ι u = φ t * ι (Z^l) →
    ((l = 0 ∧ ∃ a : Qbar, u = PowerSeries.C a + Z^b) ∨ (l = b ∧ u = 1)) →
    (∀ x : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk p) x ↔ ∃ v, φ x = ι v) →
    (∃ a : M.X.presheaf.stalk p, ∃ v, φ (algebraMap _ M.K a) = ι v ∧ v.order = 1) →
    (∃ H : R, IsUnit H ∧ ι (Z^e*H) = φ h * ι (Z^l)^(d-1)) →
    (∃ P : R, IsUnit P ∧ φ g = ι (Z^i*P)) →
    ι x₀ = φ r * ι x₂ → ι x₁ = φ s * ι x₂ → x₂ = c * Z^l →
    ∃ slots : Fin n → Fin (3*(d-2)) → R, (∀ j k, slots j k ∈ [x₀,x₁,x₂]) ∧
      ∀ x : Fin n → Qbar, (∀ k, k + 3*(b-1) + i < 3*e + 3*l → branchJet k slots ⬝ᵥ x = 0) ↔
        IsLocalization.IsInteger (M.X.presheaf.stalk p)
          (g * (aeval ![r,s] (∑ j, monomial (E j) (x j)) / (w*h)^3)) := by
  intro R ι Z hu hl hm h₁ he hg h₀ h₁' h₂
  obtain ⟨U,V,hU,hV,hf⟩ := cubicBranchFrame M p t w hframe φ b l hb u hu hl hm h₁
  obtain ⟨H,hH,eh⟩ := he
  obtain ⟨P,hP,ep⟩ := hg
  obtain ⟨slots,hs,hs'⟩ := cubicJetNumerator M r s φ _ _ l E hE x₀ x₁ x₂ c h₀ h₁' h₂
  refine ⟨slots,hs,fun x => ?_⟩
  obtain ⟨A,hA,ha⟩ := hs' x
  simp only [ha]
  rw [← cubicClearedJet d b l e i hd A U V H P hU hV hH hP _ _ _ _
    ((map_ne_zero_iff φ φ.injective).mpr hframe.1)
    ((map_ne_zero_iff φ φ.injective).mpr hh) hA hf eh ep,hm,map_mul,map_div₀,map_pow φ,map_mul φ]
  let a := φ (aeval ![r,s] (∑ j, monomial (E j) (x j)))
  let z := φ g * (a/(φ w*φ h)^3)
  let m := 3*(d-2)
  have heq : φ g * (a * ι c^m / (φ w * φ h)^3) = z * ι (c^m) := by
    unfold z; rw [map_pow]; ring
  rw [heq]
  obtain ⟨v,hv⟩ := hc.pow m
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a*↑v⁻¹,?_⟩
    change z = ι _
    rw [map_mul,ha,← hv,mul_assoc,← map_mul,v.mul_inv,map_one,mul_one]
  · rintro ⟨a,ha⟩
    exact ⟨a*c^m,by rw [map_mul,← ha]⟩

/-- At each closed branch use the finite parameter t − c or the reciprocal
parameter, retaining integrality reflection and a germ of order one. -/
private theorem cubicPrimitiveBranch (M : CurveModel) (p : M.X)
    (hn : ∃ a : M.X.presheaf.stalk p, a ≠ 0 ∧ ¬ IsUnit a) (t s : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (hy : s ∈ parameterRing t) (hy' : t⁻¹*s ∈ parameterRing t⁻¹) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    let Z := (PowerSeries.X : R)
    ∃ (φ : M.K →ₐ[Qbar] FractionRing R) (b l : ℕ) (u y : R),
      1 ≤ b ∧ b ≤ Module.finrank (IntermediateField.adjoin Qbar {t}) M.K ∧
      ((l = 0 ∧ ∃ a : Qbar, u = PowerSeries.C a + Z^b) ∨ (l = b ∧ u = 1)) ∧
      ι u = φ t * ι (Z^l) ∧ ι y = φ s * ι (Z^l) ∧
      (∀ x : M.K, IsLocalization.IsInteger (M.X.presheaf.stalk p) x ↔ ∃ v, φ x = ι v) ∧
      ∃ a : M.X.presheaf.stalk p, ∃ v, φ (algebraMap _ M.K a) = ι v ∧ v.order = 1 := by
  intro R ι Z
  let T := M.X.presheaf.stalk p
  let _ := stalkConstants M p
  have := stalkConstants_tower M p
  have := curveStalkValuation M p
  have ht₀ : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  by_cases hp : p ∈ parameterOpen M t
  · have hs := (pencilRing_iff M t s).mp ((parameterOpen_sections _ _ _).mpr hy) p hp
    obtain ⟨a,ha⟩ := hp
    obtain ⟨c,hc⟩ := closedPointScalar M p (stalkJetCriterion M p hn).1 a
    let v := t - algebraMap Qbar M.K c
    have hv : IntermediateField.adjoin Qbar {v} = IntermediateField.adjoin Qbar {t} := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
      · exact (IntermediateField.adjoin Qbar {t}).sub_mem
          (IntermediateField.mem_adjoin_simple_self _ _) ((IntermediateField.adjoin Qbar {t}).algebraMap_mem c)
      · simpa [v] using (IntermediateField.adjoin Qbar {v}).add_mem
          (IntermediateField.mem_adjoin_simple_self Qbar v)
          ((IntermediateField.adjoin Qbar {v}).algebraMap_mem c)
    have : Module.Finite (IntermediateField.adjoin Qbar {v}) M.K := by rw [hv]; exact hf
    have he : algebraMap T M.K (a - algebraMap Qbar T c) = v := by
      rw [map_sub,← IsScalarTower.algebraMap_apply,ha]
    have hz : a - algebraMap Qbar T c ≠ 0 := by
      intro e
      rw [e,map_zero] at he
      exact ht ((sub_eq_zero.mp he.symm).symm ▸ isAlgebraic_algebraMap c)
    obtain ⟨φ,b,hb,hbd,hφ,hm,hπ⟩ := branchStalkEmbedding M p v ⟨_,hz,hc,he⟩
    obtain ⟨y,ey⟩ := (hm _).mp hs
    rw [hv] at hbd
    refine ⟨φ,b,0,PowerSeries.C c + Z^b,y,hb,hbd,.inl ⟨rfl,c,rfl⟩,?_,?_,hm,hπ⟩
    · rw [show t = algebraMap Qbar M.K c + v from (add_sub_cancel _ _).symm,
        map_add,map_add,φ.commutes,hφ,pow_zero,map_one,mul_one,
        IsScalarTower.algebraMap_apply Qbar R (FractionRing R)]
      rfl
    · rw [pow_zero,map_one,mul_one,ey]
  · have hp' : p ∈ parameterOpen M t⁻¹ :=
      (ValuationRing.isInteger_or_isInteger T t).resolve_left hp
    have hs := (pencilRing_iff M t⁻¹ _).mp ((parameterOpen_sections _ _ _).mpr hy') p hp'
    obtain ⟨a,ha⟩ := hp'
    have hv : IntermediateField.adjoin Qbar {t⁻¹} = IntermediateField.adjoin Qbar {t} := by
      apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
      · exact (IntermediateField.adjoin Qbar {t}).inv_mem (IntermediateField.mem_adjoin_simple_self _ _)
      · simpa using (IntermediateField.adjoin Qbar {t⁻¹}).inv_mem
          (IntermediateField.mem_adjoin_simple_self Qbar t⁻¹)
    have := (parameterInv t ht hf).2
    have hz : a ≠ 0 := fun h => inv_ne_zero ht₀ (by rw [← ha,h,map_zero])
    have hu : ¬ IsUnit a := by
      rintro ⟨v,rfl⟩
      exact hp ⟨↑v⁻¹,by rw [map_units_inv,ha,inv_inv]⟩
    obtain ⟨φ,b,hb,hbd,hφ,hm,hπ⟩ := branchStalkEmbedding M p t⁻¹ ⟨a,hz,hu,ha⟩
    obtain ⟨y,ey⟩ := (hm _).mp hs
    rw [hv] at hbd
    refine ⟨φ,b,b,1,y,hb,hbd,.inr ⟨rfl,rfl⟩,?_,?_,hm,hπ⟩
    · rw [← hφ,← map_mul,mul_inv_cancel₀ ht₀,map_one,map_one]
    · rw [← ey,map_mul,hφ,mul_comm]

/-- The resultant bound gives polynomially many input coefficients per
row and a single exponential bound on the number of convolution terms. -/
private theorem cubicJetBudget (f : Equation) (l n : ℕ) (hl : 16 ≤ l)
    (hn : n ≤ (3*(f.totalDegree-2)+1)^2) :
    let d := f.totalDegree
    let m := 3*(d-2)
    n ≤ budget f l ∧ m ≤ budget f l ∧
    ∀ k : ℕ, k < 3*((2*d-1)*d*d)+3*d →
      n*m*(k+1) ≤ budget f l ∧ ((k : ℝ)+1)^m ≤ (2 : ℝ)^budget f l := by
  intro d m
  let T := denseSize f+2
  have hT : 2 ≤ T := by unfold T; omega
  have hd : d ≤ T := by
    have := (Elimination.denseBounds f).1
    unfold d T
    omega
  have hm : m+1 ≤ T^3 := calc
    _ ≤ 4*T := by unfold m; omega
    _ ≤ T^2*T := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hT _))
    _ = _ := by ring
  have hm' : m ≤ T^3 := by omega
  have hn' : n ≤ T^6 := hn.trans ((Nat.pow_le_pow_left hm 2).trans_eq (by ring))
  have hbud (i : ℕ) (hi : i ≤ 16) : T^i ≤ budget f l :=
    Nat.pow_le_pow_right (by omega) (hi.trans hl)
  refine ⟨hn'.trans (hbud 6 (by decide)),hm'.trans (hbud 3 (by decide)),fun k hk => ?_⟩
  have hk' : k+1 ≤ T^7 := calc
    _ ≤ 3*((2*d-1)*d*d)+3*d := hk
    _ ≤ 3*(2*T*T*T)+3*T^3 := by
      have := hd.trans (Nat.le_self_pow (by decide : 3 ≠ 0) T)
      gcongr
      omega
    _ = 9*T^3 := by ring
    _ ≤ T^4*T^3 := Nat.mul_le_mul_right _ ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left hT _))
    _ = _ := by ring
  constructor
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hn' hm') hk').trans
      ((show T^6*T^3*T^7 = T^16 by ring).trans_le (hbud _ le_rfl))
  · have h₁ : k+1 ≤ 2^(T^7) := hk'.trans (Nat.lt_two_pow_self).le
    have h₂ := Nat.pow_le_pow_left h₁ m
    rw [← pow_mul] at h₂
    have h₃ : T^7*m ≤ budget f l := (Nat.mul_le_mul_left _ hm').trans
      ((show T^7*T^3 = T^10 by ring).trans_le (hbud _ (by decide)))
    exact_mod_cast h₂.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₃)

/-- Assemble one primitive expansion per nonfield stalk. Only q receives
the shift by i, and the resulting kernel is the full single-pole space. -/
private theorem cubicBranchFamily (f : Equation) (l : ℕ) (hl : 16 ≤ l)
    (hd : 3 ≤ f.totalDegree) (M : CurveModel) (q : M.X) (π : M.X.presheaf.stalk q)
    (hπ : π ≠ 0) (hm : Ideal.span {π} = IsLocalRing.maximalIdeal (M.X.presheaf.stalk q))
    (r s w h : M.K) (j : ℕ) (ht : Transcendental Qbar (r+j*s))
    (hf : Module.Finite (IntermediateField.adjoin Qbar {r+j*s}) M.K)
    (hdeg : Module.finrank (IntermediateField.adjoin Qbar {r+j*s}) M.K ≤ f.totalDegree)
    (hy : s ∈ parameterRing (r+j*s)) (hy' : (r+j*s)⁻¹*s ∈ parameterRing (r+j*s)⁻¹)
    (hframe : ∀ p, SmaleB.Model.localGenerator M p (KaehlerDifferential.D Qbar M.K (r+j*s)) w)
    (hh : h ≠ 0) :
    let R := PowerSeries Qbar
    let ι := algebraMap R (FractionRing R)
    let Z := (PowerSeries.X : R)
    let d := f.totalDegree
    let m := 3*(d-2)
    (∀ (φ : M.K →ₐ[Qbar] FractionRing R) (b L : ℕ) (u y : R),
      1 ≤ b → b ≤ d →
      ((L = 0 ∧ ∃ c : Qbar, u = PowerSeries.C c + Z^b) ∨ (L = b ∧ u = 1)) →
      ι u = φ (r+j*s) * ι (Z^L) → ι y = φ s * ι (Z^L) →
      ∃ (e : ℕ) (H c : R), e ≤ (2*d-1)*b*d ∧ IsUnit H ∧ IsUnit c ∧
        ι (Z^e*H) = φ h * ι (Z^L)^(d-1) ∧
        ∀ v ∈ [c*(u-j*y),c*y,c*Z^L], ∀ k < 3*e+3*L,
          branchScalarBound ((2 : ℝ)^budget f l) (PowerSeries.coeff k v)) →
    ∀ (n : ℕ) (E : Fin n → Fin 2 →₀ ℕ), n ≤ (m+1)^2 → (∀ j, E j 0 + E j 1 ≤ m) →
    ∀ i : ℕ, ∃ (D : ℕ) (S : Set (ℕ × (Fin n → Fin D → R))),
      n ≤ budget f l ∧ D ≤ budget f l ∧
      (∀ v ∈ S, n*D*(v.1+1) ≤ budget f l ∧ ((v.1 : ℝ)+1)^D ≤ (2 : ℝ)^budget f l ∧
        ∀ j i k, k ≤ v.1 → branchScalarBound ((2 : ℝ)^budget f l) (PowerSeries.coeff k (v.2 j i))) ∧
      ∀ x : Fin n → Qbar, (∀ v ∈ S, branchJet v.1 v.2 ⬝ᵥ x = 0) ↔
        let z := aeval ![r,s] (∑ j, monomial (E j) (x j)) / (w*h)^3
        (∀ p : M.X, p ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk p) z) ∧
        IsLocalization.IsInteger (M.X.presheaf.stalk q) (algebraMap _ M.K π ^ i*z) := by
  classical
  intro R ι Z d m hcost n E hn hE i
  let g := fun p : M.X => if p = q then algebraMap _ M.K π ^ i else 1
  let z := fun x : Fin n → Qbar => aeval ![r,s] (∑ j, monomial (E j) (x j)) / (w*h)^3
  let T := {p : M.X // ∃ a : M.X.presheaf.stalk p, a ≠ 0 ∧ ¬ IsUnit a}
  have hbranch (p : T) : ∃ (K : ℕ) (slots : Fin n → Fin m → R),
      K ≤ 3*((2*d-1)*d*d)+3*d ∧
      (∀ a b k, k < K → branchScalarBound ((2 : ℝ)^budget f l) (PowerSeries.coeff k (slots a b))) ∧
      ∀ x, (∀ k < K, branchJet k slots ⬝ᵥ x = 0) ↔
        IsLocalization.IsInteger (M.X.presheaf.stalk p.val) (g p.val * z x) := by
    obtain ⟨φ,b,L,u,y,hb,hbd,hL,hu,ey,hreg,h₁⟩ :=
      cubicPrimitiveBranch M p.val p.property _ _ ht hf hy hy'
    have hb' : b ≤ d := hbd.trans hdeg
    obtain ⟨e,H,c,he,hH,hc,eh,hv⟩ := hcost φ b L u y hb hb' hL hu ey
    have hg : ∃ (a : ℕ) (P : R), IsUnit P ∧ φ (g p.val) = ι (Z^a*P) := by
      by_cases hp : p.val = q
      · have hr := hreg
        rw [hp] at hr h₁
        obtain ⟨U,hU,eu⟩ := cubicUniformizerImage M q π hπ hm φ hr h₁
        refine ⟨i,U^i,hU.pow i,?_⟩
        rw [show g p.val = _ from ite_eq_left hp,map_pow,eu,← map_pow,mul_pow]
      · exact ⟨0,1,isUnit_one,by simp [g,hp]⟩
    obtain ⟨a,P,hP,ep⟩ := hg
    have er : ι (c*(u-j*y)) = φ r * ι (c*Z^L) := by
      rw [map_mul,map_sub,map_mul,map_natCast,hu,ey,map_mul ι c,map_add,map_mul φ,map_natCast]
      ring
    have es : ι (c*y) = φ s * ι (c*Z^L) := by rw [map_mul,ey,map_mul]; ring
    obtain ⟨slots,hs,hjets⟩ := cubicLocalJets M p.val r s _ w h _ (hframe p.val) hh φ
      d n b L e a hd hb E hE u _ _ _ c hc hu hL hreg h₁ ⟨H,hH,eh⟩ ⟨P,hP,ep⟩ er es rfl
    refine ⟨3*e+3*L-(3*(b-1)+a),slots,?_,fun j k v hv' => hv _ (hs j k) v (by omega),fun x => ?_⟩
    · have he' := he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb'))
      rcases hL with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    · refine Iff.trans ?_ (hjets x)
      exact forall_congr' fun k => imp_congr (by omega) Iff.rfl
  choose K p hK hp hjet using hbranch
  let S := {v : ℕ × (Fin n → Fin m → R) | ∃ x : T, v.1 < K x ∧ v.2 = p x}
  obtain ⟨hn',hm',hb⟩ := cubicJetBudget f l n hl hn
  refine ⟨m,S,hn',hm',?_,fun x => ?_⟩
  · rintro ⟨k,v⟩ ⟨a,hk,he⟩
    obtain ⟨h₁,h₂⟩ := hb k (lt_of_lt_of_le hk (hK a))
    refine ⟨h₁,h₂,fun j i l hl => ?_⟩
    rw [he]
    exact hp a _ _ _ (lt_of_le_of_lt hl hk)
  constructor
  · intro hpass
    have h (a : M.X) : IsLocalization.IsInteger (M.X.presheaf.stalk a) (g a * z x) := by
      by_cases ha : ∃ u : M.X.presheaf.stalk a, u ≠ 0 ∧ ¬ IsUnit u
      · exact (hjet ⟨a,ha⟩ x).mp fun k hk => hpass (k,p ⟨a,ha⟩) ⟨⟨a,ha⟩,hk,rfl⟩
      · exact cubicFieldStalk M a ha _
    exact ⟨fun a ha => by simpa only [g,ite_eq_right ha,one_mul] using h a,
      by simpa only [g,ite_eq_left rfl] using h q⟩
  · rintro ⟨hoff,hq⟩ v ⟨a,hk,he⟩
    rw [he]
    apply (hjet a x).mpr _ v.1 hk
    by_cases ha : a.val = q
    · rw [ha,show g q = _ from ite_eq_left rfl]
      exact hq
    · rw [show g a.val = _ from ite_eq_right ha,one_mul]
      exact hoff _ ha

/-- The inverse shear preserves geometric irreducibility, before any
division by the top vertical coefficient. -/
private theorem cubicShearIrreducible {f : Equation} (hi : AbsolutelyIrreducible f) (j : ℕ) :
    AbsolutelyIrreducible (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f) := by
  let u := aeval (R := Qbar) ![X (0 : Fin 2) - C (j : Qbar) * X 1,X 1]
  let v := aeval (R := Qbar) ![X (0 : Fin 2) + C (j : Qbar) * X 1,X 1]
  have hu : u.comp v = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [u,v]
  have hv : v.comp u = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [u,v]
  let e := AlgEquiv.ofAlgHom u v hu hv
  let ι := Int.castRingHom Qbar
  have h : MvPolynomial.map ι ∘ ![X (0 : Fin 2)+C (-(j : ℤ))*X 1,X 1] =
      ![X 0 - C (j : Qbar)*X 1,X 1] := by
    funext i
    fin_cases i <;> simp [ι,sub_eq_add_neg]
  change Irreducible (MvPolynomial.map ι (eval₂ C _ f))
  rw [MvPolynomial.map_eval₂,h]
  exact (MulEquiv.irreducible_iff e).mpr hi

/-- The normalized shear is the minimal polynomial over the projection
field. Its derivative gives the vertical different and its degree is d. -/
private theorem cubicProjectionData {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (j : ℕ) (ht : Transcendental Qbar (r+j*s))
    (hj : (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f : Equation).coeff
      (exponent 0 f.totalDegree) ≠ 0) :
    let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
    let t := r+j*s
    let E := IntermediateField.adjoin Qbar {t}
    letI := paramAlgebra t
    let a : Qbar := G.coeff (exponent 0 f.totalDegree)
    G.totalDegree ≤ f.totalDegree ∧ eval₂ (Int.castRingHom M.K) ![t,s] G = 0 ∧
    (verticalPolynomial G).natDegree = f.totalDegree ∧
    (minpoly E s).natDegree = f.totalDegree ∧
    minpoly E s = (Polynomial.C (Polynomial.C a⁻¹) * verticalPolynomial G).map
      (algebraMap (Polynomial Qbar) E) ∧
    Polynomial.aeval s (Polynomial.derivative (minpoly E s)) =
      algebraMap Qbar M.K a⁻¹ * eval₂ (Int.castRingHom M.K) ![t,s] (pderiv 1 G) := by
  intro G t E
  let _ := paramAlgebra t
  intro a
  let d := f.totalDegree
  have ha : a ≠ 0 := Int.cast_ne_zero.mpr hj
  have hg : G.totalDegree ≤ d := by
    apply planeSubstitutionDegree (RingHom.id ℤ) f _ _ _ (by simp)
    apply (totalDegree_add _ _).trans
    exact max_le (by simp) ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add]))
  have he : (eval₂Hom (Int.castRingHom M.K) ![t,s]).comp
      (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] : Equation →+* Equation) =
      eval₂Hom (Int.castRingHom M.K) ![r,s] := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro l; fin_cases l <;> simp [t,eval₂Hom_X']
  have hzG : eval₂ (Int.castRingHom M.K) ![t,s] G = 0 := (RingHom.congr_fun he f).trans hf
  let P := Polynomial.C (Polynomial.C a⁻¹) * verticalPolynomial G
  have hcoeff (i l : ℕ) :
      (P.coeff l).coeff i = a⁻¹ * (G.coeff (exponent i l) : Qbar) := by
    unfold P verticalPolynomial
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,verticalSplit_coeff,coeff_map]
    rfl
  have hz (i l : ℕ) (h : d < i+l) : (P.coeff l).coeff i = 0 := by
    rw [hcoeff]
    have hc : G.coeff (exponent i l) = 0 := by
      by_contra h'
      have hle := (le_totalDegree (mem_support_iff.mpr h')).trans hg
      rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Fin.sum_univ_two] at hle
      exact h.not_ge (by simpa [exponent] using hle)
    rw [hc,Int.cast_zero,mul_zero]
  have htop : P.coeff d = 1 := by
    ext i
    rw [Polynomial.coeff_one]
    split
    · subst i
      rw [hcoeff]
      exact inv_mul_cancel₀ ha
    · exact hz _ _ (by omega)
  have hle : P.natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro l hl
    ext i
    rw [hz i l (by omega),Polynomial.coeff_zero]

  have hp : P.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle htop
  have hd : P.natDegree = d :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; exact one_ne_zero)
  have hg' : (verticalPolynomial G).natDegree = d := by
    unfold P at hd
    rwa [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero ha))] at hd
  have hu : IsUnit (Polynomial.C (Polynomial.C a⁻¹) : Polynomial (Polynomial Qbar)) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map Polynomial.C).map Polynomial.C
  have hir : Irreducible P := by
    unfold P
    rw [mul_comm]
    exact (associated_mul_unit_right _ _ hu).irreducible
      ((MulEquiv.irreducible_iff verticalSplit).mpr (cubicShearIrreducible hi j))
  have := paramFraction t ht
  let ι := algebraMap (Polynomial Qbar) E
  have hι : (algebraMap E M.K).comp ι = (Polynomial.aeval (R := Qbar) t).toRingHom :=
    RingHom.ext fun p => paramAlgebra_eval t p
  have hzP : Polynomial.aeval s (P.map ι) = 0 := by
    unfold P
    rw [Polynomial.aeval_def,Polynomial.eval₂_map,hι,Polynomial.eval₂_mul,verticalEval,hzG,mul_zero]
  have heq := minpoly.eq_of_irreducible_of_monic
    ((hp.irreducible_iff_irreducible_map_fraction_map (K := E)).mp hir) hzP (hp.map ι)
  refine ⟨hg,hzG,hg',(congrArg Polynomial.natDegree heq.symm).trans ((hp.natDegree_map ι).trans hd),heq.symm,?_⟩
  rw [← heq,Polynomial.derivative_map,Polynomial.aeval_def,Polynomial.eval₂_map,hι]
  unfold P
  rw [Polynomial.derivative_C_mul,verticalDerivative,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    verticalEval]
  simp

/-- The vertical derivative loses a degree on the total-degree triangle. -/
private theorem cubicDerivativeDegree (G : Equation) (d : ℕ) (hG : G.totalDegree ≤ d) :
    (pderiv 1 G).totalDegree ≤ d-1 := by
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coeff_pderiv] at hc
  have ht := (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))).trans hG
  rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl),Fin.sum_univ_two] at ht ⊢
  simp at ht
  omega

/-- Conjugating the change of vertical variable by the homogenizing power
preserves coprimality over the series fraction field. The resultant therefore
bounds the order even if the top coefficient is a nonunit integer. -/
private theorem cubicResultantOrder (G : Equation) (d b : ℕ) (hd : 0 < d)
    (hG : G.totalDegree ≤ d) (U T : Polynomial Qbar) (hu : U.natDegree ≤ b)
    (ht : T.natDegree ≤ b) (a : FractionRing (PowerSeries Qbar)) (y : PowerSeries Qbar) :
    let R := PowerSeries Qbar
    let F := FractionRing R
    let ιz := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* R)
    let j := (algebraMap R F).comp ιz
    let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) a).toRingHom
    P.natDegree = d → P.Separable → j U = a * j T → j T ≠ 0 →
    Polynomial.eval₂ ιz y (branchPolynomial G d U T) = 0 →
    (Polynomial.eval₂ ιz y (branchPolynomial (pderiv 1 G) (d-1) U T)).order ≤
      ↑((2*d-1)*b*d) := by
  intro R F ιz j P hdegP hsep hU hT hy
  let f := branchPolynomial G d U T
  let g := branchPolynomial (pderiv 1 G) (d-1) U T
  have hD := cubicDerivativeDegree G d hG
  have hf := branchPolynomial_map G d hG U T j a hU hT
  have hg := branchPolynomial_map _ _ hD U T j a hU hT
  unfold P at hsep
  rw [Polynomial.separable_def,Polynomial.derivative_map,verticalDerivative] at hsep
  have hdeg : f.natDegree ≠ 0 := by
    have hh : (f.map j).natDegree = d := by
      unfold f
      rw [hf,Polynomial.natDegree_mul_C (pow_ne_zero _ hT),Polynomial.natDegree_comp,
        Polynomial.natDegree_C_mul_X _ (inv_ne_zero hT),mul_one,hdegP]
    exact (hd.trans_le (hh.symm.le.trans Polynomial.natDegree_map_le)).ne'
  have hc : IsCoprime (f.map j) (g.map j) := by
    unfold f g
    rw [hf,hg]
    have h (m : ℕ) (p : Polynomial F) : IsCoprime (Polynomial.C (j T ^ m)) p := by
      have hunit : IsUnit (Polynomial.C (j T ^ m)) :=
        (isUnit_iff_ne_zero.mpr (pow_ne_zero m hT)).map Polynomial.C
      obtain ⟨x,hx⟩ := hunit
      exact ⟨↑x⁻¹,0,by rw [← hx,Units.inv_mul,zero_mul,add_zero]⟩
    exact ((hsep.map
      (Polynomial.compRingHom (Polynomial.C (j T)⁻¹ * Polynomial.X))).mul_left (h _ _)).mul_right
        (h _ _).symm
  have h₁ := branchPolynomial_degree G d hG b U T hu ht
  have h₂ := branchPolynomial_degree _ _ hD b U T hu ht
  refine (branchResultantOrder f g hdeg hc y hy).trans ?_
  apply Nat.cast_le.mpr
  refine (branchSylvesterDegree f g (b*d) h₁.2 (fun k =>
    (h₂.2 k).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul_right
  exact (Nat.add_le_add h₁.1 h₂.1).trans (by omega)

/-- Transport the degree and separability of the monic minimal polynomial
to the unnormalized equation on any branch. -/
private theorem cubicBranchSeparable (M : CurveModel) (t s : M.K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) M.K)
    (G : Equation) (a : Qbar) (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar)) :
    let E := IntermediateField.adjoin Qbar {t}
    letI := paramAlgebra t
    minpoly E s = (Polynomial.C (Polynomial.C a⁻¹) * verticalPolynomial G).map
      (algebraMap (Polynomial Qbar) E) →
    let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) (φ t)).toRingHom
    P.natDegree = (verticalPolynomial G).natDegree ∧ P.Separable := by
  intro E
  let _ := paramAlgebra t
  intro hmin P
  have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
  let f := φ.toRingHom.comp (algebraMap E M.K)
  have he : f.comp (algebraMap (Polynomial Qbar) E) =
      (Polynomial.aeval (R := Qbar) (φ t)).toRingHom := by
    refine RingHom.ext fun p => ?_
    change φ (↑(algebraMap (Polynomial Qbar) E p) : M.K) = Polynomial.aeval (φ t) p
    rw [paramAlgebra_eval,Polynomial.aeval_algHom_apply]
  have hs : (minpoly E s).Separable := Algebra.IsSeparable.isSeparable E s
  rw [hmin] at hs
  have h := hs.map (f := f)
  rw [Polynomial.map_map,he,Polynomial.map_mul] at h
  refine ⟨Polynomial.natDegree_map_eq_of_injective ?_ _,h.of_mul_right⟩
  intro p q hp
  apply transcendental_iff_injective.mp ht
  apply φ.injective
  change Polynomial.aeval (φ t) p = Polynomial.aeval (φ t) q at hp
  rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply] at hp
  exact hp

/-- At a primitive branch the sheared equation vanishes. Its cleared
derivative factors as a bounded power times a unit. Normalizing the leading
coefficient changes only this unit. -/
private theorem cubicBranchDerivative (M : CurveModel) (t s h : M.K)
    (G : Equation) (d : ℕ) (hd : 0 < d) (hG : G.totalDegree ≤ d)
    (hzG : eval₂ (Int.castRingHom M.K) ![t,s] G = 0)
    (a : Qbar) (ha : a ≠ 0)
    (he : h = algebraMap Qbar M.K a⁻¹ * eval₂ (Int.castRingHom M.K) ![t,s] (pderiv 1 G))
    (φ : M.K →ₐ[Qbar] FractionRing (PowerSeries Qbar))
    (b L : ℕ) (u y : PowerSeries Qbar) :
    let R := PowerSeries Qbar
    let F := FractionRing R
    let ι := algebraMap R F
    let Z := (PowerSeries.X : R)
    let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) (φ t)).toRingHom
    P.natDegree = d → P.Separable →
    ((L = 0 ∧ ∃ c : Qbar, u = PowerSeries.C c + Z^b) ∨ (L = b ∧ u = 1)) →
    ι u = φ t * ι (Z^L) → ι y = φ s * ι (Z^L) →
    MonicChart.branchEquation G d u y (Z^L) = 0 ∧
      ∃ (e : ℕ) (H : R), e ≤ (2*d-1)*b*d ∧ IsUnit H ∧
        ι (Z^e*H) = φ h * ι (Z^L)^(d-1) ∧
        (MonicChart.branchEquation (pderiv 1 G) (d-1) u y (Z^L)).order = ↑e := by
  intro R F ι Z P hdeg hsep hl hu hy
  let ιz := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* R)
  have heval (G' : Equation) (m : ℕ) (hm : G'.totalDegree ≤ m) :
      ι (MonicChart.branchEquation G' m u y (Z^L)) =
        φ (eval₂ (Int.castRingHom M.K) ![t,s] G') * ι (Z^L)^m := by
    rw [MonicChart.branchEquation_eval G' m hm _ _ _ _ _ hu hy]
    congr 1
    change _ = φ.toRingHom (eval₂Hom _ _ _)
    rw [map_eval₂Hom]
    exact eval₂Hom_congr (Subsingleton.elim _ _) (funext fun i => by fin_cases i <;> rfl) rfl
  have hzero : MonicChart.branchEquation G d u y (Z^L) = 0 := by
    apply IsFractionRing.injective R F
    rw [heval _ _ hG,hzG,map_zero,zero_mul,map_zero]
  have hUT : ∃ U T : Polynomial Qbar, U.natDegree ≤ b ∧ T.natDegree ≤ b ∧ ιz U = u ∧ ιz T = Z ^ L := by
    rcases hl with ⟨rfl,c,rfl⟩|⟨h,rfl⟩
    · exact ⟨Polynomial.C c + Polynomial.X^b,1,
        (Polynomial.natDegree_add_le _ _).trans (by simp),by simp,by simp [ιz,Z],by simp⟩
    · exact ⟨1,Polynomial.X^b,by simp,by simp,by simp,by simp [ιz,Z,h]⟩
  obtain ⟨U,T,hU,hT,hU',hT'⟩ := hUT
  have hz : ι (Z ^ L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (pow_ne_zero _ PowerSeries.X_ne_zero)
  have ho := cubicResultantOrder G d b hd hG U T hU hT (φ t) y hdeg hsep
    (by change ι (ιz U) = φ t * ι (ιz T); rw [hU',hT',hu])
    (by change ι (ιz T) ≠ 0; rwa [hT']) (by
      rw [MonicChart.branchPolynomial_eval,hU',hT',hzero])
  rw [MonicChart.branchPolynomial_eval,hU',hT'] at ho
  let A := MonicChart.branchEquation (pderiv 1 G) (d-1) u y (Z^L)
  let e := A.order.toNat
  have hord : A.order = ↑e := (ENat.natCast_toNat (ne_of_lt (ho.trans_lt (WithTop.coe_lt_top _)))).symm
  have hb : e ≤ (2*d-1)*b*d := Nat.cast_le (α := ENat) |>.mp (hord.ge.trans ho)
  have hunit : IsUnit A.divXPowOrder := by
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_divXPowOrder,hord,
      ENat.toNat_natCast,isUnit_iff_ne_zero]
    exact (PowerSeries.order_eq_nat.mp hord).1
  have hA : Z^e * A.divXPowOrder = A := PowerSeries.X_pow_order_mul_divXPowOrder
  refine ⟨hzero,e,A.divXPowOrder * PowerSeries.C a⁻¹,hb,
    hunit.mul ((isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map PowerSeries.C),?_,hord⟩
  have hc : ι (PowerSeries.C a⁻¹) = algebraMap Qbar F a⁻¹ :=
    (IsScalarTower.algebraMap_apply Qbar R F _).symm
  rw [← mul_assoc,hA,map_mul,hc,heval _ _ (cubicDerivativeDegree G d hG),he,map_mul φ,φ.commutes]
  ring

/-- The integral vertical presentation of the inverse shear has polynomial
coefficient bit size, with no assumption on its leading coefficient. -/
private theorem cubicShearBudget (f : Equation) (j : ℕ) (hj : j ≤ f.totalDegree) :
    let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
    let s := denseSize f
    BranchSize.integers.poly.poly.ok s (10*(s+2)^2) (branchVertical G 1) := by
  intro G s
  let R := Polynomial (Polynomial ℤ)
  let t := BranchSize.integers.poly.poly
  let u : R := Polynomial.C Polynomial.X + (-(j : R)) * Polynomial.X
  have hd : f.totalDegree+1 ≤ s := (Elimination.denseBounds f).1
  have ht : t.depth = 2 := rfl
  have hx : t.ok 1 0 Polynomial.X := BranchSize.integers.poly.variableX
  have hu : t.ok 1 (s+1) u := by
    apply t.add
    · exact t.mono (BranchSize.integers.poly.constant BranchSize.integers.variableX)
        le_rfl (Nat.zero_le _)
    · have hk : j ≤ 2^s := (show j ≤ s by omega).trans Nat.lt_two_pow_self.le
      exact t.mono (t.mul (t.neg (t.nat hk)) hx) (by decide) (by omega)
  have he : branchVertical G 1 =
      MvPolynomial.eval₂Hom (Int.castRingHom R) ![u,Polynomial.X] f := by
    unfold branchVertical G
    rw [Int.cast_one,one_mul,map_eval₂Hom]
    apply eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
    funext i
    fin_cases i <;> simp [eval₂Hom_X',u]
    exact (neg_mul (j : R) Polynomial.X).symm
  rw [he]
  conv_rhs => rw [f.as_sum,map_sum]
  apply t.mono (B := 8*(s+2)^2 + (s+s)) _ le_rfl (by nlinarith)
  apply t.sum _ _ (branchSupportBound f (show f.totalDegree ≤ s by omega))
  intro a ha
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,Int.coe_castRingHom]
  have ha' : a 0 + a 1 ≤ s := by
    have h := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
    omega
  have hc := t.int _ ((Elimination.denseBounds f).2 a)
  change t.ok 0 s _ at hc
  refine t.mono (t.mul hc (t.mul (t.power hu _) (t.power hx _))) (by omega) ?_
  rw [ht]
  nlinarith [Nat.mul_le_mul_right s (show a 0 ≤ s by omega)]

/-- Homogenization retains the same leading coefficient a, including over
infinity. All terms other than the pure vertical top power have smaller index. -/
private theorem cubicBranchTop (G : Equation) (d : ℕ) (hG : G.totalDegree ≤ d)
    (a : ℤ) (ha : G.coeff (exponent 0 d) = a) (ha₀ : a ≠ 0) (U T : Polynomial Qbar) :
    let P := branchPolynomial G d U T
    P.natDegree = d ∧ P.leadingCoeff = Polynomial.C (a : Qbar) := by
  intro P
  have ht : exponent 0 d ∈ G.support := mem_support_iff.mpr (ha ▸ ha₀)
  have hp : P.coeff d = Polynomial.C (a : Qbar) := by
    unfold P branchPolynomial
    rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem _ ht]
    · rw [ha]
      simp [exponent,Polynomial.coeff_X_pow]
    · intro b hb hn
      have h := (le_totalDegree hb).trans hG
      rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
      have hne : d ≠ b 1 := fun e => hn (by
        ext i
        fin_cases i <;> simp [exponent] <;> omega)
      rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right hne,mul_zero]
  have hdeg : P.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (branchPolynomial_degree G d hG (U.natDegree+T.natDegree) U T (by omega) (by omega)).1
    (hp.symm ▸ Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr ha₀))
  exact ⟨hdeg,by rw [Polynomial.leadingCoeff,hdeg,hp]⟩

/-- The specialization in the vertical parameter remains separable after
clearing the powers of the homogeneous coordinate on either chart. -/
private theorem cubicSeriesSeparable (G : Equation) (d : ℕ) (hG : G.totalDegree ≤ d)
    (U T : Polynomial Qbar) (x : FractionRing (PowerSeries Qbar)) :
    let R := PowerSeries Qbar
    let F := FractionRing R
    let ιz := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* R)
    let j := (algebraMap R F).comp ιz
    j U = x * j T → j T ≠ 0 →
    ((verticalPolynomial G).map (Polynomial.aeval (R := Qbar) x).toRingHom).Separable →
    ((branchPolynomial G d U T).map
      (algebraMap (Polynomial Qbar) (FractionRing (Polynomial Qbar)))).Separable := by
  intro R F ιz j hu ht hs
  have hj : Function.Injective j := (IsFractionRing.injective R F).comp (Polynomial.coe_injective _)
  have h := branchPolynomial_map G d hG U T j x hu ht
  let a : FractionRing (Polynomial Qbar) →+* F := IsFractionRing.lift hj
  have ha : a.comp (algebraMap (Polynomial Qbar) (FractionRing (Polynomial Qbar))) = j :=
    RingHom.ext (fun z => IsFractionRing.lift_algebraMap (K := FractionRing (Polynomial Qbar)) hj z)
  rw [← Polynomial.separable_map a,Polynomial.map_map,ha,h,Polynomial.separable_def,
    Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.derivative_comp,Polynomial.derivative_C_mul,Polynomial.derivative_X,mul_one]
  have hc (x : F) (hx : x ≠ 0) (p : Polynomial F) : IsCoprime (Polynomial.C x) p := by
    obtain ⟨u,he⟩ := (isUnit_iff_ne_zero.mpr hx).map (Polynomial.C : F →+* Polynomial F)
    exact ⟨↑u⁻¹,0,by rw [← he,Units.inv_mul,zero_mul,add_zero]⟩
  have hp := ((Polynomial.separable_def _).mp hs).map
    (Polynomial.compRingHom (Polynomial.C (j T)⁻¹ * Polynomial.X))
  exact ((hc _ (inv_ne_zero ht) _).symm.mul_right hp |>.mul_right
    (hc _ (pow_ne_zero _ ht) _).symm).mul_left (hc _ (pow_ne_zero _ ht) _)

/-- The homogeneous equation in the local variable and the vertical
coordinate has polynomial size over the centre. -/
private theorem cubicSeriesBound (G : Equation) (d M : ℕ) (hG : G.totalDegree ≤ d)
    (hd : d ≤ M) (hcoeff : ∀ j, (G.coeff j).natAbs ≤ 2^M)
    (c : Qbar) (U T : Polynomial Qbar)
    (hu : (BranchSize.atCenter c).poly.ok M (2*M+1) U)
    (ht : (BranchSize.atCenter c).poly.ok M (2*M+1) T) :
    (BranchSize.atCenter c).poly.poly.ok (branchSeriesCost M) (branchSeriesCost M)
      (branchPolynomial G d U T) := by
  let s := BranchSize.atCenter c
  have hD := hG.trans hd
  apply s.poly.poly.mono (D := 2*M*M+M) (B := 40*(M+1)^2+(M+M)) _
    (by unfold branchSeriesCost; nlinarith) (by unfold branchSeriesCost; nlinarith)
  apply s.poly.poly.sum _ _ (branchSupportBound _ hD)
  intro j hj
  have h := (le_totalDegree hj).trans hD
  rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at h
  have hc := s.poly.int _ (hcoeff j)
  have h₁ := s.poly.mul (s.poly.mul hc (s.poly.power hu (j 0)))
    (s.poly.power ht (d-j 0-j 1))
  have h₂ := s.poly.poly.mul (s.poly.constant h₁) (s.poly.poly.power s.poly.variableX (j 1))
  have hx := Nat.mul_le_mul_right M (show j 0 ≤ M by omega)
  have hy := Nat.mul_le_mul_right M (show d-j 0-j 1 ≤ M by omega)
  refine s.poly.poly.mono h₂ (by nlinarith) ?_
  simp only [show s.poly.depth = 2 from rfl,show s.poly.poly.depth = 3 from rfl]
  nlinarith [show d-j 0-j 1 ≤ M by omega]

/-- Scaling roots by a nonzero scalar preserves separability. This is the
change of variable needed before applying the monic coefficient estimate. -/
private theorem cubicScaleSeparable {K : Type} [Field K] [Infinite K]
    (P : Polynomial K) (hs : P.Separable) (a : K) (ha : a ≠ 0) :
    (Polynomial.C a⁻¹ * P.scaleRoots a).Separable := by
  have he : P.scaleRoots a =
      P.comp (Polynomial.C a⁻¹ * Polynomial.X) * Polynomial.C (a^P.natDegree) := by
    apply Polynomial.funext
    intro x
    rw [Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_C,mul_comm _ (a ^ _)]
    exact (congrArg (fun z => Polynomial.eval z (P.scaleRoots a))
      (mul_inv_cancel_left₀ ha x)).symm.trans (Polynomial.scaleRoots_eval_mul _ _ _)
  have hc (x : K) (hx : x ≠ 0) (p : Polynomial K) : IsCoprime (Polynomial.C x) p := by
    obtain ⟨u,h⟩ := (isUnit_iff_ne_zero.mpr hx).map (Polynomial.C : K →+* Polynomial K)
    exact ⟨↑u⁻¹,0,by rw [← h,Units.inv_mul,zero_mul,add_zero]⟩
  rw [he,Polynomial.separable_def,Polynomial.derivative_C_mul,Polynomial.derivative_mul,
    Polynomial.derivative_C,mul_zero,add_zero,Polynomial.derivative_comp,
    Polynomial.derivative_C_mul,Polynomial.derivative_X,mul_one]
  have hp := ((Polynomial.separable_def _).mp hs).map
    (Polynomial.compRingHom (Polynomial.C a⁻¹ * Polynomial.X))
  exact (hc _ (inv_ne_zero ha) _).mul_left ((hc _ (inv_ne_zero ha) _).symm.mul_right
    (((hc _ (inv_ne_zero ha) _).symm.mul_right hp |>.mul_right
      (hc _ (pow_ne_zero _ ha) _).symm).mul_left (hc _ (pow_ne_zero _ ha) _)))

/-- For a nonzero integer leading coefficient a, dividing the scaled
polynomial by a is integral coefficientwise and makes it monic. -/
private theorem cubicScaleMonic (c : Qbar) (M : ℕ) (a : ℤ) (ha : a ≠ 0) (ha' : a.natAbs ≤ 2^M)
    (P : Polynomial (Polynomial Qbar)) (hp : (BranchSize.atCenter c).poly.poly.ok M M P)
    (htop : P.leadingCoeff = Polynomial.C (a : Qbar))
    (hs : (P.map (algebraMap (Polynomial Qbar) (FractionRing (Polynomial Qbar)))).Separable)
    (y : PowerSeries Qbar) (hy : Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom y P = 0) :
    let A := Polynomial.C (a : Qbar)
    let H := Polynomial.C (Polynomial.C (a : Qbar)⁻¹) * P.scaleRoots A
    (BranchSize.atCenter c).poly.poly.ok (M+M*M) (M+M*M) H ∧
      H.Monic ∧ H.natDegree = P.natDegree ∧
      (H.map (algebraMap (Polynomial Qbar) (FractionRing (Polynomial Qbar)))).Separable ∧
      Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom (PowerSeries.C (a : Qbar)*y) H = 0 := by
  intro A H
  let B := Polynomial.C (a : Qbar)⁻¹
  have h₀ : (a : Qbar) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hB : B ≠ 0 := Polynomial.C_ne_zero.mpr (inv_ne_zero h₀)
  have hBA : B*A = 1 := by unfold B A; rw [← map_mul,inv_mul_cancel₀ h₀,map_one]
  have hd : H.natDegree = P.natDegree := by
    unfold H; rw [Polynomial.natDegree_C_mul hB,Polynomial.natDegree_scaleRoots]
  have hm : H.Monic := by
    change H.leadingCoeff = 1
    rw [show H = Polynomial.C B * _ from rfl,Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_scaleRoots,htop]
    exact hBA
  let s := (BranchSize.atCenter c).poly
  have hd' : P.natDegree ≤ M := hp.1
  have haM : s.ok 0 M A := (BranchSize.atCenter c).constant ((BranchSize.atCenter c).int _ ha')
  refine ⟨⟨by omega,fun k => ?_⟩,hm,hd,?_,?_⟩
  · rcases lt_trichotomy k P.natDegree with hk | hk | hk
    · have hk' : H.coeff k = A^(P.natDegree-k-1) * P.coeff k := by
        change (Polynomial.C B * _).coeff k = _
        rw [Polynomial.coeff_C_mul,Polynomial.coeff_scaleRoots,
          show P.natDegree-k = P.natDegree-k-1+1 by omega,pow_succ,Nat.add_sub_cancel]
        linear_combination A^(P.natDegree-k-1) * P.coeff k * hBA
      rw [hk']
      refine s.mono (s.mul (s.power haM _) (hp.2 k)) (by simp) ?_
      simp only [mul_zero,add_zero]
      have := Nat.mul_le_mul_right M (show P.natDegree-k-1 ≤ M by omega)
      omega
    · rw [hk,← hd,Polynomial.coeff_natDegree,hm.leadingCoeff]
      exact s.one _ _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact s.zero _ _
  · let K := FractionRing (Polynomial Qbar)
    let i := algebraMap (Polynomial Qbar) K
    have hi := IsFractionRing.injective (Polynomial Qbar) K
    have hn : i A ≠ 0 := (map_ne_zero_iff i hi).mpr (Polynomial.C_ne_zero.mpr h₀)
    have he : i B = (i A)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul,hBA,map_one])
    change ((Polynomial.C B * P.scaleRoots A).map i).Separable
    rw [Polynomial.map_mul,Polynomial.map_C,he,Polynomial.map_scaleRoots _ _ _ (htop.symm ▸ hn)]
    exact cubicScaleSeparable _ hs _ hn
  · let i := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* PowerSeries Qbar)
    have hi : i A = PowerSeries.C (a : Qbar) := by simp [i,A]
    have hn : i P.leadingCoeff ≠ 0 := (map_ne_zero_iff i (Polynomial.coe_injective _)).mpr
      (by rw [htop]; exact Polynomial.C_ne_zero.mpr h₀)
    unfold H
    rw [Polynomial.eval₂_mul,Polynomial.eval₂_C,← Polynomial.eval_map,Polynomial.map_scaleRoots _ _ _ hn,
      ← hi,Polynomial.scaleRoots_eval_mul,Polynomial.eval_map,hy,mul_zero,mul_zero]

/-- At a finite branch with positive derivative order the centre is a root
of the nonzero integral discriminant resultant of the shear. -/
private theorem cubicFiniteCenter (G : Equation) (d b e M : ℕ) (hd : 0 < d) (hb : 1 ≤ b)
    (he : 0 < e) (hsize : BranchSize.integers.poly.poly.ok M M (branchVertical G 1))
    (c : Qbar) (y : PowerSeries Qbar) (K : Type) [Field K] [Algebra Qbar K] (t : K)
    (ht : Transcendental Qbar t) :
    let u := PowerSeries.C c + PowerSeries.X^b
    let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) t).toRingHom
    P.natDegree = d → P.Separable → MonicChart.branchEquation G d u y 1 = 0 →
    (MonicChart.branchEquation (pderiv 1 G) (d-1) u y 1).order = ↑e →
    let N := branchDetCost (M+M)
    ∃ R : Polynomial ℤ, BranchSize.integers.poly.ok N N R ∧ R ≠ 0 ∧ Polynomial.aeval c R = 0 := by
  intro u P hdeg hsep h₁ h₂ N
  let f := branchVertical G 1
  let g := Polynomial.derivative f
  let a := Polynomial.mapRingHom (Int.castRingHom Qbar)
  let j := (Polynomial.aeval (R := Qbar) t).toRingHom
  have ha : Function.Injective a := Polynomial.map_injective _ Int.cast_injective
  have hj : Function.Injective j := transcendental_iff_injective.mp ht
  have hja : Function.Injective (j.comp a) := hj.comp ha
  have hf : f.map a = verticalPolynomial G := branchVertical_map _
  have hg : g.map a = verticalPolynomial (pderiv 1 G) := by
    rw [← verticalDerivative,← hf,Polynomial.derivative_map]
  have hn : f.natDegree ≠ 0 := by
    rw [← Polynomial.natDegree_map_eq_of_injective hja,← Polynomial.map_map,hf]
    exact hdeg.symm ▸ hd.ne'
  have hgf : g = branchVertical (pderiv 1 G) 1 :=
    Polynomial.map_injective a ha (by rw [hg,branchVertical_map])
  refine ⟨Polynomial.resultant f g,?_,?_,?_⟩
  · let s := BranchSize.integers.poly
    apply s.elim (by decide)
    · exact s.poly.mono hsize (by omega) (by omega)
    · exact s.poly.mono (s.deriv hsize) (by omega) le_rfl
  · have hc : IsCoprime (f.map (j.comp a)) (g.map (j.comp a)) := by
      unfold P at hsep
      rw [Polynomial.separable_def,Polynomial.derivative_map,verticalDerivative] at hsep
      rw [← Polynomial.map_map,← Polynomial.map_map,hf,hg]
      exact hsep
    have hh := Polynomial.resultant_ne_zero _ _ hc
    rw [Polynomial.natDegree_map_eq_of_injective hja,Polynomial.natDegree_map_eq_of_injective hja,
      Polynomial.resultant_map_map] at hh
    exact fun hz => hh (by rw [hz,map_zero])
  · have hu : PowerSeries.constantCoeff u = c := by simp [u,zero_pow (Nat.ne_of_gt hb)]
    have hz : PowerSeries.constantCoeff (MonicChart.branchEquation (pderiv 1 G) (d-1) u y 1) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      apply PowerSeries.coeff_of_lt_order
      rw [h₂]
      exact Nat.cast_lt.mpr he
    refine branchCommonRoot (Polynomial.aeval c).toRingHom (PowerSeries.constantCoeff y) _ _ hn ?_ ?_
    · unfold f
      rw [← hu,MonicChart.branchEquation_finite _ d,h₁,map_zero]
    · rw [hgf,← hu,MonicChart.branchEquation_finite _ (d-1)]
      exact hz

/-- If J vanishes at y, eliminating y against X + g(y) bounds the
coefficient −g(y). This also works when the shear coefficient is zero. -/
private theorem cubicShiftEquation (c x y : Qbar) (N : ℕ) (hN : 1 ≤ N)
    (J g : Polynomial Qbar) (hJ : (BranchSize.atCenter c).poly.ok N N J)
    (hg : (BranchSize.atCenter c).poly.ok N N g)
    (hn : J ≠ 0) (hy : J.eval y = 0) (hx : g.eval y + x = 0) :
    let M := branchDetCost (N+1)
    ∃ Q : Polynomial Qbar, (BranchSize.atCenter c).poly.ok M M Q ∧ Q ≠ 0 ∧ Q.eval x = 0 := by
  intro M
  let s := BranchSize.atCenter c
  let f := J.map (Polynomial.C : Qbar →+* Polynomial Qbar)
  let p := g.map (Polynomial.C : Qbar →+* Polynomial Qbar) + Polynomial.C Polynomial.X
  refine ⟨f.resultant p,?_,branchShiftResultant_ne J g hn,?_⟩
  · apply s.poly.elim (by change 2 ≤ 3; decide)
    · exact s.poly.poly.mono (s.insertVar hJ) (by omega) (by omega)
    · have h := s.poly.poly.add (s.insertVar hg)
        (s.poly.poly.mono (s.poly.constant s.variableX) hN (Nat.zero_le N))
      exact s.poly.poly.mono h (by omega) le_rfl
  · have hd : f.natDegree ≠ 0 := by
      unfold f
      rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective]
      intro hz
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz,Polynomial.eval_C] at hy
      exact hn ((Polynomial.eq_C_of_natDegree_eq_zero hz).trans (by rw [hy,map_zero]))
    let a := Polynomial.evalRingHom x
    have ha : a.comp Polynomial.C = RingHom.id Qbar := RingHom.ext fun _ => Polynomial.eval_C
    refine branchCommonRoot a y _ _ hd ?_ ?_
    · unfold f
      rw [Polynomial.eval₂_map,ha]
      exact hy
    · unfold p
      rw [Polynomial.eval₂_add,Polynomial.eval₂_map,ha,Polynomial.eval₂_C]
      exact (show g.eval y + a Polynomial.X = 0 by simpa [a] using hx)

/-- Bound all three original homogeneous slots using the same vertical
coefficient equation, then eliminate the centre and sum the integer coefficients. -/
private theorem cubicSlotEquation (c y : Qbar) (N : ℕ) (hN : 1 ≤ N)
    (R : Polynomial ℤ) (hR : BranchSize.integers.poly.ok N N R)
    (hr : R ≠ 0) (hc : Polynomial.aeval c R = 0)
    (J : Polynomial Qbar) (hJ : (BranchSize.atCenter c).poly.ok N N J)
    (hn : J ≠ 0) (hy : J.eval y = 0)
    (g : Polynomial Qbar) (hg : (BranchSize.atCenter c).poly.ok N N g)
    (x : Qbar) (hx : g.eval y + x = 0) :
    let L := N + branchDetCost (N+1)
    let B := branchDetCost (7*L+2)
    branchScalarBound ((2 : ℝ)^(B+B)) x := by
  intro L B
  obtain ⟨Q,hQ,hQ',hxe⟩ := cubicShiftEquation c x y N hN J g hJ hg hn hy hx
  obtain ⟨P,hP,hP',he⟩ := branchEliminateCenter c x L R
    (BranchSize.integers.poly.mono hR (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hr hc Q
    ((BranchSize.atCenter c).poly.mono hQ (Nat.le_add_left _ _) (Nat.le_add_left _ _)) hQ' hxe
  refine ⟨P,hP',he,?_⟩
  calc
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree+1), (2 : ℝ)^B := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast (show (P.coeff i).natAbs ≤ 2^B from hP.2 i)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_add]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast (Nat.succ_le_succ (show P.natDegree ≤ B from hP.1)).trans
          (show B+1 ≤ 2^B from Nat.lt_two_pow_self)) (pow_nonneg (by norm_num) _)

/-- Express the three entries of the inverse shear at one fixed index by
linear polynomials over the centre. -/
private theorem cubicSlotBounds (c : Qbar) (M N : ℕ) (hMN : 6*M+6 ≤ N)
    (R : Polynomial ℤ) (hR : BranchSize.integers.poly.ok N N R)
    (hr : R ≠ 0) (hc : Polynomial.aeval c R = 0)
    (U T : Polynomial Qbar) (hU : (BranchSize.atCenter c).poly.ok M (2*M+1) U)
    (hT : (BranchSize.atCenter c).poly.ok M (2*M+1) T)
    (a : ℤ) (ha : a.natAbs ≤ 2^M) (j : ℕ) (hj : j ≤ 2^M) (y : PowerSeries Qbar) (k : ℕ)
    (J : Polynomial Qbar) (hJ : (BranchSize.atCenter c).poly.ok N N J) (hn : J ≠ 0)
    (hy : J.eval (PowerSeries.coeff k (PowerSeries.C (a : Qbar)*y)) = 0) :
    let L := N + branchDetCost (N+1)
    let B := branchDetCost (7*L+2)
    let C' := PowerSeries.C (a : Qbar)
    let ι := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* PowerSeries Qbar)
    ∀ v ∈ [C'*(ι U-j*y),C'*y,C'*ι T],
      branchScalarBound ((2 : ℝ)^(B+B)) (PowerSeries.coeff k v) := by
  intro L B C' ι v hv
  let s := BranchSize.atCenter c
  have hb := cubicSlotEquation c _ N (by omega) R hR hr hc J hJ hn hy
  have hm (p : Polynomial Qbar) (hp : s.poly.ok M (2*M+1) p) :
      s.poly.ok M (3*M+1) (Polynomial.C ((a : Qbar)*p.coeff k)) := by
    apply s.constant
    exact s.mono (s.mul (s.int _ ha) (hp.2 k)) (by omega) (by simp; omega)
  have hx : s.poly.ok 1 M ((j : Polynomial Qbar)*Polynomial.X) :=
    s.poly.mono (s.poly.mul (s.poly.nat hj) s.variableX) (by omega) (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine hb ((j : Polynomial Qbar)*Polynomial.X - Polynomial.C ((a : Qbar)*U.coeff k))
      (s.poly.mono (s.poly.sub (s.poly.mono hx (show 1 ≤ M+1 by omega) (show M ≤ 3*M+1 by omega))
        (s.poly.mono (hm U hU) (by omega) le_rfl)) (by omega) (by omega)) _ ?_
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_natCast,Polynomial.eval_X,
      Polynomial.eval_C,C',PowerSeries.coeff_C_mul,map_sub,ι,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeff_coe]
    rw [← map_natCast (PowerSeries.C : Qbar →+* PowerSeries Qbar),PowerSeries.coeff_C_mul]
    ring
  · apply hb (-Polynomial.X) (s.poly.mono (s.poly.neg s.variableX) (by omega) (by omega))
    simp [C']
  · apply hb (-Polynomial.C ((a : Qbar)*T.coeff k))
      (s.poly.mono (s.poly.neg (hm T hT)) (by omega) (by omega))
    simp [C',ι]

/-- Choose one integer equation for the finite centre and two polynomials
representing the horizontal branch coordinates. At infinity the centre is zero. -/
private theorem cubicCenterData (G : Equation) (d b e L M : ℕ)
    (hd : 0 < d) (hb : 1 ≤ b) (hbm : b ≤ M) (hne : 0 < 3*e+3*L)
    (hsize : BranchSize.integers.poly.poly.ok M M (branchVertical G 1))
    (u y : PowerSeries Qbar) (K : Type) [Field K] [Algebra Qbar K] (t : K)
    (ht : Transcendental Qbar t) :
    let Z := (PowerSeries.X : PowerSeries Qbar)
    let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) t).toRingHom
    P.natDegree = d → P.Separable →
    ((L = 0 ∧ ∃ c : Qbar, u = PowerSeries.C c + Z^b) ∨ (L = b ∧ u = 1)) →
    MonicChart.branchEquation G d u y (Z^L) = 0 →
    (MonicChart.branchEquation (pderiv 1 G) (d-1) u y (Z^L)).order = ↑e →
    let N := branchDetCost (M+M)
    let ιz := (Polynomial.coeToPowerSeries.ringHom : Polynomial Qbar →+* PowerSeries Qbar)
    ∃ (c : Qbar) (R : Polynomial ℤ) (U T : Polynomial Qbar),
      BranchSize.integers.poly.ok N N R ∧ R ≠ 0 ∧ Polynomial.aeval c R = 0 ∧
      (BranchSize.atCenter c).poly.ok M (2*M+1) U ∧
      (BranchSize.atCenter c).poly.ok M (2*M+1) T ∧
      ιz U = u ∧ ιz T = Z^L := by
  intro Z P hdeg hs hL he hord N ιz
  have hx (c : Qbar) : (BranchSize.atCenter c).poly.ok M (2*M) (Polynomial.X ^ b) := by
    let s := BranchSize.atCenter c
    exact s.poly.mono (s.poly.power s.variableX b) (by omega)
      (by change b*(0+2*1) ≤ _; omega)
  rcases hL with ⟨rfl,c,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_zero] at he hord
    obtain ⟨R,hR,hR',hc⟩ := cubicFiniteCenter G d b e M hd hb (by omega) hsize c y K t ht
      hdeg hs he hord
    let s := BranchSize.atCenter c
    have h₁ : s.ok 1 0 c := ⟨Polynomial.X,BranchSize.integers.variableX,Polynomial.aeval_X _⟩
    exact ⟨c,R,Polynomial.C c + Polynomial.X^b,1,hR,hR',hc,
      s.poly.add (s.poly.mono (s.constant h₁) (by omega) (by omega)) (hx c),
      s.poly.one _ _,by simp [ιz,Z],by simp⟩
  · have h₁ : 1 ≤ N := by
      have : 0 < M := by omega
      change 0 < N
      unfold N branchDetCost
      positivity
    let s := BranchSize.atCenter 0
    exact ⟨0,Polynomial.X,1,Polynomial.X^L,BranchSize.integers.poly.mono
      BranchSize.integers.variableX h₁ (Nat.zero_le _),Polynomial.X_ne_zero,by simp,
      s.poly.one _ _,s.poly.mono (hx _) le_rfl (by omega),by simp,by simp [ιz,Z]⟩

/-- All determinant and convolution costs of one branch fit a fixed
polynomial in the input size, chosen before the equation. -/
private theorem cubicScalarGrowth :
    ∃ l : ℕ, 16 ≤ l ∧ ∀ t : ℕ, 2 ≤ t →
      let M := 10*t^7
      let S := branchSeriesCost M
      let A := S+S*S
      let N := 6*M+6+branchDetCost (M+M)+branchDetCost (branchDiffCost A)
      let B := branchDetCost (7*(N+branchDetCost (N+1))+2)
      B+B ≤ t^l := by
  have m := (BranchGrowth.const 10).mul (BranchGrowth.input.pow 7)
  have s := (BranchGrowth.const 50).mul ((m.add (.const 1)).pow 2)
  have p := s.add (s.mul s)
  have q := ((BranchGrowth.const 2).mul p).add (.const 1)
  have d := (((((q.mul p).add ((p.add (.const 1)).mul ((BranchGrowth.const 40).mul
    (p.pow 2)))).add (p.mul p)).add (q.mul ((p.add p).add ((BranchGrowth.const 3).mul p)))).add
    p).add (.const 6)
  have n := ((((BranchGrowth.const 6).mul m).add (.const 6)).add (m.add m).det).add d.det
  have b := (((BranchGrowth.const 7).mul (n.add (n.add (.const 1)).det)).add (.const 2)).det
  obtain ⟨l,hl⟩ := b.add b
  exact ⟨max l 16,le_max_right _ _,fun t ht => (hl t ht).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left _ _))⟩

/-- Apply the monic coefficient equation, undo the shear, and eliminate the
centre with one exponent for all inputs, all branches and every required index. -/
private theorem cubicScalarJets :
    ∃ l : ℕ, 16 ≤ l ∧ ∀ (f : Equation) (j : ℕ), 3 ≤ f.totalDegree → j ≤ f.totalDegree →
      let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
      let d := f.totalDegree
      let Z := (PowerSeries.X : PowerSeries Qbar)
      G.totalDegree ≤ d → G.coeff (exponent 0 d) ≠ 0 →
      ∀ (t : FractionRing (PowerSeries Qbar)) (b L e : ℕ) (u y : PowerSeries Qbar),
        Transcendental Qbar t → 1 ≤ b → b ≤ d → e ≤ (2*d-1)*b*d →
        ((L = 0 ∧ ∃ c : Qbar, u = PowerSeries.C c + Z^b) ∨ (L = b ∧ u = 1)) →
        let ι := algebraMap (PowerSeries Qbar) (FractionRing (PowerSeries Qbar))
        ι u = t * ι (Z^L) →
        let P := (verticalPolynomial G).map (Polynomial.aeval (R := Qbar) t).toRingHom
        P.natDegree = d → P.Separable →
        MonicChart.branchEquation G d u y (Z^L) = 0 →
        (MonicChart.branchEquation (pderiv 1 G) (d-1) u y (Z^L)).order = ↑e →
        ∃ c : PowerSeries Qbar, IsUnit c ∧
          ∀ v ∈ [c*(u-j*y),c*y,c*Z^L], ∀ k < 3*e+3*L,
            branchScalarBound ((2 : ℝ)^budget f l) (PowerSeries.coeff k v) := by
  obtain ⟨l,hl,hcost⟩ := cubicScalarGrowth
  refine ⟨l,hl,?_⟩
  intro f j hd hj G d Z hG ha t b L e u y ht hb hbd he hL ι hu P hdeg hs hz hord
  let a := G.coeff (exponent 0 d)
  have ha₀ : (a : Qbar) ≠ 0 := Int.cast_ne_zero.mpr ha
  refine ⟨PowerSeries.C (a : Qbar),(isUnit_iff_ne_zero.mpr ha₀).map PowerSeries.C,?_⟩
  intro v hv k hk
  let n := denseSize f+2
  let M := 10*n^7
  let S := branchSeriesCost M
  let A := S+S*S
  let N := 6*M+6+branchDetCost (M+M)+branchDetCost (branchDiffCost A)
  let B := branchDetCost (7*(N+branchDetCost (N+1))+2)
  have hn : 2 ≤ n := by unfold n; omega
  have hnm : n ≤ M := (Nat.le_self_pow (by decide : 7 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10))
  have hdn : d ≤ n := by
    have := (Elimination.denseBounds f).1
    unfold d n
    omega
  have hdm := hdn.trans hnm
  have hkm : k ≤ M := by
    have h₁ : e ≤ 2*n*n*n := he.trans
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hdn)
    have h₂ : L ≤ n := by rcases hL with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    have h₃ : n^3 ≤ n^7 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₄ : n ≤ n^7 := Nat.le_self_pow (by decide) _
    rw [show 2*n*n*n = 2*n^3 by ring] at h₁
    unfold M
    omega
  have hms : M ≤ S :=
    (Nat.le_succ M).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) (M+1)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 50)))
  have hsize : BranchSize.integers.poly.poly.ok M M (branchVertical G 1) :=
    BranchSize.integers.poly.poly.mono (cubicShearBudget f j hj) (by unfold n at hnm; omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 2 ≤ 7)))
  have hcoeff (a : Fin 2 →₀ ℕ) : (G.coeff a).natAbs ≤ 2^M := by
    have h := (hsize.2 (a 1)).2 (a 0)
    rw [branchVertical_coeff,one_pow,mul_one,show exponent (a 0) (a 1) = a by
      ext i; fin_cases i <;> simp [exponent]] at h
    exact h
  obtain ⟨c,R,U,T,hR,hr,hc,hU,hT,eU,eT⟩ := cubicCenterData G d b e L M (by omega)
    hb (by omega) (by omega) hsize u y _ t ht hdeg hs hL hz hord
  let Q := branchPolynomial G d U T
  obtain ⟨hQdeg,hQtop⟩ := cubicBranchTop G d hG a rfl ha U T
  have hQ := cubicSeriesBound G d M hG hdm hcoeff c U T hU hT
  have hsep := cubicSeriesSeparable G d hG U T t
    (by rw [RingHom.comp_apply,RingHom.comp_apply,eU,eT]; exact hu) (by
      rw [RingHom.comp_apply,eT]
      exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries Qbar) _)).mpr
        (pow_ne_zero _ PowerSeries.X_ne_zero)) hs
  have hy : Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom y Q = 0 := by
    rw [MonicChart.branchPolynomial_eval,eU,eT]
    exact hz
  obtain ⟨hH,hm,hHd,hHs,hHy⟩ := cubicScaleMonic c S a ha
    ((hcoeff _).trans (Nat.pow_le_pow_right (by decide) hms)) Q hQ hQtop hsep y hy
  have hma : M ≤ A := hms.trans (Nat.le_add_right _ _)
  obtain ⟨J,hJ,hJ',hy'⟩ := branchCoefficientEquation c A (by omega) _ hH hm
    ((hHd.trans hQdeg).trans_ne (show d ≠ 0 by omega)) hHs _ hHy k (hkm.trans hma)
  have hN : 6*M+6 ≤ N := by unfold N; omega
  have hRN : branchDetCost (M+M) ≤ N := by unfold N; omega
  have hJN : branchDetCost (branchDiffCost A) ≤ N := by unfold N; omega
  have hslot := cubicSlotBounds c M N hN R (BranchSize.integers.poly.mono hR hRN hRN) hr hc U T
    hU hT a (hcoeff _) j ((hj.trans hdm).trans Nat.lt_two_pow_self.le) y k J
    ((BranchSize.atCenter c).poly.mono hJ hJN hJN) hJ' hy'
  obtain ⟨p,hp,hp',hb'⟩ := hslot v (by rw [eU,eT]; exact hv)
  have hbud : B+B ≤ budget f l := hcost n hn
  exact ⟨p,hp,hp',hb'.trans (pow_le_pow_right₀ (by norm_num) hbud)⟩

/-- The odd pole excludes a linear expression in v over the rational subfield.
The remaining polynomial vanishes only when all four coefficients vanish. -/
private theorem cubicSixIndependent {L : Type} [Field L] [Algebra Qbar L] (u v : L)
    (hu : Transcendental Qbar u) (hv : v ∉ IntermediateField.adjoin Qbar {u})
    (z : Fin 6 → Qbar) (h : let i := algebraMap Qbar L
      i (z 0)*u^3 + i (z 1)*u^2 + i (z 2)*u + i (z 3) +
        (i (z 4)*u+i (z 5))*v = 0) : z = 0 := by
  let P := Polynomial.C (z 0)*Polynomial.X^3 + Polynomial.C (z 1)*Polynomial.X^2 +
    Polynomial.C (z 2)*Polynomial.X^1 + Polynomial.C (z 3)*Polynomial.X^0
  let Q := Polynomial.C (z 4)*Polynomial.X^1 + Polynomial.C (z 5)*Polynomial.X^0
  have he : Polynomial.aeval u P + Polynomial.aeval u Q * v = 0 := by
    simpa only [P,Q,map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,
      pow_one,pow_zero,mul_one] using h
  have hQ : Polynomial.aeval u Q = 0 := by
    by_contra hn
    apply hv
    refine (IntermediateField.mem_adjoin_simple_iff Qbar v).mpr ⟨-P,Q,?_⟩
    rw [map_neg,eq_div_iff hn]
    linear_combination he
  rw [hQ,zero_mul,add_zero] at he
  have hP : P = 0 := transcendental_iff_injective.mp hu (he.trans (map_zero _).symm)
  have hQ' : Q = 0 := transcendental_iff_injective.mp hu (hQ.trans (map_zero _).symm)
  have h₁ (n : ℕ) := congrArg (fun p : Polynomial Qbar => p.coeff n) hP
  have h₂ (n : ℕ) := congrArg (fun p : Polynomial Qbar => p.coeff n) hQ'
  funext j
  fin_cases j
  · simpa [P,Polynomial.coeff_C_mul_X_pow] using h₁ 3
  · simpa [P,Polynomial.coeff_C_mul_X_pow] using h₁ 2
  · simpa [P,Polynomial.coeff_C_mul_X_pow] using h₁ 1
  · simpa [P,Polynomial.coeff_C_mul_X_pow] using h₁ 0
  · simpa [Q,Polynomial.coeff_C_mul_X_pow] using h₂ 1
  · simpa [Q,Polynomial.coeff_C_mul_X_pow] using h₂ 0

/-- Coefficient arithmetic for algebraic integers bounded in all complex embeddings. -/
private theorem cubicIntegerSize :
    ∃ s : BranchSize Qbar, s.depth = 0 ∧ ∀ D B z, s.ok D B z ↔
      IsIntegral ℤ z ∧ ∀ σ : Qbar →+* ℂ, ‖σ z‖ ≤ (2 : ℝ)^B := by
  refine ⟨⟨0,fun _ B z => IsIntegral ℤ z ∧ ∀ σ : Qbar →+* ℂ, ‖σ z‖ ≤ (2 : ℝ)^B,
    ?_,?_,?_,?_,?_⟩,rfl,fun _ _ _ => Iff.rfl⟩
  · exact fun h _ hb => ⟨h.1,fun σ => (h.2 σ).trans (pow_le_pow_right₀ (by norm_num) hb)⟩
  · intro B z h
    refine ⟨isIntegral_intCast _,fun σ => ?_⟩
    rw [map_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h
  · exact fun h => ⟨h.1.neg,fun σ => by rw [map_neg,norm_neg]; exact h.2 σ⟩
  · intro I D B m t f ht hf
    refine ⟨IsIntegral.sum _ (fun i hi => (hf i hi).1),fun σ => ?_⟩
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => (hf i hi).2 σ)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)
  · intro D B d b x y hx hy
    refine ⟨hx.1.mul hy.1,fun σ => ?_⟩
    rw [map_mul,norm_mul,zero_mul,add_zero,pow_add]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) (by positivity)

/-- The two exponents index a square of side D+1 containing the support. -/
private theorem cubicSupportSize (P : MvPolynomial (Fin 2) Qbar) {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D+1)^2 := by
  rw [sq,← Finset.card_range (D+1),← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun m => (m 0,m 1))
  · intro m hm
    have ht := (le_totalDegree hm).trans h
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at ht
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show m 0 < D+1 by omega),
      Finset.mem_range.mpr (show m 1 < D+1 by omega)⟩
  · intro m _ l _ he
    ext i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

/-- Multiplication of plane forms costs two bits per degree of the left factor.
The bound uses the support of that factor even for a coefficient of high order. -/
private theorem cubicFormSize :
    ∃ t : BranchSize (MvPolynomial (Fin 2) Qbar), t.depth = 2 ∧
      ∀ D B P, t.ok D B P ↔ P.totalDegree ≤ D ∧
       ∀ m, IsIntegral ℤ (P.coeff m) ∧ ∀ σ : Qbar →+* ℂ, ‖σ (P.coeff m)‖ ≤ (2 : ℝ)^B := by
  obtain ⟨s,hs,he⟩ := cubicIntegerSize
  refine ⟨⟨2,fun D B P => P.totalDegree ≤ D ∧ ∀ m, s.ok 0 B (P.coeff m),
    ?_,?_,?_,?_,?_⟩,rfl,fun D B P => and_congr_right fun _ => forall_congr' fun _ => he _ _ _⟩
  · exact fun h hd hb => ⟨h.1.trans hd,fun i => s.mono (h.2 i) le_rfl hb⟩
  · intro B z h
    rw [← map_intCast (C : Qbar →+* MvPolynomial (Fin 2) Qbar)]
    refine ⟨(totalDegree_C _).le,fun m => ?_⟩
    rw [coeff_C]
    split
    · exact s.int _ h
    · exact s.zero _ _
  · exact fun h => ⟨by rw [totalDegree_neg]; exact h.1,fun i => by
      rw [coeff_neg]; exact s.neg (h.2 i)⟩
  · intro I D B m t f ht hf
    refine ⟨totalDegree_finsetSum_le (fun i hi => (hf i hi).1),fun i => ?_⟩
    rw [coeff_sum]
    exact s.sum _ _ ht (fun j hj => (hf j hj).2 _)
  · intro D B d b P Q hP hQ
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),fun i => ?_⟩
    have hc := (cubicSupportSize P hP.1).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self 2)
    rw [← pow_mul,mul_comm D] at hc
    rw [mul_comm P,P.as_sum,Finset.mul_sum,coeff_sum]
    apply s.sum _ _ hc
    intro j hj
    rw [coeff_mul_monomial']
    split
    · exact s.mono (s.mul (hQ.2 _) (hP.2 _)) (by decide) (by simp [add_comm])
    · exact s.zero _ _

/-- Solve an independent family of plane coefficient columns by a square minor.
Rows are restricted to the finite union of the supports of the columns. -/
private theorem cubicCoefficientMinor {I : Type} [Fintype I] (f : Equation) (k : ℕ)
    (P : I → MvPolynomial (Fin 2) Qbar) (R : MvPolynomial (Fin 2) Qbar)
    (hc : Fintype.card I ≤ budget f k)
    (hP : ∀ i m, IsIntegral ℤ ((P i).coeff m) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ ((P i).coeff m)‖ ≤ (2 : ℝ)^budget f k)
    (hR : ∀ m, IsIntegral ℤ (R.coeff m) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (R.coeff m)‖ ≤ (2 : ℝ)^budget f k)
    (hl : ∀ y : I → Qbar, ∑ i, C (y i) * P i = 0 → y = 0)
    (x : I → Qbar) (hx : ∑ i, C (x i) * P i = R) (i : I) :
    ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x i*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
        ‖σ (x i*q)‖ ≤ (2 : ℝ)^budget f (k+k+1) := by
  classical
  let S := Finset.univ.biUnion fun i => (P i).support
  let A : Matrix S I Qbar := Matrix.of fun m i => (P i).coeff m.val
  have ha : LinearIndependent Qbar A.col := by
    apply Fintype.linearIndependent_iff.mpr
    intro y hy j
    suffices y = 0 from congrFun this j
    apply hl
    ext m
    rw [coeff_sum]
    simp only [coeff_C_mul]
    by_cases hm : m ∈ S
    · have h := congrFun hy (⟨m,hm⟩ : S)
      rw [Finset.sum_apply] at h
      exact h
    · apply Finset.sum_eq_zero
      intro l _
      rw [notMem_support_iff.mp (show m ∉ (P l).support from
        fun h => hm (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,h⟩)),mul_zero]
  obtain ⟨r,hr⟩ := pivotRows A ha
  let U := A.submatrix r id
  let v : I → Qbar := fun j => R.coeff (r j).val
  have he : U.mulVec x = v := by
    funext j
    change ∑ l, (P l).coeff (r j).val * x l = R.coeff (r j).val
    rw [← hx,coeff_sum]
    exact Finset.sum_congr rfl (fun l _ => by rw [coeff_C_mul,mul_comm])
  have hd : x i*U.det = (U.updateCol i v).det := by
    rw [← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,← he,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,mul_comm]
  obtain ⟨hu,hu'⟩ := minorBound U ((2 : ℝ)^budget f k) (fun i j => hP j _)
  obtain ⟨hw,hw'⟩ := minorBound (U.updateCol i v) ((2 : ℝ)^budget f k) (by
    intro d j
    rw [Matrix.updateCol_apply]
    split
    · exact hR _
    · exact hP _ _)
  refine ⟨U.det,hr,hu,?_⟩
  rw [hd]
  have hL := cubicMinorCost f k _ hc
  exact ⟨hw,fun σ => ⟨(hu' σ).trans hL,(hw' σ).trans hL⟩⟩

/-- Coefficient comparison modulo the plane equation includes the quotient as
extra unknowns. Its degree is bounded by the degree of the cleared identity. -/
private theorem cubicModuloMinor {I : Type} [Fintype I] {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) (k D : ℕ)
    (P : I → MvPolynomial (Fin 2) Qbar) (R : MvPolynomial (Fin 2) Qbar)
    (hc : Fintype.card I + (D+1)^2 ≤ budget f k) (hs : denseSize f ≤ budget f k)
    (hP : ∀ i, (P i).totalDegree ≤ D ∧ ∀ m, IsIntegral ℤ ((P i).coeff m) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ ((P i).coeff m)‖ ≤ (2 : ℝ)^budget f k)
    (hR : R.totalDegree ≤ D ∧ ∀ m, IsIntegral ℤ (R.coeff m) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (R.coeff m)‖ ≤ (2 : ℝ)^budget f k)
    (hl : ∀ y : I → Qbar, aeval ![r,s] (∑ i, C (y i) * P i) = 0 → y = 0)
    (x : I → Qbar) (hx : aeval ![r,s] (∑ i, C (x i) * P i) = aeval ![r,s] R) (i : I) :
    ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x i*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
        ‖σ (x i*q)‖ ≤ (2 : ℝ)^budget f (k+k+1) := by
  classical
  let F := MvPolynomial.map (Int.castRingHom Qbar) f
  let ψ := aeval (R := Qbar) ![r,s]
  have hker (A) : ψ A = 0 ↔ F ∣ A := by
    change A ∈ RingHom.ker ψ ↔ _
    rw [show RingHom.ker ψ = Ideal.span {F} from chartKernel hi M r s hr hf,
      Ideal.mem_span_singleton]
  have hF : F ≠ 0 := hi.ne_zero
  obtain ⟨n,E,hn,hE,he⟩ := cubicColumns D
  let H := fun z : Fin n → Qbar => ∑ j, monomial (E j) (z j)
  let U := fun y : I → Qbar => ∑ j, C (y j) * P j
  obtain ⟨B,hB⟩ := (hker (R - U x)).mp (by rw [map_sub,show ψ (U x) = ψ R from hx,sub_self])
  have hdeg : B.totalDegree ≤ D := by
    by_cases h : B = 0
    · simp [h]
    have hu : (U x).totalDegree ≤ D := totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact (hP i).1)
    have h' := (totalDegree_sub R (U x)).trans (max_le hR.1 hu)
    rw [hB,totalDegree_mul_of_isDomain hF h] at h'
    omega
  obtain ⟨z,hz⟩ := (cubicColumnForms E hE he).2.1 B hdeg
  let V := Sum.elim P (fun j => F * monomial (E j) 1)
  have heq (y : I ⊕ Fin n → Qbar) :
      ∑ j, C (y j) * V j = U (y ∘ Sum.inl) + F * H (y ∘ Sum.inr) := by
    rw [Fintype.sum_sum_type]
    congr 1
    unfold H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change C _ * (F * monomial _ 1) = _
    rw [mul_left_comm,C_mul_monomial,mul_one]
    rfl
  refine cubicCoefficientMinor f k V R ?_ ?_ hR.2 ?_ (Sum.elim x z) ?_ (Sum.inl i)
  · rw [Fintype.card_sum,Fintype.card_fin]
    exact (Nat.add_le_add_left hn _).trans hc
  · rintro (j|j) m
    · exact (hP j).2 m
    change IsIntegral ℤ ((F * monomial (E j) 1).coeff m) ∧ _
    simp only [V,Sum.elim_inr,coeff_mul_monomial',mul_one]
    split
    · rw [show F = MvPolynomial.map (Int.castRingHom Qbar) f from rfl,coeff_map,
        Int.coe_castRingHom]
      refine ⟨isIntegral_intCast _,fun σ => ?_⟩
      rw [map_intCast,Complex.norm_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact_mod_cast (((Elimination.denseBounds f).2 _).trans (Nat.pow_le_pow_right
        (by decide) hs))
    · exact ⟨isIntegral_zero,fun σ => by rw [map_zero,norm_zero]; positivity⟩
  · intro y hy
    rw [heq] at hy
    have hy₁ := hl (y ∘ Sum.inl) (by
      apply (hker _).mpr
      change F ∣ U (y ∘ Sum.inl)
      rw [eq_neg_of_add_eq_zero_left hy]
      exact dvd_neg.mpr (dvd_mul_right _ _))
    rw [hy₁,show U 0 = 0 by simp [U],zero_add] at hy
    have hy₂ := (mul_eq_zero.mp hy).resolve_left hF
    funext j
    cases j with
    | inl j => exact congrFun hy₁ j
    | inr j =>
      have h := congrArg (fun A : MvPolynomial (Fin 2) Qbar => A.coeff (E j)) hy₂
      simpa [H,coeff_monomial,hE.eq_iff] using h
  · rw [heq]
    change U x + F * H z = R
    rw [show H z = B from hz,← hB,add_sub_cancel]

/-- Clear a finite collection of algebraic denominators. Each cleared entry
uses one numerator and all the other denominators, at the same total cost. -/
private theorem cubicClearMinors (S : Finset Qbar) (b : ℕ)
    (h : ∀ z ∈ S, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (z*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^b ∧ ‖σ (z*q)‖ ≤ (2 : ℝ)^b) :
    ∃ D : Qbar, D ≠ 0 ∧ ∀ z ∈ S, IsIntegral ℤ (D*z) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (D*z)‖ ≤ (2 : ℝ)^(S.card*b) := by
  classical
  choose d hn hd hz hσ using fun i : S => h i i.property
  obtain ⟨s,hs,he⟩ := cubicIntegerSize
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hn i),fun z hS => ?_⟩
  let j : S := ⟨z,hS⟩
  let v : S → Qbar := fun i => if i = j then z*d i else d i
  have hv : ∀ i ∈ Finset.univ, s.ok 0 b (v i) := by
    intro i _
    rw [he]
    unfold v
    split
    · subst i
      exact ⟨hz j,fun σ => (hσ j σ).2⟩
    · exact ⟨hd i,fun σ => (hσ i σ).1⟩
  have hprod := s.prod _ _ hv
  rw [Finset.card_univ,Fintype.card_coe,mul_zero,mul_zero,add_zero,he] at hprod
  have heq : (∏ i, d i)*z = ∏ i, v i := by
    rw [← Finset.prod_erase_mul _ v (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ d (Finset.mem_univ j)]
    have he' : ∏ i ∈ Finset.univ.erase j, v i = ∏ i ∈ Finset.univ.erase j, d i :=
      Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
    rw [he',show v j = z*d j from ite_eq_left rfl]
    ring
  rwa [heq]

/-- Clear the three forms together so every triple product acquires the same
scalar. The degree and the resulting coefficient budget hold simultaneously. -/
private theorem cubicClearForms (f : Equation) (b : ℕ) (A B C' : MvPolynomial (Fin 2) Qbar)
    (hd : ∀ P ∈ [A,B,C'], P.totalDegree ≤ 3*(f.totalDegree-2))
    (h : ∀ P ∈ [A,B,C'], ∀ m, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧
      IsIntegral ℤ (P.coeff m*q) ∧ ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^b ∧
        ‖σ (P.coeff m*q)‖ ≤ (2 : ℝ)^b) :
    let t := denseSize f+2
    ∃ d : Qbar, d ≠ 0 ∧ ∀ P ∈ [A,B,C'], (C d*P).totalDegree ≤ 3*t ∧
      ∀ m, IsIntegral ℤ ((C d*P).coeff m) ∧
        ∀ σ : Qbar →+* ℂ, ‖σ ((C d*P).coeff m)‖ ≤ (2 : ℝ)^(3*(3*t)^2*b) := by
  classical
  intro t
  let S := A.coeffs ∪ B.coeffs ∪ C'.coeffs
  have hmem (z) : z ∈ S ↔ ∃ P ∈ [A,B,C'], z ∈ P.coeffs := by simp [S]
  have hc : S.card ≤ 3*(3*t)^2 := by
    have h₁ := cubicCoeffCount f A (hd _ (by simp))
    have h₂ := cubicCoeffCount f B (hd _ (by simp))
    have h₃ := cubicCoeffCount f C' (hd _ (by simp))
    refine ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      (Finset.card_union_le _ _) _)).trans ?_
    unfold t
    omega
  obtain ⟨d,hne,hD⟩ := cubicClearMinors S b (by
    intro z hz
    obtain ⟨P,hP,hz⟩ := (hmem _).mp hz
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hz
    exact h _ hP m)
  refine ⟨d,hne,fun P hP => ⟨(totalDegree_mul _ _).trans ?_,fun m => ?_⟩⟩
  · rw [totalDegree_C,zero_add]
    have := (Elimination.denseBounds f).1
    exact (hd _ hP).trans (Nat.mul_le_mul_left _ (by unfold t; omega))
  · rw [coeff_C_mul]
    by_cases hm : P.coeff m = 0
    · rw [hm,mul_zero]
      exact ⟨isIntegral_zero,fun σ => by rw [map_zero,norm_zero]; positivity⟩
    have hx := hD _ ((hmem _).mpr ⟨P,hP,mem_coeffs_iff.mpr ⟨m,mem_support_iff.mpr hm,rfl⟩⟩)
    exact ⟨hx.1,fun σ => (hx.2 σ).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ hc))⟩

/-- The six cleared columns have a common degree and coefficient bound.
Their evaluations are independent after removing the common cube. -/
private theorem cubicSixMinor {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (A B V : MvPolynomial (Fin 2) Qbar) (k m b : ℕ)
    (hk : 6+(m+m+m+1)^2 ≤ budget f k) (hs : denseSize f ≤ budget f k)
    (hb : b+b+b+2*m+2*(m+m) ≤ budget f k)
    (h : ∀ H ∈ [A,B,V], H.totalDegree ≤ m ∧ ∀ a, IsIntegral ℤ (H.coeff a) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ (H.coeff a)‖ ≤ (2 : ℝ)^b)
    (u v : M.K) (hu : Transcendental Qbar u) (hv : v ∉ IntermediateField.adjoin Qbar {u})
    (he : let ψ := aeval ![r,s]
      ψ A ≠ 0 ∧ ψ B = u*ψ A ∧ ψ V = v*ψ A)
    (x : Fin 6 → Qbar) (hx : let i := algebraMap Qbar M.K
      v^2 = i (x 0)*u^3 + i (x 1)*u^2 + i (x 2)*u + i (x 3) +
        (i (x 4)*u+i (x 5))*v) (j : Fin 6) :
    ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (x j*q) ∧
      ∀ σ : Qbar →+* ℂ, ‖σ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
        ‖σ (x j*q)‖ ≤ (2 : ℝ)^budget f (k+k+1) := by
  let ψ := aeval (R := Qbar) ![r,s]
  let i := algebraMap Qbar M.K
  let P : Fin 6 → MvPolynomial (Fin 2) Qbar :=
    ![B*B*B,B*B*A,B*A*A,A*A*A,B*V*A,V*A*A]
  obtain ⟨t,ht,hq⟩ := cubicFormSize
  have h₀ (H) (hH : H ∈ [A,B,V]) := (hq m b H).mpr (h H hH)
  have h₁ (H) (hH : H ∈ [A,B,V]) (G) (hG : G ∈ [A,B,V]) (J) (hJ : J ∈ [A,B,V]) :
      t.ok (m+m+m) (budget f k) (H*G*J) :=
    t.mono (t.mul (t.mul (h₀ H hH) (h₀ G hG)) (h₀ J hJ)) le_rfl (by rw [ht]; omega)
  have hA : ψ A ≠ 0 := he.1
  have hB : ψ B = u*ψ A := he.2.1
  have hV : ψ V = v*ψ A := he.2.2
  have hsum (y : Fin 6 → Qbar) : ψ (∑ l, C (y l)*P l) =
      (i (y 0)*u^3 + i (y 1)*u^2 + i (y 2)*u + i (y 3) +
        (i (y 4)*u+i (y 5))*v) * ψ A ^ 3 := by
    have hC (z : Qbar) : ψ (C z) = i z := aeval_C _ _
    simp only [Fin.sum_univ_succ,P,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,map_add,map_mul,hC,hB,hV]
    ring!
  refine cubicModuloMinor hi M r s hr hf k (m+m+m) P (V*V*A) (by simpa using hk) hs
    ?_ ((hq _ _ _).mp (h₁ _ (by simp) _ (by simp) _ (by simp))) ?_ x ?_ j
  · intro l
    apply (hq _ _ _).mp
    fin_cases l <;> exact h₁ _ (by simp) _ (by simp) _ (by simp)
  · intro y hy
    apply cubicSixIndependent u v hu hv y
    change ψ _ = 0 at hy
    rw [hsum] at hy
    exact (mul_eq_zero.mp hy).resolve_right (pow_ne_zero _ hA)
  · change ψ _ = ψ _
    dsimp only at hx
    rw [hsum,← show v^2 = i (x 0)*u^3 + i (x 1)*u^2 + i (x 2)*u + i (x 3) +
      (i (x 4)*u+i (x 5))*v from hx,map_mul,map_mul,hV]
    ring

/-- A bounded ratio whose value is in the given number field gives a small
coefficient there. Every complex embedding extends to the algebraic closure. -/
private theorem cubicSmallOfMinor {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar)
    (f : Equation) (k : ℕ) (hd : Module.finrank ℚ K ≤ f.totalDegree) (x : K)
    (h : ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (σ x*q) ∧
      ∀ τ : Qbar →+* ℂ, ‖τ q‖ ≤ (2 : ℝ)^budget f k ∧
        ‖τ (σ x*q)‖ ≤ (2 : ℝ)^budget f k) :
    small (budget f (k+7)) x := by
  have hx : (minpoly ℚ (σ x)).natDegree ≤ f.totalDegree := by
    rw [← RingHom.toRatAlgHom_apply,minpoly.algHom_eq _ σ.toRatAlgHom.injective]
    exact (minpoly.natDegree_le x).trans hd
  obtain ⟨D,hD,hsize,hi,hσ⟩ := smallCubicMinor f k _ hx h
  let _ := σ.toAlgebra
  refine ⟨D,hD,hsize,?_,fun τ => ?_⟩
  · apply (isIntegral_algebraMap_iff (R := ℤ) (B := Qbar)).mp
    rw [map_mul,map_natCast]
    exact hi
  · let _ := τ.toAlgebra
    have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
    let ρ : Qbar →ₐ[K] ℂ := IsAlgClosed.lift
    have ht : ρ (σ x) = τ x := ρ.commutes x
    have h' := hσ ρ.toRingHom
    rw [map_mul,map_natCast] at h' ⊢
    rw [← ht]
    exact h'

/-- One exponent covers the quotient columns and every coefficient of the
triple products, independently of the curve or its field of definition. -/
private theorem cubicSixGrowth (a : ℕ) :
    ∃ k : ℕ, a ≤ k ∧ ∀ t : ℕ, 2 ≤ t →
      let m := 3*t
      let b := 3*m^2*t^a
      6+(m+m+m+1)^2 ≤ t^k ∧ t ≤ t^k ∧ b+b+b+2*m+2*(m+m) ≤ t^k := by
  have m := (BranchGrowth.const 3).mul BranchGrowth.input
  have b := ((BranchGrowth.const 3).mul (m.pow 2)).mul (BranchGrowth.input.pow a)
  have d := (BranchGrowth.const 6).add ((((m.add m).add m).add (.const 1)).pow 2)
  have e := (((b.add b).add b).add ((BranchGrowth.const 2).mul m)).add
    ((BranchGrowth.const 2).mul (m.add m))
  obtain ⟨k,hk⟩ := (d.add BranchGrowth.input).add e
  refine ⟨max a k,le_max_left _ _,fun t ht => ?_⟩
  have h := (hk t ht).trans (Nat.pow_le_pow_right (by omega) (le_max_right a k))
  dsimp only at h ⊢
  omega

/-- Descend the coefficient estimates of the adjoints to any realization of
their common field. Injectivity also preserves their actual support. -/
private theorem cubicShortForm {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar)
    (f : Equation) (a : ℕ) (hd : Module.finrank ℚ K ≤ f.totalDegree)
    (P : MvPolynomial (Fin 2) K) (H : MvPolynomial (Fin 2) Qbar) (he : MvPolynomial.map σ P = H)
    (hH : H.totalDegree ≤ 3*(f.totalDegree-2))
    (h : ∀ m, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (H.coeff m*q) ∧
      ∀ τ : Qbar →+* ℂ, ‖τ q‖ ≤ (2 : ℝ)^budget f a ∧
        ‖τ (H.coeff m*q)‖ ≤ (2 : ℝ)^budget f a) :
    P.totalDegree ≤ 3*(f.totalDegree-2) ∧ ∀ m, small (budget f (a+7)) (P.coeff m) := by
  subst H
  unfold totalDegree at hH
  rw [support_map_of_injective P σ.injective] at hH
  refine ⟨hH,fun m => cubicSmallOfMinor σ f a hd _ ?_⟩
  simpa only [coeff_map] using h m

/-- The coefficients of the six-term relation satisfy a uniform bound in K.
Use the same multiplier on the three adjoints before taking any products. -/
private theorem cubicSixBounds (a : ℕ) :
    ∃ k : ℕ, a+7 ≤ k ∧ ∀ {f : Equation}, AbsolutelyIrreducible f →
      ∀ (M : CurveModel) (r s : M.K), Transcendental Qbar r →
      eval₂ (Int.castRingHom M.K) ![r,s] f = 0 →
      ∀ (A B V : MvPolynomial (Fin 2) Qbar),
      (∀ H ∈ [A,B,V], H.totalDegree ≤ 3*(f.totalDegree-2)) →
      (∀ H ∈ [A,B,V], ∀ m, ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (H.coeff m*q) ∧
        ∀ τ : Qbar →+* ℂ, ‖τ q‖ ≤ (2 : ℝ)^budget f a ∧
          ‖τ (H.coeff m*q)‖ ≤ (2 : ℝ)^budget f a) →
      let ψ := aeval ![r,s]
      ∀ u v : M.K, ψ A ≠ 0 → u = ψ B / ψ A → v = ψ V / ψ A →
      Transcendental Qbar u → v ∉ IntermediateField.adjoin Qbar {u} →
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar),
      Module.finrank ℚ K ≤ f.totalDegree →
      let i := (algebraMap Qbar M.K).comp σ
      ∀ c₃ c₂ c₁ c₀ b₁ b₀ : K,
      v^2 = i c₃*u^3 + i c₂*u^2 + i c₁*u + i c₀ + (i b₁*u+i b₀)*v →
      ∀ z ∈ [c₃,c₂,c₁,c₀,b₁,b₀], small (budget f k) z := by
  obtain ⟨k,hk,hb⟩ := cubicSixGrowth a
  refine ⟨k+k+1+7,by omega,?_⟩
  intro f hi M r s hr hf A B V hd h ψ u v hA hu hv ht hn K _ _ σ hK i c₃ c₂ c₁ c₀ b₁ b₀ he
  obtain ⟨d,hne,hD⟩ := cubicClearForms f (budget f a) A B V hd h
  let t := denseSize f+2
  obtain ⟨h₁,h₂,h₃⟩ := hb t (by unfold t; omega)
  let x : Fin 6 → K := ![c₃,c₂,c₁,c₀,b₁,b₀]
  have hx (j : Fin 6) : small (budget f (k+k+1+7)) (x j) := by
    apply cubicSmallOfMinor σ f _ hK
    refine cubicSixMinor hi M r s hr hf (C d*A) (C d*B) (C d*V) k (3*t)
      (3*(3*t)^2*t^a) h₁ ((show denseSize f ≤ t by unfold t; omega).trans h₂) h₃ ?_
      u v ht hn ?_ (σ ∘ x) he j
    · intro H hH
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
      rcases hH with rfl|rfl|rfl
      · exact hD A (by simp)
      · exact hD B (by simp)
      · exact hD V (by simp)
    · change ψ _ ≠ 0 ∧ ψ _ = u*ψ _ ∧ ψ _ = v*ψ _
      have hh : ψ (C d) ≠ 0 := by
        unfold ψ
        rw [aeval_C]
        exact (map_ne_zero_iff _ (algebraMap Qbar M.K).injective).mpr hne
      rw [map_mul,map_mul,map_mul,← (eq_div_iff hA).mp hu,← (eq_div_iff hA).mp hv]
      exact ⟨mul_ne_zero hh hA,mul_left_comm _ _ _,mul_left_comm _ _ _⟩
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hx 0
  · exact hx 1
  · exact hx 2
  · exact hx 3
  · exact hx 4
  · exact hx 5

/-- Multiply two short field elements using the product of the denominators. -/
private theorem cubicSmallMul {K : Type} [Field K] {a b : ℕ} {x y : K}
    (hx : small a x) (hy : small b y) : small (a+b) (x*y) := by
  obtain ⟨d,hd,hd',hi,h⟩ := hx
  obtain ⟨e,he,he',hj,g⟩ := hy
  refine ⟨d*e,Nat.mul_pos hd he,by rw [pow_add]; exact Nat.mul_le_mul hd' he',?_⟩
  rw [Nat.cast_mul,mul_mul_mul_comm]
  refine ⟨hi.mul hj,fun τ => ?_⟩
  rw [map_mul,norm_mul,pow_add]
  exact mul_le_mul (h τ) (g τ) (norm_nonneg _) (by positivity)

/-- Clearing a sum uses the two cross-products and one additional bit. -/
private theorem cubicSmallAdd {K : Type} [Field K] {a b : ℕ} {x y : K}
    (hx : small a x) (hy : small b y) : small (a+b+1) (x+y) := by
  obtain ⟨d,hd,hd',hi,h⟩ := hx
  obtain ⟨e,he,he',hj,g⟩ := hy
  refine ⟨d*e,Nat.mul_pos hd he,(Nat.mul_le_mul hd' he').trans ?_,?_⟩
  · rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.cast_mul,show (d : K)*e*(x+y) = (d*x)*e+d*(e*y) by ring]
  refine ⟨(hi.mul (isIntegral_natCast _)).add ((isIntegral_natCast _).mul hj),fun τ => ?_⟩
  rw [map_add,pow_succ,mul_two,pow_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast]
    exact mul_le_mul (h τ) (by exact_mod_cast he') (by positivity) (by positivity)
  · rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hd') (g τ) (norm_nonneg _) (by positivity)

/-- Both rational factors in completion of the square cost at most two bits. -/
private theorem cubicSmallDiv {K : Type} [Field K] [CharZero K] {b : ℕ} {x : K}
    (hx : small b x) (d : ℕ) (hd : 0 < d) (hle : d ≤ 4) : small (b+2) (x/d) := by
  rw [div_eq_mul_inv]
  apply cubicSmallMul hx
  refine ⟨d,hd,hle,?_⟩
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne')]
  exact ⟨isIntegral_one,fun τ => by rw [map_one,norm_one]; norm_num⟩

/-- Bounds for the three coefficients of the monic completed cubic. -/
private theorem cubicCompletedBounds {K : Type} [Field K] [NumberField K] (f : Equation) (k : ℕ)
    (c₃ c₂ c₁ c₀ b₁ b₀ : K)
    (h : ∀ z ∈ [c₃,c₂,c₁,c₀,b₁,b₀], small (budget f k) z) :
    ∀ z ∈ [c₂+b₁^2/4,c₃*(c₁+b₁*b₀/2),c₃^2*(c₀+b₀^2/4)], small (budget f (k+3)) z := by
  have h₃ := h c₃ (by simp)
  have h₂ := h c₂ (by simp)
  have h₁ := h c₁ (by simp)
  have h₀ := h c₀ (by simp)
  have hb := h b₁ (by simp)
  have hc := h b₀ (by simp)
  have hA := cubicSmallAdd h₂ (cubicSmallDiv (cubicSmallMul hb hb) 4 (by decide) le_rfl)
  have hB := cubicSmallMul h₃ (cubicSmallAdd h₁
    (cubicSmallDiv (cubicSmallMul hb hc) 2 (by decide) (by decide)))
  have hC := cubicSmallMul (cubicSmallMul h₃ h₃) (cubicSmallAdd h₀
    (cubicSmallDiv (cubicSmallMul hc hc) 4 (by decide) le_rfl))
  norm_num only [Nat.cast_ofNat] at hA hB hC
  have hpos : 1 ≤ budget f k := Nat.one_le_pow _ _ (by omega)
  have hle : 8*budget f k ≤ budget f (k+3) := by
    unfold budget
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2 ≤ denseSize f+2 by omega) 3)
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,or_false,sq] at hz
  rcases hz with rfl|rfl|rfl
  · exact enlargeCubicBudget (by omega) hA
  · exact enlargeCubicBudget (by omega) hB
  · exact enlargeCubicBudget (by omega) hC

/-- Multiplying the numerator of u by the leading cubic coefficient fits
within the same enlargement as the completed coefficients. -/
private theorem cubicShortPair {K : Type} [Field K] (f : Equation) (b k : ℕ)
    (hk : b ≤ k) (A B : MvPolynomial (Fin 2) K) (c : K) (hc : small (budget f k) c)
    (hA : A.totalDegree ≤ 3*(f.totalDegree-2) ∧ ∀ m, small (budget f b) (A.coeff m))
    (hB : B.totalDegree ≤ 3*(f.totalDegree-2) ∧ ∀ m, small (budget f b) (B.coeff m)) :
    ∀ H ∈ [C c*A,B], H.totalDegree ≤ 3*(f.totalDegree-2) ∧
      ∀ m, small (budget f (k+3)) (H.coeff m) := by
  have h₁ : budget f b ≤ budget f k := Nat.pow_le_pow_right (by omega) hk
  have h₂ := scaledBudget f k
  intro H hH
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hH
  rcases hH with rfl|rfl
  · refine ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hA.1),fun m => ?_⟩
    rw [coeff_C_mul]
    exact enlargeCubicBudget (by omega) (cubicSmallMul hc (hA.2 m))
  · exact ⟨hB.1,fun m => enlargeCubicBudget (by omega) (hB.2 m)⟩

/-- Collect also zero, to cover all coefficients outside the projection rectangle. -/
private theorem cubicProjectionSet {K : Type} [Field K] (f : Equation) (k : ℕ) (hk : 4 ≤ k)
    (p : Polynomial (Polynomial K)) (h₁ : p.natDegree ≤ f.totalDegree)
    (h₂ : ∀ n, (p.coeff n).natDegree ≤ 2*f.totalDegree)
    (hp : ∀ n l, small (budget f k) ((p.coeff n).coeff l)) (a b c : K)
    (hg : ∀ z ∈ [a,b,c], small (budget f k) z) :
    ∃ S : Finset K, S.card ≤ budget f k ∧ (∀ z ∈ S, small (budget f k) z) ∧
      (∀ z ∈ [a,b,c], z ∈ S) ∧ ∀ n l, (p.coeff n).coeff l ∈ S := by
  classical
  let d := f.totalDegree
  let R := Finset.range (d+1) ×ˢ Finset.range (2*d+1)
  let S := R.image fun v => (p.coeff v.1).coeff v.2
  have hmem (z) : z ∈ insert 0 (insert a (insert b (insert c S))) ↔
      z = 0 ∨ z ∈ [a,b,c] ∨ z ∈ S := by simp [or_assoc]
  have hz : small (budget f k) (0 : K) := by
    refine ⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
    simp [isIntegral_zero]
  refine ⟨insert 0 (insert a (insert b (insert c S))),?_,fun z h => ?_,
    fun z h => (hmem _).mpr (.inr (.inl h)),fun n l => ?_⟩
  · have hc : S.card ≤ (d+1)*(2*d+1) := Finset.card_image_le.trans (by
      rw [Finset.card_product,Finset.card_range,Finset.card_range])
    have ht : d+1 ≤ denseSize f := (Elimination.denseBounds f).1
    have hn : (d+1)*(2*d+1)+4 ≤ (denseSize f+2)^4 := by
      have h := Nat.mul_le_mul ht (show 2*d+1 ≤ 2*denseSize f by omega)
      nlinarith [Nat.zero_le (denseSize f ^ 3),Nat.zero_le (denseSize f ^ 4)]
    refine le_trans ?_ (hn.trans (Nat.pow_le_pow_right (by omega) hk))
    have := Finset.card_insert_le 0 (insert a (insert b (insert c S)))
    have := Finset.card_insert_le a (insert b (insert c S))
    have := Finset.card_insert_le b (insert c S)
    have := Finset.card_insert_le c S
    omega
  · rcases (hmem _).mp h with rfl|h|h
    · exact hz
    · exact hg _ h
    · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
      exact hp _ _
  · apply (hmem _).mpr
    by_cases hn : n ≤ d
    · by_cases hl : l ≤ 2*d
      · exact .inr (.inr (Finset.mem_image.mpr ⟨(n,l),Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hl)⟩,rfl⟩))
      · exact .inl (Polynomial.coeff_eq_zero_of_natDegree_lt ((h₂ n).trans_lt (lt_of_not_ge hl)))
    · left
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₁.trans_lt (lt_of_not_ge hn)),
        Polynomial.coeff_zero]

/-- With pole order at most two the reciprocal chart gives twice the usual
triangle bound. No generator assumption on x is necessary. -/
private theorem cubicProjectionTriangle {K : Type} [Field K] [Algebra Qbar K] (t x : K)
    (ht : Transcendental Qbar t) (hf : Module.Finite (IntermediateField.adjoin Qbar {t}) K)
    (hx : x ∈ parameterRing t) (hx' : t⁻¹^2*x ∈ parameterRing t⁻¹) (n : ℕ) :
    ((cubicPlanePoly t x).coeff n).natDegree ≤ 2*((cubicPlanePoly t x).natDegree-n) := by
  have he : IntermediateField.adjoin Qbar {t⁻¹} = IntermediateField.adjoin Qbar {t} := by
    apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
    · exact (IntermediateField.adjoin Qbar {t}).inv_mem
        (IntermediateField.mem_adjoin_simple_self _ _)
    · simpa using (IntermediateField.adjoin Qbar {t⁻¹}).inv_mem
        (IntermediateField.mem_adjoin_simple_self _ _)
  have hi := (cubicPlaneCoefficients _ _ (parameterInv t ht hf).1 hx').2.2 n
  rw [he] at hi
  let E := IntermediateField.adjoin Qbar {t}
  let c : IntermediateField.adjoin Qbar {t} :=
    ⟨t⁻¹^(2 : ℕ),pow_mem (E.inv_mem (IntermediateField.mem_adjoin_simple_self _ _)) 2⟩
  have ht' : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hne : c ≠ 0 := fun h => pow_ne_zero 2 (inv_ne_zero ht') (congrArg Subtype.val h)
  have hmul : t⁻¹^2*x = c • x := rfl
  conv_rhs at hi => rw [hmul,IsIntegrallyClosed.minpoly_smul hne (Algebra.IsIntegral.isIntegral _),
    Polynomial.coeff_scaleRoots]
  obtain ⟨_,hd,hc⟩ := cubicPlaneCoefficients t x ht hx
  apply (parameterDegree_iff t ht _ _).mp
  rw [hd,hc,pow_mul,Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨_,hi.trans ?_⟩
  rw [IntermediateField.coe_mul,IntermediateField.coe_pow,mul_comm]

/-- The monic integral projection equation generates the full evaluation kernel. -/
private theorem cubicProjectionKernel (M : CurveModel) (t x : M.K)
    (ht : Transcendental Qbar t) (hx : x ∈ parameterRing t)
    (p : Polynomial (Polynomial Qbar)) :
    p.eval₂ (Polynomial.aeval t).toRingHom x = 0 ↔ cubicPlanePoly t x ∣ p := by
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  have : Module.IsTorsionFree (Polynomial Qbar) M.K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (transcendental_iff_injective.mp ht)
  have hi : IsIntegral (Polynomial Qbar) x := hx
  exact minpoly.isIntegrallyClosed_dvd_iff hi p

/-- Every automorphism over the coefficient field fixes the projection equation.
Transport the action through the plane chart, keeping the rational expression A/B. -/
private theorem cubicProjectionDescent {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hrs : IntermediateField.adjoin Qbar {r,s} = ⊤)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) (j : ℕ)
    {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar) (A B : MvPolynomial (Fin 2) K)
    (x : M.K) (he : let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
      x = φ A / φ B)
    (ht : Transcendental Qbar (r+j*s)) (hx : x ∈ parameterRing (r+j*s)) :
    ∃ p : Polynomial (Polynomial K),
      p.map (Polynomial.mapRingHom σ) = cubicPlanePoly (r+j*s) x := by
  let t := r+j*s
  let i := (algebraMap Qbar M.K).comp σ
  let φ := eval₂Hom i ![r,s]
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : Normal K Qbar := ⟨fun _ => IsAlgClosed.splits _⟩
  have : IsGalois K Qbar := IsGalois.mk
  let P := cubicPlanePoly t x
  have hP : P.Monic := (cubicPlaneCoefficients t x ht hx).1
  have hz : P.eval₂ (Polynomial.aeval t).toRingHom x = 0 :=
    (cubicProjectionKernel M t x ht hx P).mpr dvd_rfl
  change P ∈ Polynomial.lifts (Polynomial.mapRingHom σ)
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  change P.coeff n ∈ Polynomial.lifts σ
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro l
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) _).mpr
  intro α
  obtain ⟨ρ,h₁,h₂,hρ⟩ := cubicChartAction hi M r s hr hrs hf (α.restrictScalars ℚ)
  have ht' : ρ t = t := by simp [t,h₁,h₂]
  have hφ : ρ.toRingHom.comp φ = φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,eval₂Hom_C]
      exact (hρ _).trans (congrArg (algebraMap Qbar M.K) (α.commutes a))
    · intro l
      fin_cases l <;> simp [φ,eval₂Hom_X',h₁,h₂]
  have hx' : ρ x = x := by
    rw [show x = φ A / φ B from he,map_div₀]
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ A) (RingHom.congr_fun hφ B)
  let g := (Polynomial.aeval (R := Qbar) t).toRingHom
  let a := Polynomial.mapRingHom α.toRingHom
  have hg : g.comp a = ρ.toRingHom.comp g := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.aeval t ((Polynomial.C c).map α.toRingHom) = ρ (Polynomial.aeval t
        (Polynomial.C c : Polynomial Qbar))
      rw [Polynomial.map_C,Polynomial.aeval_C,Polynomial.aeval_C]
      exact (hρ _).symm
    · change Polynomial.aeval t (Polynomial.X.map α.toRingHom) =
        ρ (Polynomial.aeval t (Polynomial.X : Polynomial Qbar))
      rw [Polynomial.map_X,Polynomial.aeval_X,ht']
  have hd : P ∣ P.map a := by
    apply (cubicProjectionKernel M t x ht hx _).mp
    change Polynomial.eval₂ g _ _ = _
    rw [Polynomial.eval₂_map,hg,← hx']
    exact (Polynomial.hom_eval₂ P g ρ.toRingHom x).symm.trans
      ((congrArg ρ.toRingHom hz).trans (map_zero _))
  have h := Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP (hP.map a) hd (hP.natDegree_map a).le
  have e := congrArg (fun p : Polynomial (Polynomial Qbar) => (p.coeff n).coeff l) h
  simp only [Polynomial.coeff_map] at e
  change ((P.coeff n).map α.toRingHom).coeff l = _ at e
  rw [Polynomial.coeff_map] at e
  exact e

/-- In the rectangle below the monic term, evaluation at (t,x) is injective.
A relation would give a multiple of the monic equation of smaller vertical degree. -/
private theorem cubicProjectionIndependent (M : CurveModel) (t x : M.K)
    (ht : Transcendental Qbar t) (hx : x ∈ parameterRing t)
    (n m : ℕ) (hn : n = (cubicPlanePoly t x).natDegree)
    (y : Fin n × Fin m → Qbar)
    (hy : ∑ z, algebraMap Qbar M.K (y z)*t^z.2.val*x^z.1.val = 0) : y = 0 := by
  let H (i : Fin n) := ∑ j : Fin m, Polynomial.monomial j.val (y (i,j))
  let R := ∑ i : Fin n, Polynomial.monomial i.val (H i)
  have hr : cubicPlanePoly t x ∣ R := by
    apply (cubicProjectionKernel M t x ht hx R).mp
    rw [Fintype.sum_prod_type] at hy
    unfold R
    rw [Polynomial.eval₂_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hy
    rw [Polynomial.eval₂_monomial]
    change Polynomial.aeval t (H i) * x^i.val = _
    unfold H
    rw [Polynomial.aeval_def,Polynomial.eval₂_finsetSum,Finset.sum_mul]
    simp only [Polynomial.eval₂_monomial]
  have hz : R = 0 := by
    by_contra h
    have hle := Polynomial.natDegree_le_of_dvd hr h
    rw [← hn] at hle
    apply Polynomial.leadingCoeff_ne_zero.mpr h
    rw [← Polynomial.coeff_natDegree]
    unfold R at *
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Polynomial.coeff_monomial,ite_eq_right (ne_of_lt (i.isLt.trans_le hle))]
  funext z
  obtain ⟨i,j⟩ := z
  have hi : H i = 0 := by
    have h := congrArg (fun p : Polynomial (Polynomial Qbar) => p.coeff i.val) hz
    simpa [R,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj] using h
  have h := congrArg (fun p : Polynomial Qbar => p.coeff j.val) hi
  simpa [H,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Fin.val_inj] using h

/-- The monic term is the right hand side for the rectangular comparison. -/
private theorem cubicProjectionRelation (M : CurveModel) (t x : M.K)
    (ht : Transcendental Qbar t) (hx : x ∈ parameterRing t)
    (P : Polynomial (Polynomial Qbar)) (he : P = cubicPlanePoly t x)
    (n m : ℕ) (hn : n = P.natDegree) (hm : ∀ i, (P.coeff i).natDegree < m) :
    ∑ z : Fin n × Fin m, algebraMap Qbar M.K ((P.coeff z.1.val).coeff z.2.val) *
      t^z.2.val*x^z.1.val = -(x^n) := by
  have hp : P.Monic := he.symm ▸ (cubicPlaneCoefficients t x ht hx).1
  have hz := (cubicProjectionKernel M t x ht hx P).mpr (he ▸ dvd_rfl)
  rw [Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,hp.coeff_natDegree,map_one,
    one_mul,← hn] at hz
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left hz)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change _ = Polynomial.aeval t (P.coeff i.val) * _
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range' _ (hm i.val),
    ← Fin.sum_univ_eq_sum_range,Finset.sum_mul]

/-- The two short forms can be multiplied by a common scalar before the
projection comparison. The ratio x and the nonzero denominator are unchanged. -/
private theorem cubicProjectionForms {K : Type} [Field K] [NumberField K]
    (σ : K →+* Qbar) (f : Equation) (k : ℕ) (M : CurveModel) (r s x : M.K)
    (A B : MvPolynomial (Fin 2) K)
    (h : ∀ H ∈ [A,B], H.totalDegree ≤ 3*(f.totalDegree-2) ∧ ∀ m, small (budget f k) (H.coeff m))
    (hx : let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
      φ B ≠ 0 ∧ x = φ A / φ B) :
    let ψ := aeval (R := Qbar) ![r,s]
    let w := denseSize f+2
    ∃ U V : MvPolynomial (Fin 2) Qbar, ψ V ≠ 0 ∧ ψ U = x*ψ V ∧
      ∀ H ∈ [U,V], H.totalDegree ≤ 3*w ∧ ∀ m, IsIntegral ℤ (H.coeff m) ∧
        ∀ τ : Qbar →+* ℂ, ‖τ (H.coeff m)‖ ≤ (2 : ℝ)^(3*(3*w)^2*w^k) := by
  intro ψ w
  let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
  let m := MvPolynomial.map (σ := Fin 2) σ
  have hm (H) : ψ (m H) = φ H := eval₂Hom_map_hom _ _ _ _
  have hmem (G) (hG : G ∈ [m A,m B,m B]) : ∃ H ∈ [A,B], G = m H := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hG
    rcases hG with rfl|rfl|rfl
    · exact ⟨A,by simp,rfl⟩
    · exact ⟨B,by simp,rfl⟩
    · exact ⟨B,by simp,rfl⟩
  obtain ⟨d,hne,hd⟩ := cubicClearForms f (budget f k) (m A) (m B) (m B) (by
    intro G hG
    obtain ⟨H,hH,rfl⟩ := hmem _ hG
    unfold m totalDegree
    rw [support_map_of_injective H σ.injective]
    exact (h H hH).1) (by
    intro G hG l
    obtain ⟨H,hH,rfl⟩ := hmem _ hG
    obtain ⟨D,hD,hb,hi,ht⟩ := (h H hH).2 l
    refine ⟨D,Nat.cast_ne_zero.mpr hD.ne',isIntegral_natCast _,?_⟩
    unfold m
    rw [coeff_map,mul_comm,← map_natCast σ,← map_mul]
    let _ := σ.toAlgebra
    refine ⟨(isIntegral_algebraMap_iff (R := ℤ) (B := Qbar)).mpr hi,
      fun τ => ⟨?_,ht (τ.comp σ)⟩⟩
    rw [map_natCast,map_natCast,Complex.norm_natCast]
    exact_mod_cast hb)
  have hψ : ψ (C d) ≠ 0 := by
    unfold ψ
    rw [aeval_C]
    exact (map_ne_zero_iff _ (algebraMap Qbar M.K).injective).mpr hne
  refine ⟨C d*m A,C d*m B,?_,?_,?_⟩
  · rw [map_mul,hm]
    exact mul_ne_zero hψ hx.1
  · have he : x * φ B = φ A := (eq_div_iff hx.1).mp hx.2
    rw [map_mul,map_mul,hm,hm,← he,mul_left_comm]
  · intro G hG
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hG
    rcases hG with rfl|rfl
    · exact hd _ (by simp)
    · exact hd _ (by simp)

/-- Uniform budget for the powers of T, A and B, the rectangular unknowns
and the additional quotient columns. -/
private theorem cubicProjectionGrowth (a : ℕ) :
    ∃ k : ℕ, a ≤ k ∧ ∀ w : ℕ, 2 ≤ w →
      let m := 3*w
      let b := 3*m^2*w^a + w+3
      let c := b+2*m
      let D := 2*w*m+w*m+w*m
      w*(2*w+1)+(D+1)^2 ≤ w^k ∧ w ≤ w^k ∧
      2*w*c+w*c+2*(2*w*m)+w*c+2*(2*w*m+w*m) ≤ w^k := by
  have w := BranchGrowth.input
  have m := (BranchGrowth.const 3).mul w
  have b := ((((BranchGrowth.const 3).mul (m.pow 2)).mul (w.pow a)).add w).add (.const 3)
  have c := b.add ((BranchGrowth.const 2).mul m)
  have u := (BranchGrowth.const 2).mul w
  have d := (u.mul m).add (w.mul m)
  have h := (w.mul (u.add (.const 1))).add (((d.add (w.mul m)).add (.const 1)).pow 2)
  have g := ((((u.mul c).add (w.mul c)).add ((BranchGrowth.const 2).mul
    (u.mul m))).add (w.mul c)).add ((BranchGrowth.const 2).mul d)
  obtain ⟨k,hk⟩ := (h.add w).add g
  refine ⟨max a k,le_max_left _ _,fun t ht => ?_⟩
  have h' := (hk t ht).trans (Nat.pow_le_pow_right (by omega) (le_max_right a k))
  dsimp only at h' ⊢
  omega

/-- Quantitative plane columns for T^l A^i B^(n-i). In particular the case
l = 0 and i = n gives the monic term A^n with the very same bound. -/
private theorem cubicProjectionColumns (w a j n k : ℕ) (hw : 2 ≤ w) (hj : j ≤ w) (hn : n ≤ w)
    (A B : MvPolynomial (Fin 2) Qbar)
    (h : ∀ H ∈ [A,B], H.totalDegree ≤ 3*w ∧ ∀ m, IsIntegral ℤ (H.coeff m) ∧
      ∀ τ : Qbar →+* ℂ, ‖τ (H.coeff m)‖ ≤ (2 : ℝ)^(3*(3*w)^2*w^a))
    (hk : let m := 3*w
          let c := 3*m^2*w^a + w+3+2*m
          2*w*c+w*c+2*(2*w*m)+w*c+2*(2*w*m+w*m) ≤ k) :
    let T : MvPolynomial (Fin 2) Qbar := X 0 + (j : MvPolynomial (Fin 2) Qbar)*X 1
    let m := 3*w
    let D := 2*w*m+w*m+w*m
    ∀ i ≤ n, ∀ l ≤ 2*w, let F := T^l*A^i*B^(n-i)
      F.totalDegree ≤ D ∧ ∀ v, IsIntegral ℤ (F.coeff v) ∧
        ∀ τ : Qbar →+* ℂ, ‖τ (F.coeff v)‖ ≤ (2 : ℝ)^k := by
  intro T m D i hi l hl F
  obtain ⟨s,hs,he⟩ := cubicFormSize
  let b := 3*m^2*w^a+w+3
  let c := b+2*m
  have hm : 1 ≤ m := by
    unfold m
    omega
  have hX (r : Fin 2) : s.ok 1 0 (X r) := by
    rw [he]
    refine ⟨by simp,fun v => ?_⟩
    rw [coeff_X]
    split <;> simp [isIntegral_zero,isIntegral_one]
  have hT : s.ok m b T := by
    have hj' := s.nat (hj.trans Nat.lt_two_pow_self.le)
    have h' := s.mul hj' (hX 1)
    rw [zero_add,add_zero,mul_zero,add_zero] at h'
    exact s.mono (s.add (s.mono (hX 0) le_rfl (Nat.zero_le w)) h') hm
      (by unfold b; omega)
  have hAB (P) (hP : P ∈ [A,B]) : s.ok m b P :=
    s.mono ((he _ _ _).mpr (h _ hP)) le_rfl (by unfold b m; omega)
  have hp (P) (hP : s.ok m b P) (i u : ℕ) (hu : i ≤ u) : s.ok (u*m) (u*c) (P^i) :=
    s.mono (s.power hP i) (Nat.mul_le_mul_right _ hu)
      (by rw [hs]; exact Nat.mul_le_mul_right _ hu)
  apply (he _ _ _).mp
  exact s.mono (s.mul (s.mul (hp T hT l _ hl) (hp A (hAB _ (by simp)) i w (hi.trans hn)))
    (hp B (hAB _ (by simp)) (n-i) w (by omega))) le_rfl (by rw [hs]; exact hk)

/-- Evaluating all the cleared columns extracts precisely the common power B^n. -/
private theorem cubicProjectionEvaluate (M : CurveModel) (r s x : M.K) (j n m : ℕ)
    (A B : MvPolynomial (Fin 2) Qbar)
    (h : aeval ![r,s] A = x*aeval ![r,s] B) (y : Fin n × Fin m → Qbar) :
    let T : MvPolynomial (Fin 2) Qbar := X 0 + (j : MvPolynomial (Fin 2) Qbar)*X 1
    let ψ := aeval (R := Qbar) ![r,s]
    ψ (∑ z, C (y z)*(T^z.2.val*A^z.1.val*B^(n-z.1.val))) =
      (∑ z, algebraMap Qbar M.K (y z)*(r+j*s)^z.2.val*x^z.1.val) * ψ B ^ n := by
  intro T ψ
  have ht : ψ T = r+j*s := by simp [ψ,T]
  have hc (z : Qbar) : ψ (C z) = algebraMap Qbar M.K z := aeval_C _ _
  rw [map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  rw [map_mul,hc,map_mul,map_mul,map_pow,ht,map_pow,map_pow,show ψ A = x*ψ B from h,mul_pow]
  have e : ψ B ^ z.1.val * ψ B ^ (n-z.1.val) = ψ B ^ n := by
    rw [← pow_add,Nat.add_sub_of_le z.1.isLt.le]
  rw [← e]
  ring

/-- Bound the coefficients of the monic projection factor directly from
the linear system of its cleared powers. This comparison works in Qbar. -/
private theorem cubicProjectionMinor {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hr : Transcendental Qbar r)
    (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0) (j : ℕ) (hj : j ≤ f.totalDegree)
    (x : M.K) (a k : ℕ)
    (A B : MvPolynomial (Fin 2) Qbar) (hB : aeval ![r,s] B ≠ 0)
    (hA : aeval ![r,s] A = x*aeval ![r,s] B)
    (h : let w := denseSize f+2
      ∀ H ∈ [A,B], H.totalDegree ≤ 3*w ∧ ∀ m, IsIntegral ℤ (H.coeff m) ∧
        ∀ τ : Qbar →+* ℂ, ‖τ (H.coeff m)‖ ≤ (2 : ℝ)^(3*(3*w)^2*w^a))
    (hk : let w := denseSize f+2
          let m := 3*w
          let b := 3*m^2*w^a + w+3
          let c := b+2*m
          let D := 2*w*m+w*m+w*m
          w*(2*w+1)+(D+1)^2 ≤ w^k ∧ w ≤ w^k ∧
          2*w*c+w*c+2*(2*w*m)+w*c+2*(2*w*m+w*m) ≤ w^k)
    (ht : Transcendental Qbar (r+j*s)) (hx : x ∈ parameterRing (r+j*s))
    (P : Polynomial (Polynomial Qbar)) (he : P = cubicPlanePoly (r+j*s) x)
    (hn : P.natDegree ≤ f.totalDegree) (hm : ∀ i, (P.coeff i).natDegree ≤ 2*f.totalDegree)
    (u l : ℕ) (hu : u < P.natDegree) (hl : l ≤ 2*f.totalDegree) :
    let z := (P.coeff u).coeff l
    ∃ q : Qbar, q ≠ 0 ∧ IsIntegral ℤ q ∧ IsIntegral ℤ (z*q) ∧
      ∀ τ : Qbar →+* ℂ, ‖τ q‖ ≤ (2 : ℝ)^budget f (k+k+1) ∧
        ‖τ (z*q)‖ ≤ (2 : ℝ)^budget f (k+k+1) := by
  let t := r+j*s
  let w := denseSize f+2
  let m := 3*w
  let D := 2*w*m+w*m+w*m
  let d := f.totalDegree
  let n := P.natDegree
  let I := Fin n × Fin (2*d+1)
  let T := X 0 + (j : MvPolynomial (Fin 2) Qbar)*X 1
  let F (z : I) := T^z.2.val*A^z.1.val*B^(n-z.1.val)
  let y (z : I) := (P.coeff z.1.val).coeff z.2.val
  let ψ := aeval (R := Qbar) ![r,s]
  obtain ⟨hk₁,hk₂,hk₃⟩ := hk
  have hd : d ≤ w := by
    have := (Elimination.denseBounds f).1
    unfold d w
    omega
  have hn' : n ≤ w := hn.trans hd
  have hw : 2 ≤ w := by unfold w; omega
  have hc := cubicProjectionColumns w a j n (budget f k) hw (hj.trans hd) hn' A B h hk₃
  refine cubicModuloMinor hi M r s hr hf k D F (-(A^n)) ?_ ?_ ?_ ?_ ?_ y ?_
    (⟨u,hu⟩,⟨l,Nat.lt_succ_of_le hl⟩)
  · unfold I
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.add_le_add_right (Nat.mul_le_mul hn' (show 2*d+1 ≤ 2*w+1 by omega)) _).trans hk₁
  · exact (show denseSize f ≤ w by unfold w; omega).trans hk₂
  · exact fun z => hc _ z.1.isLt.le _ (by have := z.2.isLt; omega)
  · have hc' := hc n le_rfl 0 (Nat.zero_le _)
    simp only [pow_zero,one_mul,tsub_self,mul_one] at hc'
    refine ⟨by rw [totalDegree_neg]; exact hc'.1,fun m => ?_⟩
    rw [coeff_neg]
    exact ⟨(hc'.2 m).1.neg,fun τ => by rw [map_neg,norm_neg]; exact (hc'.2 m).2 _⟩
  · intro z hz
    rw [cubicProjectionEvaluate M r s x j n (2*d+1) A B hA z] at hz
    apply cubicProjectionIndependent M t x ht hx n _ (congrArg Polynomial.natDegree he) z
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hB)
  · rw [cubicProjectionEvaluate M r s x j n (2*d+1) A B hA y,
      show (∑ z : I, algebraMap Qbar M.K (y z)*t^z.2.val*x^z.1.val) = -(x^n) from
        cubicProjectionRelation M t x ht hx P he n (2*d+1) rfl
          (fun i => Nat.lt_succ_of_le (hm i)),map_neg,map_pow,hA,mul_pow,neg_mul]

/-- The projection resultant is nonzero. Specialize W away from x and the
roots of the leading coefficient so the Sylvester matrix keeps its sizes.
Specialization at x instead gives a common root and hence zero. -/
private theorem cubicLinearResultant {R E L : Type} [CommRing R] [Field E] [Infinite E]
    [Field L] (ι : R →+* E) (hι : Function.Injective ι) (e : E →+* L)
    (F A B : Polynomial R) (s x : L) (hir : Irreducible (F.map ι))
    (hf : F.eval₂ (e.comp ι) s = 0) (hb : B.eval₂ (e.comp ι) s ≠ 0)
    (ha : A.eval₂ (e.comp ι) s = x*B.eval₂ (e.comp ι) s) :
    let U := F.map (Polynomial.C : R →+* Polynomial R)
    let V := A.map Polynomial.C - Polynomial.C Polynomial.X * B.map Polynomial.C
    U.resultant V ≠ 0 ∧ (U.resultant V).eval₂ (e.comp ι) x = 0 := by
  intro U V
  let j := e.comp ι
  let g (z : L) := Polynomial.eval₂RingHom j z
  have hg (z : L) : (g z).comp Polynomial.C = j :=
    RingHom.ext fun _ => Polynomial.eval₂_C _ _
  have hu (z : L) : U.eval₂ (g z) s = 0 := by
    unfold U
    rw [Polynomial.eval₂_map,hg]
    exact hf
  have hv (z : L) : V.eval₂ (g z) s = (x-z)*B.eval₂ j s := by
    unfold V
    rw [Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      Polynomial.eval₂_map,Polynomial.eval₂_map,hg,
      show g z Polynomial.X = z from Polynomial.eval₂_X _ _,show A.eval₂ j s = x*B.eval₂ j s
        from ha,sub_mul]
  have hV : V ≠ 0 := by
    intro h
    have h' := hv (x+1)
    rw [h,Polynomial.eval₂_zero] at h'
    exact (mul_ne_zero (by simp : x-(x+1) ≠ 0) hb) h'.symm
  let k (c : E) := Polynomial.eval₂RingHom ι c
  have hU (c : E) : U.map (k c) = F.map ι := by
    unfold U
    rw [Polynomial.map_map,show (k c).comp Polynomial.C = ι from
      RingHom.ext fun _ => Polynomial.eval₂_C _ _]
  have hd : (F.map ι).natDegree = U.natDegree := by
    unfold U
    rw [Polynomial.natDegree_map_eq_of_injective hι,Polynomial.natDegree_map_eq_of_injective
      Polynomial.C_injective]
  have hn : U.natDegree ≠ 0 := by
    rw [← hd]
    intro h
    obtain ⟨z,hz⟩ := Polynomial.natDegree_eq_zero.mp h
    have hz' : z ≠ 0 := fun h' => hir.ne_zero (by rw [← hz,h',map_zero])
    exact hir.not_isUnit (hz ▸ (isUnit_iff_ne_zero.mpr hz').map Polynomial.C)
  constructor
  · obtain ⟨c,hc,hx⟩ : ∃ c : E, k c V.leadingCoeff ≠ 0 ∧ x ≠ e c := by
      by_contra! h
      have h' : V.leadingCoeff.map ι = 0 := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply (Set.infinite_univ.sdiff ((Set.finite_singleton x).preimage
          e.injective.injOn)).mono
        intro c hc
        rw [Set.mem_ofPred_eq,Polynomial.eval_map,Polynomial.eval_zero]
        by_contra hne
        exact hc.2 (show e c = x from (h c hne).symm)
      exact (Polynomial.leadingCoeff_ne_zero.mpr hV) ((Polynomial.map_eq_zero_iff hι).mp h')
    have hdeg : (V.map (k c)).natDegree = V.natDegree :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero Polynomial.natDegree_map_le
        (by rw [Polynomial.coeff_map,Polynomial.coeff_natDegree]; exact hc)
    have hcop : IsCoprime (U.map (k c)) (V.map (k c)) := by
      rw [hU]
      apply isCoprime_of_irreducible_dvd (fun h => hir.ne_zero h.1)
      intro z hz h₁ h₂
      have he : e.comp (k c) = g (e c) := by
        apply RingHom.ext
        intro p
        exact Polynomial.hom_eval₂ p ι e c
      obtain ⟨q,hq⟩ := (hz.dvd_symm hir h₁).trans h₂
      apply mul_ne_zero (sub_ne_zero.mpr hx) hb
      rw [← hv,← he,← Polynomial.eval₂_map,hq,Polynomial.eval₂_mul,
        Polynomial.eval₂_map,hf,zero_mul]
    have hne := Polynomial.resultant_ne_zero _ _ hcop
    have hUdeg : (U.map (k c)).natDegree = U.natDegree := by rw [hU,hd]
    rw [hUdeg,hdeg,Polynomial.resultant_map_map] at hne
    exact fun h => hne (by rw [h,map_zero])
  · obtain ⟨p,q,_,_,h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant U V
      le_rfl le_rfl (.inl hn)
    have h' := congrArg (Polynomial.eval₂ (g x) s) h
    rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_mul,hu,hv,
      sub_self,zero_mul,zero_mul,zero_mul,zero_add,Polynomial.eval₂_C] at h'
    exact h'.symm

/-- Collect the two forms after the shear over K. Evaluation at (t,s)
recovers evaluation at (r,s) before the shear. -/
private theorem cubicShearedEvaluation {K L : Type} [Field K] [Field L] (i : K →+* L)
    (r s : L) (j : ℕ) (H : MvPolynomial (Fin 2) K) :
    let Y : Polynomial (Polynomial K) := Polynomial.X
    let T : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
    let ψ := eval₂Hom (Polynomial.C.comp Polynomial.C) ![T-(j : Polynomial (Polynomial K))*Y,Y]
    (ψ H).eval₂ (Polynomial.eval₂RingHom i (r+j*s)) s = eval₂Hom i ![r,s] H := by
  intro Y T ψ
  let g := Polynomial.eval₂RingHom i (r+j*s)
  let h := Polynomial.eval₂RingHom g s
  have he : h.comp ψ = eval₂Hom i ![r,s] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
      change Polynomial.eval₂ g s _ = _
      rw [Polynomial.eval₂_C]
      exact Polynomial.eval₂_C _ _
    · intro l
      rw [RingHom.comp_apply,eval₂Hom_X',eval₂Hom_X']
      have hT : h T = r+j*s := by
        change Polynomial.eval₂ g s (Polynomial.C Polynomial.X) = _
        rw [Polynomial.eval₂_C]
        exact Polynomial.eval₂_X _ _
      have hY : h Y = s := Polynomial.eval₂_X _ _
      fin_cases l <;> simp [hY,hT]
  exact RingHom.congr_fun he H

/-- The descended polynomial generates the kernel over K[T]. In particular
it divides the nonzero resultant against A-WB, formed over K itself. -/
private theorem cubicProjectionResultant {f : Equation} (hi : AbsolutelyIrreducible f)
    (M : CurveModel) (r s : M.K) (hf : eval₂ (Int.castRingHom M.K) ![r,s] f = 0)
    (j : ℕ) (hj : (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f : Equation).coeff
      (exponent 0 f.totalDegree) ≠ 0)
    (ht : Transcendental Qbar (r+j*s))
    (hfin : Module.Finite (IntermediateField.adjoin Qbar {r+j*s}) M.K)
    {K : Type} [Field K] (σ : K →+* Qbar) (A B : MvPolynomial (Fin 2) K) (x : M.K)
    (h : let φ := eval₂Hom ((algebraMap Qbar M.K).comp σ) ![r,s]
      φ B ≠ 0 ∧ x = φ A / φ B)
    (hx : x ∈ parameterRing (r+j*s)) (p : Polynomial (Polynomial K)) (hp : p.Monic)
    (he : p.map (Polynomial.mapRingHom σ) = cubicPlanePoly (r+j*s) x) :
    let i := (algebraMap Qbar M.K).comp σ
    let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
    let Y : Polynomial (Polynomial K) := Polynomial.X
    let T : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
    let ψ := eval₂Hom (Polynomial.C.comp Polynomial.C) ![T-(j : Polynomial (Polynomial K))*Y,Y]
    (∀ R : Polynomial (Polynomial K),
      R.eval₂ (Polynomial.eval₂RingHom i (r+j*s)) x = 0 ↔ p ∣ R) ∧
    ∃ F : Polynomial (Polynomial K), F.map (Polynomial.mapRingHom σ) = verticalPolynomial G ∧
      let R := (F.map Polynomial.C).resultant
        ((ψ A).map Polynomial.C - Polynomial.C Polynomial.X * (ψ B).map Polynomial.C)
      R ≠ 0 ∧ p ∣ R := by
  intro i G Y T ψ
  let t := r+j*s
  let E := IntermediateField.adjoin Qbar {t}
  let _ := paramAlgebra t
  let e := algebraMap E M.K
  let ι := algebraMap (Polynomial Qbar) E
  let g := Polynomial.mapRingHom σ
  let u := ι.comp g
  have hg : Function.Injective g := Polynomial.map_injective σ σ.injective
  have he' : e.comp ι = (Polynomial.aeval (R := Qbar) t).toRingHom :=
    RingHom.ext fun P => paramAlgebra_eval t P
  have hu : e.comp u = Polynomial.eval₂RingHom i t := by
    change (e.comp ι).comp g = _
    rw [he']
    exact RingHom.ext fun P => Polynomial.eval₂_map σ (algebraMap Qbar M.K) t
  have hker (R : Polynomial (Polynomial K)) :
      R.eval₂ (Polynomial.eval₂RingHom i t) x = 0 ↔ p ∣ R := by
    rw [← Polynomial.map_dvd_map g hg hp,he,← cubicProjectionKernel M t x ht hx,
      Polynomial.eval₂_map,← he']
    rw [← hu]
    rfl
  refine ⟨hker,?_⟩
  obtain ⟨F,hF⟩ : ∃ F : Polynomial (Polynomial K), F.map g = verticalPolynomial G := by
    change verticalPolynomial G ∈ Polynomial.lifts g
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    change (verticalPolynomial G).coeff n ∈ Polynomial.lifts σ
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro l
    rw [verticalPolynomial,verticalSplit_coeff,coeff_map,Int.coe_castRingHom]
    exact ⟨_,map_intCast σ _⟩
  refine ⟨F,hF,?_⟩
  obtain ⟨_,hz,_,_,hmin,_⟩ := cubicProjectionData hi M r s hf j ht hj
  have hι : Function.Injective ι := by
    intro P Q hpq
    apply transcendental_iff_injective.mp ht
    exact (paramAlgebra_eval t P).symm.trans ((congrArg e hpq).trans (paramAlgebra_eval t Q))
  have hir : Irreducible (F.map u) := by
    let a : Qbar := G.coeff (exponent 0 f.totalDegree)
    have ha : a ≠ 0 := Int.cast_ne_zero.mpr hj
    have hc : IsUnit (Polynomial.C (Polynomial.C a⁻¹) : Polynomial (Polynomial Qbar)) :=
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map Polynomial.C).map Polynomial.C
    rw [show u = ι.comp g from rfl,← Polynomial.map_map,hF]
    apply (associated_mul_unit_left _ _ (hc.map (Polynomial.mapRingHom ι))).irreducible
    rw [mul_comm]
    change Irreducible ((Polynomial.C (Polynomial.C a⁻¹)).map ι * (verticalPolynomial G).map ι)
    rw [← Polynomial.map_mul,← show minpoly E s = _ from hmin]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have hzero : F.eval₂ (e.comp u) s = 0 := by
    change F.eval₂ ((e.comp ι).comp g) s = 0
    rw [← Polynomial.eval₂_map,hF,he',verticalEval]
    exact hz
  have hv (H : MvPolynomial (Fin 2) K) :
      (ψ H).eval₂ (e.comp u) s = eval₂Hom i ![r,s] H := by
    rw [hu]
    exact cubicShearedEvaluation i r s j H
  obtain ⟨hne,heval⟩ := cubicLinearResultant u (hι.comp hg) e F (ψ A) (ψ B) s x hir hzero
    (by rw [hv]; exact h.1) (by rw [hv,hv]; exact ((eq_div_iff h.1).mp h.2).symm)
  rw [hu] at heval
  exact ⟨hne,(hker _).mp heval⟩

/-- Descend the projection factor with its bounded coefficient rectangle.
The outer degree is the degree of x over the projection field. -/
private theorem cubicBoundedProjection (b : ℕ) :
    ∃ k : ℕ, b+3 ≤ k ∧ 4 ≤ k ∧
      ∀ {f : Equation}, AbsolutelyIrreducible f →
      ∀ (M : CurveModel) (r s : M.K), Transcendental Qbar r →
      IntermediateField.adjoin Qbar {r,s} = ⊤ → eval₂ (Int.castRingHom M.K) ![r,s] f = 0 →
      ∀ j : ℕ, j ≤ f.totalDegree →
      (eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f : Equation).coeff (exponent 0 f.totalDegree) ≠ 0 →
      let t := r+j*s
      Transcendental Qbar t → Module.Finite (IntermediateField.adjoin Qbar {t}) M.K →
      Module.finrank (IntermediateField.adjoin Qbar {t}) M.K ≤ f.totalDegree →
      ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* Qbar), Module.finrank ℚ K ≤ f.totalDegree →
      ∀ A B : MvPolynomial (Fin 2) K,
      (∀ H ∈ [A,B], H.totalDegree ≤ 3*(f.totalDegree-2) ∧
        ∀ m, small (budget f (b+3)) (H.coeff m)) →
      let i := (algebraMap Qbar M.K).comp σ
      let φ := eval₂Hom i ![r,s]
      ∀ x : M.K, φ B ≠ 0 → x = φ A / φ B →
      x ∈ parameterRing t → t⁻¹^2*x ∈ parameterRing t⁻¹ →
      ∃ p : Polynomial (Polynomial K), p.Monic ∧
        p.eval₂ (Polynomial.eval₂RingHom i t) x = 0 ∧
        p.natDegree ≤ f.totalDegree ∧ (∀ n, (p.coeff n).natDegree ≤ 2*f.totalDegree) ∧
        (∀ n l, small (budget f k) ((p.coeff n).coeff l)) ∧
        let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
        let Y : Polynomial (Polynomial K) := Polynomial.X
        let T : Polynomial (Polynomial K) := Polynomial.C Polynomial.X
        let ψ := eval₂Hom (Polynomial.C.comp Polynomial.C) ![T-(j : Polynomial (Polynomial K))*Y,Y]
        ∃ F : Polynomial (Polynomial K), F.map (Polynomial.mapRingHom σ) = verticalPolynomial G ∧
          let R := (F.map Polynomial.C).resultant
            ((ψ A).map Polynomial.C - Polynomial.C Polynomial.X * (ψ B).map Polynomial.C)
          R ≠ 0 ∧ p ∣ R := by
  obtain ⟨a,ha,hgrow⟩ := cubicProjectionGrowth (b+3)
  refine ⟨a+a+1+7,by omega,by omega,?_⟩
  intro f hi M r s hr hrs hf j hj hdir t ht hfin hrank K _ _ σ hK A B h i φ x hB he hx hx'
  obtain ⟨p,hp⟩ := cubicProjectionDescent hi M r s hr hrs hf j σ A B x he ht hx
  let P := cubicPlanePoly t x
  let g := Polynomial.mapRingHom σ
  have hg : Function.Injective g := Polynomial.map_injective σ σ.injective
  have hp' : p.map g = P := hp
  obtain ⟨hmon,hdeg,_⟩ := cubicPlaneCoefficients t x ht hx
  have hm : p.Monic := hg.monic_map_iff.mpr (hp'.symm ▸ hmon)
  have hn : p.natDegree = P.natDegree := (hm.natDegree_map g).symm.trans
    (congrArg Polynomial.natDegree hp')
  have hd : P.natDegree ≤ f.totalDegree :=
    hdeg.trans_le ((minpoly.natDegree_le x).trans hrank)
  have htriangle (n : ℕ) : (P.coeff n).natDegree ≤ 2*f.totalDegree :=
    (cubicProjectionTriangle t x ht hfin hx hx' n).trans (Nat.mul_le_mul_left _
      ((Nat.sub_le _ _).trans hd))
  have hc (n : ℕ) : (p.coeff n).map σ = P.coeff n := by
    rw [← hp',Polynomial.coeff_map]
    rfl
  have hc' (n : ℕ) : (p.coeff n).natDegree ≤ 2*f.totalDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective σ.injective,hc]
    exact htriangle _
  obtain ⟨hker,hres⟩ := cubicProjectionResultant hi M r s hf j hdir ht hfin σ A B x
    ⟨hB,he⟩ hx p hm hp
  refine ⟨p,hm,(hker p).mpr dvd_rfl,hn.trans_le hd,hc',?_,hres⟩
  intro n l
  have h₀ : small (budget f (a+a+1+7)) (0 : K) := by
    refine ⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
    simp [isIntegral_zero]
  by_cases hn' : n < p.natDegree
  · by_cases hl : l ≤ 2*f.totalDegree
    · obtain ⟨U,V,hV,hU,hUV⟩ := cubicProjectionForms σ f (b+3) M r s x A B h ⟨hB,he⟩
      apply cubicSmallOfMinor σ f (a+a+1) hK
      rw [← Polynomial.coeff_map,hc]
      exact cubicProjectionMinor hi M r s hr hf j hj x (b+3) a U V hV hU hUV
        (hgrow _ (by omega)) ht hx P rfl hd htriangle n l (hn'.trans_eq hn) hl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hc' n).trans_lt (lt_of_not_ge hl))]
      exact h₀
  · rcases (le_of_not_gt hn').eq_or_lt with hn'|hn'
    · rw [← hn',hm.coeff_natDegree,Polynomial.coeff_one]
      split
      · refine ⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
        simp [isIntegral_one,one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)]
      · exact h₀
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn',Polynomial.coeff_zero]
      exact h₀

end CubicModel

/-- §10.3, pp. 37–38. Use the conductor, adjoint forms and Riemann–Roch,
then the projection resultant and the integral change of variables. -/
theorem cubicModel :
    ∃ k : ℕ, ∀ f : Equation, 2 ≤ f.totalDegree → AbsolutelyIrreducible f →
      cohomologicalGenus (normalizedPlaneMap f) = 1 → ∃ M, Good f (budget f k) M := by
  obtain ⟨l,hl,hcost⟩ := cubicScalarJets
  let a := 3*l+1
  obtain ⟨b,hb,hsix⟩ := cubicSixBounds (a+a+1)
  obtain ⟨k,hak,hk,hproj⟩ := cubicBoundedProjection b
  refine ⟨(k+7+1)*3+4+3,fun f hd hi hg => ?_⟩
  obtain ⟨M,hM,hg',r,s,hr,hrs,hf⟩ := genusOneChart hi hg
  obtain ⟨q,π,hq,hπ,hm⟩ := branchAtInfinity M hg' r hr
  have hd' := genusOneDegree M hg' r s hr hrs f hd hf
  obtain ⟨j,hj,hdir⟩ := projectionDirection f (fun h => hi.ne_zero (by rw [h,map_zero]))
  let t := r+j*s
  obtain ⟨ht,hgen⟩ := projectionCoordinates M hg' r s hr hrs j
  obtain ⟨P,hmon,hdeg,hz,hcoeff⟩ := projectionPolynomial M r s f hf j hdir
  obtain ⟨pb,hy,hpb,hy₀,hy₁⟩ := projectionPowerBasis M t s ht hgen P hmon hz hcoeff
  rw [hdeg] at hpb
  have hqt : ¬ IsLocalization.IsInteger (M.X.presheaf.stalk q) t := by
    intro h
    have hs := (pencilRing_iff M t s).mp ((parameterOpen_sections M t _).mpr hy₀) q h
    let R := (algebraMap (M.X.presheaf.stalk q) M.K).range
    have h' : t - j*s ∈ R := R.sub_mem h (R.mul_mem ⟨j,map_natCast _ _⟩ hs)
    rw [show t - j*s = r by unfold t; ring] at h'
    exact hq h'
  have hgen' := pb.adjoin_gen_eq_top
  rw [hy] at hgen'
  obtain ⟨w,hframe,hrow⟩ := cubicFramedAdjoints M hg' t ht pb (hy.symm ▸ hy₀)
    (by rw [hy]; exact hy₁) q π hm hqt
  rw [hy] at hrow
  let W := w * Polynomial.aeval s (Polynomial.derivative
    (minpoly (IntermediateField.adjoin Qbar {t}) s))
  have hW : W ≠ 0 := mul_ne_zero (hframe q).1 (cubicConductorDual M t s ht pb.finite hy₀ hgen').1
  obtain ⟨lab,hstab⟩ := cubicStableSections hi M hg' r s hr hrs hf q π hm j hqt ht pb.finite
    (pb.finrank.trans_le hpb) hy₀ hy₁ hgen' w hframe
  let G : Equation := eval₂Hom C ![X 0+C (-(j : ℤ))*X 1,X 1] f
  let c₀ : Qbar := G.coeff (exponent 0 f.totalDegree)
  obtain ⟨hG,hzG,hGdeg,_,hmin,hder⟩ := cubicProjectionData hi M r s hf j ht hdir
  have hjet := cubicBranchFamily f l hl hd' M q π hπ hm r s w _ j ht pb.finite
    (pb.finrank.trans_le hpb) hy₀ hy₁ hframe (cubicConductorDual M t s ht pb.finite hy₀ hgen').1
    (by
      intro φ b L u y hb hbd hL hu ey
      obtain ⟨he,hsep⟩ := cubicBranchSeparable M t s ht pb.finite G c₀ φ hmin
      obtain ⟨hz',e,H,he',hH,eh,hord⟩ := cubicBranchDerivative M t s _ G f.totalDegree
        (by omega) hG hzG c₀ (Int.cast_ne_zero.mpr hdir) hder φ b L u y
        (he.trans hGdeg) hsep hL hu ey
      have htφ : Transcendental Qbar (φ t) := by
        apply transcendental_iff_injective.mpr
        intro p q h
        rw [Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply] at h
        exact transcendental_iff_injective.mp ht (φ.injective h)
      obtain ⟨c,hc,hslot⟩ := hcost f j hd' hj hG hdir (φ t) b L e u y htφ hb hbd he' hL hu
        (he.trans hGdeg) hsep hz' hord
      exact ⟨e,H,c,he',hH,hc,eh,hslot⟩)
  obtain ⟨n,E,hn,hE,hdegE⟩ := cubicColumns (3*(f.totalDegree-2))
  have htest := hjet n E hn (fun j => (hdegE _).mp ⟨j,rfl⟩)
  have hselect (i : ℕ) (hi' : i ≤ 3) (z : M.K)
      (hoff : ∀ p : M.X, p ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk p) z)
      (u : M.X.presheaf.stalk q) (hu : IsUnit u)
      (eu : algebraMap _ M.K π ^ i*z = algebraMap _ M.K u) :
      ∃ H : MvPolynomial (Fin 2) Qbar, (H.totalDegree ≤ 3*(f.totalDegree-2) ∧
        (∀ p : M.X, p ≠ q → IsLocalization.IsInteger (M.X.presheaf.stalk p) (aeval ![r,s] H/W^3)) ∧
        ∃ b : M.X.presheaf.stalk q, IsUnit b ∧
          algebraMap _ M.K π ^ i * (aeval ![r,s] H/W^3) = algebraMap _ M.K b) ∧
        (∀ m, ∃ v : Qbar, v ≠ 0 ∧ IsIntegral ℤ v ∧ IsIntegral ℤ (H.coeff m*v) ∧
          ∀ σ : Qbar →+* ℂ, ‖σ v‖ ≤ (2 : ℝ)^budget f (a+a+1) ∧
            ‖σ (H.coeff m*v)‖ ≤ (2 : ℝ)^budget f (a+a+1)) ∧
        ∀ α β, lab α = lab β → ∀ m, α (H.coeff m) = β (H.coeff m) := by
    obtain ⟨D,S,hn',hD,hb,he⟩ := htest i
    obtain ⟨m,A,hrA,hA,heA⟩ := cubicBranchMatrix f l a le_rfl S hn' hD hb
    apply cubicSelectSection f a M r s W q π i lab E hE hdegE A hrA hA
      (fun x => (heA x).trans (he x)) (fun α β h => hstab α β h i)
    obtain ⟨G,hG,eG⟩ := cubicPlaneLift M r s W j _ hd' q π (fun z n h h' => by
      obtain ⟨H,hH,eH⟩ := hrow z n h h'
      exact ⟨H,hH.trans (by omega),eH⟩) z i hi' hoff ⟨u,eu.symm⟩
    refine ⟨G,hG,?_⟩
    dsimp only
    rw [eG,mul_div_cancel_left₀ _ (pow_ne_zero 3 hW)]
    exact ⟨hoff,u,hu,eu⟩
  obtain ⟨u₀,hu₀,a₀,ha₀,he₀⟩ := genusOnePole M hg' q π hπ hm 0
  obtain ⟨v₀,hv₀,b₀',hb₀',he₁⟩ := genusOnePole M hg' q π hπ hm 1
  obtain ⟨H₀,hP₀,hs₀,ho₀⟩ := hselect 0 (by decide) 1 (fun _ _ => IsLocalization.isInteger_one)
    1 isUnit_one (by simp)
  obtain ⟨H₁,hP₁,hs₁,ho₁⟩ := hselect 2 (by decide) u₀ hu₀ a₀ ha₀ he₀
  obtain ⟨H₂,hP₂,hs₂,ho₂⟩ := hselect 3 (by decide) v₀ hv₀ b₀' hb₀' he₁
  have hsH (H) (h : H ∈ [H₀,H₁,H₂]) (m) :
      ∃ z : Qbar, z ≠ 0 ∧ IsIntegral ℤ z ∧ IsIntegral ℤ (H.coeff m*z) ∧
        ∀ σ : Qbar →+* ℂ, ‖σ z‖ ≤ (2 : ℝ)^budget f (a+a+1) ∧
          ‖σ (H.coeff m*z)‖ ≤ (2 : ℝ)^budget f (a+a+1) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hs₀ m
    · exact hs₁ m
    · exact hs₂ m
  have hdegH (H) (h : H ∈ [H₀,H₁,H₂]) : H.totalDegree ≤ 3*(f.totalDegree-2) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact hP₀.1
    · exact hP₁.1
    · exact hP₂.1
  obtain ⟨h₀,hoff,hu⟩ := cubicDivideSection M hg' q π _ _ W 2
    hP₀.2.1 hP₀.2.2 hP₁.2.1 hP₁.2.2
  obtain ⟨_,hoff',hv⟩ := cubicDivideSection M hg' q π _ _ W 3
    hP₀.2.1 hP₀.2.2 hP₂.2.1 hP₂.2.2
  have horbit (α β) (he : lab α = lab β) (H) (h : H ∈ [H₀,H₁,H₂]) (m) :
      α (H.coeff m) = β (H.coeff m) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ho₀ α β he m
    · exact ho₁ α β he m
    · exact ho₂ α β he m
  obtain ⟨K,_,_,σ,hdeg,hdisc₀,hF⟩ :=
    cubicPlaneField f (a+a+1) H₀ H₁ H₂ hdegH hsH ⟨lab,horbit⟩
  have hdisc : (NumberField.discr K).natAbs ≤ 2 ^ budget f ((k+7+1)*3+4) :=
    hdisc₀.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
  obtain ⟨F₀,e₀⟩ := hF H₀ (by simp)
  obtain ⟨F₁,e₁⟩ := hF H₁ (by simp)
  obtain ⟨F₂,e₂⟩ := hF H₂ (by simp)
  have h₀' := cubicShortForm σ f _ hdeg F₀ H₀ e₀ (hdegH _ (by simp)) (hsH _ (by simp))
  have h₁' := cubicShortForm σ f _ hdeg F₁ H₁ e₁ (hdegH _ (by simp)) (hsH _ (by simp))
  have hbounds := hsix hi M r s hr hf H₀ H₁ H₂ hdegH hsH
  let i := (algebraMap Qbar M.K).comp σ
  let φ := eval₂Hom i ![r,s]
  have hφ (F) : aeval ![r,s] (MvPolynomial.map σ F) = φ F := eval₂Hom_map_hom _ _ _ _
  simp only [← e₀, ← e₁, ← e₂, hφ] at h₀ hoff hoff' hu hv hbounds
  let u := φ F₁ / φ F₀
  let v := φ F₂ / φ F₀
  have hn : ¬ IsUnit π := show π ∈ IsLocalRing.maximalIdeal _ by
    rw [← hm]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c₃,c₂,c₁,c₀,b₁,b₀,hc,hrel⟩ := descendSixSections hi M r s hr hf σ F₀ F₁ F₂ u v
    ⟨h₀,rfl,rfl⟩ (sixSectionRelation M hg' q π hπ hm u v hoff hoff' hu hv)
  have htu := transcendentalOfPole M q π hn u 1 hu
  have hodd := oddPoleNotRational M q π hπ hn u v hu hv
  have hshort := hbounds u v h₀ rfl rfl htu hodd σ hdeg c₃ c₂ c₁ c₀ b₁ b₀ hrel
  have hforms := cubicShortPair f _ _ hb F₁ F₀ c₃ (hshort _ (by simp)) h₁' h₀'
  have hcomp := cubicCompletedBounds f b c₃ c₂ c₁ c₀ b₁ b₀ hshort
  have hx' : φ (C c₃ * F₁) / φ F₀ = i c₃*u := by rw [map_mul, eval₂Hom_C, mul_div_assoc]
  have hxoff (x : M.X) (h : x ≠ q) :
      IsLocalization.IsInteger (M.X.presheaf.stalk x) (i c₃*u) := by
    let _ := stalkConstants M x
    have := stalkConstants_tower M x
    exact IsLocalization.isInteger_mul
      ⟨_,(IsScalarTower.algebraMap_apply Qbar (M.X.presheaf.stalk x) M.K (σ c₃)).symm⟩ (hoff x h)
  have hxq : IsLocalization.IsInteger (M.X.presheaf.stalk q)
      (algebraMap _ M.K π ^ 2 * (i c₃*u)) := by
    let _ := stalkConstants M q
    have := stalkConstants_tower M q
    obtain ⟨z,_,hz⟩ := hu
    rw [mul_left_comm,hz]
    exact IsLocalization.isInteger_mul
      ⟨_,(IsScalarTower.algebraMap_apply Qbar (M.X.presheaf.stalk q) M.K (σ c₃)).symm⟩ ⟨z,rfl⟩
  obtain ⟨hx₀,hx₁⟩ := poleOnProjectionCharts M t q π hm hqt _ 2 hxoff hxq
  obtain ⟨p,hp,he,hpn,hpt,hps,_⟩ := hproj hi M r s hr hrs hf j hj hdir ht pb.finite
    (pb.finrank.trans_le hpb) σ hdeg (C c₃*F₁) F₀ hforms _ h₀ hx'.symm hx₀ hx₁
  have hk' : budget f (b+3) ≤ budget f k := Nat.pow_le_pow_right (by omega) hak
  obtain ⟨S,hcard,hs,hcoeff,hpcoeff⟩ := cubicProjectionSet f k hk p hpn hpt hps
    (c₂+b₁^2/4) (c₃*(c₁+b₁*b₀/2)) (c₃^2*(c₀+b₀^2/4))
    (fun z hz => enlargeCubicBudget hk' (hcomp z hz))
  obtain ⟨D,hD,hsize,hclear⟩ := commonCubicDenominator f k S hcard hs
  have hle : budget f k ≤ budget f ((k+7+1)*3+4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsize' : D ≤ 2 ^ budget f ((k+7+1)*3+4) :=
    hsize.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
  have htwo : Module.finrank (IntermediateField.adjoin Qbar {u}) M.K = 2 := by
    obtain ⟨z,_,hz⟩ := hu
    exact le_antisymm (singlePoleDegree M hg' q π hπ hm u htu hoff 2 ⟨z,hz.symm⟩)
      (singlePoleDegreeLower M hg' u htu)
  obtain ⟨hx,hxy,hsep⟩ := cubicFromSections σ M hg' u v htu htwo
    hodd c₃ c₂ c₁ c₀ b₁ b₀ hc hrel
  let Y := C c₃ * (F₂ - C ((2 : K)⁻¹) * (C b₁*F₁ + C b₀*F₀))
  refine goodScaledCubic hi M r s hr hf σ ((k+7+1)*3+4) hdeg hdisc (C c₃*F₁) Y F₀
    (c₂+b₁^2/4) (c₃*(c₁+b₁*b₀/2)) (c₃^2*(c₀+b₀^2/4))
    (fun H hH => ⟨(hforms H hH).1,fun m => enlargeCubicBudget (hk'.trans hle) ((hforms H hH).2 m)⟩)
    D hD hsize' (fun z hz => ⟨hclear z (hcoeff z hz),enlargeCubicBudget hle (hs z (hcoeff z hz))⟩)
    hsep j p hp (fun n l => hclear _ (hpcoeff n l)) ?_
  have hy' : φ Y / φ F₀ = i c₃*(v-(i b₁*u+i b₀)/2) := by
    have : CharZero M.K := charZero_of_injective_algebraMap (algebraMap Qbar M.K).injective
    have hne : φ F₀ ≠ 0 := h₀
    have hC (z : K) : φ (C z) = i z := eval₂Hom_C _ _ _
    simp only [Y, map_mul, map_sub, map_add, hC, map_inv₀, map_ofNat, u, v]
    field_simp
  refine ⟨h₀, hx'.symm ▸ hx, ?_, ?_⟩
  · rw [hy', hx', eval₂Hom_C, eval₂Hom_C, eval₂Hom_C]
    exact hxy
  · rw [hx', eval₂Hom_comp_C, map_add, map_mul, eval₂Hom_X', eval₂Hom_X', eval₂Hom_C,
      map_intCast, Int.cast_natCast]
    exact he

section Exceptional

variable {K : Type} [Field K]

/-- The two exponents of a supported monomial lie in the degree triangle. -/
private theorem triangle {F : MvPolynomial (Fin 2) K} {a : Fin 2 →₀ ℕ}
    (ha : a ∈ F.support) : a 0 + a 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] using
    le_totalDegree ha

/-- A box of side H contains the whole support when the total degree is below H. -/
private theorem support_bound {B : MvPolynomial (Fin 2) K} {H : ℕ}
    (hd : B.totalDegree < H) : B.support.card ≤ H ^ 2 := by
  rw [pow_two, ← Finset.card_range H, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => (a 0, a 1))
  · intro a ha
    have ht := (triangle (F := B) ha).trans_lt hd
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.le_add_right _ _).trans_lt ht),
      Finset.mem_range.mpr ((Nat.le_add_left _ _).trans_lt ht)⟩
  · intro a _ b _ hab
    ext i
    fin_cases i
    · exact congrArg Prod.fst hab
    · exact congrArg Prod.snd hab

/-- Clear the denominators once, reserving one factor for the given coefficient. -/
private theorem clear_coeffs {B : MvPolynomial (Fin 2) K} {b H U : ℕ}
    (hd : B.totalDegree < H) (hb : ∀ a, small b (B.coeff a)) (hu : b * H ^ 2 ≤ U) :
    ∃ D : ℕ, 0 < D ∧ ∀ a, IsIntegral ℤ ((C (D : K) * B).coeff a) ∧
      ∀ σ : K →+* ℂ, ‖σ ((C (D : K) * B).coeff a)‖ ≤ (2 : ℝ) ^ U := by
  choose d hpos hle hint hnorm using hb
  refine ⟨∏ a ∈ B.support, d a, Finset.prod_pos (fun a _ => hpos a), fun a => ?_⟩
  rw [coeff_C_mul]
  by_cases ha : a ∈ B.support
  · let r := ∏ x ∈ B.support.erase a, d x
    rw [← Finset.prod_erase_mul _ d ha, Nat.cast_mul, mul_assoc]
    refine ⟨(isIntegral_natCast r).mul (hint a), fun σ => ?_⟩
    have hr : r ≤ (2 ^ b) ^ (B.support.erase a).card :=
      Finset.prod_le_pow_card _ d _ (fun x _ => hle x)
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    calc
      _ ≤ ((2 : ℝ) ^ b) ^ (B.support.erase a).card * 2 ^ b :=
        mul_le_mul (by exact_mod_cast hr) (hnorm a σ) (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (b * B.support.card) := by
        rw [← pow_succ, Finset.card_erase_add_one ha, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ (support_bound hd)).trans hu)
  · rw [notMem_support_iff.mp ha, mul_zero]
    exact ⟨isIntegral_zero, fun σ => by rw [map_zero, norm_zero]; positivity⟩

/-- Reflect units by total degree and descend absolute irreducibility to the model field. -/
private theorem prime_equation [NumberField K] {f : Equation} (ha : AbsolutelyIrreducible f) :
    Prime (MvPolynomial.map (Int.castRingHom K) f) := by
  let u := (IsAlgClosed.lift (R := ℚ) (S := K) (M := Qbar)).toRingHom
  have : IsLocalHom (MvPolynomial.map (σ := Fin 2) u) := by
    constructor
    intro p hp
    have hd := totalDegree_le_of_dvd_of_isDomain (isUnit_iff_dvd_one.mp hp) one_ne_zero
    rw [totalDegree_one] at hd
    unfold totalDegree at hd
    rw [support_map_of_injective _ u.injective] at hd
    have he := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 from Nat.eq_zero_of_le_zero hd)
    have hn : p.coeff 0 ≠ 0 := by
      intro hz
      apply hp.ne_zero
      rw [he, hz, map_zero, map_zero]
    rw [he]
    exact (isUnit_iff_ne_zero.mpr hn).map C
  apply Irreducible.prime
  apply Irreducible.of_map (f := MvPolynomial.map u)
  rw [MvPolynomial.map_map,
    RingHom.ext_int (u.comp (Int.castRingHom K)) (Int.castRingHom Qbar)]
  exact ha

open Polynomial

/-- Relative primality forces both polynomials in a Sylvester kernel vector to vanish. -/
private theorem resultant_ne {f g : K[X][X]} (hf : f ≠ 0) (hfg : IsRelPrime f g) :
    resultant f g ≠ 0 := by
  let b := ((degreeLT.basis K[X] f.natDegree).prod
    (degreeLT.basis K[X] g.natDegree)).reindex finSumFinEquiv
  let c := degreeLT.basis K[X] (f.natDegree + g.natDegree)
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
  have eq : f * (B : K[X][X]) + g * (A : K[X][X]) = 0 := congrArg Subtype.val hz
  have hdiv : f ∣ g * (A : K[X][X]) := by
    rw [eq_neg_of_add_eq_zero_right eq]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ha : (A : K[X][X]) = 0 := by
    by_contra hn
    have hd := Polynomial.degree_le_of_dvd (hfg.dvd_of_dvd_mul_left hdiv) hn
    rw [degree_eq_natDegree hf] at hd
    exact (mem_degreeLT.mp A.property).not_ge hd
  rw [ha, mul_zero, add_zero] at eq
  have hb := (mul_eq_zero.mp eq).resolve_left hf
  apply hv
  rw [show (A, B) = 0 from Prod.ext (Subtype.ext ha) (Subtype.ext hb), map_zero]

/-- With both outer degrees zero a common point gives a forbidden inner factor.
Otherwise specialize the Sylvester identity at the given point. -/
private theorem resultant_root {f g : K[X][X]} {a b : K} (hfg : IsRelPrime f g)
    (hf : Polynomial.eval₂ (evalRingHom a) b f = 0)
    (hg : Polynomial.eval₂ (evalRingHom a) b g = 0) :
    (resultant f g).IsRoot a := by
  have factor (p : K[X][X]) (hd : p.natDegree = 0)
      (he : Polynomial.eval₂ (evalRingHom a) b p = 0) :
      Polynomial.C (Polynomial.X - Polynomial.C a) ∣ p := by
    rw [eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at he
    rw [eq_C_of_natDegree_eq_zero hd]
    exact _root_.map_dvd Polynomial.C (dvd_iff_isRoot.mpr he)
  have h : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by
    by_contra! h
    exact not_isUnit_X_sub_C a (Polynomial.isUnit_C.mp
      (hfg (factor f h.1 hf) (factor g h.2 hg)))
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl h
  have hz := congrArg (Polynomial.eval₂ (evalRingHom a) b) he
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hf, hg,
    zero_mul, zero_mul, zero_add, Polynomial.eval₂_C] at hz
  exact hz.symm

/-- Split the variables in either order, preserving evaluation and individual coefficients. -/
private theorem split_vars (K : Type) [Field K] (e : Equiv.Perm (Fin 2)) :
    ∃ E : MvPolynomial (Fin 2) K ≃+* K[X][X],
      (∀ (P : Fin 2 → K) F, Polynomial.eval₂ (evalRingHom (P (e 1))) (P (e 0)) (E F) =
        MvPolynomial.eval P F) ∧
      ∀ F k j, ((E F).coeff k).coeff j =
        (MvPolynomial.rename e.symm F).coeff (exponent k j) := by
  let E := ((MvPolynomial.renameEquiv K e.symm).trans
    (MvPolynomial.finSuccEquiv K 1)).toRingEquiv.trans
    (mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)
  refine ⟨E, ?_, ?_⟩
  · intro P F
    suffices (eval₂RingHom (evalRingHom (P (e 1))) (P (e 0))).comp E.toRingHom =
        MvPolynomial.eval P from RingHom.congr_fun this F
    apply MvPolynomial.ringHom_ext
    · intro a
      have hc : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C a) =
          Polynomial.C (MvPolynomial.C a) := (MvPolynomial.finSuccEquiv K 1).commutes a
      have hc' : MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.C a) =
          Polynomial.C a := (MvPolynomial.uniqueAlgEquiv K (Fin 1)).commutes a
      simp [E, hc, hc']
    · intro i
      have hx : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 1) =
          Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
      obtain ⟨j, rfl⟩ := e.surjective i
      fin_cases j <;> simp [E, MvPolynomial.finSuccEquiv_X_zero, hx,
        MvPolynomial.uniqueAlgEquiv_apply, coe_eval₂RingHom]
  intro F k j
  have he : Finsupp.cons k (Finsupp.single (default : Fin 1) j) = exponent k j := by
    ext i
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [exponent]
    · fin_cases l
      rw [Finsupp.cons_succ]
      simp [exponent]
  change (((MvPolynomial.finSuccEquiv K 1 (MvPolynomial.rename e.symm F)).map
    (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom).coeff k).coeff j = _
  rw [Polynomial.coeff_map]
  change (MvPolynomial.uniqueAlgEquiv K (Fin 1) _).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff, he]

/-- The coefficient formula for a split form controls both degrees and all conjugates. -/
private theorem split_bounds {e : Equiv.Perm (Fin 2)}
    {E : MvPolynomial (Fin 2) K ≃+* K[X][X]}
    (he : ∀ F k j, ((E F).coeff k).coeff j =
      (MvPolynomial.rename e.symm F).coeff (exponent k j))
    {F : MvPolynomial (Fin 2) K} {H B : ℕ} (hd : F.totalDegree ≤ H)
    (hb : ∀ a, IsIntegral ℤ (F.coeff a) ∧ ∀ σ : K →+* ℂ, ‖σ (F.coeff a)‖ ≤ (B : ℝ)) :
    (E F).natDegree ≤ H ∧ ∀ k, ((E F).coeff k).natDegree ≤ H ∧
      ∀ j, IsIntegral ℤ (((E F).coeff k).coeff j) ∧
        ∀ σ : K →+* ℂ, ‖σ (((E F).coeff k).coeff j)‖ ≤ (B : ℝ) := by
  have hz (k j : ℕ) (h : H < k + j) : ((E F).coeff k).coeff j = 0 := by
    rw [he]
    by_contra hn
    have ht := (triangle (MvPolynomial.mem_support_iff.mpr hn)).trans
      ((MvPolynomial.totalDegree_rename_le _ F).trans hd)
    exact h.not_ge (by simpa [exponent] using ht)
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext j
    rw [hz k j (by omega), Polynomial.coeff_zero]
  · intro k
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hz k j (by omega)), ?_⟩
    intro j
    rw [he]
    let a := Finsupp.mapDomain e (exponent k j)
    have ha : Finsupp.mapDomain e.symm a = exponent k j := by
      ext i
      simp [a, Finsupp.mapDomain_equiv_apply]
    rw [← ha, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact hb a

/-- Each convolution uses at most H + 1 products of integral coefficients. -/
private theorem coeff_mul_bound {Q P : K[X]} {H B L : ℕ} (hd : Q.natDegree ≤ H)
    (hq : ∀ i, IsIntegral ℤ (Q.coeff i) ∧ ∀ σ : K →+* ℂ, ‖σ (Q.coeff i)‖ ≤ (B : ℝ))
    (hp : ∀ i, IsIntegral ℤ (P.coeff i) ∧ ∀ σ : K →+* ℂ, ‖σ (P.coeff i)‖ ≤ (L : ℝ))
    (j : ℕ) : IsIntegral ℤ ((Q * P).coeff j) ∧
      ∀ σ : K →+* ℂ, ‖σ ((Q * P).coeff j)‖ ≤ (((H + 1) * B * L : ℕ) : ℝ) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => Q.coeff i * P.coeff k)]
  have cut : Finset.range (min j H + 1) ⊆ Finset.range j.succ :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset cut (f := fun i => Q.coeff i * P.coeff (j - i)) (by
    intro i hi hi'
    simp only [Finset.mem_range] at hi hi'
    rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega), zero_mul])]
  refine ⟨IsIntegral.sum _ (fun i _ => (hq i).1.mul (hp _).1), fun σ => ?_⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (min j H + 1), (B : ℝ) * L := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul ((hq i).2 σ) ((hp _).2 σ) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact_mod_cast (show (min j H + 1) * (B * L) ≤ (H + 1) * B * L by
        rw [mul_assoc (H + 1)]
        exact Nat.mul_le_mul_right _ (by omega))

/-- Expand by permutations, retaining integrality and the same bound at every embedding. -/
private theorem det_bound {N H B : ℕ} (A : Matrix (Fin N) (Fin N) K[X])
    (ha : ∀ i k, (A i k).natDegree ≤ H ∧ ∀ j, IsIntegral ℤ ((A i k).coeff j) ∧
      ∀ σ : K →+* ℂ, ‖σ ((A i k).coeff j)‖ ≤ (B : ℝ)) (j : ℕ) :
    IsIntegral ℤ (A.det.coeff j) ∧ ∀ σ : K →+* ℂ,
      ‖σ (A.det.coeff j)‖ ≤ ((N.factorial * ((H + 1) * B) ^ N : ℕ) : ℝ) := by
  have product (π : Equiv.Perm (Fin N)) (s : Finset (Fin N)) :
      ∀ t, IsIntegral ℤ ((∏ i ∈ s, A (π i) i).coeff t) ∧ ∀ σ : K →+* ℂ,
        ‖σ ((∏ i ∈ s, A (π i) i).coeff t)‖ ≤ ((((H + 1) * B) ^ s.card : ℕ) : ℝ) := by
    induction s using Finset.induction_on with
    | empty =>
      intro t
      rw [Finset.prod_empty, Polynomial.coeff_one, Finset.card_empty, pow_zero]
      split <;> simp [isIntegral_one, isIntegral_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact coeff_mul_bound (ha (π i) i).1 (ha (π i) i).2 ih
  have signed (π : Equiv.Perm (Fin N)) :
      IsIntegral ℤ ((Equiv.Perm.sign π • ∏ i, A (π i) i).coeff j) ∧ ∀ σ : K →+* ℂ,
        ‖σ ((Equiv.Perm.sign π • ∏ i, A (π i) i).coeff j)‖ ≤ ((((H + 1) * B) ^ N : ℕ) : ℝ) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      simpa [h, Units.smul_def] using product π Finset.univ j
  rw [Matrix.det_apply, finsetSum_coeff]
  refine ⟨IsIntegral.sum _ (fun π _ => (signed π).1), fun σ => ?_⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  simpa [Fintype.card_perm, nsmul_eq_mul] using Finset.sum_le_sum
    (s := (Finset.univ : Finset (Equiv.Perm (Fin N)))) (fun π _ => (signed π).2 σ)

/-- Eliminate the other variable over K. Each entry of the Sylvester matrix is
a coefficient polynomial of one input or zero, so the determinant budget applies. -/
private theorem coordinate_resultant {F G : MvPolynomial (Fin 2) K} {P : Fin 2 → K}
    {H U : ℕ} (hu : H + 1 ≤ U) (hf : F ≠ 0) (hfg : IsRelPrime F G)
    (hf₀ : MvPolynomial.eval P F = 0) (hg₀ : MvPolynomial.eval P G = 0)
    (hdf : F.totalDegree ≤ H) (hdg : G.totalDegree ≤ H)
    (hcf : ∀ a, IsIntegral ℤ (F.coeff a) ∧ ∀ σ : K →+* ℂ, ‖σ (F.coeff a)‖ ≤ (2 : ℝ) ^ U)
    (hcg : ∀ a, IsIntegral ℤ (G.coeff a) ∧ ∀ σ : K →+* ℂ, ‖σ (G.coeff a)‖ ≤ (2 : ℝ) ^ U)
    (i : Fin 2) :
    ∃ R : K[X], R ≠ 0 ∧ R.IsRoot (P i) ∧ ∀ j, IsIntegral ℤ (R.coeff j) ∧
      ∀ σ : K →+* ℂ, ‖σ (R.coeff j)‖ ≤ (2 : ℝ) ^ (10 * H * U) := by
  let e := Equiv.swap i (1 : Fin 2)
  obtain ⟨E, heval, hcoeff⟩ := split_vars K e
  let f := E F
  let g := E G
  have hn : f ≠ 0 := (map_ne_zero_iff E E.injective).mpr hf
  have hr : IsRelPrime f g := by
    apply IsRelPrime.of_map E.symm
    simpa [f, g] using hfg
  refine ⟨resultant f g, resultant_ne hn hr, ?_, ?_⟩
  · have he : e 1 = i := Equiv.swap_apply_right _ _
    rw [← he]
    exact resultant_root (b := P (e 0)) hr ((heval P F).trans hf₀) ((heval P G).trans hg₀)
  obtain ⟨hm, hfb⟩ := split_bounds (B := 2 ^ U) hcoeff hdf (by push_cast; exact hcf)
  obtain ⟨hn', hgb⟩ := split_bounds (B := 2 ^ U) hcoeff hdg (by push_cast; exact hcg)
  let N := f.natDegree + g.natDegree
  have hN : N ≤ 2 * H := by
    rw [two_mul]
    exact Nat.add_le_add hm hn'
  let A := sylvester f g f.natDegree g.natDegree
  have entries (r k : Fin N) : (A r k).natDegree ≤ H ∧
      ∀ j, IsIntegral ℤ ((A r k).coeff j) ∧
        ∀ σ : K →+* ℂ, ‖σ ((A r k).coeff j)‖ ≤ ((2 ^ U : ℕ) : ℝ) := by
    refine Fin.addCases (m := f.natDegree) (n := g.natDegree) (fun l => ?_) (fun l => ?_) k
    · simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact hgb _
      · simp [isIntegral_zero]
    · simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact hfb _
      · simp [isIntegral_zero]
  intro j
  obtain ⟨hi, hb⟩ := det_bound A entries j
  refine ⟨hi, fun σ => (hb σ).trans ?_⟩
  have hmul : H + 1 ≤ (H + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hsize : N.factorial * ((H + 1) * 2 ^ U) ^ N ≤ 2 ^ (10 * H * U) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hmul) _)).trans
      (Elimination.detBudget hu hN).1
  exact_mod_cast hsize

open NumberField

/-- An injective change of coefficients preserves the index of the first nonzero term. -/
private theorem map_trailing {A L : Type} [CommRing A] [CommRing L] {ι : A →+* L}
    (hi : Function.Injective ι) (R : A[X]) :
    (R.map ι).trailingCoeff = ι R.trailingCoeff := by
  unfold trailingCoeff natTrailingDegree trailingDegree
  rw [Polynomial.support_map_of_injective R hi, Polynomial.coeff_map]

/-- The lowest nonzero coefficient of the product of the conjugates is the norm
of the lowest nonzero coefficient. Bound this coefficient of the norm polynomial. -/
private theorem norm_trailing_bound [NumberField K] {R : K[X]} {Q : (𝓞 K)[X]} {b : ℕ}
    (hq : Q.map (algebraMap (𝓞 K) K) = R)
    (hb : ∀ j, ∀ σ : K →+* ℂ, ‖σ (R.coeff j)‖ ≤ (2 : ℝ) ^ b) :
    (Algebra.norm ℤ Q.trailingCoeff).natAbs ≤ (2 ^ b) ^ Module.finrank ℚ K := by
  classical
  have hprod (s : Finset (K →ₐ[ℚ] ℂ)) :
      (∏ σ ∈ s, R.map σ.toRingHom).trailingCoeff = ∏ σ ∈ s, σ R.trailingCoeff ∧
      ‖(∏ σ ∈ s, R.map σ.toRingHom).trailingCoeff‖ ≤ ((2 : ℝ) ^ b) ^ s.card := by
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (1 : ℂ[X]).trailingCoeff = 1 :=
        (trailingCoeff_eq_coeff_zero (by simp)).trans coeff_one_zero
      simp [h1]
    | @insert σ s hσ ih =>
      rw [Finset.prod_insert hσ, trailingCoeff_mul, Finset.prod_insert hσ,
        map_trailing σ.toRingHom.injective, Finset.card_insert_of_notMem hσ, pow_succ', norm_mul]
      exact ⟨congrArg (σ R.trailingCoeff * ·) ih.1,
        mul_le_mul (hb R.natTrailingDegree σ.toRingHom) ih.2 (norm_nonneg _) (by positivity)⟩
  obtain ⟨h, hle⟩ := hprod Finset.univ
  have ht : R.trailingCoeff = (Q.trailingCoeff : K) := by
    rw [← hq, map_trailing RingOfIntegers.coe_injective]
  rw [h, Finset.card_univ, AlgHom.card, ← Algebra.norm_eq_prod_embeddings,
    ht, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast] at hle
  exact_mod_cast hle

/-- For a nonzero integer root, the linear factor divides the polynomial over
the ring of integers. Take norms of the resulting divisibility of trailing coefficients. -/
private theorem integer_root_bound [NumberField K] {R : K[X]} {z : ℤ} {b : ℕ}
    (hr : R ≠ 0) (hz : R.IsRoot (z : K))
    (hc : ∀ j, IsIntegral ℤ (R.coeff j) ∧ ∀ σ : K →+* ℂ, ‖σ (R.coeff j)‖ ≤ (2 : ℝ) ^ b) :
    z.natAbs ≤ 2 ^ b := by
  by_cases hz₀ : z = 0
  · simp [hz₀]
  let ι := algebraMap (𝓞 K) K
  have hl : R ∈ Polynomial.lifts ι :=
    (lifts_iff_coeff_lifts R).mpr (fun j => ⟨⟨R.coeff j, (hc j).1⟩, rfl⟩)
  obtain ⟨Q, hq⟩ := (mem_lifts R).mp hl
  have hne : Q ≠ 0 := by
    intro he
    apply hr
    rw [← hq, he, Polynomial.map_zero]
  let a := algebraMap ℤ (𝓞 K) z
  have ha : a ≠ 0 := by
    change (z : 𝓞 K) ≠ 0
    exact_mod_cast hz₀
  have hroot : Q.IsRoot a := by
    apply (isRoot_map_iff (f := ι) RingOfIntegers.coe_injective).mp
    rw [hq, show ι a = (z : K) from map_intCast ι z]
    exact hz
  have hd : a ∣ Q.trailingCoeff := by
    obtain ⟨T, ht⟩ := dvd_iff_isRoot.mpr hroot
    have he : (Polynomial.X - Polynomial.C a).coeff 0 = -a := by simp
    rw [ht, trailingCoeff_mul, trailingCoeff_eq_coeff_zero (he ▸ neg_ne_zero.mpr ha), he]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl a)) _
  have hn : Algebra.norm ℤ Q.trailingCoeff ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (mt trailingCoeff_eq_zero.mp hne)
  have hle := Int.natAbs_le_of_dvd_ne_zero (_root_.map_dvd (Algebra.norm ℤ) hd) hn
  unfold a at hle
  rw [Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at hle
  exact (Nat.pow_le_pow_iff_left (Module.finrank_pos (R := ℚ) (M := K)).ne').mp
    (hle.trans (norm_trailing_bound hq (fun j => (hc j).2)))

end Exceptional

/-- §10.3, p. 38. Eliminate against the exceptional denominator. -/
theorem exceptionalBox (k : ℕ) :
    ∃ j : ℕ, ∀ f : Equation, AbsolutelyIrreducible f → ∀ M, Good f (budget f k) M →
      ∀ P : Point, eval P f = 0 → eval (fun i => (P i : M.K)) M.B = 0 →
        ∀ i, (P i).natAbs < 2 ^ budget f j := by
  refine ⟨k + 10, fun f ha M hm P hp hb i => ?_⟩
  let t := denseSize f + 2
  let H := t ^ 2
  let U := t ^ (k + 4)
  have ht : 2 ≤ t := Nat.le_add_left _ _
  obtain ⟨hs, hc⟩ := Elimination.denseBounds f
  obtain ⟨hB, hsmall⟩ := hm.forms M.B (by simp)
  have hdt : denseSize f < H :=
    (show denseSize f < t by unfold t; omega).trans_le (Nat.le_self_pow (by decide) _)
  have hdB : M.B.totalDegree < H := by
    unfold H t
    nlinarith [Nat.sub_le f.totalDegree 2]
  have hu : H + 1 ≤ U := Nat.pow_lt_pow_right ht (by omega : 2 < k + 4)
  have hbu : budget f k * H ^ 2 ≤ U := by
    change t ^ k * (t ^ 2) ^ 2 ≤ t ^ (k + 4)
    rw [← pow_mul, pow_add]
  obtain ⟨D, hD, hcg⟩ := clear_coeffs hdB hsmall hbu
  let F := MvPolynomial.map (Int.castRingHom M.K) f
  let G := C (D : M.K) * M.B
  have hf : Prime F := prime_equation ha
  have hfg : IsRelPrime F G := by
    have hunit : IsUnit (C (D : M.K) : MvPolynomial (Fin 2) M.K) :=
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hD.ne')).map C
    exact hf.irreducible.isRelPrime_iff_not_dvd.mpr fun h => hm.denominator (hunit.dvd_mul_left.mp h)
  have hf₀ : eval (fun j => (P j : M.K)) F = 0 := by
    have he := congrArg (Int.castRingHom M.K) hp
    rw [MvPolynomial.map_eval, map_zero] at he
    exact he
  have hg₀ : eval (fun j => (P j : M.K)) G = 0 := by
    rw [show G = C (D : M.K) * M.B from rfl, map_mul, hb, mul_zero]
  have hdf : F.totalDegree ≤ H := by
    unfold F totalDegree
    rw [support_map_of_injective _ (show Function.Injective (Int.castRingHom M.K) from
      Int.cast_injective)]
    exact (Nat.le_of_succ_le hs).trans hdt.le
  have hdg : G.totalDegree ≤ H := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hdB.le
  have hcf (a) : IsIntegral ℤ (F.coeff a) ∧
      ∀ σ : M.K →+* ℂ, ‖σ (F.coeff a)‖ ≤ (2 : ℝ) ^ U := by
    unfold F
    rw [coeff_map, Int.coe_castRingHom]
    refine ⟨isIntegral_intCast _, fun σ => ?_⟩
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast (hc a).trans (Nat.pow_le_pow_right (by decide) (hdt.le.trans (Nat.le_of_succ_le hu)))
  obtain ⟨R, hr, hroot, hcoeff⟩ := coordinate_resultant hu hf.ne_zero hfg
    hf₀ hg₀ hdf hdg hcf hcg i
  refine (integer_root_bound hr hroot hcoeff).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)
  have h4 : 10 < t ^ 4 := (by decide : 10 < 2 ^ 4).trans_le (Nat.pow_le_pow_left ht _)
  calc
    10 * H * U < t ^ 4 * H * U := by
      have ht' : 0 < t := by omega
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h4 (by unfold H; positivity))
        (by unfold U; positivity)
    _ = budget f (k + 10) := by
      change t ^ 4 * t ^ 2 * t ^ (k + 4) = t ^ (k + 10)
      rw [pow_add, pow_add]
      ring

section CubicHeights

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Remove the positive clearing denominator before bounding the relative height. -/
private theorem ichCoeff {a : K} {b : ℕ} (hi : IsIntegral ℤ a) (hs : small b a) :
    (∀ σ : K →+* ℂ, ‖σ a‖ ≤ (2 : ℝ)^b) ∧
    Height.logHeight₁ a ≤ (finrank ℚ K : ℝ) * (b * Real.log 2) := by
  obtain ⟨d, hd, _, _, h⟩ := hs
  have ha (σ : K →+* ℂ) : ‖σ a‖ ≤ (2 : ℝ)^b := by
    have he := h σ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at he
    exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans he
  exact ⟨ha, by simpa only [Real.log_pow] using
    logHeight_le_of_integral hi (one_le_pow₀ (by norm_num)) ha⟩

/-- The places in S have weight one or two. -/
private theorem ichPlaces (K : Type) [Field K] [NumberField K] :
    let s := Fintype.card (InfinitePlace K)
    1 ≤ s ∧ s ≤ finrank ℚ K ∧ finrank ℚ K ≤ 2*s := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank K
  have := finrank_pos (R := ℚ) (M := K)
  simp only [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- Local maximum in the coefficient height of the monic cubic, with multiplier one. -/
private def ichMax (a b c : K) (v : InfinitePlace K) : ℝ :=
  max 1 (max (v a) (max (v b) (v c)))

/-- The finite places contribute zero for each integral coefficient. -/
private theorem ichIntegralSum {a : K} (ha : IsIntegral ℤ a) :
    Height.logHeight₁ a = ∑ v : InfinitePlace K, v.mult * Real.posLog (v a) := by
  have hfin (v : FinitePlace K) : Real.posLog (v a) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _), ← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨a, ha⟩ : 𝓞 K)
  simp [NumberField.logHeight₁_eq, hfin]

/-- The unnormalized coefficient height lies between the individual relative
heights and their sum. This keeps the degree factor in (2.6) explicit. -/
private theorem ichHeights {a b c : K} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b)
    (hc : IsIntegral ℤ c) :
    let H := ∑ v : InfinitePlace K, v.mult * Real.log (ichMax a b c v)
    0 ≤ H ∧ Height.logHeight₁ a ≤ H ∧ Height.logHeight₁ b ≤ H ∧
      Height.logHeight₁ c ≤ H ∧
      H ≤ Height.logHeight₁ a + Height.logHeight₁ b + Height.logHeight₁ c := by
  intro H
  have he (v : InfinitePlace K) :
      Real.log (ichMax a b c v) = max (Real.posLog (v a))
        (max (Real.posLog (v b)) (Real.posLog (v c))) := by
    have h (z : K) : Real.posLog (v z) = Real.log (max 1 (v z)) := by
      rcases le_total (v z) 1 with hz | hz
      · rw [max_eq_left hz, Real.log_one, Real.posLog_eq_zero_iff,
          abs_of_nonneg (apply_nonneg _ _)]
        exact hz
      · rw [max_eq_right hz, Real.posLog_apply, max_eq_right (Real.log_nonneg hz)]
    rw [h, h, h]
    unfold ichMax
    have hm : Monotone (fun x : ℝ => Real.log (max 1 x)) :=
      fun x y hxy => Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le_max le_rfl hxy)
    exact hm.map_max.trans (congrArg (max _) hm.map_max)
  have hp (v : InfinitePlace K) (z : K) : 0 ≤ Real.posLog (v z) := by
    rw [Real.posLog_apply]; exact le_max_left _ _
  rw [ichIntegralSum ha, ichIntegralSum hb, ichIntegralSum hc,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold H
  refine ⟨Finset.sum_nonneg fun v _ => ?_, Finset.sum_le_sum fun v _ => ?_,
    Finset.sum_le_sum fun v _ => ?_, Finset.sum_le_sum fun v _ => ?_,
    Finset.sum_le_sum fun v _ => ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  all_goals rw [he]
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (Nat.cast_nonneg _)
  · rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have := hp v a
    have := hp v b
    have := hp v c
    grind

/-- The right hand side of Bérczes–Evertse–Győry (2.6) for n = 3 and Q_S = 1. -/
private def ichR (s : ℕ) (D H : ℝ) : ℝ :=
  (12*(s:ℝ))^(17172*s) * D^216 * Real.exp (4050*H)

/-- Multiply three independent dyadic estimates, reserving one bit for log 2. -/
private theorem ichMultiply {q T D E : ℝ} {v i j b d r p : ℕ} (ht : 0 ≤ T)
    (hd : 0 ≤ D) (he : 0 ≤ E) (hq : q ≤ 2^v) (ht' : T ≤ 2^i) (hd' : D ≤ 2^b)
    (he' : E ≤ 2^r) (hp : 1 + v + i*j + b*d + r ≤ p) :
    q * (T^j * D^d * E) ≤ 2^p * Real.log 2 := by
  calc
    _ ≤ 2^v * (((2:ℝ)^i)^j * (2^b)^d * 2^r) := by gcongr
    _ = (2:ℝ)^(1 + v + i*j + b*d + r) * (1/2) := by
      rw [← pow_mul, ← pow_mul, pow_add, pow_add, pow_add, pow_add, pow_one]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hp)
      (by linarith [Real.log_two_gt_d9]) (by norm_num) (by positivity)

/-- Numerical absorption of the three exponents into the input budget. -/
private theorem ichBits {S V b s : ℕ} (hS : 2 ≤ S) (hv : 1 ≤ V)
    (hb : b ≤ V) (hs : s ≤ V) :
    1 + V + 5*V*(17172*s) + b*216 + 12150*V^2 ≤ V^2*S^17 := by
  have h17 : 131072 ≤ S^17 := (by decide : 131072 ≤ 2^17).trans (Nat.pow_le_pow_left hS _)
  apply le_trans _ (Nat.mul_le_mul_left _ h17)
  nlinarith only [hv, hb, Nat.mul_le_mul_left V hs]

/-- Convert the exponential height factor in (2.6) to a power of two. -/
private theorem ichExpBound {V q b : ℕ} {H : ℝ} (hqv : q ≤ V) (hb : b ≤ V)
    (hh : H ≤ 3 * q * (b * Real.log 2)) :
    Real.exp (4050*H) ≤ (2:ℝ)^(12150*V^2) := by
  rw [← Real.exp_log (by positivity : (0:ℝ) < 2^(12150*V^2)), Real.log_pow]
  rw [Real.exp_le_exp]
  push_cast
  calc
    _ ≤ 4050 * (3 * (V:ℝ) * (V * Real.log 2)) := by
      apply mul_le_mul_of_nonneg_left (hh.trans _) (by norm_num)
      gcongr
    _ = _ := by ring

/-- Pay for the field degree when returning from absolute to relative height.
The resulting exponent depends only on k. -/
private theorem ichBudget {f : Equation} {k s q : ℕ} {D H : ℝ}
    (hs : s ≤ q) (hq : q ≤ f.totalDegree) (hd : 0 ≤ D)
    (hd' : D ≤ (2:ℝ)^budget f k)
    (hh : H ≤ 3 * q * (budget f k * Real.log 2)) :
    q * ichR s D H ≤ ((2 ^ budget f (2 * max 1 k + 17) : ℕ) : ℝ) * Real.log 2 := by
  let S := denseSize f + 2
  let V := S ^ max 1 k
  have hS : 2 ≤ S := Nat.le_add_left _ _
  have hv : S ≤ V := Nat.le_self_pow (by omega) _
  have hv1 : 1 ≤ V := by omega
  have hqv : q ≤ V := by have := (Elimination.denseBounds f).1; unfold S at hv; omega
  have hb : budget f k ≤ V := Nat.pow_le_pow_right (by omega : 0 < S) (le_max_right _ _)
  have hQ : (q : ℝ) ≤ 2^V := by exact_mod_cast hqv.trans Nat.lt_two_pow_self.le
  have hT : 12*(s:ℝ) ≤ 2^(5*V) := by
    calc
      _ ≤ 2^4 * (2:ℝ)^V := by
        have : (s:ℝ) ≤ 2^V := (Nat.cast_le.mpr hs).trans hQ
        gcongr
        norm_num
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hE := ichExpBound hqv hb hh
  have hpow : 1 + V + 5*V*(17172*s) + budget f k*216 + 12150*V^2 ≤
      budget f (2 * max 1 k + 17) := by
    change _ ≤ S ^ (2 * max 1 k + 17)
    rw [pow_add, mul_comm 2, pow_mul]
    exact ichBits hS hv1 hb (hs.trans hqv)
  have hT0 : 0 ≤ 12*(s:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  unfold ichR
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact ichMultiply (j := 17172*s) (d := 216) hT0 hd
    (Real.exp_pos (4050*H)).le hQ hT hd' hE hpow

/-- Absolute logarithmic height is unchanged under an arbitrary embedding. -/
private theorem ichTransport (ι : K →+* L) (x : K) :
    Height.logHeight₁ (ι x) / finrank ℚ L = Height.logHeight₁ x / finrank ℚ K := by
  let := ι.toAlgebra
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  change Height.logHeight₁ (algebraMap K L x) / _ = _
  rw [g0ThueHeightExtension, ← finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ (by exact_mod_cast (finrank_pos (R := K) (M := L)).ne')]

/-- Conversion to a conjugate bound works at zero as well. -/
private theorem ichOutput {x : K} {n : ℕ} {R : ℝ}
    (hx : Height.logHeight₁ x / finrank ℚ K ≤ R)
    (hr : finrank ℚ K * R ≤ (n : ℝ) * Real.log 2) (σ : K →+* ℂ) :
    ‖σ x‖ ≤ (2 : ℝ)^n := by
  have hq : (0:ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  apply conjugate_le_pow_of_logHeight _ σ
  rw [mul_comm] at hr
  exact ((div_le_iff₀ hq).mp hx).trans hr

/-- A root of the monic cubic is bounded by three times the coefficient bound. -/
private theorem ichRoot {a b c z : ℂ} {H : ℝ} (hh : 0 ≤ H)
    (ha : ‖a‖ ≤ Real.exp H) (hb : ‖b‖ ≤ Real.exp H) (hc : ‖c‖ ≤ Real.exp H)
    (hz : z^3 + a*z^2 + b*z + c = 0) : ‖z‖ ≤ 3*Real.exp H := by
  by_contra! h
  have hz1 : 1 ≤ ‖z‖ := by linarith [Real.one_le_exp_iff.mpr hh]
  have he : z^3 = -(a*z^2 + b*z + c) := by linear_combination hz
  have hle : ‖z‖^3 ≤ 3*Real.exp H * ‖z‖^2 := by
    calc
      _ = ‖a*z^2 + b*z + c‖ := by rw [← norm_pow, he, norm_neg]
      _ ≤ ‖a*z^2‖ + ‖b*z‖ + ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ Real.exp H * ‖z‖^2 + Real.exp H * ‖z‖ + Real.exp H := by
        rw [norm_mul, norm_mul, norm_pow]; gcongr
      _ = Real.exp H * (‖z‖^2 + ‖z‖ + 1) := by ring
      _ ≤ _ := by rw [mul_assoc, mul_left_comm]; gcongr; nlinarith
  nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < ‖z‖^2)]

/-- Local discriminant estimate before multiplying the archimedean factors. -/
private theorem ichLocal (a b c : ℂ) {m : ℝ} (hm : 1 ≤ m)
    (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) (hc : ‖c‖ ≤ m) :
    ‖2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c)‖ ≤ 108*m^4 := by
  rw [norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (‖a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2‖ + ‖18*a*b*c‖) := by
      gcongr; apply norm_add_le
    _ ≤ 2 * (‖a^2*b^2‖ + ‖4*b^3‖ + ‖4*a^3*c‖ + ‖27*c^2‖ + ‖18*a*b*c‖) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add_left
        ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ 2 * (m^2*m^2 + 4*m^3 + 4*m^3*m + 27*m^2 + 18*m*m*m) := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr
    _ ≤ _ := by
      linarith [pow_le_pow_right₀ hm (by decide : 2 ≤ 4),
        pow_le_pow_right₀ hm (by decide : 3 ≤ 4)]

/-- Norm bound for twice the discriminant with the relative joint height. -/
private theorem ichNorm (a b c : 𝓞 K) :
    let d := 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c)
    let H := ∑ v : InfinitePlace K, v.mult * Real.log (ichMax (a:K) b c v)
    ((Algebra.norm ℤ d).natAbs : ℝ) ≤ 108^finrank ℚ K * Real.exp (4*H) := by
  intro d H
  let m := ichMax (a:K) b c
  have h (v : InfinitePlace K) : v (d:K) ≤ 108 * m v^4 := by
    let j := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖j d‖ ≤ _
    simp only [d, map_mul, map_add, map_sub, map_pow, map_ofNat]
    have hj (u : 𝓞 K) : ‖j u‖ = v (u : K) := v.norm_embedding_eq _
    apply ichLocal _ _ _ (le_max_left _ _)
    all_goals rw [hj]; grind
  have he : ((Algebra.norm ℤ d).natAbs : ℝ) = (↑|Algebra.norm ℚ (d:K)| : ℝ) := by
    rw [← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast,
      ← Int.natCast_natAbs, Int.cast_natCast]
  rw [he, ← InfinitePlace.prod_eq_abs_norm, ← InfinitePlace.sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  unfold H
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun v _ => pow_nonneg (apply_nonneg _ _) _)
  intro v _
  apply (pow_le_pow_left₀ (apply_nonneg _ _) (h v) v.mult).trans
  rw [mul_pow, mul_left_comm (4:ℝ), Real.exp_nat_mul]
  have hmv : 0 < m v := zero_lt_one.trans_le (le_max_left _ _)
  rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hmv]

end CubicHeights

section HeightTower

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

open Polynomial IntermediateField

/-- The discriminant cost of a layer, with r further layers still to pay for.
Use the norm in the base field before taking the relative-degree power. -/
private theorem ichLayer [Algebra K L] (d : 𝓞 K) (hd : d ≠ 0)
    (h : algebraMap (𝓞 K) (𝓞 L) d ∈ differentIdeal (𝓞 K) (𝓞 L)) (r : ℕ) :
    (discr L).natAbs * (Algebra.norm ℤ (algebraMap (𝓞 K) (𝓞 L) d)).natAbs^r ≤
      ((discr K).natAbs * (Algebra.norm ℤ d).natAbs^(r+1))^finrank K L := by
  let i := algebraMap (𝓞 K) (𝓞 L)
  have hn : Algebra.norm ℤ (i d) = (Algebra.norm ℤ d)^finrank K L := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, Int.cast_pow, Algebra.coe_norm_int]
    change Algebra.norm ℚ (algebraMap K L (d:K)) = _
    rw [← Algebra.norm_norm (S := K), Algebra.norm_algebraMap, map_pow]
  have hv := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  rw [Ideal.absNorm_span_singleton, hn, Int.natAbs_pow] at hv
  have hp := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff (R := ℤ) |>.mpr hd)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L),
    hn, Int.natAbs_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (pow_pos hp _) hv))).trans
  rw [pow_succ, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r]
  exact le_of_eq (by ring)

/-- The derivative at an integral generator belongs to the different, even
when the polynomial used to adjoin it is reducible. -/
private theorem ichDerivative [Algebra K L] {z : 𝓞 L}
    (hg : Algebra.adjoin K {(z:L)} = ⊤) {p : (𝓞 K)[X]} (hp : aeval z p = 0) :
    aeval z (derivative p) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite _ z) hp
  rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K L z hg)

/-- A single integral root suffices at each layer. Keep the relative degree
for the norm and discriminant computations. -/
private theorem ichAdjoin (K : Type) [Field K] [NumberField K] (p : (𝓞 K)[X])
    {n : ℕ} (hm : p.Monic) (he : p.natDegree = n) (hn : 0 < n) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (z : 𝓞 L),
      finrank K L ≤ n ∧ Algebra.adjoin K {(z:L)} = ⊤ ∧ aeval z p = 0 := by
  let q := p.map (algebraMap (𝓞 K) K)
  have hq : q.natDegree = n := (hm.natDegree_map _).trans he
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective
    (algebraMap K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective q
    (by simpa using degree_ne_of_natDegree_ne (n := 0) (p := q) (by omega))
  change aeval u q = 0 at hu
  have hi : IsIntegral K u := ⟨q, hm.map _, hu⟩
  let L := K⟮u⟯
  let : FiniteDimensional K L := adjoin.finiteDimensional hi
  let : NumberField L := NumberField.of_module_finite K L
  let z : L := (adjoin.powerBasis hi).gen
  have hz : aeval z p = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K]
    apply (algebraMap L (AlgebraicClosure K)).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hu
  let : IsScalarTower ℤ (𝓞 K) L := IsScalarTower.of_algebraMap_eq fun x => by simp
  let w : 𝓞 L := ⟨z, isIntegral_trans z (show IsIntegral (𝓞 K) z from ⟨p, hm, hz⟩)⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, w, ?_,
    (adjoin.powerBasis hi).adjoin_gen_eq_top, ?_⟩
  · rw [show finrank K L = _ from adjoin.finrank hi, ← hq]
    exact natDegree_le_of_dvd (minpoly.dvd K u hu) (hm.map _).ne_zero
  · apply RingOfIntegers.coe_injective
    exact (Polynomial.aeval_algebraMap_apply (A := 𝓞 L) L w p).symm.trans
      (hz.trans (map_zero _).symm)

/-- Include a cube root of two only for fields below the regulator threshold. -/
private theorem ichPad (K : Type) [Field K] [NumberField K] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ι : K →+* L) (m : ℕ),
      finrank ℚ L = finrank ℚ K * m ∧ 3 ≤ finrank ℚ L ∧
      finrank ℚ L ≤ max 6 (finrank ℚ K) ∧
      (discr L).natAbs ≤ 6^finrank ℚ L * (discr K).natAbs^m := by
  by_cases h : 3 ≤ finrank ℚ K
  · refine ⟨K, inferInstance, inferInstance, RingHom.id _, 1, by simp, h, le_max_right _ _, ?_⟩
    rw [pow_one]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨L, fL, nL, iL, z, hn, hg, he⟩ := ichAdjoin K
    (Polynomial.X^3 - Polynomial.C 2) (monic_X_pow_sub_C _ (by decide))
    natDegree_X_pow_sub_C (by decide)
  have hz : z^3 = 2 := by simpa [sub_eq_zero, map_ofNat] using he
  have ht : 3*z^2 ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    have ht' := ichDerivative hg he
    norm_num [map_ofNat] at ht'
    exact ht'
  have hd : algebraMap (𝓞 K) (𝓞 L) 6 ∈ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [map_ofNat, show (6:𝓞 L) = 3*z^2*z by rw [mul_assoc, ← pow_succ, hz]; norm_num]
    exact Ideal.mul_mem_right _ _ ht
  have hd' := ichLayer (6:𝓞 K) (by norm_num) hd 0
  have hq := finrank_mul_finrank ℚ K L
  have heq (a : ℕ) : (Algebra.norm ℤ (a : 𝓞 K)).natAbs = a^finrank ℚ K := by
    have ha := Algebra.coe_norm_int (a : 𝓞 K)
    have h' : Algebra.norm ℤ (a : 𝓞 K) = (a:ℤ)^finrank ℚ K := by
      apply Int.cast_injective (α := ℚ)
      rw [ha, Int.cast_pow, Int.cast_natCast]
      simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) (a:ℚ)
    rw [h', Int.natAbs_pow, Int.natAbs_natCast]
  refine ⟨L, fL, nL, algebraMap K L, finrank K L, hq.symm, ?_, ?_, ?_⟩
  · have he' : (Algebra.norm ℤ z).natAbs^3 = 2^finrank ℚ L := by
      rw [← Int.natAbs_pow, ← map_pow, hz]
      have ha := Algebra.coe_norm_int (2 : 𝓞 L)
      have h' : Algebra.norm ℤ (2 : 𝓞 L) = (2:ℤ)^finrank ℚ L := by
        apply Int.cast_injective (α := ℚ)
        rw [ha, Int.cast_pow, Int.cast_ofNat]
        change Algebra.norm ℚ (algebraMap (𝓞 L) L 2) = _
        rw [map_ofNat]
        simpa using Algebra.norm_algebraMap (R := ℚ) (S := L) (2:ℚ)
      rw [h', Int.natAbs_pow]; norm_num
    have hv := congrArg (fun a : ℕ => a.factorization 2) he'
    change ((Algebra.norm ℤ z).natAbs^3).factorization 2 = (2^finrank ℚ L : ℕ).factorization 2 at hv
    rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul] at hv
    have := finrank_pos (R := ℚ) (M := L)
    omega
  · rw [← hq]
    exact (Nat.mul_le_mul (by omega : finrank ℚ K ≤ 2) hn).trans (le_max_left _ _)
  · norm_num only [pow_zero, mul_one, zero_add, pow_one] at hd'
    rw [show (6:𝓞 K) = ↑(6:ℕ) by norm_num, heq, mul_pow, ← pow_mul, hq, mul_comm] at hd'
    exact hd'

/-- The first two layers split the cubic. The first derivative and the
discriminant of the quotient account for both contributions to the different. -/
private theorem ichSplit (a b c d : 𝓞 K) (hd : d ≠ 0)
    (hd' : d = 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (j : 𝓞 K →+* 𝓞 L) (u v w : 𝓞 L) (m : ℕ),
      (∀ z, (j z : L) = ι (z : K)) ∧ finrank ℚ L = finrank ℚ K * m ∧ m ≤ 6 ∧
      (discr L).natAbs * (Algebra.norm ℤ (j d)).natAbs^2 ≤
        ((discr K).natAbs * (Algebra.norm ℤ d).natAbs^4)^m ∧
      j d = 2 * ((u-v)*(u-w)*(v-w))^2 ∧
      (∀ x, x^3 + j a*x^2 + j b*x + j c = (x-u)*(x-v)*(x-w)) := by
  let p : (𝓞 K)[X] := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hp : p.natDegree < 3 := by unfold p; compute_degree!
  have hm : (Polynomial.X ^ 3 + p).Monic := monic_X_pow_add
    (degree_le_natDegree.trans_lt (by exact_mod_cast hp))
  have he : (Polynomial.X ^ 3 + p).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  obtain ⟨F, fF, nF, iF, e, hF, hg, hz⟩ := ichAdjoin K _ hm he (by decide)
  let i := algebraMap (𝓞 K) (𝓞 F)
  let A := i a + e
  let B := i b + e * A
  let D := 3*e^2 + 2*i a*e + i b
  have hc : i c = -e * B := by
    simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hz
    unfold B A i
    linear_combination hz
  have heD : D ∈ differentIdeal (𝓞 K) (𝓞 F) := by
    have h := ichDerivative hg hz
    norm_num [p, derivative_mul, map_ofNat] at h
    unfold D i
    convert h using 1
    ring
  have h₁ : i d = 2 * (D^2 * (A^2 - 4*B)) := by
    rw [hd']
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, hc]
    unfold D B A
    ring
  have hdf : i d ∈ differentIdeal (𝓞 K) (𝓞 F) := by
    rw [h₁]
    apply Ideal.mem_of_dvd _ _ heD
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) _
  let q := Polynomial.C A * Polynomial.X + Polynomial.C B
  have hq : q.natDegree < 2 := by unfold q; compute_degree!
  have hm' : (Polynomial.X ^ 2 + q).Monic := monic_X_pow_add
    (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
  have he' : (Polynomial.X ^ 2 + q).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  obtain ⟨L, fL, nL, iL, v, hL, hg', hv⟩ := ichAdjoin F _ hm' he' (by decide)
  let j := algebraMap (𝓞 F) (𝓞 L)
  let u := j e
  let w := -j A - v
  have hvD : 2*v + j A ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    have h := ichDerivative hg' hv
    norm_num [q, derivative_mul, map_ofNat] at h
    exact h
  have hb : j B = v*w := by
    simp only [q, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hv
    unfold w j
    linear_combination hv
  have ha : j (i a) = -(u + v + w) := by unfold w A u; rw [map_add]; ring
  have hb' : j (i b) = u*v + u*w + v*w := by
    have h : j (i b) + u * (j (i a) + u) = v*w := by
      simpa only [B, A, map_add, map_mul] using hb
    rw [ha] at h
    linear_combination h
  have hc' : j (i c) = -(u*v*w) := by
    rw [hc, map_mul, map_neg, hb]
    change -u * (v*w) = _
    ring
  have h₂ : j (i d) = 2 * ((u-v)*(u-w)*(v-w))^2 := by
    have hd' : j D = (u-v)*(u-w) := by
      simp only [D, map_add, map_mul, map_pow, map_ofNat, ha, hb']
      change 3*u^2 + 2*_ * u + _ = _
      ring
    simp only [h₁, map_mul, map_sub, map_pow, map_ofNat, hd', hb]
    unfold w
    ring
  have hdl : j (i d) ∈ differentIdeal (𝓞 F) (𝓞 L) := by
    rw [h₂]
    apply Ideal.mem_of_dvd _ _ hvD
    apply dvd_mul_of_dvd_right
    exact dvd_pow (dvd_mul_of_dvd_right (dvd_of_eq (by unfold w; ring)) _) (by decide)
  refine ⟨L, fL, nL, (algebraMap F L).comp (algebraMap K F), j.comp i, u, v, w,
    finrank K F * finrank F L, fun _ => rfl, ?_, Nat.mul_le_mul hF hL, ?_, h₂, ?_⟩
  · rw [← mul_assoc, finrank_mul_finrank, finrank_mul_finrank]
  · have hi : Function.Injective i := FaithfulSMul.algebraMap_injective _ _
    apply (ichLayer _ ((map_ne_zero_iff i hi).mpr hd) hdl 2).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ichLayer _ hd hdf 3) _
  · intro x
    simp only [RingHom.comp_apply, ha, hb', hc']
    ring

/-- Either of the two complementary square roots gives twice its radicand
in the relative different. -/
private theorem ichTwice [Algebra K L] {z : 𝓞 L} {A : 𝓞 K}
    (hg : Algebra.adjoin K {(z:L)} = ⊤) (hz : z^2 = algebraMap (𝓞 K) (𝓞 L) A) :
    2 * algebraMap (𝓞 K) (𝓞 L) A ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  have h := ichDerivative hg (p := Polynomial.X ^ 2 - Polynomial.C A) (by simp [hz])
  norm_num [map_ofNat] at h
  rw [← hz, sq, ← mul_assoc]
  exact Ideal.mul_mem_right _ _ h

/-- In the layer adjoining √A, y/√A generates the same field and is integral.
The two generators eliminate the dependence of the different on the point. -/
private theorem ichSquare (A B C y d : 𝓞 K) (hy : y^2 = A*(B*C)) (hn : y ≠ 0)
    (hd : 2 * ((A-B)*(A-C)) ∣ d) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (z : 𝓞 L),
      finrank K L ≤ 2 ∧ z^2 = algebraMap (𝓞 K) (𝓞 L) A ∧
      algebraMap (𝓞 K) (𝓞 L) d ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  obtain ⟨L, fL, nL, iL, z, hl, hg, hz⟩ := ichAdjoin K
    (Polynomial.X^2 - Polynomial.C A) (monic_X_pow_sub_C _ (by decide))
    natDegree_X_pow_sub_C (by decide)
  let i := algebraMap (𝓞 K) (𝓞 L)
  let j := (algebraMap (𝓞 L) L).comp i
  have hj : Function.Injective j :=
    RingOfIntegers.coe_injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h : z^2 = i A := by simpa [sub_eq_zero] using hz
  refine ⟨L, fL, nL, iL, z, hl, h, ?_⟩
  have h₁ : (z:L)^2 = j A := congrArg (algebraMap (𝓞 L) L) h
  have h₂ : j y ^ 2 = (z:L)^2 * j (B*C) := by rw [h₁, ← map_pow, hy, map_mul]
  have h₃ : (z:L)^2 * j (B*C) ≠ 0 := by
    rw [← h₂]; exact pow_ne_zero _ ((map_ne_zero_iff j hj).mpr hn)
  have hZ := left_ne_zero_of_mul h₃
  let t := j y / (z:L)
  have ht : t^2 = j (B*C) := by
    unfold t; rw [div_pow, h₂, mul_div_cancel_left₀ _ hZ]
  let w : 𝓞 L := ⟨t, IsIntegral.of_pow (n := 2) (by decide)
    (ht.symm ▸ (i (B*C)).property)⟩
  have hw : w^2 = i (B*C) := RingOfIntegers.coe_injective ht
  have hwg : Algebra.adjoin K {(w:L)} = ⊤ := by
    change Algebra.adjoin K {t} = ⊤
    refine top_unique (hg ▸ ?_ : ⊤ ≤ Algebra.adjoin K {t})
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    have ht' : (z:L) = t * algebraMap K L ((y:K) / (B*C:𝓞 K)) := by
      rw [map_div₀]
      change (z:L) = t * (j y / j (B*C))
      rw [← mul_div_assoc, eq_div_iff (right_ne_zero_of_mul h₃), ← ht]
      have he : t * (z:L) = j y := div_mul_cancel₀ _ (fun h => hZ (by rw [h]; norm_num))
      rw [← he]; ring
    rw [ht']
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
      (Subalgebra.algebraMap_mem _ _)
  let I := differentIdeal (𝓞 K) (𝓞 L)
  apply I.mem_of_dvd (map_dvd i hd)
  convert I.add_mem (I.mul_mem_right (i A - i B - i C) (ichTwice hg h)) (ichTwice hwg hw) using 1
  simp only [map_mul, map_sub, map_ofNat]
  unfold i
  ring

/-- Two radical layers. Retain both square identities over the integers. -/
private theorem ichRadicals (u v w x y d : 𝓞 K) (hy : y^2 = (x-u)*(x-v)*(x-w))
    (hn : y ≠ 0) (hd : d ≠ 0) (he : d = 2 * ((u-v)*(u-w)*(v-w))^2) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (j : 𝓞 K →+* 𝓞 L) (z t : 𝓞 L) (m : ℕ),
      (∀ a, (j a : L) = ι (a : K)) ∧ finrank ℚ L = finrank ℚ K * m ∧ m ≤ 4 ∧
      (discr L).natAbs ≤ ((discr K).natAbs * (Algebra.norm ℤ d).natAbs^2)^m ∧
      z^2 = j (x-u) ∧ t^2 = j (x-v) := by
  have h₁ : 2 * (((x-u)-(x-v))*((x-u)-(x-w))) ∣ d :=
    ⟨(v-w)*((u-v)*(u-w)*(v-w)), by rw [he]; ring⟩
  have h₂ : 2 * (((x-v)-(x-u))*((x-v)-(x-w))) ∣ d :=
    ⟨-(u-w)*((u-v)*(u-w)*(v-w)), by rw [he]; ring⟩
  obtain ⟨F, fF, nF, iF, z, hF, hz, hf⟩ := ichSquare (x-u) (x-v) (x-w) y d
    (by rwa [← mul_assoc]) hn h₁
  let i := algebraMap (𝓞 K) (𝓞 F)
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective _ _
  have hy' : (i y)^2 = i (x-v) * (i (x-u) * i (x-w)) := by
    rw [← map_pow, hy, map_mul, map_mul]; ring
  obtain ⟨L, fL, nL, iL, t, hL, ht, hl⟩ := ichSquare _ _ _ _ (i d) hy'
    ((map_ne_zero_iff i hi).mpr hn) (by simpa only [map_mul, map_sub, map_ofNat] using map_dvd i h₂)
  let j := algebraMap (𝓞 F) (𝓞 L)
  refine ⟨L, fL, nL, (algebraMap F L).comp (algebraMap K F), j.comp i, j z, t,
    finrank K F * finrank F L, fun _ => rfl, ?_, Nat.mul_le_mul hF hL, ?_, ?_, ht⟩
  · rw [← mul_assoc, finrank_mul_finrank, finrank_mul_finrank]
  · have h := ichLayer _ ((map_ne_zero_iff i hi).mpr hd) hl 0
    rw [pow_zero, mul_one] at h
    apply h.trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ichLayer _ hd hf 1) _
  · rw [← map_pow, hz]; rfl

/-- Combine the four layers and any necessary degree correction. The discriminant
is bounded by the initial norm budget to the actual relative degree. -/
private theorem ichTower (a b c x y d : 𝓞 K) (hd : d ≠ 0)
    (hd' : d = 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c))
    (hy : y^2 = x^3+a*x^2+b*x+c) (hn : y ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (u v w z t r : L) (m : ℕ),
      finrank ℚ L = finrank ℚ K * m ∧ m ≤ 24 ∧ 3 ≤ finrank ℚ L ∧
      (discr L).natAbs ≤ 6^finrank ℚ L *
        ((discr K).natAbs * (Algebra.norm ℤ d).natAbs^4)^m ∧
      (∀ e ∈ [u,v,w], IsIntegral ℤ e ∧ e^3 + ι a*e^2 + ι b*e + ι c = 0) ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      z^2 = ι x - u ∧ t^2 = ι x - v ∧ r^2 = ι x - w ∧ ι y = z*t*r := by
  obtain ⟨F, fF, nF, i, j, u, v, w, l, hj, hf, hl, hD, hdF, hfac⟩ :=
    ichSplit a b c d hd hd'
  have hinj : Function.Injective j := by
    intro a b h
    exact RingOfIntegers.coe_injective (i.injective (by rw [← hj, ← hj, h]))
  have hyd : (j y)^2 = (j x-u)*(j x-v)*(j x-w) := by
    rw [← map_pow, hy, ← hfac]
    simp only [map_add, map_mul, map_pow]
  have hdj := (map_ne_zero_iff j hinj).mpr hd
  obtain ⟨E, fE, nE, k, p, z, t, g, hp, he, hg, hE, hz, ht⟩ :=
    ichRadicals u v w (j x) (j y) (j d) hyd ((map_ne_zero_iff j hinj).mpr hn) hdj hdF
  obtain ⟨L, fL, nL, ρ, s, hr, h3, h6, hL⟩ := ichPad E
  let φ := ρ.comp k
  let ψ := φ.comp (algebraMap (𝓞 F) F)
  let ι := φ.comp i
  have hψ (a : 𝓞 K) : ψ (j a) = ι a := by
    change φ (j a : F) = φ (i a)
    rw [hj]
  have hpi : Function.Injective ψ := φ.injective.comp RingOfIntegers.coe_injective
  have heq : finrank ℚ L = finrank ℚ K * (l*g*s) := by rw [hr, he, hf]; ring
  have h24 : l*g*s ≤ 24 := by
    have hq := finrank_pos (R := ℚ) (M := K)
    have hn' : finrank ℚ L ≤ finrank ℚ K * 24 := by
      apply h6.trans
      rw [he, hf, mul_assoc]
      exact max_le (by omega) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hl hg))
    exact Nat.le_of_mul_le_mul_left (heq ▸ hn') hq
  have hdisc : (discr L).natAbs ≤ 6^finrank ℚ L *
      ((discr K).natAbs * (Algebra.norm ℤ d).natAbs^4)^(l*g*s) := by
    apply hL.trans
    apply Nat.mul_le_mul_left
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (hE.trans (Nat.pow_le_pow_left hD _)) _
  have hroot (e : 𝓞 F) (h : e = u ∨ e = v ∨ e = w) :
      IsIntegral ℤ (ψ e) ∧ (ψ e)^3 + ι a*(ψ e)^2 + ι b*ψ e + ι c = 0 := by
    refine ⟨e.property.map φ.toIntAlgHom, ?_⟩
    rw [← hψ, ← hψ, ← hψ, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      ← map_add, ← map_add, ← map_add, hfac]
    rcases h with rfl | rfl | rfl <;> simp
  have hvw : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    rw [hdF] at hdj
    constructor
    · intro h; simp [h] at hdj
    constructor <;> intro h <;> simp [h] at hdj
  have hsq (e : 𝓞 F) (Z : 𝓞 E) (h : Z^2 = p (j x-e)) : ρ Z ^ 2 = ι x - ψ e := by
    rw [← map_pow, ← hψ, ← map_sub]
    change ρ _ = ρ (k _)
    rw [← hp]
    exact congrArg (ρ.comp (algebraMap (𝓞 E) E)) h
  have hz' := hsq _ _ hz
  have ht' := hsq _ _ ht
  have hprod : ι y ^ 2 = (ι x-ψ u)*(ι x-ψ v)*(ι x-ψ w) := by
    rw [← hψ, ← hψ, ← map_pow, hyd, map_mul, map_mul, map_sub, map_sub, map_sub]
  have hne : ι y ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr
    ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hn)
  have hnv : ι x ≠ ψ u ∧ ι x ≠ ψ v := by
    have h := pow_ne_zero 2 hne
    rw [hprod] at h
    exact ⟨fun he => h (by rw [he]; ring), fun he => h (by rw [he]; ring)⟩
  refine ⟨L, fL, nL, ι, ψ u, ψ v, ψ w, ρ z, ρ t, ι y / (ρ z * ρ t), l*g*s,
    heq, h24, h3, hdisc, ?_, hpi.ne hvw.1, hpi.ne hvw.2.1, hpi.ne hvw.2.2,
    hz', ht', cubic_third_root hprod hz' ht' hnv.1 hnv.2, ?_⟩
  · intro e he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> apply hroot <;> simp
  · symm
    apply mul_div_cancel₀
    intro h
    have h' := congrArg (fun a : L => a^2) h
    simp only [mul_pow, hz', ht', ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true] at h'
    exact mul_ne_zero (sub_ne_zero.mpr hnv.1) (sub_ne_zero.mpr hnv.2) h'

end HeightTower

section HeightConstants

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- For T = 12s and N = 48s, the main scale covers all the degree factors. -/
private theorem ichScale {N : ℕ} {T U : ℝ} (ht : 12 ≤ T) (hn : 48 ≤ N)
    (he : (N:ℝ) = 4*T) (hu : T^N = U) :
    100 * ((N:ℝ)+1) ≤ U ∧ (N:ℝ)+1 ≤ T^2 ∧ 32*(N:ℝ) ≤ T^3 := by
  have h : 1 ≤ T := by linarith
  have hs : 144 ≤ T^2 := by nlinarith
  rw [he]
  refine ⟨?_, by nlinarith, by nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ T)]⟩
  rw [← hu]
  apply le_trans _ (pow_le_pow_right₀ h (by omega : 4 ≤ N))
  nlinarith [sq_nonneg (T^2-72)]

/-- Over the splitting and radical tower the discriminant uses at most
nine powers of the degree scale and one coefficient factor. -/
private theorem ichDisc {T U D H B : ℝ} {N n q m : ℕ}
    (ht : 12 ≤ T) (hu : T^N = U) (hd : 1 ≤ D) (hh : 0 ≤ H)
    (hb : 0 ≤ B) (hb' : B ≤ 108^q * Real.exp (4*H))
    (he : n = q*m) (hn : n ≤ N) (hm : m ≤ 24) :
    6^n * (D * B^4)^m ≤ U^9 * (D^24 * Real.exp (384*H)) := by
  have ht1 : 1 ≤ T := by linarith
  have h6 : (6:ℝ)^n ≤ U := by
    rw [← hu]
    exact (pow_le_pow_left₀ (by norm_num) (by linarith : (6:ℝ) ≤ T) _).trans
      (pow_le_pow_right₀ ht1 hn)
  have hu0 : 0 ≤ U := (by positivity : (0:ℝ) ≤ 6^n).trans h6
  have h108 : ((108:ℝ)^q)^m ≤ U^2 := by
    rw [← pow_mul, ← he, ← hu, ← pow_mul, mul_comm N, pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by nlinarith : (108:ℝ) ≤ T^2) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ ht1) hn)
  have he' : (Real.exp (4*H)^m)^4 ≤ Real.exp (384*H) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have : (m:ℝ) ≤ 24 := by exact_mod_cast hm
    push_cast
    nlinarith
  calc
    _ ≤ 6^n * (D * (108^q * Real.exp (4*H))^4)^m := by gcongr
    _ = 6^n * (D^m * (((108:ℝ)^q)^m)^4 * (Real.exp (4*H)^m)^4) := by
      rw [mul_pow, ← pow_mul, mul_comm 4 m, pow_mul, mul_pow, mul_pow, mul_assoc (D^m)]
    _ ≤ U * (D^24 * (U^2)^4 * Real.exp (384*H)) := by gcongr
    _ = _ := by ring

/-- Keep the factorial when bounding the regulator. The exponential series
at log Δ / 2 cancels it and the two half powers of Δ recombine. -/
private theorem ichRegulator (K : Type) [Field K] [NumberField K] (hn : 3 ≤ finrank ℚ K) :
    Units.regulator K ≤ 2^(finrank ℚ K - 1) * ((discr K).natAbs:ℝ) := by
  let D : ℝ := (discr K).natAbs
  let r := finrank ℚ K - 1
  have hd : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ (discr K).natAbs from Int.natAbs_pos.mpr (discr_ne_zero K))
  have hdp : 0 < D := zero_lt_one.trans_le hd
  have hf : (0:ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h := Real.pow_div_factorial_le_exp (Real.log D/2) (div_nonneg (Real.log_nonneg hd) (by norm_num)) r
  rw [div_pow, div_le_iff₀ hf, div_le_iff₀ (by positivity)] at h
  have hsq := pow_le_pow_left₀ (pow_nonneg (Real.log_nonneg hd) _) h 2
  rw [mul_pow, mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log hdp] at hsq
  have hb := regulator_sq_le_discr K hn
  change (r.factorial:ℝ)^2 * Units.regulator K ^ 2 ≤ D * Real.log D ^ (2*finrank ℚ K-2) at hb
  rw [show 2*finrank ℚ K-2 = r*2 by unfold r; omega, pow_mul] at hb
  change _ ≤ 2^r * D
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hf 2)
  exact hb.trans ((mul_le_mul_of_nonneg_left hsq hdp.le).trans (le_of_eq (by ring)))

open NumberField.Units.dirichletUnitTheorem

/-- Bound the product of the unit heights with just one factor of the regulator.
The inverse rows require only the factorial and the lower bound on a row. -/
private theorem ichUnits {N : ℕ} {T U M : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hk : 3 ≤ finrank ℚ K) (hk' : finrank ℚ K ≤ N)
    (hD : ((discr K).natAbs:ℝ) ≤ U^9 * M)
    {u : Fin (Units.rank K) → (𝓞 K)ˣ} (h : Units.IsMaxRank u)
    (hp : (∏ i, ∑ w, |Units.basisOfIsMaxRank h i w|) ≤
      ((Units.rank K).factorial:ℝ) * Units.regulator K) :
    let B := Units.basisOfIsMaxRank h
    (∏ i, max 1 (Height.logHeight₁ (u i : K))) ≤ U^15 * M ∧
    (∀ i, (∑ w, |B i w|) ≤ U^15 * M) ∧
    (∀ i, (∑ w, |B.repr (Pi.single w 1) i|) ≤ U^4) := by
  intro B
  obtain ⟨hs, hs2, hs3⟩ := ichScale ht hn he hu
  let n := finrank ℚ K
  let r := Units.rank K
  have hr : r ≤ N := (Nat.le_of_succ_le (g0ThueUnitRank K)).trans hk'
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast hk'
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr finrank_pos
  have hr' : (r:ℝ) ≤ N := by exact_mod_cast hr
  have ht1 : 1 ≤ T := by linarith
  have hu1 : 1 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have h32 : 1 ≤ 32*(n:ℝ) := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have hpow : (32*(n:ℝ))^r ≤ U^3 := by
    rw [← hu, ← pow_mul, mul_comm N, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : 32*(n:ℝ) ≤ T^3) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ ht1) hr)
  have hf : (r.factorial:ℝ) ≤ U^2 := by
    rw [← hu, ← pow_mul, mul_comm N, pow_mul]
    exact (show (r.factorial:ℝ) ≤ (r:ℝ)^r by exact_mod_cast Nat.factorial_le_pow r).trans
      ((pow_le_pow_left₀ (by positivity) (by linarith : (r:ℝ) ≤ T^2) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ ht1) hr))
  have hreg : Units.regulator K ≤ U^10 * M := by
    have h2 : (2:ℝ)^(n-1) ≤ U := by
      rw [← hu]
      exact (pow_le_pow_left₀ (by norm_num) (by linarith : (2:ℝ) ≤ T) _).trans
        (pow_le_pow_right₀ ht1 ((Nat.sub_le n _).trans hk'))
    apply (ichRegulator K hk).trans
    exact (mul_le_mul h2 hD (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have hreg0 := (Units.regulator_pos K).le
  have hlow (i : Fin r) : 1 ≤ (32*(n:ℝ)) * ∑ w, |B i w| := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (short_unit_length_bounds h hp i).1
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · calc
      _ ≤ ∏ i, (32*(n:ℝ)) * ∑ w, |B i w| := by
        apply Finset.prod_le_prod₀ (fun _ _ => le_trans zero_le_one (le_max_left _ _))
        intro i _
        exact max_le (hlow i) ((unit_length_bounds h i).1.trans
          (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) h32))
      _ ≤ U^3 * (U^2 * (U^10*M)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul hpow (hp.trans (mul_le_mul hf hreg hreg0 (by positivity)))
          (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hi := (short_unit_length_bounds h hp i).2
    rw [max_eq_right hk] at hi
    apply hi.trans
    have hpow' := (pow_le_pow_right₀ h32 (Nat.sub_le r 1)).trans hpow
    exact (mul_le_mul (mul_le_mul hf hpow' (by positivity) (by positivity)) hreg hreg0
      (by positivity)).trans (le_of_eq (by ring))
  · let I := ∑ w, |B.repr (Pi.single w 1) i|
    have hi : 0 ≤ I := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc
      I ≤ (32*(n:ℝ) * ∑ w, |B i w|) * I := le_mul_of_one_le_left hi (hlow i)
      _ ≤ (32*(n:ℝ)) * ((r:ℝ)*r.factorial) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (g0ThueInverse h hp i) (by positivity)
      _ ≤ U * (U * U^2) := by gcongr <;> linarith
      _ = _ := by ring

/-- Reduce one integral difference by the chosen units. The norm controls the
residual height, while the house controls only the exponents. -/
private theorem ichFactor {U M P H : ℝ} (hU : 100 * ((finrank ℚ K:ℝ)+1) ≤ U)
    (hm : H+1 ≤ M) (hh : 0 ≤ H) (hP : 4 ≤ P)
    {u : Fin (Units.rank K) → (𝓞 K)ˣ} (h : Units.IsMaxRank u)
    (hrow : ∀ i, (∑ w, |Units.basisOfIsMaxRank h i w|) ≤ U^15 * M)
    (hinv : ∀ i, (∑ w, |(Units.basisOfIsMaxRank h).repr (Pi.single w 1) i|) ≤ U^4)
    {ν : K} (hne : ν ≠ 0) (hi : IsIntegral ℤ ν)
    (hn : Real.log |(Algebra.norm ℚ ν:ℝ)| ≤ finrank ℚ K * (H+2))
    (hb : ∀ σ : K →+* ℂ, ‖σ ν‖ ≤ Real.exp (2*P)) :
    ∃ (γ : K) (a : Fin (Units.rank K) → ℤ), γ ≠ 0 ∧
      ν = γ * ∏ i, (u i:K)^a i ∧
      2 * Height.logHeight₁ γ ≤ U^32*M ∧ ∀ i, 2*|(a i:ℝ)| ≤ U^6*P := by
  let n : ℝ := finrank ℚ K
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hr : (Units.rank K:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_succ_le (g0ThueUnitRank K))
  change 100*(n+1) ≤ U at hU
  have hu : 100 ≤ U := by linarith
  have hu1 : 1 ≤ U := by linarith
  have hM : 1 ≤ M := by linarith
  let B := Units.basisOfIsMaxRank h
  let v : logSpace K := fun w => w.val.mult * Real.log (w.val ν)
  obtain ⟨γ, hγ, hγ0, hγn, he, hlog⟩ := g0ThueUnitReduction u h ν hne hi
  refine ⟨γ, fun i => ⌊B.repr v i⌋, hγ0, he, ?_, fun i => ?_⟩
  · have hg := g0ThueResidualHeight hγ0 hγ (L := n*(H+2)) (by positivity)
      (by rw [hγn, Rat.cast_abs]; exact hn) B hlog
    rw [Finset.sum_comm] at hg
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have h15 := one_le_pow₀ (n := 15) hu1
    have h' : H+2 ≤ 2*(U^15*M) := by
      linarith [le_mul_of_one_le_left (by positivity : 0 ≤ M) h15]
    have hc : 8*n ≤ U := by linarith
    calc
      _ ≤ 2 * (n * (2 * (U^15*M)) + 2 * (n * (U^15*M))) := by
        apply mul_le_mul_of_nonneg_left (hg.trans _) (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_left h' hn0)
          (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right hr (by positivity)))
            (by norm_num))
      _ = (8*n) * (U^15*M) := by ring
      _ ≤ U * (U^15*M) := by gcongr
      _ = U^16*M := by ring
      _ ≤ _ := by gcongr; norm_num
  · have hv (w) : |v w| ≤ 4*n*P := by
      have hl := g0ThueLogVector hne hi (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ 2*P))
        (fun σ => hb σ.toRingHom) w.val
      rw [Real.log_exp] at hl
      exact hl.trans (le_of_eq (by unfold n; ring))
    have hz := g0ThueExponents B v hv i
    have h1 : 1 ≤ U^4*P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) (by linarith)
    calc
      _ ≤ 2 * (U^4*P + 4*n*P*U^4) := by
        apply mul_le_mul_of_nonneg_left (hz.trans _) (by norm_num)
        exact add_le_add h1 (mul_le_mul_of_nonneg_left (hinv i) (by positivity))
      _ = (2+8*n) * (U^4*P) := by ring
      _ ≤ U * (U^4*P) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U^5 * P := by ring
      _ ≤ _ := by gcongr; norm_num

/-- Form the quotient in the same unit family, appending the ratio of
residuals with exponent exactly one as required by the linear form bound. -/
private theorem ichProduct {U M P : ℝ} (hu : 100 ≤ U) (hm : 1 ≤ M) (hp : 4 ≤ P)
    {r : ℕ} (ε : Fin r → K) (hε : ∀ i, ε i ≠ 0)
    (hheight : (∏ i, max 1 (Height.logHeight₁ (ε i))) ≤ U^15*M)
    {α β γ δ : K} {a b : Fin r → ℤ} (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (hα : α = γ * ∏ i, ε i ^ a i) (hβ : β = δ * ∏ i, ε i ^ b i)
    (hγ' : 2 * Height.logHeight₁ γ ≤ U^32*M) (hδ' : 2 * Height.logHeight₁ δ ≤ U^32*M)
    (ha : ∀ i, 2*|(a i:ℝ)| ≤ U^6*P) (hb : ∀ i, 2*|(b i:ℝ)| ≤ U^6*P) :
    ∃ (x : Fin (r+1) → K) (z : Fin (r+1) → ℤ),
      (∀ i, x i ≠ 0) ∧ z (Fin.last r) = 1 ∧ (∏ i, x i ^ z i) = α/β ∧
      (∏ i, max 1 (Height.logHeight₁ (x i))) ≤ (U^32*M)^2 ∧
      (∀ i, ((z i).natAbs:ℝ) ≤ U^6*P) := by
  let x : Fin (r+1) → K := Fin.snoc ε (γ/δ)
  let z : Fin (r+1) → ℤ := Fin.snoc (fun i => a i - b i) (1:ℤ)
  have hu1 : 1 ≤ U := by linarith
  refine ⟨x, z, ?_, by simp [z], ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [x] using div_ne_zero hγ hδ
    | cast i => simpa [x] using hε i
  · rw [Fin.prod_univ_castSucc, hα, hβ, mul_div_mul_comm, ← Finset.prod_div_distrib, mul_comm]
    simp only [x, z, Fin.snoc_castSucc, Fin.snoc_last, zpow_one]
    congr 1
    exact Finset.prod_congr rfl fun i _ => zpow_sub₀ (hε i) _ _
  · have hg : max 1 (Height.logHeight₁ (γ/δ)) ≤ U^32*M := by
      refine max_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hm) ?_
      rw [div_eq_mul_inv]
      apply (Height.logHeight₁_mul_le _ _).trans
      rw [Height.logHeight₁_inv]
      linarith
    rw [Fin.prod_univ_castSucc, sq]
    simp only [x, Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_le_mul (hheight.trans (by gcongr; norm_num)) hg
      (zero_le_one.trans (le_max_left _ _)) (by positivity)
  · intro i
    cases i using Fin.lastCases with
    | last =>
      simpa [z] using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 6) hu1)
        (by linarith : 1 ≤ P)
    | cast i =>
      simp only [z, Fin.snoc_castSucc]
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
      linarith [ha i, hb i, abs_sub (a i:ℝ) (b i:ℝ)]

end HeightConstants

section HeightWald

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- The two logarithmic parameters in the product bound. Keeping only
a square root of P will make the final inequality quadratic. -/
private theorem ichLogs {U P n B Z : ℝ} {d : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hd' : 100*(d:ℝ) ≤ U) (hn' : 100*n ≤ U)
    (hp : 4 ≤ P) (hb : 0 ≤ B) (hb' : B ≤ U^6*P)
    (hz : Z = max (7+3*Real.log d) (Real.log n)) :
    0 ≤ Z ∧ Z ≤ U ∧
    max (4*(d:ℝ)*Z) (Real.log (n*(1 + ((d:ℝ)-1)*B))) ≤ U^2*Real.sqrt P := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hu : 100 ≤ U := by linarith
  have hu1 : 1 ≤ U := by linarith
  have hs : 1 ≤ Real.sqrt P := by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ P)
  have hz0 : 0 ≤ Z := by rw [hz]; exact le_max_of_le_right (Real.log_nonneg hn)
  have hz1 : Z ≤ U := by
    rw [hz]
    exact max_le (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < d)])
      (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < n)])
  refine ⟨hz0, hz1, max_le ?_ ?_⟩
  · apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) hs)
    rw [sq]
    exact mul_le_mul (by linarith) hz1 hz0 (by positivity)
  have h1 : 1 ≤ U^7*P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) (by linarith)
  have harg : n*(1 + ((d:ℝ)-1)*B) ≤ U^9*P := by
    calc
      _ ≤ U*(U^7*P + U*(U^6*P)) := by gcongr <;> linarith
      _ = 2*(U^8*P) := by ring
      _ ≤ U*(U^8*P) := by gcongr; linarith
      _ = _ := by ring
  have hs' : 0 < Real.sqrt P := by linarith
  have hlog : Real.log P ≤ 2*Real.sqrt P := by
    have hl := Real.log_le_sub_one_of_pos hs'
    rw [Real.log_sqrt (by linarith : 0 ≤ P)] at hl
    linarith
  have hpos : 0 < n*(1 + ((d:ℝ)-1)*B) := by
    have : 0 ≤ (d:ℝ)-1 := by linarith
    positivity
  apply (Real.log_le_log hpos harg).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  calc
    _ ≤ 9*U + 2*Real.sqrt P := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < U)]
    _ ≤ (9*U+2)*Real.sqrt P := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hs'.le

/-- Absorb the dimension constants without exponentiating the regulator. -/
private theorem ichDimension {N d : ℕ} {T U : ℝ} (ht : 12 ≤ T) (hn : 48 ≤ N)
    (he : (N:ℝ) = 4*T) (hu : T^N = U) (hd : d ≤ N+1) :
    375 * (2 * (1 + 2 * (3.3 * Real.exp 1)))^d * (d:ℝ)^(3*d+5) ≤ U^10 := by
  have ht1 : 1 ≤ T := by linarith
  have hb : 2 * (1 + 2 * (3.3 * Real.exp 1)) ≤ T^2 := by
    nlinarith [Real.exp_one_lt_three]
  have hT : (375:ℝ) ≤ T^3 :=
    (by norm_num : (375:ℝ) ≤ 12^3).trans (pow_le_pow_left₀ (by norm_num) ht _)
  have hd' : (d:ℝ) ≤ T^2 :=
    (show (d:ℝ) ≤ (N:ℝ)+1 by exact_mod_cast hd).trans (ichScale ht hn he hu).2.1
  calc
    _ ≤ T^3 * (T^2)^d * (T^2)^(3*d+5) := by gcongr
    _ ≤ U^10 := by
      rw [← hu, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ ht1 (by omega)

/-- Explicit estimate for W in the multiplicative form of Waldschmidt's bound. -/
private theorem ichW {N r : ℕ} {T U M P n B Y : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hm : 1 ≤ M) (hp : 4 ≤ P) (hk : 1 ≤ n) (hk' : n ≤ N)
    (hr : r+1 ≤ N) (hb : 0 ≤ B) (hb' : B ≤ U^6*P)
    (hy : Y ≤ n^2 * (U^32*M)^2) :
    let d := r+2
    let Z := max (7+3*Real.log d) (Real.log n)
    let G := max (4*(d:ℝ)*Z) (Real.log (n*(1 + (↑(r+1:ℕ):ℝ)*B)))
    375 * (2 * (1 + 2 * (3.3 * Real.exp 1)))^d * (d:ℝ)^(3*d+5) * (Y*G*Z) ≤
      (U^32*M)^3 * Real.sqrt P := by
  intro d Z G
  have hs := (ichScale ht hn he hu).1
  have hu1 : 1 ≤ U := by linarith
  have hd : d ≤ N+1 := by unfold d; omega
  have hd' : (d:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hd
  obtain ⟨hz0, hz, hg⟩ := ichLogs (d := d) (Z := Z) (by unfold d; omega) hk
    (by linarith : 100*(d:ℝ) ≤ U) (by linarith) hp hb hb' rfl
  rw [show (d:ℝ)-1 = ↑(r+1:ℕ) by unfold d; push_cast; ring] at hg
  change G ≤ _ at hg
  have hg0 : 0 ≤ G := le_max_of_le_left (by positivity)
  let C := U^32*M
  have hc : U^15 ≤ C :=
    (pow_le_pow_right₀ hu1 (by decide : 15 ≤ 32)).trans
      (le_mul_of_one_le_right (by positivity) hm)
  have hc0 : 0 ≤ C := (by positivity : 0 ≤ U^15).trans hc
  have hy' : Y ≤ U^2*C^2 := hy.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith : n ≤ U) 2) (sq_nonneg _))
  calc
    _ ≤ U^10 * (U^2*C^2 * (U^2*Real.sqrt P) * U) := by
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hy' hg hg0 (by positivity)) hz0) (by positivity)).trans
      exact mul_le_mul (ichDimension ht hn he hu hd)
        (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity) (by positivity)
    _ = U^15 * (C^2 * Real.sqrt P) := by ring
    _ ≤ C * (C^2 * Real.sqrt P) := by gcongr
    _ = C^3 * Real.sqrt P := by ring

/-- Apply the shared lower bound at the selected embedding. All heights and
the nontrivial product are in the same field. -/
private theorem ichWald {N r : ℕ} {T U M P : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hm : 1 ≤ M) (hp : 4 ≤ P) (hk : finrank ℚ K ≤ N) (hr : r+1 ≤ N)
    (σ : K →+* ℂ) (x : Fin (r+1) → K) (z : Fin (r+1) → ℤ)
    (hx : ∀ i, x i ≠ 0) (hz : z (Fin.last r) = 1) {a : K}
    (hprod : (∏ i, x i ^ z i) = a) (ha : a ≠ 1)
    (hy : (∏ i, max 1 (Height.logHeight₁ (x i))) ≤ (U^32*M)^2)
    (hb : ∀ i, ((z i).natAbs:ℝ) ≤ U^6*P) :
    Real.exp (-((U^32*M)^3 * Real.sqrt P + finrank ℚ K * Real.log 2)) ≤ ‖σ a - 1‖ := by
  let B := max 3 (Finset.univ.sup fun i => (z i).natAbs)
  have hU : 1 ≤ U := by
    have := (ichScale ht hn he hu).1
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hB : (B:ℝ) ≤ U^6*P := by
    unfold B
    rw [Nat.cast_max]
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty (α := Fin (r+1)))
      (fun i => (z i).natAbs)
    rw [hi]
    refine max_le ?_ (hb i)
    exact (by norm_num; linarith : ((3:ℕ):ℝ) ≤ P).trans
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hU))
  have hn1 : (1:ℝ) ≤ finrank ℚ K := by
    exact_mod_cast (show 1 ≤ finrank ℚ K from finrank_pos)
  have h := ichW ht hn he hu hm hp hn1 (Nat.cast_le.mpr hk) hr
    (Nat.cast_nonneg B) hB (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  have hw := productLowerBoundAt σ x z hx hz (by rwa [hprod])
  have heq : (∏ i, σ (x i) ^ z i) = σ a := by rw [← hprod]; simp
  rw [heq] at hw
  apply le_trans _ hw
  rw [Real.exp_le_exp, neg_le_neg_iff, add_le_add_iff_right, Nat.cast_mul]
  exact h

/-- Apply unit reduction twice and subtract the two integer vectors. -/
private theorem ichLower {N : ℕ} {T U M P H : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hm : H+1 ≤ M) (hh : 0 ≤ H) (hp : 4 ≤ P)
    (hk : 3 ≤ finrank ℚ K) (hk' : finrank ℚ K ≤ N)
    (hD : ((discr K).natAbs:ℝ) ≤ U^9 * M)
    (σ : K →+* ℂ) {α β : K} (hne : α ≠ β)
    (ha : α ≠ 0 ∧ IsIntegral ℤ α ∧
      Real.log |(Algebra.norm ℚ α:ℝ)| ≤ finrank ℚ K * (H+2) ∧
      ∀ τ : K →+* ℂ, ‖τ α‖ ≤ Real.exp (2*P))
    (hb : β ≠ 0 ∧ IsIntegral ℤ β ∧
      Real.log |(Algebra.norm ℚ β:ℝ)| ≤ finrank ℚ K * (H+2) ∧
      ∀ τ : K →+* ℂ, ‖τ β‖ ≤ Real.exp (2*P)) :
    Real.exp (-((U^32*M)^3 * Real.sqrt P + finrank ℚ K * Real.log 2)) ≤ ‖σ (α/β) - 1‖ := by
  have hs := (ichScale ht hn he hu).1
  have hU : 100 * ((finrank ℚ K:ℝ)+1) ≤ U := by
    apply le_trans _ hs
    gcongr
  have hu' : 100 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hm' : 1 ≤ M := by linarith
  obtain ⟨u, h, hu₀⟩ := exists_short_units K
  obtain ⟨hu₁, hrow, hinv⟩ := ichUnits ht hn he hu hk hk' hD h hu₀
  obtain ⟨γ, a, hγ, hα, hγ', ha'⟩ := ichFactor hU hm hh hp h hrow hinv
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  obtain ⟨δ, b, hδ, hβ, hδ', hb'⟩ := ichFactor hU hm hh hp h hrow hinv
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
  obtain ⟨x, z, hx, hz, heq, hy, hB⟩ := ichProduct hu' hm' hp (fun i => (u i : K))
    (fun i => Units.coe_ne_zero _) hu₁ hγ hδ hα hβ hγ' hδ' ha' hb'
  exact ichWald ht hn he hu hm' hp hk' ((g0ThueUnitRank K).trans hk') σ x z hx hz heq
    (mt (div_eq_one_iff_eq hb.1).mp hne) hy hB

end HeightWald

section HeightDifferences

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

omit [NumberField K] in
/-- The two equations (4.32) with all multipliers one recover the original
three squares with x = z²+u. Multiplication then recovers the cubic. -/
private theorem ichPell (x u v w z t r : K) (hz : z^2 = x-u) :
    (t^2 = x-v ∧ r^2 = x-w) ↔
      (z^2-t^2 = v-u ∧ z^2-r^2 = w-u ∧ x = z^2+u ∧
        (z*t*r)^2 = (x-u)*(x-v)*(x-w)) := by
  constructor
  · rintro ⟨ht, hr⟩
    rw [mul_pow, mul_pow, hz, ht, hr]
    exact ⟨by ring, by ring, by ring, rfl⟩
  · rintro ⟨ht, hr, _⟩
    exact ⟨by linear_combination hz - ht, by linear_combination hz - hr⟩

omit [NumberField K] in
/-- Multiplying the three differences of squares yields the six factors
of (3.15). This identity is only used in the forward direction. -/
private theorem ichSix {x u v w z t r : K} (hz : z^2 = x-u) (ht : t^2 = x-v)
    (hr : r^2 = x-w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    (z-t)*(z+t) * ((z-r)*(z+r)) * ((t-r)*(t+r)) = (v-u)*(w-u)*(w-v) ∧
    (z-t)*(z+t) * ((z-r)*(z+r)) * ((t-r)*(t+r)) ≠ 0 := by
  obtain ⟨h₁, h₂, _⟩ := (ichPell x u v w z t r hz).mp ⟨ht, hr⟩
  rw [mul_comm (z-t), mul_comm (z-r), ← sq_sub_sq z t, ← sq_sub_sq z r, h₁, h₂,
    cubic_difference_mul ht hr]
  exact ⟨rfl, mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr huw.symm))
    (sub_ne_zero.mpr hvw.symm)⟩

/-- A root difference has norm bounded by taking the product over infinite places. -/
private theorem ichRootNorm {u v : K} {H : ℝ} (huv : u ≠ v)
    (hu : ∀ τ : K →+* ℂ, ‖τ u‖ ≤ 3*Real.exp H)
    (hv : ∀ τ : K →+* ℂ, ‖τ v‖ ≤ 3*Real.exp H) :
    Real.log |(Algebra.norm ℚ (v-u):ℝ)| ≤ finrank ℚ K * (H+2) := by
  have h6 : 6 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have h (p : InfinitePlace K) : p (v-u) ≤ Real.exp (H+2) := by
    rw [← p.norm_embedding_eq, map_sub, Real.exp_add]
    apply (norm_sub_le _ _).trans
    exact (add_le_add (hv p.embedding) (hu p.embedding)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left h6 (Real.exp_pos H).le])
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    Real.log_prod (fun p _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr huv.symm)).ne'),
    ← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [Real.log_pow]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp
    (InfinitePlace.pos_iff.mpr (sub_ne_zero.mpr huv.symm))).mpr (h p)) (Nat.cast_nonneg _)

omit [NumberField K] in
/-- From a bound on the first square root, control x and either of the
other square roots. No bound on x is assumed. -/
private theorem ichHouse {x u v z t : K} (hz : z^2 = x-u) (ht : t^2 = x-v)
    {X H P : ℝ} (hx : 1 ≤ X) (hh : 0 ≤ H) (hp : P = Real.log X + H + 4)
    (τ : K →+* ℂ) (hZ : ‖τ z‖ ≤ X) (hu : ‖τ u‖ ≤ 3*Real.exp H)
    (hv : ‖τ v‖ ≤ 3*Real.exp H) :
    ‖τ x‖ ≤ Real.exp (2*P) ∧ ‖τ t‖ ≤ Real.exp P := by
  have h1 := Real.one_le_exp_iff.mpr hh
  have h4 : 4 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  have h : X + 3*Real.exp H ≤ Real.exp P := by
    rw [hp, Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ X * Real.exp H)]
  have he : X^2 + 6*Real.exp H ≤ Real.exp P ^ 2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) h 2)
    nlinarith
  have hxx : ‖τ x‖ ≤ X^2 + 3*Real.exp H := by
    rw [show x = z^2+u by rw [hz]; ring, map_add, map_pow]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    gcongr
  constructor
  · rw [two_mul, Real.exp_add, ← sq]
    linarith [Real.exp_pos H]
  · apply le_of_sq_le_sq _ (Real.exp_pos _).le
    rw [← norm_pow, ← map_pow, ht, map_sub]
    exact (norm_sub_le _ _).trans (by linarith)

omit [NumberField K] in
/-- One of the two signs makes the difference large at σ, forcing the
complementary factor to be small by the difference-of-squares identity. -/
private theorem ichSign {x u v z t : K} (hz : z^2 = x-u) (ht : t^2 = x-v)
    (σ : K →+* ℂ) {X H : ℝ} (hx : X = ‖σ z‖)
    (hu : ‖σ u‖ ≤ 3*Real.exp H) (hv : ‖σ v‖ ≤ 3*Real.exp H) :
    ∃ w : K, w^2 = x-v ∧ X ≤ ‖σ (z-w)‖ ∧ ‖σ (z+w)‖ * X ≤ 6*Real.exp H := by
  have h : ∃ w : K, w^2 = x-v ∧ X ≤ ‖σ (z-w)‖ := by
    by_cases h : X ≤ ‖σ (z-t)‖
    · exact ⟨t, ht, h⟩
    refine ⟨-t, by rw [neg_sq, ht], ?_⟩
    have h' := norm_add_le (σ (z-t)) (σ (z- -t))
    rw [← map_add, show z-t+(z- -t) = 2*z by ring, map_mul, map_ofNat,
      norm_mul, Complex.norm_ofNat] at h'
    linarith
  obtain ⟨w, hw, hlarge⟩ := h
  refine ⟨w, hw, hlarge, ?_⟩
  apply (mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)).trans
  rw [mul_comm, ← norm_mul, ← map_mul, cubic_difference_mul hz hw, map_sub]
  exact (norm_sub_le _ _).trans (by linarith)

/-- The difference is integral and has small norm regardless of its sign.
The house estimate is allowed to depend on P. -/
private theorem ichDifference {x u v z t : K} (hx : IsIntegral ℤ x)
    (hui : IsIntegral ℤ u) (hvi : IsIntegral ℤ v) (huv : u ≠ v)
    (hz : z^2 = x-u) (ht : t^2 = x-v) {X H P : ℝ} (hX : 1 ≤ X)
    (hh : 0 ≤ H) (hp : P = Real.log X + H + 4)
    (hu : ∀ τ : K →+* ℂ, ‖τ u‖ ≤ 3*Real.exp H)
    (hv : ∀ τ : K →+* ℂ, ‖τ v‖ ≤ 3*Real.exp H)
    (hZ : ∀ τ : K →+* ℂ, ‖τ z‖ ≤ X) :
    z-t ≠ 0 ∧ IsIntegral ℤ (z-t) ∧
      Real.log |(Algebra.norm ℚ (z-t):ℝ)| ≤ finrank ℚ K * (H+2) ∧
      ∀ τ : K →+* ℂ, ‖τ (z-t)‖ ≤ Real.exp (2*P) := by
  refine ⟨cubic_difference_ne_zero hz ht huv,
    (cubic_root_integral hx hui hz).sub (cubic_root_integral hx hvi ht),
    (cubic_log_norm_le_of_integral hx hui hvi hz ht huv).trans (ichRootNorm huv hu hv), ?_⟩
  intro τ
  have ht' := (ichHouse hz ht hX hh hp τ (hZ τ) (hu τ) (hv τ)).2
  have hz' := (ichHouse hz hz hX hh hp τ (hZ τ) (hu τ) (hu τ)).2
  have he : 2 ≤ Real.exp P := by linarith [Real.add_one_le_exp P, Real.log_nonneg hX]
  rw [map_sub, two_mul, Real.exp_add]
  apply (norm_sub_le _ _).trans
  nlinarith

omit [NumberField K] in
/-- Estimate the quotient minus one after multiplying through by X². -/
private theorem ichUpper {z t r : K} {X H : ℝ} (σ : K →+* ℂ)
    (hne : z-r ≠ 0) (hx : 1 ≤ X) (hb : X ≤ ‖σ (z-r)‖)
    (ht : ‖σ (z+t)‖ * X ≤ 6*Real.exp H) (hr : ‖σ (z+r)‖ * X ≤ 6*Real.exp H) :
    ‖σ ((z-t)/(z-r)) - 1‖ * X^2 ≤ 12*Real.exp H := by
  have hβ : σ (z-r) ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr hne
  have hnum : ‖σ (z-t) - σ (z-r)‖ * X ≤ 12*Real.exp H := by
    rw [← map_sub, show z-t-(z-r) = (z+r)-(z+t) by ring, map_sub]
    apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by linarith : 0 ≤ X)).trans
    linarith
  rw [map_div₀, div_sub_one hβ, norm_div, sq, ← mul_assoc, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.mpr hβ)]
  exact mul_le_mul hnum hb (by linarith) (by positivity)

/-- Convert the exponential comparison to a polynomial estimate in √P.
The coefficient and degree terms are covered by C. -/
private theorem ichSolve {C X H P n : ℝ} (hx : 1 ≤ X) (hh : 0 ≤ H)
    (hp : P = Real.log X + H + 4) (hn : 0 ≤ n) (hc : n + 3*H + 20 ≤ C)
    (h : Real.exp (-(C^3 * Real.sqrt P + n * Real.log 2)) * X^2 ≤ 12*Real.exp H) :
    P ≤ C^6 := by
  have hP : 4 ≤ P := by linarith [Real.log_nonneg hx]
  have hC : 1 ≤ C := by linarith
  have he : -(C^3 * Real.sqrt P + n * Real.log 2) + 2 * Real.log X ≤ Real.log 12 + H := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 12),
      two_mul, Real.exp_add, Real.exp_log (by linarith : 0 < X), ← sq]
    exact h
  have h2 : 2*P ≤ C^3 * Real.sqrt P + C := by
    linarith [mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hn,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have hs : 1 ≤ Real.sqrt P := by
    simpa using Real.sqrt_le_sqrt (by linarith : 1 ≤ P)
  have hle : C ≤ C^3 * Real.sqrt P :=
    (by simpa using pow_le_pow_right₀ hC (by decide : 1 ≤ 3) : C ≤ C^3).trans
      (le_mul_of_one_le_right (by positivity) hs)
  have hsq : Real.sqrt P ≤ C^3 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.sqrt P)
    rw [← sq, Real.sq_sqrt (by linarith)]
    linarith
  rw [show 6 = 3*2 by decide, pow_mul, ← Real.sq_sqrt (by linarith : 0 ≤ P)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _

end HeightDifferences

section HeightPoint

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Compare the two bounds at a largest conjugate of z. If no conjugate
exceeds one, the coefficient bound alone suffices. -/
private theorem ichBoundP {N : ℕ} {T U M H : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hm : H+1 ≤ M) (hh : 0 ≤ H)
    (hk : 3 ≤ finrank ℚ K) (hk' : finrank ℚ K ≤ N)
    (hD : ((discr K).natAbs:ℝ) ≤ U^9 * M)
    {x u v w z t r : K} (hx : IsIntegral ℤ x)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hz : z^2 = x-u) (ht' : t^2 = x-v) (hr : r^2 = x-w)
    (hroots : ∀ e ∈ [u,v,w], IsIntegral ℤ e ∧ ∀ τ : K →+* ℂ, ‖τ e‖ ≤ 3*Real.exp H)
    (σ : K →+* ℂ) {X P : ℝ} (hX : X = max 1 ‖σ z‖)
    (hZ : ∀ τ : K →+* ℂ, ‖τ z‖ ≤ X) (hp : P = Real.log X + H + 4) :
    P ≤ (U^32*M)^6 := by
  have hs := (ichScale ht hn he hu).1
  have hnk : (finrank ℚ K:ℝ) ≤ N := by exact_mod_cast hk'
  have hn0 : (0:ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  have hu' : 100 ≤ U := by linarith
  have hu1 : U ≤ U^32 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide : 1 ≤ 32)
  have hc : (finrank ℚ K:ℝ) + 3*H + 20 ≤ U^32*M := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hu1 (by linarith : 0 ≤ M))
    nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ U)]
  have hx1 : 1 ≤ X := by rw [hX]; exact le_max_left _ _
  have hP : 4 ≤ P := by linarith [Real.log_nonneg hx1]
  rcases le_total ‖σ z‖ 1 with hsmall | hlarge
  · rw [max_eq_left hsmall] at hX
    rw [hp, hX, Real.log_one]
    apply le_trans _ (show U^32*M ≤ (U^32*M)^6 by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U^32*M) (by decide : 1 ≤ 6))
    linarith
  rw [max_eq_right hlarge] at hX
  obtain ⟨hui, hu'⟩ := hroots u (by simp)
  obtain ⟨hvi, hv'⟩ := hroots v (by simp)
  obtain ⟨hwi, hw'⟩ := hroots w (by simp)
  obtain ⟨a, ha, _, hsmall⟩ := ichSign hz ht' σ hX (hu' σ) (hv' σ)
  obtain ⟨b, hb, hbig, hsmall'⟩ := ichSign hz hr σ hX (hu' σ) (hw' σ)
  have hne : z-a ≠ z-b := by
    intro h
    have hid : a = b := sub_right_injective h
    have hzero := (ichSix hz ha hb huv huw hvw).2
    exact hzero (by rw [hid]; ring)
  have hα := ichDifference hx hui hvi huv hz ha hx1 hh hp hu' hv' hZ
  have hβ := ichDifference hx hui hwi huw hz hb hx1 hh hp hu' hw' hZ
  have hl := ichLower ht hn he hu hm hh hP hk hk' hD σ hne hα hβ
  exact ichSolve hx1 hh hp hn0 hc
    ((mul_le_mul_of_nonneg_right hl (sq_nonneg X)).trans
      (ichUpper σ hβ.1 hx1 hbig hsmall hsmall'))

/-- Bound both absolute heights in the final field using the signed
differences only to estimate P. The unsigned product is the original y. -/
private theorem ichPoint {N : ℕ} {T U M H : ℝ}
    (ht : 12 ≤ T) (hn : 48 ≤ N) (he : (N:ℝ) = 4*T) (hu : T^N = U)
    (hm : H+1 ≤ M) (hh : 0 ≤ H)
    (hk : 3 ≤ finrank ℚ K) (hk' : finrank ℚ K ≤ N)
    (hD : ((discr K).natAbs:ℝ) ≤ U^9 * M)
    {x y u v w z t r : K} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hz : z^2 = x-u) (ht' : t^2 = x-v) (hr : r^2 = x-w) (hy' : y = z*t*r)
    (hroots : ∀ e ∈ [u,v,w], IsIntegral ℤ e ∧ ∀ τ : K →+* ℂ, ‖τ e‖ ≤ 3*Real.exp H) :
    max (Height.logHeight₁ x / finrank ℚ K) (Height.logHeight₁ y / finrank ℚ K) ≤
      (U^32*M)^7 := by
  obtain ⟨σ, _, hs⟩ := Finset.exists_max_image Finset.univ (fun τ : K →+* ℂ => ‖τ z‖)
    Finset.univ_nonempty
  let X := max 1 ‖σ z‖
  let P := Real.log X + H + 4
  have hx1 : 1 ≤ X := le_max_left _ _
  have hP : 4 ≤ P := by unfold P; linarith [Real.log_nonneg hx1]
  have hZ (τ : K →+* ℂ) : ‖τ z‖ ≤ X := (hs τ (Finset.mem_univ _)).trans (le_max_right _ _)
  have hp : P ≤ (U^32*M)^6 := ichBoundP ht hn he hu hm hh hk hk' hD hx huv huw hvw
    hz ht' hr hroots σ rfl hZ rfl
  have hhouse (τ : K →+* ℂ) : ‖τ x‖ ≤ Real.exp (3*P) ∧ ‖τ y‖ ≤ Real.exp (3*P) := by
    have h1 := (hroots u (by simp)).2 τ
    have h2 := (hroots v (by simp)).2 τ
    have h3 := (hroots w (by simp)).2 τ
    have h₁ := ichHouse hz hz hx1 hh (rfl : P = _) τ (hZ τ) h1 h1
    have h₂ := ichHouse hz ht' hx1 hh (rfl : P = _) τ (hZ τ) h1 h2
    have h₃ := ichHouse hz hr hx1 hh (rfl : P = _) τ (hZ τ) h1 h3
    refine ⟨h₁.1.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
    rw [hy', map_mul, map_mul, norm_mul, norm_mul, show 3*P = P+P+P by ring,
      Real.exp_add, Real.exp_add]
    exact mul_le_mul (mul_le_mul h₁.2 h₂.2 (norm_nonneg _) (by positivity)) h₃.2
      (norm_nonneg _) (by positivity)
  have hC : 3 ≤ U^32*M := by
    have hs := (ichScale ht hn he hu).1
    have h100 : 100 ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h32 : U ≤ U^32 := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide : 1 ≤ 32)
    exact (show 3 ≤ U^32 by linarith).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  have hq : (0:ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hheight (a : K) (hi : IsIntegral ℤ a) (ha : ∀ τ : K →+* ℂ, ‖τ a‖ ≤ Real.exp (3*P)) :
      Height.logHeight₁ a / finrank ℚ K ≤ 3*P := by
    have h := logHeight_le_of_integral hi (Real.one_le_exp_iff.mpr (by linarith)) ha
    rw [Real.log_exp, mul_comm] at h
    exact (div_le_iff₀ hq).mpr h
  apply (max_le (hheight x hx (fun τ => (hhouse τ).1))
    (hheight y hy (fun τ => (hhouse τ).2))).trans
  rw [pow_succ']
  exact mul_le_mul hC hp (by linarith) (by linarith)

end HeightPoint

section HeightSpecialization

open NumberField Module HeightTools
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Comparison of the tower estimate C⁷ with the precise constants of
(2.6) for degree three. -/
private theorem ichCompare {s : ℕ} {D H : ℝ} (hs : 1 ≤ s) (hd : 1 ≤ D) (hh : 0 ≤ H) :
    let U := (12*(s:ℝ))^(48*s)
    let M := D^24 * Real.exp (384*H)
    H+1 ≤ M ∧ H+2 ≤ (U^32*M)^7 ∧ (U^32*M)^7 ≤ ichR s D H := by
  intro U M
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have ht : 12 ≤ 12*(s:ℝ) := by linarith
  have ht' : 1 ≤ 12*(s:ℝ) := by linarith
  have hm : H+1 ≤ M := by
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hd))
    linarith [Real.add_one_le_exp (384*H)]
  have h2 : 2 ≤ U^32 := by
    have hu : 12*(s:ℝ) ≤ U := by
      simpa using pow_le_pow_right₀ ht' (by omega : 1 ≤ 48*s)
    have hU : U ≤ U^32 := by
      simpa using pow_le_pow_right₀ (ht'.trans hu) (by decide : 1 ≤ 32)
    linarith
  refine ⟨hm, ?_, ?_⟩
  · have hc : H+2 ≤ U^32*M := by nlinarith
    apply hc.trans
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U^32*M) (by decide : 1 ≤ 7)
  · unfold ichR U M
    rw [mul_pow, mul_pow (D^24), ← pow_mul, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul, ← mul_assoc]
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · exact mul_le_mul (pow_le_pow_right₀ ht' (by omega)) (pow_le_pow_right₀ hd (by decide))
        (by positivity) (by positivity)
    · rw [Real.exp_le_exp]
      push_cast
      linarith

/-- At a branch point we need only the elementary root estimate. -/
private theorem ichZero {a b c x y : K} {H : ℝ} (hh : 0 ≤ H)
    (ha : Height.logHeight₁ a ≤ H) (hb : Height.logHeight₁ b ≤ H) (hc : Height.logHeight₁ c ≤ H)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (he : y^2 = x^3+a*x^2+b*x+c) (hz : y = 0) :
    max (Height.logHeight₁ x / finrank ℚ K) (Height.logHeight₁ y / finrank ℚ K) ≤ H+2 := by
  have hq : (0:ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have h1 : 1 ≤ Real.exp H := Real.one_le_exp_iff.mpr hh
  have h (z : K) (hi : IsIntegral ℤ z) (hb : ∀ σ : K →+* ℂ, ‖σ z‖ ≤ 3*Real.exp H) :
      Height.logHeight₁ z / finrank ℚ K ≤ H+2 := by
    apply (div_le_iff₀ hq).mpr
    rw [mul_comm]
    apply (logHeight_le_of_integral hi (by linarith) hb).trans
    apply mul_le_mul_of_nonneg_left _ hq.le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  apply max_le (h x hx _) (h y hy _)
  · intro σ
    apply ichRoot hh (conjugate_le_of_logHeight ha σ)
      (conjugate_le_of_logHeight hb σ) (conjugate_le_of_logHeight hc σ)
    simpa [hz] using (congrArg σ he.symm)
  · intro σ
    rw [hz, map_zero, norm_zero]
    positivity

/-- Bérczes–Evertse–Győry (2.6), specialized to a separable monic cubic,
multiplier one and just the infinite places. H is the sum of the weighted
local logarithms, so it already includes the field degree. -/
private theorem ichCubic {a b c x y : K}
    (hai : IsIntegral ℤ a) (hbi : IsIntegral ℤ b) (hci : IsIntegral ℤ c)
    (hsep : a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (he : y^2 = x^3+a*x^2+b*x+c) :
    let H := ∑ v : InfinitePlace K, v.mult * Real.log (ichMax a b c v)
    max (Height.logHeight₁ x / finrank ℚ K) (Height.logHeight₁ y / finrank ℚ K) ≤
      ichR (Fintype.card (InfinitePlace K)) (discr K).natAbs H := by
  intro H
  let s := Fintype.card (InfinitePlace K)
  let T := 12*(s:ℝ)
  let N := 48*s
  let U := T^N
  let D : ℝ := (discr K).natAbs
  let M := D^24 * Real.exp (384*H)
  obtain ⟨hs, _, hq⟩ := ichPlaces K
  have hd : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ (discr K).natAbs from Int.natAbs_pos.mpr (discr_ne_zero K))
  obtain ⟨hh, ha, hb, hc, _⟩ := ichHeights hai hbi hci
  obtain ⟨hm, hsmall, hbig⟩ := ichCompare hs hd hh
  apply le_trans _ hbig
  by_cases hzero : y = 0
  · exact (ichZero hh ha hb hc hx hy he hzero).trans hsmall
  let A : 𝓞 K := ⟨a, hai⟩
  let B : 𝓞 K := ⟨b, hbi⟩
  let C : 𝓞 K := ⟨c, hci⟩
  let d := 2 * (A^2*B^2 - 4*B^3 - 4*A^3*C - 27*C^2 + 18*A*B*C)
  have hd0 : d ≠ 0 := by
    apply (map_ne_zero_iff _ RingOfIntegers.coe_injective).mp
    simp only [d, map_mul, map_pow, map_add, map_sub, map_ofNat]
    exact mul_ne_zero (by norm_num) hsep
  obtain ⟨L, fL, nL, ι, u, v, w, z, t, r, m, hnL, hm24, h3, hD, hroot,
      huv, huw, hvw, hz, ht', hr, hy'⟩ :=
    ichTower A B C ⟨x,hx⟩ ⟨y,hy⟩ d hd0 rfl (Subtype.ext he)
      (fun h => hzero (congrArg Subtype.val h))
  have hT : 12 ≤ T := by
    have h : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    unfold T
    linarith
  have hN : 48 ≤ N := by unfold N s; omega
  have heN : (N:ℝ) = 4*T := by unfold N T; push_cast; ring
  have hk' : finrank ℚ L ≤ N := by
    rw [hnL]
    exact (Nat.mul_le_mul hq hm24).trans (by unfold N s; omega)
  have hdL : ((discr L).natAbs:ℝ) ≤ U^9*M := by
    have hb' : ((Algebra.norm ℤ d).natAbs:ℝ) ≤ 108^finrank ℚ K * Real.exp (4*H) :=
      ichNorm A B C
    apply le_trans _ (ichDisc hT (rfl : T^N = U) hd hh (by positivity) hb' hnL hk' hm24)
    unfold D
    exact_mod_cast hD
  have hroots (e : L) (he' : e ∈ [u,v,w]) :
      IsIntegral ℤ e ∧ ∀ τ : L →+* ℂ, ‖τ e‖ ≤ 3*Real.exp H := by
    obtain ⟨hi, h⟩ := hroot e he'
    refine ⟨hi, fun τ => ?_⟩
    apply ichRoot hh (conjugate_le_of_logHeight ha (τ.comp ι))
      (conjugate_le_of_logHeight hb (τ.comp ι)) (conjugate_le_of_logHeight hc (τ.comp ι))
    have h' := congrArg τ h
    simp only [map_add, map_mul, map_pow, map_zero] at h'
    exact h'
  rw [← ichTransport ι x, ← ichTransport ι y]
  exact ichPoint hT hN heN (rfl : T^N = U) hm hh h3 hk' hdL
    (hx.map ι.toIntAlgHom) (hy.map ι.toIntAlgHom) huv huw hvw hz ht' hr hy' hroots

end HeightSpecialization

/-- §10.3, p. 39. The Bérczes–Evertse–Győry estimate with archimedean S,
converted to a uniform bound on the conjugates of the integral coordinate. -/
theorem integralCubicHeight (k : ℕ) :
    ∃ t : ℕ, ∀ f M, Good f (budget f k) M → ∀ x y, M.integralPair x y →
      ∀ σ : M.K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ) ^ (2 ^ budget f t : ℕ) := by
  refine ⟨2 * max 1 k + 17, fun f M h x y hxy σ => ?_⟩
  obtain ⟨hai, has⟩ := h.coeffs M.a (by simp)
  obtain ⟨hbi, hbs⟩ := h.coeffs M.b (by simp)
  obtain ⟨hci, hcs⟩ := h.coeffs M.c (by simp)
  obtain ⟨hx, hy, he⟩ := hxy
  have hpoint := ichCubic hai hbi hci h.separable hx hy he
  have hsum := (ichHeights hai hbi hci).2.2.2.2
  have ha := (ichCoeff hai has).2
  have hb := (ichCoeff hbi hbs).2
  have hc := (ichCoeff hci hcs).2
  apply ichOutput ((le_max_left _ _).trans hpoint) _ σ
  apply ichBudget (ichPlaces M.K).2.1 h.degree (Nat.cast_nonneg _)
    (by exact_mod_cast h.discr)
  exact hsum.trans (by linarith only [ha, hb, hc])

/-- Objects retained by the search. No point, genus or distinguished model
is an input to the enumeration. -/
structure Packet where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  A : MvPolynomial (Fin 2) L
  B : MvPolynomial (Fin 2) L
  e : Fin 3 → L

attribute [instance] Packet.field Packet.nf

/-- A short description in a common power basis. -/
def shortCoordinates {L : Type} [Field L] [NumberField L]
    (b : ℕ) (pb : PowerBasis ℚ L) (z : L) : Prop :=
  ∃ r : Fin pb.dim → ℚ,
    (∀ j, (r j).num.natAbs ≤ 2 ^ b ∧ (r j).den ≤ 2 ^ b) ∧
      z = ∑ j, (r j : L) * pb.gen ^ j.val

def Presented (f : Equation) (b : ℕ) (D : Packet) : Prop :=
  Module.finrank ℚ D.L ≤ 24 * f.totalDegree ∧
    ∃ pb : PowerBasis ℚ D.L, IsIntegral ℤ pb.gen ∧
      (∀ n, ((minpoly ℤ pb.gen).coeff n).natAbs ≤ 2 ^ b) ∧
      (∀ H ∈ [D.A, D.B], H.totalDegree ≤ 3 * (f.totalDegree - 2) ∧
        ∀ m, shortCoordinates b pb (H.coeff m)) ∧
      ∀ i, shortCoordinates b pb (D.e i)

/-- The two constraints have different scales, as on pp. 39–41. -/
def SmallNorm (D : Packet) (b : ℕ) (α : D.L) : Prop :=
  α ≠ 0 ∧ IsIntegral ℤ α ∧
    Real.log |(Algebra.norm ℚ α : ℝ)| ≤ Real.log ((2 : ℝ) ^ b) ∧
    ∀ σ : D.L →+* ℂ, ‖σ α‖ ≤ (2 : ℝ) ^ (2 ^ b : ℕ)

/-- A point-dependent field before finding its short generator. -/
structure Lift (f : Equation) (b : ℕ) (D : Packet) (x : D.L) : Prop where
  degree : Module.finrank ℚ D.L ≤ 24 * f.totalDegree
  discr : (NumberField.discr D.L).natAbs ≤ 2 ^ b
  forms : ∀ H ∈ [D.A, D.B], H.totalDegree ≤ 3 * (f.totalDegree - 2) ∧
    ∀ m, small b (H.coeff m)
  roots : ∀ i, IsIntegral ℤ (D.e i) ∧ small b (D.e i)
  distinct : D.e 0 ≠ D.e 1
  integral : IsIntegral ℤ x
  rootNorm : Real.log |(Algebra.norm ℚ (D.e 1 - D.e 0) : ℝ)| ≤ Real.log ((2 : ℝ) ^ b)
  branch : (∃ i, x = D.e i) ∨ ∃ z₁ z₂ : D.L,
    z₁ ^ 2 = x - D.e 0 ∧ z₂ ^ 2 = x - D.e 1 ∧
      ∀ σ : D.L →+* ℂ, ‖σ (z₁ - z₂)‖ ≤ (2 : ℝ) ^ (2 ^ b : ℕ)

section Extension

open NumberField Module Polynomial IntermediateField

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Any annihilating polynomial of an integral field generator gives a
multiple of the different on taking its derivative. -/
private theorem derivative_mem [Algebra K L] {z : 𝓞 L}
    (hg : Algebra.adjoin K {(z : L)} = ⊤) {p : (𝓞 K)[X]} (hp : aeval z p = 0) :
    aeval z (derivative p) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite _ z) hp
  rw [derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 K) K L z hg)

/-- Adjoin one root, allowing the minimal polynomial to have smaller degree. -/
private theorem one_root (K : Type) [Field K] [NumberField K]
    (p : (𝓞 K)[X]) (hm : p.Monic) (hd : 0 < p.natDegree) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (z : 𝓞 L),
      finrank ℚ L ≤ p.natDegree * finrank ℚ K ∧
      Algebra.adjoin K {(z : L)} = ⊤ ∧ aeval z p = 0 := by
  let q := p.map (algebraMap (𝓞 K) K)
  have hq : q.natDegree = p.natDegree := hm.natDegree_map _
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective
    (algebraMap K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective q
    (by simpa using degree_ne_of_natDegree_ne (n := 0) (p := q) (by omega))
  change aeval u q = 0 at hu
  have hi : IsIntegral K u := ⟨q, hm.map _, hu⟩
  let L := K⟮u⟯
  let : FiniteDimensional K L := adjoin.finiteDimensional hi
  let : NumberField L := NumberField.of_module_finite K L
  let z : L := (adjoin.powerBasis hi).gen
  have hz : aeval z q = 0 := by
    apply (algebraMap L (AlgebraicClosure K)).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hu
  have hp : aeval z p = 0 := by rwa [← Polynomial.aeval_map_algebraMap K]
  let : IsScalarTower ℤ (𝓞 K) L := IsScalarTower.of_algebraMap_eq fun x => by simp
  have hzi : IsIntegral ℤ z := isIntegral_trans z (show IsIntegral (𝓞 K) z from ⟨p, hm, hp⟩)
  refine ⟨L, inferInstance, inferInstance, inferInstance, ⟨z, hzi⟩, ?_,
    (adjoin.powerBasis hi).adjoin_gen_eq_top, ?_⟩
  · rw [← finrank_mul_finrank ℚ K L, mul_comm]
    apply Nat.mul_le_mul_right
    rw [show finrank K L = _ from adjoin.finrank hi, ← hq]
    exact natDegree_le_of_dvd (minpoly.dvd K u hu) (hm.map _).ne_zero
  · apply RingOfIntegers.coe_injective
    exact (Polynomial.aeval_algebraMap_apply (A := 𝓞 L) L (⟨z, hzi⟩ : 𝓞 L) p).symm.trans
      (hp.trans (map_zero _).symm)

/-- Multiply the bounds on successive differents along the field tower. -/
private theorem tower (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {R : ℕ} {i : ℕ}
    (h : (R : 𝓞 K) ^ i ∈ differentIdeal ℤ (𝓞 K))
    (h' : (R : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L)) :
    (R : 𝓞 L) ^ (i+1) ∈ differentIdeal ℤ (𝓞 L) := by
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 K) (𝓞 L), pow_succ']
  apply Ideal.mul_mem_mul h'
  simpa only [map_pow, map_natCast] using
    Ideal.mem_map_of_mem (algebraMap (𝓞 K) (𝓞 L)) h

/-- Adjoin a root of a cubic and propagate the discriminant into the different. -/
private theorem cubic_step (a b c : 𝓞 K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (u : 𝓞 L),
      let i := algebraMap (𝓞 K) (𝓞 L)
      finrank ℚ L ≤ 3 * finrank ℚ K ∧
      i c = -u * (i b + u * (i a + u)) ∧
      3*u^2 + 2*i a*u + i b ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  let p : (𝓞 K)[X] := Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hd : p.natDegree < 3 := by
    unfold p
    compute_degree!
  have hm : (Polynomial.X ^ 3 + p).Monic := monic_X_pow_add
    (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
  have he : (Polynomial.X ^ 3 + p).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  obtain ⟨L, hL, hN, i, u, h, hg, hu⟩ := one_root K _ hm (by omega)
  have hdif := derivative_mem hg hu
  refine ⟨L, hL, hN, i, u, by rwa [he] at h, ?_, ?_⟩
  · simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hu
    linear_combination hu
  · norm_num [p, derivative_mul, map_ofNat] at hdif
    convert hdif using 1
    ring

/-- The second simple extension splits the residual monic quadratic. -/
private theorem quadratic_step (a b : 𝓞 K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (u : 𝓞 L),
      let i := algebraMap (𝓞 K) (𝓞 L)
      finrank ℚ L ≤ 2 * finrank ℚ K ∧
      i b = u * (-i a - u) ∧
      2*u + i a ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  let p : (𝓞 K)[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hd : p.natDegree < 2 := by
    unfold p
    compute_degree!
  have hm : (Polynomial.X ^ 2 + p).Monic := monic_X_pow_add
    (degree_le_natDegree.trans_lt (by exact_mod_cast hd))
  have he : (Polynomial.X ^ 2 + p).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]
  obtain ⟨L, hL, hN, i, u, h, hg, hu⟩ := one_root K _ hm (by omega)
  have hdif := derivative_mem hg hu
  refine ⟨L, hL, hN, i, u, by rwa [he] at h, ?_, ?_⟩
  · simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hu
    linear_combination hu
  · norm_num [p, derivative_mul, map_ofNat] at hdif
    exact hdif

/-- The discriminant factors first through the derivative and the quotient,
then as the square of the Vandermonde product. Both factors control differents. -/
private theorem split (a b c : 𝓞 K) {R : ℕ}
    (hR : 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c) ∣ (R : 𝓞 K))
    (hK : (R : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (j : 𝓞 K →+* 𝓞 L) (u v w : 𝓞 L),
      (∀ z, (j z : L) = ι (z : K)) ∧ finrank ℚ L ≤ 6 * finrank ℚ K ∧
      (R : 𝓞 L)^3 ∈ differentIdeal ℤ (𝓞 L) ∧
      2 * ((u-v)*(u-w)*(v-w))^2 ∣ (R : 𝓞 L) ∧
      (∀ x, x^3 + j a*x^2 + j b*x + j c = (x-u)*(x-v)*(x-w)) := by
  obtain ⟨F, hF, nF, iF, e, hd, hc, he⟩ := cubic_step a b c
  let i := algebraMap (𝓞 K) (𝓞 F)
  let A := i a + e
  let B := i b + e * A
  let d := 3*e^2 + 2*i a*e + i b
  change i c = -e * B at hc
  have h₁ : 2 * (d^2 * (A^2 - 4*B)) ∣ (R : 𝓞 F) := by
    have h := map_dvd i hR
    simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_natCast, hc] at h
    convert h using 1
    unfold d B A
    ring
  have hF' : (R : 𝓞 F)^2 ∈ differentIdeal ℤ (𝓞 F) := by
    apply tower K F (i := 1) (by simpa)
    apply Ideal.mem_of_dvd _ _ he
    exact dvd_trans (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 2 ≠ 0)) _) _) h₁
  obtain ⟨L, hL, nL, iL, v, hn, hb, hv⟩ := quadratic_step A B
  let l := algebraMap (𝓞 F) (𝓞 L)
  let u := l e
  let w := -l A - v
  change l B = v * w at hb
  have ha : l (i a) = -(u + v + w) := by
    unfold w A u
    rw [map_add]
    ring
  have hb' : l (i b) = u*v + u*w + v*w := by
    have h : l (i b) + u * (l (i a) + u) = v*w := by
      simpa only [B, A, map_add, map_mul] using hb
    rw [ha] at h
    linear_combination h
  have hc' : l (i c) = -(u*v*w) := by
    rw [hc, map_mul, map_neg, hb]
    change -u * (v*w) = _
    ring
  have h₂ : 2 * ((u-v)*(u-w)*(v-w))^2 ∣ (R : 𝓞 L) := by
    have h := map_dvd l h₁
    have hd' : l d = (u-v)*(u-w) := by
      simp only [d, map_add, map_mul, map_pow, map_ofNat, ha, hb']
      change 3*u^2 + 2*_ * u + _ = _
      ring
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_natCast, hd', hb] at h
    convert h using 1
    unfold w
    ring
  refine ⟨L, hL, nL, (algebraMap F L).comp (algebraMap K F), l.comp i,
    u, v, w, fun _ => rfl, by omega, ?_, h₂, ?_⟩
  · apply tower F L hF'
    apply Ideal.mem_of_dvd _ _ hv
    apply dvd_trans _ h₂
    apply dvd_mul_of_dvd_right
    refine dvd_pow ?_ (by decide)
    apply dvd_mul_of_dvd_right
    change 2*v + l A ∣ v - w
    unfold w
    exact dvd_of_eq (by ring)
  · intro x
    simp only [RingHom.comp_apply, ha, hb', hc']
    ring

/-- In (10.2), outside the root differences a nonunit factor carries
the entire valuation of the square. This works over each intermediate field. -/
private theorem even_at_good {A B C y : 𝓞 K} (hy : y^2 = A*(B*C))
    (h : A*(B*C) ≠ 0) {P : Ideal (𝓞 K)} (hp : Prime P)
    (hu : (A-B)*(A-C) ∉ P) :
    Even (multiplicity P (Ideal.span {A})) ∧ (A ∉ P ∨ B*C ∉ P) := by
  have hfin (z : 𝓞 K) (hz : z ≠ 0) : FiniteMultiplicity P (Ideal.span {z}) :=
    .of_prime_left hp (fun he => hz (Ideal.span_singleton_eq_bot.mp he))
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp h
  by_cases ha' : A ∈ P
  · have hb' : B*C ∉ P := by
      intro hbc
      have hp' : P.IsPrime := Ideal.isPrime_of_prime hp
      rcases hp'.mem_or_mem hbc with h₁ | h₂
      · exact hu (P.mul_mem_right _ (P.sub_mem ha' h₁))
      · exact hu (P.mul_mem_left _ (P.sub_mem ha' h₂))
    refine ⟨⟨multiplicity P (Ideal.span {y}), ?_⟩, .inr hb'⟩
    have h₁ := multiplicity_mul hp (a := Ideal.span {A}) (b := Ideal.span {B*C})
      (by rw [Ideal.span_singleton_mul_span_singleton]; exact hfin _ h)
    have h₂ := multiplicity_mul hp (a := Ideal.span {y}) (b := Ideal.span {y})
      (by rw [Ideal.span_singleton_mul_span_singleton, ← sq, hy]; exact hfin _ h)
    rw [Ideal.span_singleton_mul_span_singleton, (multiplicity_eq_zero (hfin _ hb)).mpr
      (mt Ideal.dvd_span_singleton.mp hb'), add_zero] at h₁
    rw [Ideal.span_singleton_mul_span_singleton, ← sq, hy, h₁] at h₂
    exact h₂
  · rw [(multiplicity_eq_zero (hfin _ ha)).mpr (mt Ideal.dvd_span_singleton.mp ha')]
    exact ⟨⟨0, rfl⟩, .inl ha'⟩

/-- The derivative of the quadratic gives twice the generator in the different. -/
private theorem twice_mem [Algebra K L] {z : 𝓞 L} {A : 𝓞 K}
    (hg : Algebra.adjoin K {(z : L)} = ⊤)
    (hz : z^2 = algebraMap (𝓞 K) (𝓞 L) A) :
    2*z ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  have h := derivative_mem hg (p := Polynomial.X ^ 2 - Polynomial.C A) (by simp [hz])
  norm_num [map_ofNat] at h
  exact h

omit [NumberField K] [NumberField L] in
/-- Removing the square locally can be done with global generators.
For z² = A, the inverse of z/y is integral with square B and generates the same field. -/
private theorem complementary [Algebra K L] (A B y : 𝓞 K) (z : 𝓞 L)
    (hy : y^2 = A*B) (ha : A ≠ 0) (hb : B ≠ 0)
    (hg : Algebra.adjoin K {(z : L)} = ⊤)
    (hz : z^2 = algebraMap (𝓞 K) (𝓞 L) A) :
    ∃ w : 𝓞 L, w^2 = algebraMap (𝓞 K) (𝓞 L) B ∧
      Algebra.adjoin K {(w : L)} = ⊤ := by
  let i := algebraMap (𝓞 K) (𝓞 L)
  let j := algebraMap K L
  have hn : (z : L) ≠ 0 := by
    have h : (z : L)^2 = j (A : K) := congrArg (algebraMap (𝓞 L) L) hz
    have hA : j (A : K) ≠ 0 := (map_ne_zero_iff j j.injective).mpr
      ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr ha)
    exact fun he => hA (by rw [he, zero_pow (by decide)] at h; exact h.symm)
  let t := j (y : K) / (z : L)
  have ht : t^2 = (i B : L) := by
    have h : j (y : K)^2 = (z : L)^2 * (i B : L) := by
      have h' : (i y)^2 = z^2 * i B := by rw [hz, ← map_pow, hy, map_mul]
      exact congrArg (algebraMap (𝓞 L) L) h'
    rw [show t = _ from rfl, div_pow, h, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  have hi : IsIntegral ℤ t := IsIntegral.of_pow (n := 2) (by decide) (ht.symm ▸ (i B).property)
  refine ⟨⟨t, hi⟩, RingOfIntegers.coe_injective ht, ?_⟩
  change Algebra.adjoin K {t} = ⊤
  refine top_unique (hg ▸ ?_ : ⊤ ≤ Algebra.adjoin K {t})
  apply Algebra.adjoin_le
  apply Set.singleton_subset_iff.mpr
  have hB : j (B : K) ≠ 0 := (map_ne_zero_iff j j.injective).mpr
    ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hb)
  have he : (z : L) = t * j ((y : K) / (B : K)) := by
    rw [map_div₀, ← mul_div_assoc, eq_div_iff hB]
    change (z : L) * (i B : L) = t * j (y : K)
    rw [← ht]
    have htz : t * (z : L) = j (y : K) := div_mul_cancel₀ _ hn
    rw [← htz]
    ring
  rw [he]
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
    (Subalgebra.algebraMap_mem _ _)

/-- At every good prime the valuation is even. The two integral generators
give a simultaneous different bound, including at the bad primes. -/
private theorem square_step (A B C y : 𝓞 K) {R : ℕ} (hy : y^2 = A*(B*C))
    (hn : A*(B*C) ≠ 0) (hR : 2 * ((A-B)*(A-C)) ∣ (R : 𝓞 K)) :
    (∀ P : Ideal (𝓞 K), Prime P → (R : 𝓞 K) ∉ P → Even (multiplicity P (Ideal.span {A}))) ∧
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (z : 𝓞 L),
      finrank ℚ L ≤ 2 * finrank ℚ K ∧ z^2 = algebraMap (𝓞 K) (𝓞 L) A ∧
      (R : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  constructor
  · intro P hp h
    exact (even_at_good hy hn hp (fun h' => h (P.mem_of_dvd hR (P.mul_mem_left 2 h')))).1
  let p := Polynomial.X ^ 2 - Polynomial.C A
  have he : p.natDegree = 2 := natDegree_X_pow_sub_C
  obtain ⟨L, hL, nL, iL, z, hd, hg, hz⟩ :=
    one_root K p (monic_X_pow_sub_C A (by decide)) (by omega)
  let i := algebraMap (𝓞 K) (𝓞 L)
  have h : z^2 = i A := by simpa [p, sub_eq_zero] using hz
  refine ⟨L, hL, nL, iL, z, by rwa [he] at hd, h, ?_⟩
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨w, hw, hwg⟩ := complementary A (B*C) y z hy ha hb hg h
  have h₁ := twice_mem hg h
  have h₂ := twice_mem hwg hw
  let D := differentIdeal (𝓞 K) (𝓞 L)
  have h₃ : 2 * i A ∈ D := by rw [← h, sq, ← mul_assoc]; exact D.mul_mem_right _ h₁
  have h₄ : 2 * i (B*C) ∈ D := by rw [← hw, sq, ← mul_assoc]; exact D.mul_mem_right _ h₂
  have hr := map_dvd i hR
  rw [map_natCast] at hr
  apply D.mem_of_dvd hr
  convert D.add_mem (D.mul_mem_right (i A - i B - i C) h₃) h₄ using 1
  simp only [map_mul, map_sub, map_ofNat]
  ring

/-- Two successive quadratic steps suffice. Equation (10.2) supplies the third
square root in the resulting field. -/
private theorem radicals (x y u v w : 𝓞 K) {R : ℕ}
    (hy : y^2 = (x-u)*(x-v)*(x-w)) (hx : x ≠ u ∧ x ≠ v ∧ x ≠ w)
    (hK : (R : 𝓞 K)^3 ∈ differentIdeal ℤ (𝓞 K))
    (hR : 2 * ((u-v)*(u-w)*(v-w))^2 ∣ (R : 𝓞 K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (j : 𝓞 K →+* 𝓞 L) (z t : 𝓞 L),
      (∀ a, (j a : L) = ι (a : K)) ∧ finrank ℚ L ≤ 4 * finrank ℚ K ∧
      (R : 𝓞 L)^5 ∈ differentIdeal ℤ (𝓞 L) ∧ z^2 = j (x-u) ∧ t^2 = j (x-v) ∧
      ((j y : L) / ((z : L) * (t : L)))^2 = (j x : L) - (j w : L) ∧
      IsIntegral ℤ ((j y : L) / ((z : L) * (t : L))) := by
  have hn := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx.1) (sub_ne_zero.mpr hx.2.1))
    (sub_ne_zero.mpr hx.2.2)
  have h₁ : 2 * (((x-u)-(x-v))*((x-u)-(x-w))) ∣ (R : 𝓞 K) := by
    apply dvd_trans _ hR
    exact ⟨(v-w)*((u-v)*(u-w)*(v-w)), by ring⟩
  have h₂ : 2 * (((x-v)-(x-u))*((x-v)-(x-w))) ∣ (R : 𝓞 K) := by
    apply dvd_trans _ hR
    exact ⟨-(u-w)*((u-v)*(u-w)*(v-w)), by ring⟩
  obtain ⟨F, hF, nF, iF, z, hd, hz, hf⟩ := (square_step (x-u) (x-v) (x-w) y
    (by rwa [← mul_assoc]) (by rwa [← mul_assoc]) h₁).2
  let i := algebraMap (𝓞 K) (𝓞 F)
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective _ _
  have hy' : (i y)^2 = i (x-v) * (i (x-u) * i (x-w)) := by
    rw [← map_pow, hy, map_mul, map_mul]
    ring
  have hn' : i (x-v) * (i (x-u) * i (x-w)) ≠ 0 := by
    rw [← hy', ← map_pow, hy]
    exact (map_ne_zero_iff i hi).mpr hn
  have h₂' := map_dvd i h₂
  simp only [map_mul, map_sub, map_ofNat, map_natCast] at h₂'
  obtain ⟨L, hL, nL, iL, t, he, ht, hl⟩ := (square_step (i (x-v)) (i (x-u)) (i (x-w))
    (i y) hy' hn' (R := R) (by simpa only [map_sub] using h₂')).2
  let l := algebraMap (𝓞 F) (𝓞 L)
  let j := l.comp i
  have hj : Function.Injective j := (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)).comp hi
  have hz' : (l z)^2 = j (x-u) := by rw [← map_pow, hz]; rfl
  have ht' : t^2 = j (x-v) := ht
  refine ⟨L, hL, nL, (algebraMap F L).comp (algebraMap K F), j, l z, t, fun _ => rfl,
    by omega, tower F L (tower K F hK hf) hl, hz', ht', ?_⟩
  let k := (algebraMap (𝓞 L) L).comp j
  have hk := RingOfIntegers.coe_injective.comp hj
  have h₃ : (k y / ((l z : L)*(t : L)))^2 = k x - k w := by
    apply cubic_third_root (e₁ := k u) (e₂ := k v)
    · rw [← map_pow, hy, map_mul, map_mul, map_sub, map_sub, map_sub]
    · rw [← map_sub]
      exact congrArg (algebraMap (𝓞 L) L) hz'
    · rw [← map_sub]
      exact congrArg (algebraMap (𝓞 L) L) ht'
    · exact fun e => hx.1 (hk e)
    · exact fun e => hx.2.1 (hk e)
  exact ⟨h₃, cubic_root_integral (j x).property (j w).property h₃⟩

/-- At a branch value no quadratic step is needed. In both cases retain
the factorization and the same upper bound on the absolute different. -/
private theorem branch (x y u v w : 𝓞 K) {R : ℕ}
    (hy : y^2 = (x-u)*(x-v)*(x-w))
    (hK : (R : 𝓞 K)^3 ∈ differentIdeal ℤ (𝓞 K))
    (hR : 2 * ((u-v)*(u-w)*(v-w))^2 ∣ (R : 𝓞 K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L)
      (j : 𝓞 K →+* 𝓞 L),
      (∀ a, (j a : L) = ι (a : K)) ∧ finrank ℚ L ≤ 4 * finrank ℚ K ∧
      (R : 𝓞 L)^5 ∈ differentIdeal ℤ (𝓞 L) ∧
      ((j x = j u ∨ j x = j v ∨ j x = j w) ∨
        ∃ z t : 𝓞 L, z^2 = j x - j u ∧ t^2 = j x - j v) := by
  by_cases h : x = u ∨ x = v ∨ x = w
  · refine ⟨K, inferInstance, inferInstance, RingHom.id _, RingHom.id _, fun _ => rfl,
      by omega, ?_, .inl h⟩
    exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (by decide : 3 ≤ 5)) hK
  push Not at h
  obtain ⟨L, hL, nL, i, j, z, t, hj, hd, hD, hz, ht, _⟩ := radicals x y u v w hy h hK hR
  exact ⟨L, hL, nL, i, j, hj, hd, hD, .inr ⟨z, t, by rwa [map_sub] at hz,
    by rwa [map_sub] at ht⟩⟩

variable {U b : ℕ}

omit [NumberField K] in
/-- A positive clearing denominator cannot shrink a conjugate. -/
private theorem conjugate {a : K} (ha : small b a) (hb : b ≤ U) (σ : K →+* ℂ) :
    ‖σ a‖ ≤ (2 : ℝ)^U := by
  obtain ⟨d, hd, _, _, h⟩ := ha
  have he := h σ
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hd : (1 : ℝ) ≤ d)).trans
    (he.trans (pow_le_pow_right₀ (by norm_num) hb))

/-- Bound the absolute norm by multiplying over all complex embeddings. -/
private theorem norm_bound (a : 𝓞 K)
    (ha : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (2 : ℝ)^b) :
    (Algebra.norm ℤ a).natAbs ≤ 2^(b * finrank ℚ K) := by
  classical
  have h : ‖∏ σ : K →ₐ[ℚ] ℂ, σ (a : K)‖ ≤ ((2 : ℝ)^b) ^ finrank ℚ K := by
    refine (Finset.norm_prod_le _ _).trans ?_
    calc
      _ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, (2 : ℝ)^b :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => ha σ.toRingHom)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
  rw [← Algebra.norm_eq_prod_embeddings, ← Algebra.coe_norm_int, map_intCast,
    Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← pow_mul] at h
  exact_mod_cast h

/-- Triangle inequality for twice the discriminant of the monic cubic. -/
private theorem discr_conjugate (a b c : ℂ) (hu : 1 ≤ U)
    (ha : ‖a‖ ≤ (2 : ℝ)^U) (hb : ‖b‖ ≤ (2 : ℝ)^U) (hc : ‖c‖ ≤ (2 : ℝ)^U) :
    ‖2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c)‖ ≤ (2 : ℝ)^(11*U) := by
  let H := (2 : ℝ)^U
  have h : 1 ≤ H := one_le_pow₀ (by norm_num)
  rw [norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ 2 * (‖a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2‖ + ‖18*a*b*c‖) := by
      gcongr
      apply norm_add_le
    _ ≤ 2 * (‖a^2*b^2‖ + ‖4*b^3‖ + ‖4*a^3*c‖ + ‖27*c^2‖ + ‖18*a*b*c‖) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add_left
        ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ 2 * (H^2*H^2 + 4*H^3 + 4*H^3*H + 27*H^2 + 18*H*H*H) := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      gcongr
    _ ≤ 108 * H^4 := by
      linarith [pow_le_pow_right₀ h (by decide : 2 ≤ 4),
        pow_le_pow_right₀ h (by decide : 3 ≤ 4)]
    _ ≤ 2^7 * H^4 := by gcongr; norm_num
    _ = 2^(7 + U*4) := by rw [pow_add, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The integer on page 40 is nonzero, contains the absolute different
of the base in its factorization, and is divisible by twice the cubic discriminant. -/
private theorem bad_primes (a b c : 𝓞 K) (hu : 1 ≤ U) (hq : finrank ℚ K ≤ U)
    (hd : (discr K).natAbs ≤ 2^U)
    (ha : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (2 : ℝ)^U)
    (hb : ∀ σ : K →+* ℂ, ‖σ b‖ ≤ (2 : ℝ)^U)
    (hc : ∀ σ : K →+* ℂ, ‖σ c‖ ≤ (2 : ℝ)^U)
    (hn : a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c ≠ 0) :
    ∃ R : ℕ, 0 < R ∧ R ≤ 2^(12*U^2) ∧ (R : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K) ∧
      2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c) ∣ (R : 𝓞 K) := by
  let D := 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c)
  have hp : 0 < (Algebra.norm ℤ D).natAbs :=
    Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr (mul_ne_zero (by norm_num) hn))
  have hD : (Algebra.norm ℤ D).natAbs ≤ 2^(11*U * finrank ℚ K) := by
    apply norm_bound
    intro σ
    change ‖(σ.comp (algebraMap (𝓞 K) K)) D‖ ≤ _
    simp only [D, map_mul, map_add, map_sub, map_pow, map_ofNat]
    exact discr_conjugate _ _ _ hu (ha σ) (hb σ) (hc σ)
  refine ⟨(discr K).natAbs * (Algebra.norm ℤ D).natAbs,
    Nat.mul_pos (Int.natAbs_pos.mpr (discr_ne_zero K)) hp, ?_, ?_, ?_⟩
  · apply (Nat.mul_le_mul hd hD).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  · have h := (differentIdeal ℤ (𝓞 K)).absNorm_mem
    rw [absNorm_differentIdeal K] at h
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  · have h := (Ideal.span {D}).absNorm_mem
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    rw [Nat.cast_mul]
    exact dvd_mul_of_dvd_right h _

/-- A direct cubic root bound, simultaneously usable at every embedding. -/
private theorem root_bound (a b c z : ℂ)
    (ha : ‖a‖ ≤ (2 : ℝ)^U) (hb : ‖b‖ ≤ (2 : ℝ)^U) (hc : ‖c‖ ≤ (2 : ℝ)^U)
    (hz : z^3 + a*z^2 + b*z + c = 0) : ‖z‖ ≤ (2 : ℝ)^(U+1) := by
  let H := (2 : ℝ)^U
  have hh : 1 ≤ H := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  by_contra! h
  have h₂ : 2 < ‖z‖ := by change H * 2 < _ at h; linarith
  have he : z^3 = -(a*z^2 + b*z + c) := by linear_combination hz
  have h₃ : ‖z‖^3 ≤ H * (2 * ‖z‖^2) := by
    calc
      _ = ‖a*z^2 + b*z + c‖ := by rw [← norm_pow, he, norm_neg]
      _ ≤ ‖a*z^2‖ + ‖b*z‖ + ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ H * ‖z‖^2 + H * ‖z‖ + H := by rw [norm_mul, norm_mul, norm_pow]; gcongr
      _ = H * (‖z‖^2 + ‖z‖ + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  change H * 2 < _ at h
  nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < ‖z‖^2)]

omit [NumberField K] [NumberField L] in
/-- Transport both forms with their original denominators. -/
private theorem forms (i : K →+* L) {A B : MvPolynomial (Fin 2) K} {d : ℕ}
    (hf : ∀ H ∈ [A, B], H.totalDegree ≤ d ∧ ∀ m, small b (H.coeff m)) (hb : b ≤ U) :
    ∀ H ∈ [MvPolynomial.map i A, MvPolynomial.map i B],
      H.totalDegree ≤ d ∧ ∀ m, small U (H.coeff m) := by
  have h (H : MvPolynomial (Fin 2) K) (hh : H ∈ [A,B]) :
      (MvPolynomial.map i H).totalDegree ≤ d ∧ ∀ m, small U ((MvPolynomial.map i H).coeff m) := by
    obtain ⟨hd, hc⟩ := hf H hh
    constructor
    · unfold MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ i.injective]
      exact hd
    intro m
    rw [MvPolynomial.coeff_map]
    obtain ⟨D, hp, he, hi, hn⟩ := hc m
    refine ⟨D, hp, he.trans (Nat.pow_le_pow_right (by decide) hb), ?_, fun σ => ?_⟩
    · simpa only [map_mul, map_natCast] using map_isIntegral_int i hi
    · rw [← map_natCast i, ← map_mul i]
      exact (hn (σ.comp i)).trans (pow_le_pow_right₀ (by norm_num) hb)
  intro H hH
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl
  · exact h A (by simp)
  · exact h B (by simp)

/-- Bound the norm in the final field, including all extensions of each embedding. -/
private theorem log_norm (u v : 𝓞 L) (hne : u ≠ v)
    (hu : ∀ σ : L →+* ℂ, ‖σ u‖ ≤ (2 : ℝ)^(U+1))
    (hv : ∀ σ : L →+* ℂ, ‖σ v‖ ≤ (2 : ℝ)^(U+1)) (hb : (U+2) * finrank ℚ L ≤ b) :
    Real.log |(Algebra.norm ℚ ((v : L) - (u : L)) : ℝ)| ≤ Real.log ((2 : ℝ)^b) := by
  have h : (Algebra.norm ℤ (v-u)).natAbs ≤ 2^b := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) hb)
    apply norm_bound
    intro σ
    change ‖σ ((v : L) - (u : L))‖ ≤ _
    rw [map_sub, pow_succ _ (U+1), mul_two]
    exact (norm_sub_le _ _).trans (add_le_add (hv σ) (hu σ))
  change Real.log |(Algebra.norm ℚ (↑(v-u) : L) : ℝ)| ≤ _
  rw [← Algebra.coe_norm_int, Rat.cast_intCast]
  apply Real.log_le_log
  · have hne' : Algebra.norm ℤ (v-u) ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm)
    exact abs_pos.mpr (by exact_mod_cast hne')
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast h

/-- Off the branch locus the double exponential is used only for the conjugates
of the two square roots. -/
private theorem radical_bound (x u v z t : ℂ) (hb : U+1 ≤ b)
    (hx : ‖x‖ ≤ (2 : ℝ)^(2^U : ℕ))
    (hu : ‖u‖ ≤ (2 : ℝ)^(U+1)) (hv : ‖v‖ ≤ (2 : ℝ)^(U+1))
    (hz : z^2 = x-u) (ht : t^2 = x-v) :
    ‖z-t‖ ≤ (2 : ℝ)^(2^b : ℕ) := by
  let H := (2 : ℝ)^(2^U : ℕ)
  have hH : 2 ≤ H := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.one_le_pow U 2 (by decide) : 1 ≤ 2^U))
  have h : H+H ≤ H^2 := by nlinarith
  have bound (a r : ℂ) (ha : ‖a‖ ≤ (2 : ℝ)^(U+1)) (hr : r^2 = x-a) : ‖r‖ ≤ H := by
    have h₁ : ‖r‖^2 ≤ H^2 := by
      rw [← norm_pow, hr]
      exact (norm_sub_le _ _).trans ((add_le_add hx (ha.trans
        (pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self))).trans h)
    nlinarith
  refine (norm_sub_le _ _).trans ((add_le_add (bound u z hu hz) (bound v t hv ht)).trans
    (h.trans ?_))
  unfold H
  rw [← pow_mul, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hb)

section LocalDifferent

open scoped Classical

/-- A nonzero projection modulo a prime power larger than the dimension
has nonzero trace. Its image is a finite free summand over the local ring. -/
private theorem projection_trace {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    {ι : Type} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι < p^r)
    (E : Matrix ι ι (ZMod (p^r))) (he : E*E = E) (hE : E ≠ 0) :
    E.trace ≠ 0 := by
  let S := ZMod (p^r)
  have hn' := Nat.one_lt_pow hr.ne' hp.one_lt
  let : NeZero (p^r) := ⟨by omega⟩
  let : Fact (1 < p^r) := ⟨hn'⟩
  let : IsLocalRing S := by
    apply IsLocalRing.of_nonunits_add
    intro a b ha hb
    change ¬ IsUnit (a+b)
    change ¬ IsUnit a at ha
    change ¬ IsUnit b at hb
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add,
      ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, not_not]
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, not_not] at ha
    rw [← ZMod.natCast_zmod_val b, ZMod.isUnit_natCast_iff_not_dvd_pow hp hr, not_not] at hb
    exact dvd_add ha hb
  let f : (ι → S) →ₗ[S] (ι → S) := Matrix.toLinAlgEquiv' E
  have hf : f * f = f := by unfold f; rw [← map_mul, he]
  have hf' : f ≠ 0 := (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr hE
  let i := f.range.subtype
  let g := f.rangeRestrict
  have hgi : g.comp i = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (LinearMap.congr_fun hf x)
  let : Module.Flat S f.range := Module.Flat.of_retract i g hgi
  let : Module.Free S f.range := Module.free_of_flat_of_isLocalRing
  have hu : 0 < finrank S f.range :=
    (finrank_pos_iff_of_free _ _).mpr (Submodule.nontrivial_iff_ne_bot.mpr
      (mt LinearMap.range_eq_bot.mp hf'))
  have hd : finrank S f.range < p^r :=
    (LinearMap.finrank_range_le f).trans_lt (by rwa [finrank_pi])
  rw [← Matrix.trace_toLin'_eq]
  change LinearMap.trace S (ι → S) (i.comp g) ≠ 0
  rw [LinearMap.trace_comp_comm', hgi, LinearMap.trace_id]
  exact fun h => (not_le.mpr hd) (Nat.le_of_dvd hu ((ZMod.natCast_eq_zero_iff _ _).mp h))

/-- Reduce the multiplication matrix of a nonzero idempotent modulo p^r.
Applying it to 1 detects nonvanishing without choosing a local basis. -/
private theorem trace_mod {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hn : finrank ℚ L < p^r)
    (u : 𝓞 L) (hu : u ∉ Ideal.span {((p^r : ℕ) : 𝓞 L)})
    (he : u*u-u ∈ Ideal.span {((p^r : ℕ) : 𝓞 L)}) :
    Algebra.intTrace ℤ (𝓞 L) u ∉ Ideal.span {((p^r : ℕ) : ℤ)} := by
  let b := RingOfIntegers.basis L
  let M := Algebra.leftMulMatrix b
  let j := Int.castRingHom (ZMod (p^r))
  let E := j.mapMatrix (M u)
  have h₁ : E * E = E := by
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp he
    apply sub_eq_zero.mp
    unfold E
    rw [← map_mul, ← map_sub, ← map_mul, ← map_sub, hx, map_mul, map_natCast, map_mul,
      map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod (p^r)),
      ZMod.natCast_self, zero_smul]
  have h₂ : E ≠ 0 := by
    intro hz
    apply hu
    rw [← b.sum_repr u]
    apply Ideal.sum_mem
    intro i _
    have h := j.map_mulVec (M u) (b.repr 1) i
    change _ = E.mulVec _ i at h
    rw [hz, Matrix.zero_mulVec] at h
    unfold M at h
    rw [Algebra.leftMulMatrix_mulVec_repr, mul_one] at h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    rw [ha, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  have hcard : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 L)) < p^r := by
    rw [← finrank_eq_card_basis b, RingOfIntegers.rank]
    exact hn
  intro ht
  rw [Algebra.intTrace_eq_trace, Algebra.trace_eq_matrix_trace b, Ideal.mem_span_singleton] at ht
  have h : j (M u).trace = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
  rw [AddMonoidHom.map_trace] at h
  exact projection_trace hp hr hcard E h₁ h₂ h

/-- The component of (p^r) at P cannot divide the different. The
Chinese remainder idempotent has trace nonzero modulo p^r. -/
private theorem local_different {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hn : finrank ℚ L < p^r) (P : Ideal (𝓞 L)) (hP : Prime P) (hm : (p : 𝓞 L) ∈ P) :
    emultiplicity P (differentIdeal ℤ (𝓞 L)) <
      emultiplicity P (Ideal.span {((p^r : ℕ) : 𝓞 L)}) := by
  let I : Ideal (𝓞 L) := Ideal.span {((p^r : ℕ) : 𝓞 L)}
  have hp' := hp.pos
  have hi : I ≠ ⊥ := fun h => (Nat.cast_ne_zero.mpr (pow_ne_zero r hp'.ne'))
    (Ideal.span_singleton_eq_bot.mp h)
  have hd : P ∣ I := Ideal.dvd_span_singleton.mpr (by
    rw [Nat.cast_pow]
    exact P.pow_mem_of_mem hm r hr)
  let : P.IsPrime := Ideal.isPrime_of_prime hP
  let : P.IsMaximal := Ideal.IsPrime.isMaximal_of_ne_bot inferInstance hP.ne_zero
  let a := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)
  have ha : emultiplicity P I = (a : ℕ∞) := by
    rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hP.irreducible hi]
    simp [a]
  have hapos : a ≠ 0 := by
    have ha' := emultiplicity_pos_of_dvd hd
    rw [ha] at ha'
    exact fun e => by simp [e] at ha'
  obtain ⟨Q, hQ, h⟩ := Ideal.eq_prime_pow_mul_coprime hi P
  change I = P ^ a * Q at h
  obtain ⟨v, hv, u, hu, hvu⟩ := Ideal.isCoprime_iff_exists.mp
    (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.pow_sup_eq_top (n := a) hQ))
  have hn' : u ∉ I := by
    intro e
    have h₁ : v ∈ P := Ideal.pow_le_self hapos hv
    exact P.one_notMem (hvu ▸ P.add_mem h₁ (Ideal.dvd_iff_le.mp hd e))
  have he : u*u-u ∈ I := by
    rw [h, show u*u-u = -(v*u) by linear_combination u * hvu]
    exact neg_mem (Ideal.mul_mem_mul hv hu)
  change _ < emultiplicity P I
  rw [ha, emultiplicity_lt_iff_not_dvd]
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (P^a) Q ?_ u hu
    (trace_mod hp hr hn u hn' he)
  rw [← h, Ideal.map_span, Set.image_singleton, map_natCast]

/-- The local bound of page 40, in its integer form. Separate the p-part
before taking ideal norms, so primes over p are counted with their residue degrees. -/
private theorem discr_valuation (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    (discr L).natAbs.factorization p ≤ finrank ℚ L * (Nat.log p (finrank ℚ L) + 1) := by
  let n := finrank ℚ L
  let r := Nat.log p n + 1
  have hn : finrank ℚ L < p^r := Nat.lt_pow_succ_log_self hp.one_lt n
  have hd := Int.natAbs_ne_zero.mpr (discr_ne_zero L)
  obtain ⟨v, C, hc, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd p hp.ne_one
  have hc' : C ≠ 0 := fun h => hc (h ▸ dvd_zero p)
  have h₀ : p^r*C ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hc'
  let D := differentIdeal ℤ (𝓞 L)
  have hdvd : D ∣ Ideal.span {((p^r*C : ℕ) : 𝓞 L)} := by
    apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le
      (show D ≠ 0 from differentIdeal_ne_bot)).mpr
    intro P hP
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hP]
    by_cases hm : (p : 𝓞 L) ∈ P
    · exact (local_different hp (Nat.succ_pos _) hn P hP hm).le.trans le_self_add
    have h := D.absNorm_mem
    unfold D at h
    rw [absNorm_differentIdeal L, he, Nat.cast_mul, Nat.cast_pow] at h
    have h' := emultiplicity_le_emultiplicity_of_dvd_right (a := P)
      (Ideal.dvd_span_singleton.mpr h)
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
      emultiplicity_mul hP, emultiplicity_pow hP,
      (emultiplicity_eq_zero (a := P) (b := Ideal.span {(p : 𝓞 L)})).mpr
        (mt Ideal.dvd_span_singleton.mp hm), mul_zero, zero_add] at h'
    exact h'.trans le_add_self
  have h := map_dvd Ideal.absNorm hdvd
  unfold D at h
  rw [absNorm_differentIdeal L, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
  have h' := (Nat.factorization_le_iff_dvd hd (pow_ne_zero _ h₀)).mpr h p
  rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc',
    Nat.factorization_pow, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply,
    hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hc, add_zero, smul_eq_mul,
    smul_eq_mul, mul_one] at h'
  exact h'

/-- The absolute different bound restricts the support to the primes of R.
Apply the local estimate at each such prime and combine by divisibility. -/
private theorem discr_bound (L : Type) [Field L] [NumberField L] {R : ℕ}
    (hr : 0 < R) (hR : R ≤ 2^(12*U^2)) (hn : finrank ℚ L ≤ U)
    (hd : (R : 𝓞 L)^5 ∈ differentIdeal ℤ (𝓞 L)) :
    (discr L).natAbs ≤ 2^(12*U^4) := by
  let n := finrank ℚ L
  have hs := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hd)
  rw [absNorm_differentIdeal L, ← Nat.cast_pow, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hs
  have h : (discr L).natAbs ∣ R^(n * (Nat.log 2 n + 1)) := by
    rw [← Nat.factorization_le_iff_dvd (Int.natAbs_ne_zero.mpr (discr_ne_zero L))
      (pow_ne_zero _ hr.ne')]
    intro p
    by_cases hp : Nat.Prime p
    · by_cases hpr : p ∣ (discr L).natAbs
      · have hpR := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow (hpr.trans hs))
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        refine (discr_valuation L hp).trans (le_trans ?_
          (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd hr.ne' hpR)))
        exact Nat.mul_le_mul_left n (Nat.succ_le_succ (Nat.log_anti_left (by decide) hp.two_le))
      · rw [Nat.factorization_eq_zero_of_not_dvd hpr]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  refine (Nat.le_of_dvd (by positivity) h).trans ((Nat.pow_le_pow_left hR _).trans ?_)
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hlog : Nat.log 2 n + 1 ≤ n := Nat.log_lt_self _ finrank_pos.ne'
  calc
    _ ≤ 12*U^2 * (U * U) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn (hlog.trans hn))
    _ = _ := by ring

end LocalDifferent

/-- Combine splitting and the two branches. Transport the cubic equations
through the actual tower of embeddings, keeping the roots in the integer ring. -/
private theorem field_data (a b c x y : 𝓞 K) (hy : y^2 = x^3 + a*x^2 + b*x + c)
    {R : ℕ} (hr : 0 < R) (hK : (R : 𝓞 K) ∈ differentIdeal ℤ (𝓞 K))
    (hR : 2 * (a^2*b^2 - 4*b^3 - 4*a^3*c - 27*c^2 + 18*a*b*c) ∣ (R : 𝓞 K)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (ι : K →+* L) (e : Fin 3 → 𝓞 L),
      finrank ℚ L ≤ 24 * finrank ℚ K ∧ (R : 𝓞 L)^5 ∈ differentIdeal ℤ (𝓞 L) ∧
      (∀ i, (e i : L)^3 + ι a * (e i : L)^2 + ι b * (e i : L) + ι c = 0) ∧
      e 0 ≠ e 1 ∧ ((∃ i, ι x = (e i : L)) ∨ ∃ z t : L,
        z^2 = ι x - (e 0 : L) ∧ t^2 = ι x - (e 1 : L)) := by
  obtain ⟨F, hF, nF, i, j, u, v, w, hj, hd, hf, hD, hg⟩ := split a b c hR hK
  have hy' : (j y)^2 = (j x-u)*(j x-v)*(j x-w) := by
    rw [← map_pow, hy, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hg]
  obtain ⟨L, hL, nL, k, l, hl, hn, hdiff, hbr⟩ := branch (j x) (j y) u v w hy' hf hD
  let ι := k.comp i
  let e : Fin 3 → 𝓞 L := ![l u, l v, l w]
  let J := (algebraMap (𝓞 L) L).comp l
  have hc : ∀ z, J (j z) = ι z := fun z => (hl _).trans (congrArg k (hj z))
  have hr' (z : 𝓞 F) (hz : (z-u)*(z-v)*(z-w) = 0) :
      (l z : L)^3 + ι a * (l z : L)^2 + ι b * (l z : L) + ι c = 0 := by
    have h := congrArg J ((hg z).trans hz)
    rw [map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hc, hc, hc, map_zero] at h
    exact h
  refine ⟨L, hL, nL, ι, e, by omega, hdiff, ?_, ?_, ?_⟩
  · intro m
    fin_cases m
    · exact hr' u (by simp)
    · exact hr' v (by simp)
    · exact hr' w (by simp)
  · have huv : u ≠ v := by
      intro he
      rw [he, sub_self, zero_mul, zero_mul, zero_pow (by decide), mul_zero, zero_dvd_iff] at hD
      exact Nat.cast_ne_zero.mpr hr.ne' hD
    intro he
    apply huv
    apply RingOfIntegers.coe_injective
    apply k.injective
    rw [← hl, ← hl]
    exact congrArg (algebraMap (𝓞 L) L) (show l u = l v from he)
  · rw [← hc x]
    rcases hbr with (h|h|h) | ⟨z, t, hz, ht⟩
    · exact .inl ⟨0, congrArg (algebraMap (𝓞 L) L) h⟩
    · exact .inl ⟨1, congrArg (algebraMap (𝓞 L) L) h⟩
    · exact .inl ⟨2, congrArg (algebraMap (𝓞 L) L) h⟩
    · exact .inr ⟨z, t, congrArg (algebraMap (𝓞 L) L) hz,
        congrArg (algebraMap (𝓞 L) L) ht⟩

/-- All the size estimates in the final field use the same budget. -/
private theorem packet {f : Equation} {M : Model} {k t : ℕ} (h : Good f k M)
    (hk : k ≤ U) (ht : t ≤ U) (hn : 24 * f.totalDegree ≤ U) (hu : 1 ≤ U)
    (hb : 12 * U^4 ≤ b) (x : M.K) (hi : IsIntegral ℤ x)
    (hx : ∀ σ : M.K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ)^(2^t : ℕ))
    (ι : M.K →+* L) (e : Fin 3 → 𝓞 L)
    (hd : finrank ℚ L ≤ 24 * finrank ℚ M.K) (hD : (discr L).natAbs ≤ 2^(12*U^4))
    (he : ∀ i, (e i : L)^3 + ι M.a * (e i : L)^2 + ι M.b * (e i : L) + ι M.c = 0)
    (hne : e 0 ≠ e 1) (hbr : (∃ i, ι x = (e i : L)) ∨ ∃ z t : L,
      z^2 = ι x - (e 0 : L) ∧ t^2 = ι x - (e 1 : L)) :
    ∃ (D : Packet) (ι : M.K →+* D.L), D.A = MvPolynomial.map ι M.A ∧
      D.B = MvPolynomial.map ι M.B ∧
      (∀ i, (D.e i)^3 + ι M.a * (D.e i)^2 + ι M.b * D.e i + ι M.c = 0) ∧
      Lift f b D (ι x) := by
  have hd' := hd.trans (Nat.mul_le_mul_left 24 h.degree)
  have h₂ : U^2 ≤ U^4 := Nat.pow_le_pow_right hu (by decide)
  have h₁ : U ≤ U^2 := by nlinarith
  have hU : U+1 ≤ b := by omega
  have hN : (U+2) * finrank ℚ L ≤ b := by
    apply (Nat.mul_le_mul_left (U+2) (hd'.trans hn)).trans
    nlinarith
  have hroots (i : Fin 3) (σ : L →+* ℂ) : ‖σ (e i)‖ ≤ (2 : ℝ)^(U+1) := by
    have h' := congrArg σ (he i)
    simp only [map_add, map_mul, map_pow, map_zero] at h'
    exact root_bound _ _ _ _ (conjugate (h.coeffs M.a (by simp)).2 hk (σ.comp ι))
      (conjugate (h.coeffs M.b (by simp)).2 hk (σ.comp ι))
      (conjugate (h.coeffs M.c (by simp)).2 hk (σ.comp ι)) h'
  let D : Packet := ⟨L, MvPolynomial.map ι M.A, MvPolynomial.map ι M.B, fun i => e i⟩
  refine ⟨D, ι, rfl, rfl, he, hd', hD.trans (Nat.pow_le_pow_right (by decide) hb),
    forms ι h.forms (by omega), ?_, ?_, map_isIntegral_int ι hi,
    log_norm _ _ hne (hroots 0) (hroots 1) hN, ?_⟩
  · intro i
    refine ⟨(e i).property, 1, Nat.one_pos, Nat.one_le_pow _ _ (by decide), ?_⟩
    rw [Nat.cast_one, one_mul]
    exact ⟨(e i).property, fun σ => (hroots i σ).trans (pow_le_pow_right₀ (by norm_num) hU)⟩
  · exact fun eq => hne (RingOfIntegers.coe_injective eq)
  · rcases hbr with hbr | ⟨z, t', hz, ht'⟩
    · exact .inl hbr
    refine .inr ⟨z, t', hz, ht', fun σ => ?_⟩
    change L →+* ℂ at σ
    rw [map_sub]
    have hz' := congrArg σ hz
    have ht'' := congrArg σ ht'
    rw [map_pow, map_sub] at hz' ht''
    exact radical_bound _ _ _ _ _ hU
      ((hx (σ.comp ι)).trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) ht)))
      (hroots 0 σ) (hroots 1 σ) hz' ht''

end Extension

/-- §10.4, pp. 39–40. Split the cubic and adjoin at most two square roots.
Use the even valuations away from the bad primes to bound the discriminant. -/
theorem shortExtension (k t : ℕ) :
    ∃ j : ℕ, ∀ f M, Good f (budget f k) M → ∀ x y, M.integralPair x y →
      (∀ σ : M.K →+* ℂ, ‖σ x‖ ≤ (2 : ℝ) ^ (2 ^ budget f t : ℕ)) →
      ∃ (D : Packet) (ι : M.K →+* D.L), D.A = MvPolynomial.map ι M.A ∧
        D.B = MvPolynomial.map ι M.B ∧
        (∀ i, (D.e i)^3 + ι M.a * (D.e i)^2 + ι M.b * D.e i + ι M.c = 0) ∧
        Lift f (budget f j) D (ι x) := by
  let m := max 6 (max k t)
  refine ⟨4*m + 4, fun f M h x y hxy hx => ?_⟩
  let s := denseSize f + 2
  let U := s^m
  have hs : 2 ≤ s := Nat.le_add_left _ _
  have hp : 0 < s := by omega
  have hu : 1 ≤ U := Nat.one_le_pow _ _ hp
  have hk : budget f k ≤ U := Nat.pow_le_pow_right hp
    ((le_max_left _ _).trans (le_max_right _ _))
  have ht : budget f t ≤ U := Nat.pow_le_pow_right hp
    ((le_max_right _ _).trans (le_max_right _ _))
  have hn : 24 * f.totalDegree ≤ U := by
    have h₁ := (Elimination.denseBounds f).1
    have h₂ : f.totalDegree ≤ s := by unfold s; omega
    have h₃ : 24 ≤ s^5 := (by decide : 24 ≤ 2^5).trans (Nat.pow_le_pow_left hs _)
    refine (Nat.mul_le_mul h₃ h₂).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (le_max_left _ _)
  have hb : 12 * U^4 ≤ budget f (4*m + 4) := by
    change 12 * (s^m)^4 ≤ s^(4*m + 4)
    rw [mul_comm 4 m, pow_add, pow_mul, mul_comm 12]
    exact Nat.mul_le_mul_left _ ((by decide : 12 ≤ 2^4).trans (Nat.pow_le_pow_left hs _))
  have ha := h.coeffs M.a (by simp)
  have hbb := h.coeffs M.b (by simp)
  have hc := h.coeffs M.c (by simp)
  let a : NumberField.RingOfIntegers M.K := ⟨M.a, ha.1⟩
  let b : NumberField.RingOfIntegers M.K := ⟨M.b, hbb.1⟩
  let c : NumberField.RingOfIntegers M.K := ⟨M.c, hc.1⟩
  have hq : Module.finrank ℚ M.K ≤ U := h.degree.trans (by omega)
  obtain ⟨R, hr, hR, hK, hΔ⟩ := bad_primes a b c hu hq
    (h.discr.trans (Nat.pow_le_pow_right (by decide) hk))
    (conjugate ha.2 hk) (conjugate hbb.2 hk)
    (conjugate hc.2 hk)
    (fun e => h.separable (congrArg (algebraMap (NumberField.RingOfIntegers M.K) M.K) e))
  obtain ⟨L, hL, nL, ι, e, hd, hdif, he, hne, hbr⟩ :=
    field_data a b c ⟨x, hxy.1⟩ ⟨y, hxy.2.1⟩
      (NumberField.RingOfIntegers.coe_injective hxy.2.2) hr hK hΔ
  have hL' := hd.trans ((Nat.mul_le_mul_left 24 h.degree).trans hn)
  exact packet h hk ht hn hu hb x hxy.1 hx ι e hd
    (discr_bound L hr hR hL' hdif) he hne hbr

section Presentation

open Matrix Module

variable {L : Type} [Field L] [NumberField L] {U b : ℕ}

/-- The permutation expansion costs at most U² extra bits. -/
private theorem presentation_det {n : ℕ} (hn : n ≤ U)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i k, IsIntegral ℤ (A i k) ∧ ‖A i k‖ ≤ (2 : ℝ) ^ (5 * U ^ 3)) :
    IsIntegral ℤ A.det ∧ ‖A.det‖ ≤ (2 : ℝ) ^ (6 * U ^ 4) := by
  refine ⟨IsIntegral.det (fun i k => (ha i k).1), ?_⟩
  have hs (π : Equiv.Perm (Fin n)) :
      ‖Equiv.Perm.sign π • ∏ i, A (π i) i‖ ≤ ((2 : ℝ) ^ (5 * U ^ 3)) ^ n := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (A (π i) i)) (fun i _ => (ha (π i) i).2)
    rw [← norm_prod] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;>
      simpa [e, Units.smul_def] using h
  have hf : n.factorial ≤ 2 ^ (U ^ 2) := by
    refine (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans ?_)
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hn hn)
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun π _ => hs π)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (n.factorial : ℝ) ≤ 2 ^ (U ^ 2) by
    exact_mod_cast hf) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h : U ^ 2 ≤ U ^ 4 := by
    by_cases hu : U = 0
    · simp [hu]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith [Nat.mul_le_mul_left (5 * U ^ 3) hn]

/-- An integral rational with bounded complex image descends to a bounded integer. -/
private theorem presentation_int (q : ℚ) {N : ℕ}
    (hi : IsIntegral ℤ (q : ℂ)) (hb : ‖(q : ℂ)‖ ≤ (2 : ℝ) ^ N) :
    ∃ a : ℤ, (a : ℚ) = q ∧ a.natAbs ≤ 2 ^ N := by
  have hq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (a : ℚ) = q at ha
  refine ⟨a, ha, ?_⟩
  rw [← ha, Rat.cast_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] at hb
  exact_mod_cast hb

/-- Reduction of a signed fraction cannot increase either size, including at zero. -/
private theorem presentation_fraction {q : ℚ} {a d : ℤ} {N : ℕ}
    (hd : d ≠ 0) (he : (d : ℚ) * q = a)
    (ha : a.natAbs ≤ N) (hb : d.natAbs ≤ N) :
    q.num.natAbs ≤ N ∧ q.den ≤ N := by
  have eq : q = Rat.divInt a d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hd), mul_comm, he]
  rw [eq]
  constructor
  · by_cases h : a = 0
    · simp [h, Rat.divInt_eq_div]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hd) h).trans ha
  · simpa using (Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a d) hd).trans hb

/-- Multiply Cramer's numerator by the Vandermonde determinant to descend both
parts of the ratio using the power-basis discriminant. -/
private theorem presentation_cramer {n d : ℕ} (hn : n ≤ U) (hb : b ≤ U)
    (hd : 0 < d) (hdb : d ≤ 2 ^ b) (q Δ : ℚ) (hΔ : Δ ≠ 0)
    (V W : Matrix (Fin n) (Fin n) ℂ)
    (hv : ∀ i k, IsIntegral ℤ (V i k) ∧ ‖V i k‖ ≤ (2 : ℝ) ^ (5 * U ^ 3))
    (hw : ∀ i k, IsIntegral ℤ (W i k) ∧ ‖W i k‖ ≤ (2 : ℝ) ^ (5 * U ^ 3))
    (hs : (Δ : ℂ) = V.det ^ 2)
    (he : W.det = V.det * ((d : ℂ) * (q : ℂ))) :
    q.num.natAbs ≤ 2 ^ (13 * U ^ 4) ∧ q.den ≤ 2 ^ (13 * U ^ 4) := by
  obtain ⟨hi, hI⟩ := presentation_det hn V hv
  obtain ⟨hj, hJ⟩ := presentation_det hn W hw
  have hprod : ‖V.det‖ * ‖W.det‖ ≤ (2 : ℝ) ^ (13 * U ^ 4) := by
    refine (mul_le_mul hI hJ (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hden : ‖V.det‖ ^ 2 * ‖(d : ℂ)‖ ≤ (2 : ℝ) ^ (13 * U ^ 4) := by
    rw [Complex.norm_natCast]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hI 2)
      (show (d : ℝ) ≤ 2 ^ b by exact_mod_cast hdb) (by positivity) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := Nat.le_self_pow (by decide : 4 ≠ 0) U; omega)
  have heq : ((Δ * d * q : ℚ) : ℂ) = V.det * W.det := by
    push_cast
    rw [hs, he]
    ring
  obtain ⟨a, ha, ha'⟩ := presentation_int (Δ * d * q) (N := 13 * U ^ 4)
    (by rw [heq]; exact hi.mul hj) (by rw [heq, norm_mul]; exact hprod)
  obtain ⟨c, hc, hc'⟩ := presentation_int (Δ * d) (N := 13 * U ^ 4)
    (by push_cast; rw [hs]; exact (hi.pow 2).mul (isIntegral_natCast _))
    (by push_cast; rw [hs, norm_mul, norm_pow]; exact hden)
  have hc₀ : (c : ℚ) ≠ 0 := hc.symm ▸ mul_ne_zero hΔ (Nat.cast_ne_zero.mpr hd.ne')
  exact presentation_fraction (by exact_mod_cast hc₀ : c ≠ 0) (by rw [hc, ha]) ha' hc'

/-- Apply the same Vandermonde system to any element after clearing its denominator. -/
private theorem presentation_coordinates (pb : PowerBasis ℚ L) (hn : finrank ℚ L ≤ U)
    (hb : b ≤ U) (hi : IsIntegral ℤ pb.gen)
    (ht : ∀ σ : L →+* ℂ, ‖σ pb.gen‖ ≤ (2 : ℝ) ^ (5 * U ^ 2))
    {z : L} (hz : small b z) {N : ℕ} (hN : 13 * U ^ 4 ≤ N) :
    shortCoordinates N pb z := by
  classical
  obtain ⟨d, hd, hdb, hy, hyb⟩ := hz
  let c := pb.basis.equivFun z
  have hc : z = ∑ k, (c k : L) * pb.gen ^ k.val := by
    simpa [c, pb.basis_eq_pow, Algebra.smul_def] using (pb.basis.sum_equivFun z).symm
  refine ⟨c, fun k => ?_, hc⟩
  let e : Fin pb.dim ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  let V := vandermonde (fun i => e i pb.gen)
  let y := fun i => e i ((d : L) * z)
  let u := fun i => (d : ℂ) * (c i : ℂ)
  have hV : V *ᵥ u = y := by
    funext i
    simp only [mulVec, dotProduct, V, vandermonde_apply, u, y]
    rw [hc, map_mul, map_natCast, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_ratCast, map_pow]
    ring
  have he : (V.updateCol k y).det = V.det * ((d : ℂ) * (c k : ℂ)) := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, ← hV, mulVec_mulVec,
      adjugate_mul, smul_mulVec, one_mulVec]
    rfl
  have hs : ((Algebra.discr ℚ pb.basis : ℚ) : ℂ) = V.det ^ 2 := by
    change algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e,
      Algebra.embeddingsMatrixReindex_eq_vandermonde, det_transpose]
  rw [pb.finrank] at hn
  have hv (i j) : IsIntegral ℤ (V i j) ∧ ‖V i j‖ ≤ (2 : ℝ) ^ (5 * U ^ 3) := by
    rw [show V i j = e i pb.gen ^ j.val by simp [V]]
    refine ⟨(map_isIntegral_int (e i) hi).pow _, ?_⟩
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (ht (e i).toRingHom) j.val).trans ?_
    rw [← pow_mul, show 5 * U ^ 3 = 5 * U ^ 2 * U by ring]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (j.isLt.le.trans hn))
  have hw (i j) : IsIntegral ℤ (V.updateCol k y i j) ∧
      ‖V.updateCol k y i j‖ ≤ (2 : ℝ) ^ (5 * U ^ 3) := by
    rw [updateCol_apply]
    split
    · refine ⟨map_isIntegral_int (e i) hy, (hyb (e i).toRingHom).trans ?_⟩
      exact pow_le_pow_right₀ (by norm_num) (by have := Nat.le_self_pow (by decide : 3 ≠ 0) U; omega)
    exact hv i j
  obtain ⟨h₁, h₂⟩ := presentation_cramer hn hb hd hdb (c k) _
    (Algebra.discr_not_zero_of_basis ℚ pb.basis) V _ hv hw hs he
  exact ⟨h₁.trans (Nat.pow_le_pow_right (by decide) hN),
    h₂.trans (Nat.pow_le_pow_right (by decide) hN)⟩

/-- Bound the primitive polynomial over ℚ and transfer the bound coefficientwise to ℤ. -/
private theorem presentation_minpoly {θ : L} (hn : finrank ℚ L ≤ U)
    (hi : IsIntegral ℤ θ) (ht : ∀ σ : L →+* ℂ, ‖σ θ‖ ≤ (2 : ℝ) ^ (5 * U ^ 2))
    {N : ℕ} (hN : 13 * U ^ 4 ≤ N) (k : ℕ) :
    ((minpoly ℤ θ).coeff k).natAbs ≤ 2 ^ N := by
  have h := NumberField.Embeddings.coeff_bdd_of_norm_le ht k
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, Polynomial.coeff_map,
    algebraMap_int_eq, Int.coe_castRingHom, Int.norm_cast_rat,
    max_eq_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))] at h
  change |(((minpoly ℤ θ).coeff k : ℤ) : ℝ)| ≤ _ at h
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h
  have hc := Nat.choose_le_two_pow (finrank ℚ L) (finrank ℚ L / 2)
  suffices (↑((minpoly ℤ θ).coeff k).natAbs : ℝ) ≤ 2 ^ N by exact_mod_cast this
  refine h.trans ((mul_le_mul_of_nonneg_left
    (show (((finrank ℚ L).choose (finrank ℚ L / 2) : ℕ) : ℝ) ≤ 2 ^ finrank ℚ L by
      exact_mod_cast hc) (by positivity)).trans ?_)
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have hu := (finrank_pos (R := ℚ) (M := L)).trans_le hn
  have h₁ := Nat.pow_le_pow_right hu (by decide : 3 ≤ 4)
  have h₂ := Nat.le_self_pow (by decide : 4 ≠ 0) U
  nlinarith [Nat.mul_le_mul_left (5 * U ^ 2) hn]

/-- Avoid every coincidence hyperplane at once on the integer grid of side n²+1. -/
private theorem presentation_separate {n : ℕ} (a : Basis (Fin n) ℚ L)
    (hn : finrank ℚ L = n) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ n ^ 2) ∧
      Function.Injective (fun σ : L →ₐ[ℚ] ℂ => σ (∑ i, (c i : L) * a i)) := by
  classical
  let S := (Finset.univ : Finset ((L →ₐ[ℚ] ℂ) × (L →ₐ[ℚ] ℂ))).filter
    (fun p => p.1 ≠ p.2)
  let F := fun p : (L →ₐ[ℚ] ℂ) × (L →ₐ[ℚ] ℂ) =>
    ∑ i, C (p.1 (a i) - p.2 (a i)) * (X i : MvPolynomial (Fin n) ℂ)
  let P := ∏ p ∈ S, F p
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp h
    apply (Finset.mem_filter.mp hp).2
    apply AlgHom.toLinearMap_injective
    apply a.ext
    intro i
    have ht := congrArg (eval (fun j => if j = i then (1 : ℂ) else 0)) h
    simpa [F, map_sum, mul_ite, sub_eq_zero] using ht
  have hdeg : P.totalDegree ≤ n ^ 2 := by
    refine (totalDegree_finsetProd S F).trans ?_
    have hF (p) : (F p).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
    refine (Finset.sum_le_sum (fun p _ => hF p)).trans ?_
    simpa [AlgHom.card, hn, sq] using
      (Finset.card_filter_le Finset.univ (fun p : (L →ₐ[ℚ] ℂ) × (L →ₐ[ℚ] ℂ) => p.1 ≠ p.2))
  let T := (Finset.range (n ^ 2 + 1)).image (Nat.cast : ℕ → ℂ)
  have hT : T.card = n ^ 2 + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨x, hx, hxP⟩ : ∃ x : Fin n → ℂ, (∀ i, x i ∈ T) ∧ eval x P ≠ 0 := by
    by_contra! h
    exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ => T)
      (fun i => (degreeOf_le_totalDegree P i).trans_lt (by rw [hT]; omega)) h)
  choose c hc he using fun i => Finset.mem_image.mp (hx i)
  refine ⟨c, fun i => Nat.le_of_lt_succ (Finset.mem_range.mp (hc i)), ?_⟩
  intro σ τ h
  by_contra hne
  unfold P at hxP
  rw [map_prod] at hxP
  apply Finset.prod_ne_zero_iff.mp hxP (σ, τ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  change σ (∑ i, (c i : L) * a i) = τ (∑ i, (c i : L) * a i) at h
  simp only [map_sum, map_mul, map_natCast] at h
  simp only [F, map_sum, map_mul, eval_C, eval_X, ← he, sub_mul, Finset.sum_sub_distrib]
  simpa only [mul_comm] using sub_eq_zero.mpr h

/-- A short integral basis of the vector space supplies a common integral generator. -/
private theorem presentation_generator {n : ℕ} (a : Basis (Fin n) ℚ L)
    (hr : finrank ℚ L = n) (hn : n ≤ U) (hi : ∀ i, IsIntegral ℤ (a i))
    (ha : ∀ i (σ : L →+* ℂ), ‖σ (a i)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2)) :
    ∃ pb : PowerBasis ℚ L, IsIntegral ℤ pb.gen ∧
      ∀ σ : L →+* ℂ, ‖σ pb.gen‖ ≤ (2 : ℝ) ^ (5 * U ^ 2) := by
  obtain ⟨c, hc, hs⟩ := presentation_separate a hr
  let θ := ∑ i, (c i : L) * a i
  have hint : IsIntegral ℤ θ :=
    IsIntegral.sum _ (fun i _ => (isIntegral_natCast _).mul (hi i))
  have ht := (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
    (fun _ => IsAlgClosed.splits _) θ).mpr hs
  refine ⟨PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ θ) ht, ?_⟩
  rw [PowerBasis.ofAdjoinSimpleEqTop_gen]
  refine ⟨hint, fun σ => ?_⟩
  unfold θ
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h (i) : ‖σ ((c i : L) * a i)‖ ≤ (n : ℝ) ^ 2 * 2 ^ (2 * U ^ 2) := by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast hc i) (ha i σ) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ← pow_succ']
  have h₂ : (n : ℝ) ≤ 2 ^ U := by
    exact_mod_cast hn.trans Nat.lt_two_pow_self.le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 3)
    (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := Nat.le_self_pow (by decide : 2 ≠ 0) U; omega)

section Geometry

open MeasureTheory Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- A shortest lattice point off a proper subspace exists by finiteness in closed balls. -/
private theorem presentation_shortest (W : Submodule ℝ E) (hw : W ≠ ⊤) :
    ∃ x ∈ Λ, x ∉ W ∧ ∀ y ∈ Λ, y ∉ W → ‖x‖ ≤ ‖y‖ := by
  obtain ⟨w, hwΛ, hww⟩ : ∃ w ∈ Λ, w ∉ W := by
    by_contra! h
    apply hw
    exact top_unique ((IsZLattice.span_top (K := ℝ) (L := Λ)) ▸
      (show Submodule.span ℝ (Λ : Set E) ≤ W from Submodule.span_le.mpr h))
  have hfin : (closedBall (0 : E) ‖w‖ ∩ (Λ : Set E)).Finite :=
    finite_isBounded_inter_isClosed (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
      isBounded_closedBall (AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup))
  obtain ⟨x, ⟨⟨hx, hxΛ⟩, hxw⟩, hm⟩ := Set.exists_min_image
    ((closedBall (0 : E) ‖w‖ ∩ (Λ : Set E)) \ (W : Set E)) (norm : E → ℝ)
    hfin.sdiff ⟨w, ⟨by simp, hwΛ⟩, hww⟩
  refine ⟨x, hxΛ, hxw, fun y hy hyw => ?_⟩
  by_cases h : ‖y‖ ≤ ‖w‖
  · exact hm y ⟨⟨by simpa using h, hy⟩, hyw⟩
  exact le_trans (by simpa using hx : ‖x‖ ≤ ‖w‖) (le_of_not_ge h)

/-- Greedily extend independent prefixes, recording minimality outside each earlier span. -/
private theorem presentation_greedy (k : ℕ) (hk : k ≤ finrank ℝ E) :
    ∃ v : Fin k → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ Λ) ∧
      ∀ i, ∀ y ∈ Λ, y ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖y‖ := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨v, hi, hv, hm⟩ := ih (by omega)
    have hne : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro h
      have hd := finrank_span_eq_card hi
      rw [h, finrank_top, Fintype.card_fin] at hd
      omega
    obtain ⟨x, hx, hxv, hmin⟩ := presentation_shortest Λ _ hne
    let w : Fin (k + 1) → E := Fin.snoc v x
    have hw (i : Fin k) : w i.castSucc = v i := by simp [w]
    have hl : w (Fin.last k) = x := by simp [w]
    refine ⟨w, hi.finSnoc hxv, ?_, ?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => rwa [hl]
      | cast j => rw [hw]; exact hv j
    intro i y hy h
    cases i using Fin.lastCases with
    | last =>
      rw [hl]
      apply hmin y hy
      apply mt _ h
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j.castSucc, j.castSucc_lt_last, hw j⟩
    | cast i =>
      rw [hw]
      apply hm i y hy
      apply mt _ h
      apply Submodule.span_mono
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj, hw j⟩

variable {n : ℕ} {v : Fin n → E}

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- The greedy radii are exactly the successive minima for closed balls. -/
private theorem presentation_minima (hi : LinearIndependent ℝ v) (hv : ∀ i, v i ∈ Λ)
    (hm : ∀ i, ∀ y ∈ Λ, y ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖y‖) :
    Monotone (fun i => ‖v i‖) ∧ ∀ (i : Fin n) (r : ℝ), ‖v i‖ ≤ r ↔
      ∃ w : Fin (i.val + 1) → E, LinearIndependent ℝ w ∧
        ∀ j, w j ∈ Λ ∧ w j ∈ closedBall (0 : E) r := by
  have hmono : Monotone (fun i => ‖v i‖) := fun i j h =>
    hm i _ (hv j) (hi.notMem_span_image (not_lt.mpr h))
  refine ⟨hmono, fun i r => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨v ∘ Fin.castLE i.isLt, hi.comp _ (Fin.castLE_injective _), fun j => ⟨hv _, ?_⟩⟩
    rw [mem_closedBall, dist_zero_right]
    exact (hmono (show Fin.castLE i.isLt j ≤ i from Nat.le_of_lt_succ j.isLt)).trans h
  rintro ⟨w, hw, hw'⟩
  obtain ⟨j, hj⟩ : ∃ j, w j ∉ Submodule.span ℝ (v '' Set.Iio i) := by
    by_contra! h
    have hle : Submodule.span ℝ (Set.range w) ≤ Submodule.span ℝ (v '' Set.Iio i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact h j
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hw, Fintype.card_fin, ← Set.range_domRestrict] at hd
    have ht := hd.trans (finrank_range_le_card _)
    rw [Fintype.card_Iio, Fin.card_Iio] at ht
    omega
  exact (hm i _ (hw' j).1 hj).trans (by simpa using (hw' j).2)

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- Dilate Gram–Schmidt axes by the successive minima. The last nonzero coordinate
puts a hypothetical lattice point outside the prefix span but below its minimum. -/
private theorem presentation_ellipsoid (hr : finrank ℝ E = n)
    (hpos : ∀ i, 1 ≤ ‖v i‖) (hmono : Monotone (fun i => ‖v i‖))
    (hm : ∀ i, ∀ y ∈ Λ, y ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖y‖) :
    ∃ S : E →ₗ[ℝ] E, LinearMap.det S = ∏ i, ‖v i‖ ∧
      ∀ y ∈ Λ, y ∈ S '' ball (0 : E) 1 → y = 0 := by
  classical
  have hd : finrank ℝ E = Fintype.card (Fin n) := hr.trans (Fintype.card_fin _).symm
  let B := InnerProductSpace.gramSchmidtOrthonormalBasis hd v
  let S := Matrix.toLin B.toBasis B.toBasis (diagonal (fun i => ‖v i‖))
  have hc (u : E) (i : Fin n) : B.repr (S u) i = ‖v i‖ * B.repr u i := by
    have h := LinearMap.toMatrix_mulVec_repr B.toBasis B.toBasis S u
    unfold S at h
    rw [LinearMap.toMatrix_toLin, ← Basis.equivFun_apply, ← Basis.equivFun_apply,
      B.coe_toBasis_repr] at h
    exact (congrFun h.symm i).trans (mulVec_diagonal _ _ i)
  refine ⟨S, ?_, ?_⟩
  · unfold S
    rw [← LinearMap.det_toMatrix B.toBasis, LinearMap.toMatrix_toLin, det_diagonal]
  rintro _ hy ⟨u, hu, rfl⟩
  by_contra hne
  let I := Finset.univ.filter (fun i => B.repr u i ≠ 0)
  have hI : I.Nonempty := by
    by_contra h
    have hu₀ : u = 0 := by
      apply B.repr.injective
      ext i
      rw [map_zero]
      exact by_contra fun h' => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
    exact hne (by rw [hu₀, map_zero])
  let k := I.max' hI
  have hk : B.repr (S u) k ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (zero_lt_one.trans_le (hpos k)).ne'
      (Finset.mem_filter.mp (I.max'_mem hI)).2
  have hzero (z : E) (h : z ∈ Submodule.span ℝ (v '' Set.Iio k)) : B.repr z k = 0 := by
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd v hj
    | zero => simp
    | add x y _ _ hx hy' => simp [hx, hy']
    | smul a x _ hx => simp [hx]
  have hmin := hm k _ hy (fun h => hk (hzero _ h))
  have hsq : ‖S u‖ ^ 2 ≤ ‖v k‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← B.repr.norm_map (S u), ← B.repr.norm_map u, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hc, mul_pow]
    by_cases h : B.repr u i = 0
    · simp [h]
    have hik : i ≤ k := Finset.le_max' I i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmono hik) _)
      (sq_nonneg _)
  have hu' : ‖u‖ < 1 := by simpa using hu
  have hu₂ : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hmin 2))
    (hsq.trans_lt (mul_lt_of_lt_one_right (by nlinarith [hpos k]) hu₂))

variable [MeasurableSpace E] [BorelSpace E]

/-- Minkowski's first theorem applied to the open ellipsoid gives the upper
half of the second theorem for the Euclidean unit ball. -/
private theorem presentation_second (hr : finrank ℝ E = n)
    (hpos : ∀ i, 1 ≤ ‖v i‖) (hmono : Monotone (fun i => ‖v i‖))
    (hm : ∀ i, ∀ y ∈ Λ, y ∉ Submodule.span ℝ (v '' Set.Iio i) → ‖v i‖ ≤ ‖y‖) :
    (∏ i, ‖v i‖) * volume.real (ball (0 : E) 1) ≤
      ZLattice.covolume Λ volume * 2 ^ n := by
  obtain ⟨S, hdet, hs⟩ := presentation_ellipsoid Λ hr hpos hmono hm
  let a := Module.Free.chooseBasis ℤ Λ
  let : Countable Λ.toAddSubgroup := a.equivFun.injective.countable
  let F := ZSpan.fundamentalDomain (Basis.ofZLatticeBasis ℝ Λ a)
  have hf : IsAddFundamentalDomain Λ F volume := ZLattice.isAddFundamentalDomain a volume
  have hle : volume (S '' ball (0 : E) 1) ≤ volume F * 2 ^ finrank ℝ E := by
    by_contra! h
    have hsym : ∀ y ∈ S '' ball (0 : E) 1, -y ∈ S '' ball (0 : E) 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, by simpa using hx, map_neg S x⟩
    obtain ⟨x, hx, hmem⟩ :=
      exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
        (L := Λ.toAddSubgroup) hf hsym ((convex_ball (0 : E) 1).linear_image S) h
    exact hx (Subtype.ext (hs _ x.property hmem))
  have hF : volume F < ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  have ht := ENNReal.toReal_mono (by finiteness) hle
  rw [Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (Finset.prod_nonneg
    (fun i _ => norm_nonneg _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Finset.prod_nonneg (fun i _ => norm_nonneg _)), ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, hr] at ht
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hf]
  exact ht

/-- The open cube of side 2/√n fits inside the Euclidean open ball. -/
private theorem presentation_cube (B : OrthonormalBasis (Fin n) ℝ E) (hn : 0 < n) :
    (2 / Real.sqrt n) ^ n ≤ volume.real (ball (0 : E) 1) := by
  let a := (Real.sqrt n)⁻¹
  let T := Set.univ.pi (fun _ : Fin n => Set.Ioo (-a) a)
  have ha : 0 < a := by unfold a; positivity
  have hT : MeasurableSet T :=
    (measurableSet_pi (Set.countable_univ)).mpr (.inl (fun _ _ => measurableSet_Ioo))
  have hp := (PiLp.volume_preserving_ofLp (Fin n)).comp B.measurePreserving_repr
  have hsub : (WithLp.ofLp ∘ B.repr) ⁻¹' T ⊆ ball (0 : E) 1 := by
    intro x hx
    have h (i : Fin n) : (B.repr x i) ^ 2 < a ^ 2 := by
      have hi : B.repr x i ∈ Set.Ioo (-a) a := hx i (Set.mem_univ _)
      exact sq_lt_sq.mpr (by rw [abs_of_pos ha]; exact abs_lt.mpr hi)
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsq : ‖x‖ ^ 2 < 1 := by
      rw [← B.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)).trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show a ^ 2 = (n : ℝ)⁻¹ by unfold a; rw [inv_pow, Real.sq_sqrt (by positivity)],
        mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)]
    rw [mem_ball, dist_zero_right]
    nlinarith
  refine le_trans ?_ (measureReal_mono (μ := volume) hsub)
  rw [measureReal_def, hp.measure_preimage hT.nullMeasurableSet]
  have hab : (fun _ : Fin n => -a) ≤ fun _ => a := fun _ => by dsimp; linarith
  unfold T
  rw [Real.volume_pi_Ioo_toReal hab, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (by unfold a; rw [div_eq_mul_inv, sub_neg_eq_add, two_mul])

/-- Each greedy vector is bounded by the product of the minima, hence by n^(n/2)
times the covolume. -/
private theorem presentation_vectors (hr : finrank ℝ E = n) (hn : 0 < n)
    (hunit : ∀ y ∈ Λ, y ≠ 0 → 1 ≤ ‖y‖) :
    ∃ v : Fin n → E, LinearIndependent ℝ v ∧ ∀ i, v i ∈ Λ ∧
      ‖v i‖ ≤ (Real.sqrt n) ^ n * ZLattice.covolume Λ volume := by
  obtain ⟨v, hi, hv, hm⟩ := presentation_greedy Λ n hr.ge
  have hpos (i) := hunit _ (hv i) (hi.ne_zero i)
  have hmono := (presentation_minima Λ hi hv hm).1
  have hle := presentation_second Λ hr hpos hmono hm
  let B := InnerProductSpace.gramSchmidtOrthonormalBasis
    (hr.trans (Fintype.card_fin n).symm) v
  have hc := presentation_cube B hn
  have hp : (∏ i, ‖v i‖) * (2 / Real.sqrt n) ^ n ≤ ZLattice.covolume Λ volume * 2 ^ n :=
    (mul_le_mul_of_nonneg_left hc (Finset.prod_nonneg (fun i _ => norm_nonneg _))).trans hle
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hp
  refine ⟨v, hi, fun i => ⟨hv i, ?_⟩⟩
  have hs : ‖v i‖ ≤ ∏ j, ‖v j‖ := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.subset_univ ({i} : Finset (Fin n))) (fun j _ => norm_nonneg (v j))
        (fun j _ _ => hpos j)
  refine hs.trans ((mul_le_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp ?_)
  exact hp.trans_eq (by ring)

end Geometry

open NumberField NumberField.mixedEmbedding MeasureTheory
open scoped Classical

/-- Membership in the Euclidean integer lattice in terms of the mixed embedding. -/
private theorem presentation_lattice (v : euclidean.mixedSpace L) :
    v ∈ euclidean.integerLattice L ↔
      ∃ a : 𝓞 L, mixedEmbedding L (a : L) = euclidean.toMixed L v := by
  rfl

/-- Every conjugate is bounded by the Euclidean length, including both members
of each complex pair. -/
private theorem presentation_conjugates {v : euclidean.mixedSpace L} {a : L}
    (h : mixedEmbedding L a = euclidean.toMixed L v) :
    ∀ σ : L →+* ℂ, ‖σ a‖ ≤ ‖v‖ := by
  apply (InfinitePlace.le_iff_le _ _).mp
  intro w
  rw [← normAtPlace_apply, h]
  rcases w.isReal_or_isComplex with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    exact (PiLp.norm_apply_le v.fst ⟨w, hw⟩).trans (WithLp.norm_fst_le _ v)
  · rw [normAtPlace_apply_of_isComplex hw]
    exact (PiLp.norm_apply_le v.snd ⟨w, hw⟩).trans (WithLp.norm_snd_le _ v)

/-- Transport volume along the Euclidean coordinates and use the field discriminant. -/
private theorem presentation_covolume (hd : (NumberField.discr L).natAbs ≤ 2 ^ b) :
    ZLattice.covolume (euclidean.integerLattice L) volume ≤ (2 : ℝ) ^ b := by
  unfold euclidean.integerLattice
  rw [ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed L),
    mixedEmbedding.covolume_integerLattice]
  have hdisc : |((NumberField.discr L : ℤ) : ℝ)| ≤ 2 ^ b := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hd
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, hdisc.trans
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩)

/-- The discriminant estimate and the degree budget absorb the Euclidean factor. -/
private theorem presentation_radius {n : ℕ} (hn : n ≤ U) (hb : b ≤ U) :
    (Real.sqrt n) ^ n * (2 : ℝ) ^ b ≤ 2 ^ (2 * U ^ 2) := by
  have ht : Real.sqrt n ≤ (2 : ℝ) ^ U := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact (show (n : ℝ) ≤ 2 ^ U by exact_mod_cast hn.trans Nat.lt_two_pow_self.le).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht n)
    (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) U
  nlinarith [Nat.mul_le_mul_left U hn]

/-- Pull the greedy integer vectors back to a rational basis with a common
bound at every embedding. -/
private theorem presentation_basis (hn : finrank ℚ L ≤ U) (hb : b ≤ U)
    (hd : (NumberField.discr L).natAbs ≤ 2 ^ b) :
    ∃ a : Basis (Fin (finrank ℚ L)) ℚ L, (∀ i, IsIntegral ℤ (a i)) ∧
      ∀ i (σ : L →+* ℂ), ‖σ (a i)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2) := by
  have hunit : ∀ v ∈ euclidean.integerLattice L, v ≠ 0 → 1 ≤ ‖v‖ := by
    intro v hv hne
    obtain ⟨x, hx⟩ := (presentation_lattice v).mp hv
    have hx₀ : x ≠ 0 := by
      intro h
      apply hne
      apply (euclidean.toMixed L).injective
      rw [← hx, h, map_zero]
      simp
    obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hx₀
    exact hσ.trans (presentation_conjugates hx σ)
  obtain ⟨v, hi, hv⟩ := presentation_vectors (euclidean.integerLattice L)
    (euclidean.finrank L) (finrank_pos (R := ℚ) (M := L)) hunit
  choose x hx using fun i => (presentation_lattice _).mp (hv i).1
  let a := fun i => (x i : L)
  let ι : L →ₗ[ℚ] euclidean.mixedSpace L :=
    ((euclidean.toMixed L).symm.toLinearEquiv.toLinearMap.restrictScalars ℚ).comp
      (mixedEmbedding L).toRatAlgHom.toLinearMap
  have he : ι ∘ a = v := by
    funext i
    change (euclidean.toMixed L).symm (mixedEmbedding L (x i : L)) = v i
    rw [hx, ContinuousLinearEquiv.symm_apply_apply]
  have ha : LinearIndependent ℚ a := by
    apply LinearIndependent.of_comp ι
    rw [he]
    exact hi.restrict_scalars (by
      intro p q h
      simpa [Algebra.smul_def] using h)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' a ha (Fintype.card_fin _), ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨fun i => (x i).property, fun i σ => ?_⟩
  exact (presentation_conjugates (hx i) σ).trans ((hv i).2.trans
    ((mul_le_mul_of_nonneg_left (presentation_covolume hd) (by positivity)).trans
      (presentation_radius hn hb)))

end Presentation

/-- §10.4, p. 40. Minkowski's second theorem, a separating primitive
element and the Vandermonde system supply the polynomial-size description. -/
theorem shortPresentation (j : ℕ) :
    ∃ r : ℕ, ∀ f D x, Lift f (budget f j) D x → Presented f (budget f r) D := by
  let m := max j 6
  refine ⟨4 * m + 4, fun f D x h => ?_⟩
  let t := denseSize f + 2
  let U := t ^ m
  have ht : 2 ≤ t := Nat.le_add_left _ _
  have hb : budget f j ≤ U :=
    Nat.pow_le_pow_right (by omega : 0 < t) (le_max_left _ _)
  have hn : Module.finrank ℚ D.L ≤ U := by
    have hs := (Elimination.denseBounds f).1
    have hdt : f.totalDegree ≤ t := by unfold t; omega
    have h24 : 24 ≤ t ^ 5 :=
      (by decide : 24 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left ht _)
    refine h.degree.trans ((Nat.mul_le_mul h24 hdt).trans ?_)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (le_max_right j 6)
  have hN : 13 * U ^ 4 ≤ budget f (4 * m + 4) := by
    change 13 * (t ^ m) ^ 4 ≤ t ^ (4 * m + 4)
    rw [mul_comm 4 m, pow_add, pow_mul, mul_comm 13]
    exact Nat.mul_le_mul_left _ ((by decide : 13 ≤ 2 ^ 4).trans (Nat.pow_le_pow_left ht _))
  obtain ⟨a, ha, hab⟩ := presentation_basis hn hb h.discr
  obtain ⟨pb, hi, hpb⟩ := presentation_generator a rfl hn ha hab
  refine ⟨h.degree, pb, hi, presentation_minpoly hn hi hpb hN, ?_, ?_⟩
  · intro H hH
    obtain ⟨hdeg, hc⟩ := h.forms H hH
    exact ⟨hdeg, fun i => presentation_coordinates pb hn hb hi hpb (hc i) hN⟩
  · exact fun i => presentation_coordinates pb hn hb hi hpb (h.roots i).2 hN

def coordinate (D : Packet) (b : ℕ) (x : D.L) : Prop :=
  (∃ i, x = D.e i) ∨ ∃ α, SmallNorm D b α ∧
    x = D.e 0 + (α + (D.e 1 - D.e 0) / α) ^ 2 / 4

/-- Equation (10.3) turns the two square roots into one small-norm candidate. -/
theorem liftCoordinate {f b D x} (h : Lift f b D x) : coordinate D b x := by
  rcases h.branch with hr | ⟨u, v, hu, hv, hb⟩
  · exact .inl hr
  have h₀ := (h.roots 0).1
  have h₁ := (h.roots 1).1
  exact .inr ⟨u - v, ⟨cubic_difference_ne_zero hu hv h.distinct,
    (cubic_root_integral h.integral h₀ hu).sub (cubic_root_integral h.integral h₁ hv),
    (cubic_log_norm_le_of_integral h.integral h₀ h₁ hu hv h.distinct).trans h.rootNorm, hb⟩,
    cubic_recover_x hu hv h.distinct⟩

/-- Require a proper intersection for each tested coordinate. This also
prevents spurious packets from generating a positive-dimensional fibre. -/
def fibre (f : Equation) (D : Packet) (x : D.L) : Set Point :=
  {P | let G := D.A - C x * D.B
       IsRelPrime (MvPolynomial.map (Int.castRingHom D.L) f) G ∧
       eval P f = 0 ∧ eval (fun i => (P i : D.L)) G = 0}

/-- Projecting the coefficients of a quotient along a linear retraction descends divisibility. -/
private theorem dvd_of_map_dvd_map_field {K L : Type} [Field K] [Field L] (u : K →+* L)
    {p q : MvPolynomial (Fin 2) K} (h : MvPolynomial.map u p ∣ MvPolynomial.map u q) :
    p ∣ q := by
  let _ := u.toAlgebra
  obtain ⟨r, hr⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr u.injective)
  obtain ⟨t, ht⟩ := h
  refine ⟨AddMonoidAlgebra.map r.toAddMonoidHom t, ?_⟩
  apply MvPolynomial.ext
  intro m
  calc
    q.coeff m = r ((MvPolynomial.map u q).coeff m) := by
      rw [coeff_map]
      exact (LinearMap.congr_fun hr _).symm
    _ = _ := by
      rw [ht, coeff_mul, map_sum, coeff_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map, coeff_addMonoidAlgebraMap]
      exact r.map_algebraMap_mul _ _

/-- An absolutely irreducible equation stays irreducible over each number field. -/
private theorem irreducible_over_numberField {f : Equation} (ha : AbsolutelyIrreducible f)
    (L : Type) [Field L] [NumberField L] :
    Irreducible (MvPolynomial.map (Int.castRingHom L) f) := by
  let u := (IsAlgClosed.lift (R := ℚ) (S := L) (M := Qbar)).toRingHom
  have : IsLocalHom (MvPolynomial.map (σ := Fin 2) u) := by
    constructor
    intro p hp
    apply isUnit_iff_dvd_one.mpr
    apply dvd_of_map_dvd_map_field u
    rw [map_one]
    exact isUnit_iff_dvd_one.mp hp
  apply Irreducible.of_map (f := MvPolynomial.map u)
  rw [MvPolynomial.map_map,
    RingHom.ext_int (u.comp (Int.castRingHom L)) (Int.castRingHom Qbar)]
  exact ha

/-- §10.4, p. 42. Transport a genuine preimage into a proper fibre over L. -/
theorem trueFibre {f : Equation} {M : Model} {b : ℕ} (ha : AbsolutelyIrreducible f)
    (hm : Good f b M) {P : Point} (hp : eval P f = 0)
    (hB : eval (fun i => (P i : M.K)) M.B ≠ 0)
    {D : Packet} (ι : M.K →+* D.L)
    (hA : D.A = MvPolynomial.map ι M.A) (hD : D.B = MvPolynomial.map ι M.B) :
    P ∈ fibre f D (ι (M.value P)) := by
  let H := M.A - C (M.value P) * M.B
  have hH : eval (fun i => (P i : M.K)) H = 0 := by
    dsimp only [H, Model.value]
    rw [map_sub, map_mul, eval_C, div_mul_cancel₀ _ hB, sub_self]
  have hG : D.A - C (ι (M.value P)) * D.B = MvPolynomial.map ι H := by
    dsimp only [H]
    rw [hA, hD, map_sub, map_mul, map_C]
  simp only [fibre, Set.mem_ofPred_eq, hG]
  refine ⟨(irreducible_over_numberField ha D.L).isRelPrime_iff_not_dvd.mpr ?_, hp, ?_⟩
  · intro hd
    apply hm.nonconstant (M.value P)
    apply dvd_of_map_dvd_map_field ι
    rw [MvPolynomial.map_map,
      RingHom.ext_int (ι.comp (Int.castRingHom M.K)) (Int.castRingHom D.L)]
    exact hd
  · have he := congrArg ι hH
    rw [MvPolynomial.map_eval, map_zero] at he
    simpa only [Function.comp_def, map_intCast] using he

/-- Two independent polynomial exponents govern the description and norm tests. -/
def points (r j : ℕ) (f : Equation) : Set Point :=
  {P | ∃ (D : Packet), Presented f (budget f r) D ∧
    ∃ x, coordinate D (budget f j) x ∧ P ∈ fibre f D x}

/-- Quantitative set bound. The separate finiteness clause is necessary
since ncard alone would give a vacuous bound on infinite sets. -/
def bounded {α : Type} (s : Set α) (N : ℕ) : Prop := s.Finite ∧ s.ncard ≤ N

def NormBudget (r j : ℕ) : Prop :=
  ∃ l : ℕ, ∀ f D, Presented f (budget f r) D →
    bounded {α | SmallNorm D (budget f j) α} (2 ^ budget f l)

section NormSearch

open NumberField NumberField.InfinitePlace Module Matrix
open scoped Classical

variable {L : Type} [Field L] [NumberField L] {U b n : ℕ}

omit [NumberField L] in
/-- Cauchy's bound applied to the supplied monic polynomial at every embedding. -/
private theorem normSearch_root {θ : L} (hi : IsIntegral ℤ θ)
    (hc : ∀ i, ((minpoly ℤ θ).coeff i).natAbs ≤ 2 ^ b) (σ : L →+* ℂ) :
    ‖σ θ‖ ≤ (2 : ℝ) ^ (b + 1) := by
  let ι := σ.comp (algebraMap ℤ L)
  let p := (minpoly ℤ θ).map ι
  have hm : p.Monic := (minpoly.monic hi).map ι
  have hr : p.IsRoot (σ θ) := by
    have he := congrArg σ (minpoly.aeval ℤ θ)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at he
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact he
  have hb : p.cauchyBound ≤ (2 : NNReal) ^ b + 1 := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    apply Finset.sup_le
    intro i _
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, NNReal.coe_pow, show p = _ from rfl, Polynomial.coeff_map,
      show ι = Int.castRingHom ℂ from RingHom.ext_int _ _, Int.coe_castRingHom,
      Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hc i
  have he := NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hm.ne_zero).le.trans hb)
  rw [coe_nnnorm, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_one] at he
  norm_num at he
  rw [pow_succ, mul_two]
  exact he.trans (add_le_add_right (one_le_pow₀ (by norm_num)) _)

/-- The determinant here is the discriminant of the power basis, with its sign. -/
private theorem normSearch_discr (pb : PowerBasis ℚ L) (hn : pb.dim ≤ U)
    (hi : IsIntegral ℤ pb.gen) (hb : b ≤ U)
    (hc : ∀ i, ((minpoly ℤ pb.gen).coeff i).natAbs ≤ 2 ^ b) :
    ∃ d : ℤ, (d : ℚ) = Algebra.discr ℚ pb.basis ∧
      0 < d.natAbs ∧ d.natAbs ≤ 2 ^ (12 * U ^ 4) ∧
      ∀ (σ : L →+* ℂ) (i : Fin pb.dim), ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2) := by
  have hu : 0 < U := (pb.finrank ▸ finrank_pos (R := ℚ) (M := L) : 0 < pb.dim).trans_le hn
  have h (σ : L →+* ℂ) (i : Fin pb.dim) :
      ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2) := by
    rw [map_pow, norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (normSearch_root hi hc σ) i.val).trans ?_
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    exact (Nat.mul_le_mul (show b + 1 ≤ 2 * U by omega) (i.isLt.le.trans hn)).trans_eq (by ring)
  let e : Fin pb.dim ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  let V := vandermonde (fun i => e i pb.gen)
  have hs : ((Algebra.discr ℚ pb.basis : ℚ) : ℂ) = V.det ^ 2 := by
    change algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e,
      Algebra.embeddingsMatrixReindex_eq_vandermonde, det_transpose]
  have hv (i j) : IsIntegral ℤ (V i j) ∧ ‖V i j‖ ≤ (2 : ℝ) ^ (5 * U ^ 3) := by
    rw [show V i j = (e i).toRingHom (pb.gen ^ j.val) by simp [V]]
    exact ⟨map_isIntegral_int _ (hi.pow _), (h _ _).trans
      (pow_le_pow_right₀ (by norm_num) (by
        have := Nat.pow_le_pow_right hu (by decide : 2 ≤ 3)
        omega))⟩
  obtain ⟨hint, hbound⟩ := presentation_det hn V hv
  obtain ⟨d, hd, hd'⟩ := presentation_int (Algebra.discr ℚ pb.basis) (N := 12 * U ^ 4)
    (by rw [hs]; exact hint.pow _) (by
      rw [hs, norm_pow, show 12 * U ^ 4 = 6 * U ^ 4 * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) hbound _)
  refine ⟨d, hd, Int.natAbs_pos.mpr ?_, hd', h⟩
  intro hz
  exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hd, hz, Int.cast_zero])

/-- The trace pairing clears every integral element into the power order. -/
private theorem normSearch_trace (pb : PowerBasis ℚ L) (hi : IsIntegral ℤ pb.gen)
    {d : ℤ} (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) {x : L} (hx : IsIntegral ℤ x) :
    (d.natAbs : L) * x ∈ Algebra.adjoin ℤ ({pb.gen} : Set L) := by
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) hi hx
  rw [← hd, Algebra.smul_def, eq_ratCast, Rat.cast_intCast] at h
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 d with he | he
  · rwa [abs_of_nonneg he]
  rw [abs_of_nonpos he, Int.cast_neg, neg_mul]
  exact Subalgebra.neg_mem _ h

/-- Integer coordinates for the whole trace lattice, including uniqueness. -/
private theorem normSearch_coords (pb : PowerBasis ℚ L) (hi : IsIntegral ℤ pb.gen)
    (M : ℕ) (x : L) :
    (M : L) * x ∈ Algebra.adjoin ℤ ({pb.gen} : Set L) ↔
      ∃! c : Fin pb.dim → ℤ, ∑ i, c i • pb.gen ^ i.val = (M : L) * x := by
  constructor
  · intro hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    have h := hi.mem_span_pow ⟨p, hp.symm⟩
    have hd := pb.natDegree_minpoly
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int] at hd
    rw [hd] at h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
    refine ⟨c, hc, fun d hd' => ?_⟩
    have hz : ∑ i, ((d i : ℚ) - c i) • pb.basis i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, pb.basis_eq_pow, Int.cast_smul_eq_zsmul,
        hc, hd', sub_self]
    funext i
    exact_mod_cast sub_eq_zero.mp (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ hz i)
  rintro ⟨c, hc, _⟩
  rw [← hc]
  exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.zsmul_mem _ (Subalgebra.pow_mem _
    (Algebra.subset_adjoin (Set.mem_singleton _)) _) _)

/-- An integral nonzero element has positive integral absolute norm. -/
private theorem normSearch_one {x : L} (hx : x ≠ 0) (hi : IsIntegral ℤ x) :
    1 ≤ |(Algebra.norm ℚ x : ℝ)| := by
  let y : 𝓞 L := ⟨x, hi⟩
  have h : (Algebra.norm ℤ y : ℚ) = Algebra.norm ℚ x := Algebra.coe_norm_int y
  have hn : Algebra.norm ℤ y ≠ 0 := by
    intro hz
    exact Algebra.norm_ne_zero_iff.mpr hx (by rw [← h, hz, Int.cast_zero])
  rw [← h, Rat.cast_intCast]
  exact_mod_cast Int.one_le_abs hn

/-- Remove the logarithm without losing the equality case in the exact test. -/
private theorem normSearch_log {x : L} (hx : x ≠ 0) (hi : IsIntegral ℤ x) :
    Real.log |(Algebra.norm ℚ x : ℝ)| ≤ Real.log ((2 : ℝ) ^ b) ↔
      |(Algebra.norm ℚ x : ℝ)| ≤ 2 ^ b :=
  Real.log_le_log_iff (zero_lt_one.trans_le (normSearch_one hx hi)) (by positivity)

/-- Combine the signed exponents with the multiplicities of the places. -/
private theorem normSearch_prod (t : InfinitePlace L → ℤ) :
    ∏ w, ((2 : ℝ) ^ t w) ^ w.mult = 2 ^ (∑ w, t w * w.mult) := by
  generalize (Finset.univ : Finset (InfinitePlace L)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw, ih, zpow_add₀ (by norm_num),
      _root_.zpow_mul, zpow_natCast]

/-- Identify the integer scale used in the search with the ceiling of log base two. -/
private theorem normSearch_clog {x : ℝ} (hx : 0 < x) :
    Int.clog 2 x = ⌈Real.logb 2 x⌉ ∧ (2 : ℝ) ^ (Int.clog 2 x - 1) < x ∧
      x ≤ (2 : ℝ) ^ Int.clog 2 x := by
  exact ⟨by simpa using (Real.ceil_logb_natCast (b := 2) hx.le).symm,
    by simpa using Int.zpow_pred_clog_lt_self (by decide : 1 < 2) hx,
    by simpa using Int.self_le_zpow_clog (by decide : 1 < 2) x⟩

/-- The norm and house control even the smallest conjugate, hence negative scales. -/
private theorem normSearch_scales {D : Packet} {x : D.L} (h : SmallNorm D b x) :
    ∃ t : InfinitePlace D.L → ℤ,
      (∀ w, |t w| ≤ ((finrank ℚ D.L * 2 ^ b : ℕ) : ℤ)) ∧
      (∑ w, t w * w.mult) ≤ (finrank ℚ D.L : ℤ) + b ∧
      ∀ w, (2 : ℝ) ^ (-t w) * w x ≤ 1 := by
  let E : ℕ := 2 ^ b
  let n := finrank ℚ D.L
  let t := fun w : InfinitePlace D.L => Int.clog 2 (w x)
  have hn : 0 < n := finrank_pos
  have hp (w : InfinitePlace D.L) : 0 < w x := by
    rw [← w.norm_embedding_eq]
    exact norm_pos_iff.mpr ((map_ne_zero w.embedding).mpr h.1)
  have hh : house x ≤ (2 : ℝ) ^ E := by
    rw [house_eq_sup']
    apply le_trans (b := (((2 : NNReal) ^ E : NNReal) : ℝ))
    · exact NNReal.coe_le_coe.mpr (Finset.sup'_le _ _ fun σ _ =>
        NNReal.coe_le_coe.mp (by simpa [E] using h.2.2.2 σ))
    simp
  have hl (w : InfinitePlace D.L) : (2 : ℝ) ^ (-((n * E : ℕ) : ℤ)) ≤ w x := by
    rw [_root_.zpow_neg, zpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hw := norm_norm_le_norm_mul_house_pow x w.embedding
    rw [← Rat.norm_cast_real, Real.norm_eq_abs, w.norm_embedding_eq] at hw
    refine (normSearch_one h.1 h.2.1).trans (hw.trans (mul_le_mul_of_nonneg_left ?_ (hp w).le))
    rw [Nat.mul_comm n E, pow_mul]
    exact (pow_le_pow_left₀ (by rw [house_eq_sup']; positivity) hh _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (Nat.sub_le n 1))
  have hu (w : InfinitePlace D.L) : w x ≤ (2 : ℝ) ^ t w := by
    simpa [t] using Int.self_le_zpow_clog (by decide : 1 < 2) (w x)
  refine ⟨t, fun w => abs_le.mpr ⟨?_, ?_⟩, ?_, fun w => ?_⟩
  · have e := Int.clog_mono_right (b := 2) (by positivity) (hl w)
    have he := Int.clog_zpow (R := ℝ) (by decide : 1 < 2) (-((n * E : ℕ) : ℤ))
    rw [Nat.cast_ofNat] at he
    rw [he] at e
    exact e
  · have e := (InfinitePlace.le_iff_le _ _).mpr h.2.2.2 w
    apply (Int.le_zpow_iff_clog_le (by decide : 1 < 2) (hp w)).mp
    rw [zpow_natCast]
    norm_num
    exact e.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hn))
  · have he : (2 : ℝ) ^ (∑ w, (t w - 1) * w.mult) ≤ 2 ^ b := by
      rw [← normSearch_prod (fun w => t w - 1)]
      refine le_trans (b := ∏ w : InfinitePlace D.L, w x ^ w.mult) ?_ ?_
      · exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
          pow_le_pow_left₀ (by positivity)
            (by simpa [t] using (Int.zpow_pred_clog_lt_self (by decide : 1 < 2) (hp w)).le) _
      rw [prod_eq_abs_norm, Rat.cast_abs]
      exact (normSearch_log h.1 h.2.1).mp h.2.2.1
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_mult_eq] at he
    rw [← zpow_natCast (2 : ℝ) b, zpow_le_zpow_iff_right₀ (by norm_num)] at he
    omega
  · rw [_root_.zpow_neg, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hu w

/-- A common bound on scaled coordinates gives a lower bound on the nth power
of the length by the norm of the cleared lattice point. -/
private theorem normSearch_separation {M : ℕ} (hm : 0 < M) (hM : M ≤ 2 ^ (12 * U ^ 4))
    (hn : finrank ℚ L ≤ U) (hb : b ≤ U) {t : InfinitePlace L → ℤ}
    (ht : (∑ w, t w * w.mult) ≤ (finrank ℚ L : ℤ) + b)
    {x : L} (hx : x ≠ 0) (hi : IsIntegral ℤ ((M : L) * x))
    {R : ℝ} (hr : 0 ≤ R) (hw : ∀ w, (2 : ℝ) ^ (-t w) * w x ≤ R) :
    1 ≤ (2 : ℝ) ^ (20 * U ^ 5) * R := by
  let n := finrank ℚ L
  have hn' : 0 < n := finrank_pos
  have hu : 0 < U := hn'.trans_le hn
  have hc := normSearch_one (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hx) hi
  rw [map_mul, Algebra.norm_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (M : ℝ) ^ n), ← Rat.cast_abs, ← prod_eq_abs_norm] at hc
  have hp : ∏ w : InfinitePlace L, w x ^ w.mult ≤ (2 : ℝ) ^ (n + b) * R ^ n := by
    calc
      _ ≤ ∏ w : InfinitePlace L, ((2 : ℝ) ^ t w * R) ^ w.mult := by
        apply Finset.prod_le_prod₀
        · intro i _
          rw [← i.norm_embedding_eq]
          positivity
        intro w _
        apply pow_le_pow_left₀ (by rw [← w.norm_embedding_eq]; positivity)
        rw [← inv_mul_le_iff₀ (by positivity), ← _root_.zpow_neg]
        exact hw w
      _ ≤ _ := by
        simp only [mul_pow, Finset.prod_mul_distrib, normSearch_prod, Finset.prod_pow_eq_pow_sum,
          sum_mult_eq]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← zpow_natCast (2 : ℝ) (n+b), zpow_le_zpow_iff_right₀ (by norm_num), Nat.cast_add]
        exact ht
  by_cases h : 1 ≤ R
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) h
  refine hc.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul _ (pow_le_of_le_one hr (le_of_not_ge h) hn'.ne') (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (M : ℝ) ≤ 2 ^ (12 * U ^ 4) by exact_mod_cast hM) n) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h₁ : U ≤ U ^ 5 := Nat.le_self_pow (by decide) U
  have h₂ : 12 * U ^ 4 * n ≤ 12 * U ^ 5 :=
    (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
  unfold n at *
  omega

section MixedRows

open NumberField.mixedEmbedding

/-- Both real coordinates of a complex place use the same exponent. -/
private def normSearch_place : index L → InfinitePlace L
  | .inl w => w.val
  | .inr (w, _) => w.val

/-- Real coordinate of the mixed embedding in the standard basis. -/
private def normSearch_entry (x : L) (i : index L) : ℝ :=
  (mixedEmbedding.stdBasis L).repr (mixedEmbedding L x) i

/-- The standard real coordinates are bounded by the corresponding conjugate. -/
private theorem normSearch_entry_le (x : L) (i : index L) :
    |normSearch_entry x i| ≤ normSearch_place i x := by
  rcases i with w | ⟨w, j⟩
  · change |(mixedEmbedding L x).1 w| ≤ w.val x
    rw [mixedEmbedding_apply_isReal, ← Real.norm_eq_abs, norm_embedding_of_isReal]
  rw [show normSearch_place (.inr (w, j)) = w.val from rfl, ← norm_embedding_eq]
  fin_cases j
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

/-- Sum of squares in real coordinates counts each complex modulus once. -/
private theorem normSearch_length (x : L) (t : InfinitePlace L → ℤ)
    (e : Fin n ≃ index L) :
    ∑ i, ((2 : ℝ) ^ (-t (normSearch_place (e i))) * normSearch_entry x (e i)) ^ 2 =
      ∑ w, ((2 : ℝ) ^ (-t w) * w x) ^ 2 := by
  rw [e.sum_comp (fun i => ((2 : ℝ) ^ (-t (normSearch_place i)) * normSearch_entry x i) ^ 2),
    Fintype.sum_sum_type, Fintype.sum_prod_type, sum_eq_sum_add_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro w _
    change ((2 : ℝ) ^ (-t w.val) * (mixedEmbedding L x).1 w) ^ 2 = _
    rw [mixedEmbedding_apply_isReal, mul_pow, ← sq_abs (embedding_of_isReal w.property x), ← Real.norm_eq_abs,
      norm_embedding_of_isReal, mul_pow]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fin.sum_univ_two]
  change ((2 : ℝ) ^ (-t w.val) * (w.val.embedding x).re) ^ 2 +
    ((2 : ℝ) ^ (-t w.val) * (w.val.embedding x).im) ^ 2 =
    ((2 : ℝ) ^ (-t w.val) * w.val x) ^ 2
  rw [mul_pow, mul_pow, mul_pow, ← norm_embedding_eq, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Change from the full Vandermonde system to the real mixed rows. -/
private theorem normSearch_det (pb : PowerBasis ℚ L) {d : ℤ}
    (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) (e : Fin pb.dim ≃ index L) :
    |(Matrix.of fun i j : Fin pb.dim => normSearch_entry (pb.gen ^ j.val) (e i)).det| =
      (2⁻¹ : ℝ) ^ nrComplexPlaces L * Real.sqrt d.natAbs := by
  let a := (e.trans (indexEquiv L)).trans (RingHom.equivRatAlgHom L ℂ)
  let A := vandermonde fun i => a i pb.gen
  let B := Matrix.of fun i j : Fin pb.dim => normSearch_entry (pb.gen ^ j.val) (e i)
  have ha : ((d : ℤ) : ℂ) = A.det ^ 2 := by
    rw [← Rat.cast_intCast, hd]
    change algebraMap ℚ ℂ _ = _
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis a,
      Algebra.embeddingsMatrixReindex_eq_vandermonde, det_transpose]
  have hnorm : Real.sqrt d.natAbs = ‖A.det‖ := by
    rw [← Real.sqrt_sq (norm_nonneg A.det), ← norm_pow, ← ha, Complex.norm_intCast,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hmat : Complex.ofRealHom.mapMatrix B =
      reindex e.symm e.symm (matrixToStdBasis L) * A := by
    ext i j : 1
    have h := stdBasis_repr_eq_matrixToStdBasis_mul L
      (canonicalEmbedding L (pb.gen ^ j.val)) (by intro φ; rfl) (e i)
    rw [commMap_canonical_eq_mixed, mulVec, dotProduct,
      ← e.sum_comp (fun k => matrixToStdBasis L (e i) k *
        (canonicalEmbedding L (pb.gen ^ j.val) ∘ indexEquiv L) k)] at h
    change (normSearch_entry (pb.gen ^ j.val) (e i) : ℂ) = _
    rw [show (normSearch_entry (pb.gen ^ j.val) (e i) : ℂ) = _ from h, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [show A k j = a k pb.gen ^ j.val by simp [A], ← map_pow]
    rfl
  change |B.det| = _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, show (B.det : ℂ) = Complex.ofRealHom B.det from rfl,
    RingHom.map_det, hmat, det_mul, det_reindex_self, det_matrixToStdBasis, norm_mul,
    norm_pow, norm_mul, norm_inv, Complex.norm_I, Complex.norm_ofNat, mul_one, hnorm]

/-- The power order divided by M has real matrix V, with exact determinant
and an action formula for every integer column, before and after scaling. -/
private theorem normSearch_matrix (pb : PowerBasis ℚ L) {d : ℤ}
    (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) (hm : 0 < d.natAbs)
    (hc : ∀ (σ : L →+* ℂ) (i : Fin pb.dim), ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2)) :
    ∃ (V : Matrix (Fin pb.dim) (Fin pb.dim) ℝ) (w : Fin pb.dim → InfinitePlace L),
      |V.det| = (2⁻¹ : ℝ) ^ nrComplexPlaces L * Real.sqrt d.natAbs / (d.natAbs : ℝ) ^ pb.dim ∧
      (∀ i j, |V i j| ≤ (2 : ℝ) ^ (2 * U ^ 2)) ∧
      ∀ (x : L) (c : Fin pb.dim → ℤ), ∑ i, c i • pb.gen ^ i.val = (d.natAbs : L) * x →
        ∀ t : InfinitePlace L → ℤ,
        ∑ i, ((2 : ℝ) ^ (-t (w i)) * (V *ᵥ (fun j => (c j : ℝ))) i) ^ 2 =
          ∑ u, ((2 : ℝ) ^ (-t u) * u x) ^ 2 := by
  let e : Fin pb.dim ≃ index L := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_congr (indexEquiv L), Embeddings.card, pb.finrank])
  let A := Matrix.of fun i j : Fin pb.dim => normSearch_entry (pb.gen ^ j.val) (e i)
  let V := (d.natAbs : ℝ)⁻¹ • A
  refine ⟨V, fun i => normSearch_place (e i), ?_, ?_, ?_⟩
  · unfold V A
    rw [det_smul, abs_mul, normSearch_det pb hd, Fintype.card_fin, abs_of_nonneg (by positivity),
      inv_pow, mul_comm, div_eq_mul_inv]
  · intro i j
    change |(d.natAbs : ℝ)⁻¹ * normSearch_entry (pb.gen ^ j.val) (e i)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d.natAbs : ℝ)⁻¹)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast hm : (1 : ℝ) ≤ d.natAbs))).trans ((normSearch_entry_le _ _).trans ?_)
    rw [← norm_embedding_eq]
    exact hc _ _
  intro x c hx t
  have he (i) : (V *ᵥ fun j => (c j : ℝ)) i = normSearch_entry x (e i) := by
    rw [show V = _ from rfl, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      inv_mul_eq_div, div_eq_iff (by positivity)]
    rw [← nsmul_eq_mul] at hx
    have heq := congrArg (fun z : L => (mixedEmbedding.stdBasis L).repr (mixedEmbedding L z) (e i)) hx
    simp only [map_sum, map_zsmul, map_nsmul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply] at heq
    simp only [zsmul_eq_mul, nsmul_eq_mul] at heq
    rw [mulVec, dotProduct]
    simpa only [A, Matrix.of_apply, normSearch_entry, mul_comm] using heq
  simp_rw [he]
  exact normSearch_length x t e

end MixedRows

/-- There are at most n places, even before attaching multiplicities. -/
private theorem normSearch_places : Fintype.card (InfinitePlace L) ≤ finrank ℚ L := by
  rw [← sum_mult_eq]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun (w : InfinitePlace L) _ => show 1 ≤ w.mult from mult_pos)

/-- Pointwise action bounds and Euclidean operator norm bounds are equivalent. -/
private theorem normSearch_operator (A : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hc : 0 ≤ C) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ C ↔
      ∀ x, ‖toEuclideanLin A x‖ ≤ C * ‖x‖ :=
  ⟨fun h x => ((toEuclideanLin A).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h => ContinuousLinearMap.opNorm_le_bound _ hc h⟩

/-- A uniform entry bound gives an n² loss in Euclidean operator norm. -/
private theorem normSearch_rows (A : Matrix (Fin n) (Fin n) ℝ) {C : ℝ} (hc : 0 ≤ C)
    (ha : ∀ i j, |A i j| ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin A x‖ ≤ (n : ℝ) ^ 2 * C * ‖x‖ := by
  have h (i) : |(toEuclideanLin A x) i| ≤ n * (C * ‖x‖) := by
    change |(A *ᵥ x.ofLp) i| ≤ _
    rw [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (j) : |A i j * x j| ≤ C * ‖x‖ := by
      rw [abs_mul]
      exact mul_le_mul (ha i j) (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x j)
        (abs_nonneg _) hc
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum (fun i _ => (sq_le_sq.mpr
    ((h i).trans (le_abs_self _))))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq (by ring)

/-- The same permutation estimate applies after replacing a row by a unit vector. -/
private theorem normSearch_cofactor (hn : n ≤ U) (hu : 0 < U)
    (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, |A i j| ≤ (2 : ℝ) ^ (2 * U ^ 2))
    (i j : Fin n) : |A.adjugate i j| ≤ (2 : ℝ) ^ (3 * U ^ 3) := by
  let B := A.updateRow j (Pi.single i 1)
  have hb (k l) : |B k l| ≤ (2 : ℝ) ^ (2 * U ^ 2) := by
    have h : (1 : ℝ) ≤ 2 ^ (2 * U ^ 2) := one_le_pow₀ (by norm_num)
    unfold B
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    · rw [abs_one]; exact h
    · rw [abs_zero]; positivity
    exact ha k l
  have hs (π : Equiv.Perm (Fin n)) :
      ‖Equiv.Perm.sign π • ∏ k, B (π k) k‖ ≤ ((2 : ℝ) ^ (2 * U ^ 2)) ^ n := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun k _ => abs_nonneg (B (π k) k)) (fun k _ => hb (π k) k)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;>
      simpa [e, Units.smul_def, Real.norm_eq_abs] using h
  have hf : n.factorial ≤ 2 ^ (U ^ 2) := by
    refine (Nat.factorial_le_pow n).trans ((Nat.pow_le_pow_left Nat.lt_two_pow_self.le n).trans ?_)
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hn hn)
  rw [adjugate_apply, ← Real.norm_eq_abs, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun π _ => hs π)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (n.factorial : ℝ) ≤ 2 ^ (U ^ 2) by
    exact_mod_cast hf) (by positivity)).trans ?_
  rw [← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith [Nat.pow_le_pow_right hu (by decide : 2 ≤ 3), Nat.mul_le_mul_left (2 * U ^ 2) hn]

/-- The determinant and cofactor bounds control both maps in Euclidean norm. -/
private theorem normSearch_condition {M q : ℕ} (hm : 0 < M) (hM : M ≤ 2 ^ (12 * U ^ 4))
    (hn : n ≤ U) (hu : 0 < U) (hq : q ≤ n) (V : Matrix (Fin n) (Fin n) ℝ)
    (hd : |V.det| = (2⁻¹ : ℝ) ^ q * Real.sqrt M / (M : ℝ) ^ n)
    (hv : ∀ i j, |V i j| ≤ (2 : ℝ) ^ (2 * U ^ 2)) :
    IsUnit V.det ∧ ∀ x, ‖toEuclideanLin V x‖ ≤ (2 : ℝ) ^ (20 * U ^ 5) * ‖x‖ ∧
      ‖toEuclideanLin V⁻¹ x‖ ≤ (2 : ℝ) ^ (20 * U ^ 5) * ‖x‖ := by
  have hd₀ : IsUnit V.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (by rw [hd]; positivity))
  have hd' : |V.det|⁻¹ ≤ (2 : ℝ) ^ (q + 12 * U ^ 4 * n) := by
    rw [hd, inv_div, inv_pow, ← div_eq_inv_mul, div_div_eq_mul_div, pow_add, pow_mul]
    have h : (1 : ℝ) ≤ Real.sqrt M := Real.le_sqrt_of_sq_le (by
      rw [one_pow]; exact_mod_cast hm)
    refine (div_le_self (by positivity) h).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hM) n) (by positivity)
  have hi (i j) : |V⁻¹ i j| ≤ (2 : ℝ) ^ (q + 12 * U ^ 4 * n + 3 * U ^ 3) := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      pow_add]
    exact mul_le_mul hd' (normSearch_cofactor hn hu V hv i j) (abs_nonneg _) (by positivity)
  have hn' : (n : ℝ) ^ 2 ≤ 2 ^ (2 * U) := by
    rw [Nat.mul_comm 2 U, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.trans Nat.lt_two_pow_self.le) 2
  have h₁ : U ≤ U ^ 5 := Nat.le_self_pow (by decide) U
  have h₂ : 12 * U ^ 4 * n ≤ 12 * U ^ 5 := (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
  have h₃ := Nat.pow_le_pow_right hu (by decide : 3 ≤ 5)
  have h₄ := Nat.pow_le_pow_right hu (by decide : 2 ≤ 5)
  refine ⟨hd₀, fun x => ⟨(normSearch_rows _ (by positivity) hv x).trans ?_,
    (normSearch_rows _ (by positivity) hi x).trans ?_⟩⟩ <;>
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _) <;>
    refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans ?_ <;>
    rw [← pow_add] <;> exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Exact scaling by a signed power of two on each real row. -/
private def normSearch_scale (u : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => (2 : ℝ) ^ u i

/-- Row scaling costs at most T additional bits. -/
private theorem normSearch_scale_le {T : ℕ} {u : Fin n → ℤ} (hu : ∀ i, u i ≤ T)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin (normSearch_scale u) x‖ ≤ (2 : ℝ) ^ T * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ((normSearch_scale u *ᵥ x.ofLp) i) ^ 2 ≤ _
  rw [normSearch_scale, mulVec_diagonal, mul_pow, ← zpow_natCast (2 : ℝ) T]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (hu i)) _) (sq_nonneg _)

/-- Matrix multiplication acts by composition in Euclidean coordinates. -/
private theorem normSearch_comp (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  change WithLp.toLp 2 ((A * B) *ᵥ x.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp))
  rw [mulVec_mulVec]

/-- Undo row scaling and then apply the inverse of the power matrix. -/
private theorem normSearch_scaled_condition {P T : ℕ} {u : Fin n → ℤ} (hu : ∀ i, |u i| ≤ T)
    (V : Matrix (Fin n) (Fin n) ℝ) (hd : IsUnit V.det)
    (hv : ∀ x, ‖toEuclideanLin V x‖ ≤ (2 : ℝ) ^ P * ‖x‖ ∧
      ‖toEuclideanLin V⁻¹ x‖ ≤ (2 : ℝ) ^ P * ‖x‖)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖toEuclideanLin (normSearch_scale u * V) x‖ ≤ (2 : ℝ) ^ (T+P) * ‖x‖ ∧
    ‖x‖ ≤ (2 : ℝ) ^ (T+P) * ‖toEuclideanLin (normSearch_scale u * V) x‖ := by
  have h : normSearch_scale (-u) * normSearch_scale u = 1 := by
    rw [normSearch_scale, normSearch_scale, diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    rw [Pi.neg_apply, _root_.zpow_neg, inv_mul_cancel₀ (by positivity)]
  have he : V⁻¹ * (normSearch_scale (-u) * (normSearch_scale u * V)) = 1 := by
    rw [← Matrix.mul_assoc (normSearch_scale (-u)), h, one_mul, nonsing_inv_mul V hd]
  constructor
  · rw [normSearch_comp, pow_add, mul_assoc]
    exact (normSearch_scale_le (fun i => (le_abs_self _).trans (hu i)) _).trans
      (mul_le_mul_of_nonneg_left (hv x).1 (by positivity))
  have he' : toEuclideanLin (V⁻¹ * (normSearch_scale (-u) * (normSearch_scale u * V))) x = x := by
    rw [he]
    change WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) = _
    rw [one_mulVec]
  conv_lhs => rw [← he', normSearch_comp, normSearch_comp (normSearch_scale (-u))]
  rw [add_comm T P, pow_add, mul_assoc]
  exact (hv _).2.trans (mul_le_mul_of_nonneg_left
    (normSearch_scale_le (u := -u) (fun i => (neg_le_abs _).trans (hu i)) _) (by positivity))

/-- The power difference factorization gives sufficient root precision for
evaluating every column, with a quarter grid step left for the power error. -/
private theorem normSearch_power_error {a h k : ℕ} (ha : a ≤ U) (hk : k < U)
    {z z' : ℂ} (hz : ‖z‖ ≤ (2 : ℝ) ^ (a+1))
    (he : ‖z'-z‖ ≤ ((2 : ℝ) ^ (h + 4*U^2 + 2))⁻¹) :
    ‖z' ^ k - z ^ k‖ ≤ ((2 : ℝ) ^ (h+2))⁻¹ := by
  have hr : 1 ≤ (2 : ℝ) ^ (a+1) := one_le_pow₀ (by norm_num)
  have hz' : ‖z'‖ ≤ (2 : ℝ) ^ (a+2) := by
    have h₁ := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    rw [pow_succ _ (a+1)]
    linarith [norm_sub_norm_le z' z]
  have h₀ := hz.trans (pow_le_pow_right₀ (by norm_num) (by omega : a+1 ≤ a+2))
  have hfac : ‖∑ i ∈ Finset.range k, z' ^ i * z ^ (k - 1 - i)‖ ≤ (2 : ℝ) ^ (4*U^2) := by
    have hterm (i) (hi : i ∈ Finset.range k) :
        ‖z' ^ i * z ^ (k - 1 - i)‖ ≤ ((2 : ℝ) ^ (a+2)) ^ U := by
      rw [norm_mul, norm_pow, norm_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz' i)
        (pow_le_pow_left₀ (norm_nonneg _) h₀ _) (by positivity) (by positivity)).trans ?_
      rw [← pow_add]
      have := Finset.mem_range.mp hi
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hku : (k : ℝ) ≤ 2 ^ U := by exact_mod_cast hk.le.trans Nat.lt_two_pow_self.le
    refine (mul_le_mul_of_nonneg_right hku (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by
      nlinarith [Nat.mul_le_mul_right U ha, Nat.le_self_pow (by decide : 2 ≠ 0) U])
  rw [← geom_sum₂_mul, norm_mul]
  refine (mul_le_mul hfac he (norm_nonneg _) (by positivity)).trans ?_
  rw [show h + 4*U^2 + 2 = 4*U^2 + (h+2) by omega, pow_add, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Nearest-grid rounding after division by M absorbs the propagated error
of a real or imaginary coordinate. -/
private theorem normSearch_grid {h M : ℕ} (hm : 0 < M) {x x' : ℝ}
    (he : |x'-x| ≤ ((2 : ℝ) ^ (h+2))⁻¹) :
    |(round ((2 : ℝ) ^ h * (x'/M)) : ℝ) / (2 : ℝ) ^ h - x/M| ≤ ((2 : ℝ) ^ h)⁻¹ := by
  let C := (2 : ℝ) ^ h
  have hp : 0 < C := by unfold C; positivity
  have h₁ : |C * (x'/M) - C * (x/M)| ≤ 1/4 := by
    rw [← mul_sub, ← sub_div, abs_mul, abs_of_pos hp, abs_div, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left ((div_le_self (abs_nonneg _)
      (by exact_mod_cast hm : (1 : ℝ) ≤ M)).trans he) hp.le).trans ?_
    rw [pow_add, mul_inv, ← mul_assoc, show (2 : ℝ) ^ h = C from rfl,
      mul_inv_cancel₀ hp.ne']
    norm_num
  have h₂ := abs_sub_round (C * (x'/M))
  rw [abs_sub_comm] at h₂
  have h₃ := abs_sub_le (round (C * (x'/M)) : ℝ) (C * (x'/M)) (C * (x/M))
  change |(round (C * (x'/M)) : ℝ) / C - x/M| ≤ C⁻¹
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, ← one_div, div_le_div_iff_of_pos_right hp]
  linarith

/-- Round the real matrix on a common dyadic grid, prior to row scaling. -/
private theorem normSearch_round (V : Matrix (Fin n) (Fin n) ℝ) (h : ℕ) :
    ∃ V' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |V' i j - V i j| ≤ ((2 : ℝ) ^ h)⁻¹) ∧
      ∀ i j, ∃ a : ℤ, (2 : ℝ) ^ h * V' i j = a := by
  let a := fun i j => ⌊(2 : ℝ) ^ h * V i j⌋
  refine ⟨Matrix.of fun i j => (a i j : ℝ) / (2 : ℝ) ^ h, fun i j => ?_, fun i j => ⟨a i j, ?_⟩⟩
  · rw [Matrix.of_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Int.floor_le _))),
      sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ (by positivity), mul_comm, add_comm]
    exact (Int.lt_floor_add_one _).le
  rw [Matrix.of_apply, mul_div_cancel₀ _ (by positivity)]

/-- Including negative row exponents still permits a single power-of-two denominator. -/
private theorem normSearch_clear {h T : ℕ} {u : Fin n → ℤ} (hu : ∀ i, |u i| ≤ T)
    {V' : Matrix (Fin n) (Fin n) ℝ} (ha : ∀ i j, ∃ a : ℤ, (2 : ℝ) ^ h * V' i j = a) :
    ∀ i j, ∃ a : ℤ, (2 : ℝ) ^ (h+T) * (normSearch_scale u * V') i j = a := by
  intro i j
  obtain ⟨a, ha⟩ := ha i j
  have he : 0 ≤ (T : ℤ) + u i := by have := (abs_le.mp (hu i)).1; omega
  refine ⟨2 ^ ((T : ℤ) + u i).toNat * a, ?_⟩
  push_cast
  rw [normSearch_scale, diagonal_mul, pow_add, ← ha, ← zpow_natCast (2 : ℝ) (_ + _ : ℤ).toNat,
    Int.toNat_of_nonneg he, zpow_add₀ (by norm_num), zpow_natCast]
  ring

/-- The specified precision gives absolute operator error and a relative half-error
for every real input vector. -/
private theorem normSearch_precision {P T : ℕ} (hn : n ≤ U)
    {u : Fin n → ℤ} (hu : ∀ i, |u i| ≤ T) {V V' : Matrix (Fin n) (Fin n) ℝ}
    (hv : ∀ x, ‖x‖ ≤ (2 : ℝ) ^ (T+P) * ‖toEuclideanLin (normSearch_scale u * V) x‖)
    (ha : ∀ i j, |V' i j - V i j| ≤ ((2 : ℝ) ^ (2*T+P+2*U+1))⁻¹)
    (x : EuclideanSpace ℝ (Fin n)) :
    let y := toEuclideanLin (normSearch_scale u * V) x
    let z := toEuclideanLin (normSearch_scale u * V') x
    (2 : ℝ) ^ (T+P+1) * ‖z-y‖ ≤ ‖x‖ ∧ 2 * ‖z-y‖ ≤ ‖y‖ := by
  intro y z
  have hrow := normSearch_rows (V'-V) (by positivity) ha x
  have h : (2 : ℝ) ^ (T+P+1) * ‖z-y‖ ≤ ‖x‖ := by
    have he : z-y = toEuclideanLin (normSearch_scale u) (toEuclideanLin (V'-V) x) := by
      rw [← normSearch_comp, mul_sub, map_sub, LinearMap.sub_apply]
    rw [he]
    refine (mul_le_mul_of_nonneg_left ((normSearch_scale_le (u := u)
      (fun i => (le_abs_self _).trans (hu i)) _).trans
      (mul_le_mul_of_nonneg_left hrow (by positivity))) (by positivity)).trans ?_
    have hn' : (n : ℝ) ^ 2 ≤ 2 ^ (2 * U) := by
      rw [Nat.mul_comm 2 U, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.trans Nat.lt_two_pow_self.le) 2
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    refine (mul_le_mul_of_nonneg_left hn' (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨h, ?_⟩
  have hh := h.trans (hv x)
  rw [pow_succ, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2 ^ (T+P))).mp hh

/-- True and dyadic lengths differ by at most a factor of two either way. -/
private theorem normSearch_compare {x y : EuclideanSpace ℝ (Fin n)}
    (h : 2 * ‖y-x‖ ≤ ‖x‖) : ‖x‖ ≤ 2 * ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖ := by
  have h₁ := norm_sub_norm_le y x
  have h₂ := norm_sub_norm_le x y
  rw [norm_sub_rev] at h₂
  constructor <;> linarith [norm_nonneg x]

section Reduction

open InnerProductSpace Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Λ : Submodule ℤ E} {v : Fin n → E}

/-- Projection coefficient on the ith Gram–Schmidt vector. -/
private def normSearch_mu (v : Fin n → E) (i : Fin n) (x : E) : ℝ :=
  inner ℝ (gramSchmidt ℝ v i) x / ‖gramSchmidt ℝ v i‖ ^ 2

/-- Orthogonal remainder relative to the columns strictly before i. -/
private def normSearch_rem (v : Fin n → E) (i : Fin n) (x : E) : E :=
  x - ∑ j ∈ Finset.Iio i, normSearch_mu v j x • gramSchmidt ℝ v j

/-- Gram–Schmidt only uses the prefix ending at the current column. -/
private theorem normSearch_prefix {w : Fin n → E} (i : Fin n) (he : ∀ j ≤ i, v j = w j) :
    gramSchmidt ℝ v i = gramSchmidt ℝ w i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def, gramSchmidt_def ℝ w, he i le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have h := Finset.mem_Iio.mp hj
    rw [ih j h (fun k hk => he k (hk.trans h.le))]

/-- Prefix agreement allows measuring the next remainder in either completion. -/
private theorem normSearch_rem_eq {w : Fin n → E} (i : Fin n) (he : ∀ j < i, v j = w j) :
    normSearch_rem v i (w i) = gramSchmidt ℝ w i := by
  rw [normSearch_rem, gramSchmidt_def]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [normSearch_mu, normSearch_prefix j (fun k hk => he k (hk.trans_lt (Finset.mem_Iio.mp hj))),
    Submodule.starProjection_singleton]
  simp

/-- Projection onto the diagonal is one and earlier columns have projection zero. -/
private theorem normSearch_triangular (hv : LinearIndependent ℝ v) (i : Fin n) :
    normSearch_mu v i (v i) = 1 ∧ ∀ j < i, normSearch_mu v i (v j) = 0 := by
  refine ⟨?_, fun j hj => by rw [normSearch_mu, gramSchmidt_inv_triangular ℝ v hj, zero_div]⟩
  unfold normSearch_mu
  have he := gramSchmidt_def'' ℝ v i
  rw [he, inner_add_right, real_inner_self_eq_norm_sq, inner_sum,
    Finset.sum_eq_zero (fun j hj => by
      rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hj).ne', mul_zero]),
    add_zero]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hv)))

/-- Subtraction of an integral multiple of an earlier column is reversible over ℤ. -/
private theorem normSearch_shear (hv : LinearIndependent ℝ v) {i j : Fin n} (hji : j < i)
    (a : ℤ) :
    ∃ w : Fin n → E, LinearIndependent ℝ w ∧
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v) ∧
      (∀ k < i, w k = v k) ∧ w i = v i - a • v j := by
  let c : Fin n → ℝ := fun k => if k = i then -(a : ℝ) else 0
  let w := v + fun k => c k • v j
  have he (k) (hk : k ≠ i) : w k = v k := by simp [w, c, hk]
  have hi : w i = v i - a • v j := by simp [w, c, sub_eq_add_neg, Int.cast_smul_eq_zsmul]
  refine ⟨w, (linearIndependent_add_smul_iff (c := c) (i := j)
    (by simp [c, hji.ne])).mpr hv, ?_, fun k hk => he k hk.ne, hi⟩
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨k, rfl⟩
    have hm (l) : v l ∈ Submodule.span ℤ (Set.range v) := Submodule.subset_span ⟨l, rfl⟩
    by_cases hk : k = i
    · rw [hk, hi]
      exact Submodule.sub_mem _ (hm i) (Submodule.smul_mem _ a (hm j))
    rw [he k hk]; exact hm k
  rintro _ ⟨k, rfl⟩
  have hm (l) : w l ∈ Submodule.span ℤ (Set.range w) := Submodule.subset_span ⟨l, rfl⟩
  by_cases hk : k = i
  · rw [hk, show v i = w i + a • w j by rw [hi, he j hji.ne, sub_add_cancel]]
    exact Submodule.add_mem _ (hm i) (Submodule.smul_mem _ a (hm j))
  rw [← he k hk]; exact hm k

/-- Size reduction runs from right to left so later coefficients stay reduced. -/
private theorem normSearch_reduce (hv : LinearIndependent ℝ v) (i : Fin n) :
    ∃ w : Fin n → E, LinearIndependent ℝ w ∧
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v) ∧
      (∀ k < i, w k = v k) ∧ ∀ j < i, |normSearch_mu v j (w i)| ≤ 1/2 := by
  let P := fun m : ℕ => ∃ w : Fin n → E, LinearIndependent ℝ w ∧
    Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range v) ∧
    (∀ k < i, w k = v k) ∧ ∀ j < i, m ≤ j.val → |normSearch_mu v j (w i)| ≤ 1/2
  have step (k : ℕ) (hk : k < i.val) (_ : 0 ≤ k) (h : P (k+1)) : P k := by
    let j : Fin n := ⟨k, hk.trans i.isLt⟩
    have hj : j < i := hk
    obtain ⟨w, hw, hs, he, hr⟩ := h
    let a := round (normSearch_mu v j (w i))
    obtain ⟨u, hu, hu', hpre, hi⟩ := normSearch_shear hw hj a
    refine ⟨u, hu, hu'.trans hs, fun l hl => (hpre l hl).trans (he l hl), fun l hl hkl => ?_⟩
    have hm : normSearch_mu v l (u i) =
        normSearch_mu v l (w i) - a * normSearch_mu v l (v j) := by
      rw [hi, he j hj, ← Int.cast_smul_eq_zsmul ℝ, normSearch_mu, inner_sub_right,
        real_inner_smul_right, sub_div, mul_div_assoc]
      rfl
    rw [hm]
    rcases (show j ≤ l from hkl).eq_or_lt with h | h
    · subst l
      rw [(normSearch_triangular hv j).1, mul_one]
      exact abs_sub_round _
    rw [(normSearch_triangular hv l).2 j h, mul_zero, sub_zero]
    exact hr l hl h
  have start : P i.val := ⟨v, hv, rfl, fun _ _ => rfl, fun j hj h => (not_le.mpr hj h).elim⟩
  obtain ⟨w, hw, hs, he, hr⟩ := Nat.decreasingInduction' (P := P) step (Nat.zero_le _) start
  exact ⟨w, hw, hs, he, fun j hj => hr j hj (Nat.zero_le _)⟩

/-- A column is eligible when it is reduced and extends the fixed prefix to a basis. -/
private def normSearch_eligible (Λ : Submodule ℤ E) (v : Fin n → E) (i : Fin n) (x : E) : Prop :=
  (∀ j < i, |normSearch_mu v j x| ≤ 1/2) ∧
    ∃ w : Fin n → E, LinearIndependent ℝ w ∧ Submodule.span ℤ (Set.range w) = Λ ∧
      (∀ j < i, w j = v j) ∧ w i = x

/-- All competitive reduced columns lie in one bounded ball, regardless of completion. -/
private theorem normSearch_best (hf : ∀ R, (closedBall (0 : E) R ∩ (Λ : Set E)).Finite)
    (hv : LinearIndependent ℝ v) (hs : Submodule.span ℤ (Set.range v) = Λ) (i : Fin n) :
    ∃ x, normSearch_eligible Λ v i x ∧ ∀ y, normSearch_eligible Λ v i y →
      ‖normSearch_rem v i x‖ ≤ ‖normSearch_rem v i y‖ := by
  obtain ⟨w, hw, hw', he, hr⟩ := normSearch_reduce hv i
  let r := fun x => ‖normSearch_rem v i x‖
  let S := {x | normSearch_eligible Λ v i x ∧ r x ≤ r (w i)}
  have hfin : S.Finite := by
    apply (hf (r (w i) + ∑ j ∈ Finset.Iio i, (1/2 : ℝ) * ‖gramSchmidt ℝ v j‖)).subset
    rintro x ⟨⟨hx, u, _, hu, _, hux⟩, hle⟩
    refine ⟨?_, hu ▸ Submodule.subset_span (Set.mem_range.mpr ⟨i, hux⟩)⟩
    rw [mem_closedBall, dist_zero_right]
    have h := norm_add_le (normSearch_rem v i x)
      (∑ j ∈ Finset.Iio i, normSearch_mu v j x • gramSchmidt ℝ v j)
    rw [show normSearch_rem v i x + _ = x from sub_add_cancel _ _] at h
    refine h.trans (add_le_add hle ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_)))
    intro j hj
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hx j (Finset.mem_Iio.mp hj)) (norm_nonneg _)
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image r hfin
    ⟨w i, ⟨hr, w, hw, hw'.trans hs, he, rfl⟩, le_rfl⟩
  refine ⟨x, hx.1, fun y hy => ?_⟩
  rcases le_total (r y) (r (w i)) with h | h
  · exact hmin y ⟨hy, h⟩
  exact hx.2.trans h

/-- Eligibility and the objective are determined by the already fixed prefix. -/
private theorem normSearch_congr {w : Fin n → E} (i : Fin n) (he : ∀ j < i, w j = v j)
    (x : E) :
    (normSearch_eligible Λ w i x ↔ normSearch_eligible Λ v i x) ∧
      normSearch_rem w i x = normSearch_rem v i x := by
  have hg (j) (hj : j < i) := normSearch_prefix j (fun k hk => he k (hk.trans_lt hj))
  constructor
  · unfold normSearch_eligible
    apply and_congr
    · apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [normSearch_mu, hg j hj, normSearch_mu]
    apply exists_congr
    intro u
    have heq : (∀ j < i, u j = w j) ↔ (∀ j < i, u j = v j) :=
      ⟨fun h j hj => (h j hj).trans (he j hj), fun h j hj => (h j hj).trans (he j hj).symm⟩
    rw [heq]
  unfold normSearch_rem
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [normSearch_mu, normSearch_mu, hg j (Finset.mem_Iio.mp hj)]

/-- Successively minimize the orthogonal remainders without restricting later completions. -/
private theorem normSearch_greedy (hf : ∀ R, (closedBall (0 : E) R ∩ (Λ : Set E)).Finite)
    (hv : LinearIndependent ℝ v) (hs : Submodule.span ℤ (Set.range v) = Λ) (k : ℕ) (hk : k ≤ n) :
    ∃ w : Fin n → E, LinearIndependent ℝ w ∧ Submodule.span ℤ (Set.range w) = Λ ∧
      ∀ i : Fin n, i.val < k → normSearch_eligible Λ w i (w i) ∧
        ∀ y, normSearch_eligible Λ w i y → ‖normSearch_rem w i (w i)‖ ≤ ‖normSearch_rem w i y‖ := by
  induction k with
  | zero => exact ⟨v, hv, hs, fun i h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨u, hu, hu', hmin⟩ := ih (by omega)
    let i : Fin n := ⟨k, hk⟩
    obtain ⟨x, hx, hm⟩ := normSearch_best hf hu hu' i
    obtain ⟨w, hw, hw', he, hwx⟩ := hx.2
    refine ⟨w, hw, hw', fun j hj => ?_⟩
    have hji : j ≤ i := Nat.le_of_lt_succ hj
    have hc := normSearch_congr (Λ := Λ) j (fun l hl => he l (hl.trans_le hji))
    have h : normSearch_eligible Λ u j (w j) ∧
        ∀ y, normSearch_eligible Λ u j y → ‖normSearch_rem u j (w j)‖ ≤ ‖normSearch_rem u j y‖ := by
      rcases hji.eq_or_lt with h | h
      · rw [h, hwx]; exact ⟨hx, hm⟩
      rw [he j h]; exact hmin j h
    refine ⟨(hc _).1.mpr h.1, fun y hy => ?_⟩
    rw [(hc _).2, (hc y).2]
    exact h.2 y ((hc y).1.mp hy)

/-- The two LLL inequalities, with Lovász parameter 3/4. -/
private def normSearch_lll (v : Fin n → E) : Prop :=
  (∀ i, ∀ j < i, |normSearch_mu v j (v i)| ≤ 1/2) ∧
  ∀ i j : Fin n, i.val + 1 = j.val →
    3/4 * ‖gramSchmidt ℝ v i‖ ^ 2 ≤ ‖gramSchmidt ℝ v j‖ ^ 2 +
      (normSearch_mu v i (v j)) ^ 2 * ‖gramSchmidt ℝ v i‖ ^ 2

/-- Swapping consecutive columns in the minimizer yields the Lovász inequality. -/
private theorem normSearch_basis (hf : ∀ R, (closedBall (0 : E) R ∩ (Λ : Set E)).Finite)
    (hv : LinearIndependent ℝ v) (hs : Submodule.span ℤ (Set.range v) = Λ) :
    ∃ w : Fin n → E, LinearIndependent ℝ w ∧ Submodule.span ℤ (Set.range w) = Λ ∧
      normSearch_lll w := by
  obtain ⟨w, hw, hs', hm⟩ := normSearch_greedy hf hv hs n le_rfl
  have hr (i : Fin n) := (hm i i.isLt).1.1
  refine ⟨w, hw, hs', hr, fun i j hij => ?_⟩
  have hlt : i < j := by omega
  have hel : normSearch_eligible Λ w i (w j) := by
    refine ⟨fun k hk => hr j k (hk.trans hlt), w ∘ Equiv.swap i j,
      hw.comp _ (Equiv.swap i j).injective, ?_, fun k hk => ?_, by simp⟩
    · rw [EquivLike.range_comp, hs']
    simp [Equiv.swap_apply_of_ne_of_ne hk.ne (hk.trans hlt).ne]
  have h := (hm i i.isLt).2 (w j) hel
  have hij' : Finset.Iio j = insert i (Finset.Iio i) := by
    ext k
    simp only [Finset.mem_Iio, Finset.mem_insert]
    omega
  have he : normSearch_rem w i (w j) =
      gramSchmidt ℝ w j + normSearch_mu w i (w j) • gramSchmidt ℝ w i := by
    have heq := normSearch_rem_eq (v := w) j (fun _ _ => rfl)
    unfold normSearch_rem at heq ⊢
    rw [hij', Finset.sum_insert (by simp)] at heq
    rw [← heq]
    abel
  rw [normSearch_rem_eq i (fun _ _ => rfl), he] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_add_sq_real, real_inner_smul_right, gramSchmidt_orthogonal ℝ w hlt.ne',
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  nlinarith [sq_nonneg ‖gramSchmidt ℝ w i‖]

/-- Successive orthogonal lengths can decrease by at most a factor of √2. -/
private theorem normSearch_decay (hr : normSearch_lll v) (i j : Fin n) (h : i.val + 1 = j.val) :
    ‖gramSchmidt ℝ v i‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ v j‖ ^ 2 := by
  have hm := hr.1 j i (by omega)
  have hs : normSearch_mu v i (v j) ^ 2 ≤ (1/2 : ℝ) ^ 2 := sq_le_sq.mpr
    (hm.trans (le_abs_self _))
  nlinarith [hr.2 i j h, mul_le_mul_of_nonneg_right hs (sq_nonneg ‖gramSchmidt ℝ v i‖)]

/-- Propagate a lower bound for the first length to every orthogonal direction. -/
private theorem normSearch_lower {P : ℕ} (hr : normSearch_lll v)
    (hmin : ∀ i : Fin n, i.val = 0 → 1 ≤ (2 : ℝ) ^ P * ‖v i‖) (i : Fin n) :
    1 ≤ (2 : ℝ) ^ (P+n) * ‖gramSchmidt ℝ v i‖ := by
  have h (k : ℕ) (hk : k < n) : 1 ≤ (2 : ℝ) ^ (P+k) * ‖gramSchmidt ℝ v ⟨k, hk⟩‖ := by
    induction k with
    | zero =>
      have he : Finset.Iio (⟨0, hk⟩ : Fin n) = ∅ := by
        ext i; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]; exact Nat.not_lt_zero i.val
      rw [gramSchmidt_def, he, Finset.sum_empty, sub_zero, add_zero]
      exact hmin _ rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have he := normSearch_decay hr ⟨k, hk'⟩ ⟨k+1, hk⟩ rfl
      rw [← add_assoc, pow_succ, mul_assoc]
      refine (ih hk').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [sq_nonneg ‖gramSchmidt ℝ v ⟨k+1, hk⟩‖]
  exact (h i i.isLt).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left i.isLt.le _)) (norm_nonneg _))

/-- Cauchy–Schwarz gives the closed interval tested at each enumeration level. -/
private theorem normSearch_interval (hv : LinearIndependent ℝ v) (i : Fin n)
    {x : E} {R : ℝ} (hx : ‖x‖ ≤ R) :
    |normSearch_mu v i x| ≤ R / ‖gramSchmidt ℝ v i‖ := by
  have hp := norm_pos_iff.mpr (gramSchmidt_ne_zero i hv)
  rw [normSearch_mu, abs_div, abs_of_pos (by positivity : 0 < ‖gramSchmidt ℝ v i‖ ^ 2),
    div_le_div_iff₀ (by positivity) hp]
  refine (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hx hp.le)) hp.le).trans_eq ?_
  ring

/-- Project an integral combination. Only the coefficient and its suffix survive. -/
private theorem normSearch_expand (hv : LinearIndependent ℝ v) (m : Fin n → ℤ) (i : Fin n) :
    normSearch_mu v i (∑ k, m k • v k) =
      (m i : ℝ) + ∑ k ∈ Finset.Ioi i, (m k : ℝ) * normSearch_mu v i (v k) := by
  have h : normSearch_mu v i (∑ k, m k • v k) = ∑ k, (m k : ℝ) * normSearch_mu v i (v k) := by
    rw [normSearch_mu, inner_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, mul_div_assoc, normSearch_mu]
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), (normSearch_triangular hv i).1, mul_one]
  congr 1
  symm
  apply Finset.sum_subset
  · intro k hk
    exact Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hk).ne', Finset.mem_univ _⟩
  intro k hk hki
  have hlt : k < i := lt_of_le_of_ne (not_lt.mp (mt Finset.mem_Ioi.mpr hki))
    (Finset.mem_erase.mp hk).1
  rw [(normSearch_triangular hv i).2 k hlt, mul_zero]

/-- Each fixed suffix admits only the integers in the specified closed interval. -/
private theorem normSearch_choices (r s : ℝ) (hr : 0 ≤ r) :
    {z : ℤ | |(z : ℝ) + s| ≤ r}.Finite ∧
    ({z : ℤ | |(z : ℝ) + s| ≤ r}.ncard : ℝ) ≤ 1 + 2*r := by
  have he : {z : ℤ | |(z : ℝ) + s| ≤ r} =
      (↑(Finset.Icc ⌈-r-s⌉ ⌊r-s⌋) : Set ℤ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    constructor <;> intro h <;> constructor <;> linarith
  rw [he, Set.ncard_coe_finset, Int.card_Icc]
  refine ⟨Finset.finite_toSet _, ?_⟩
  by_cases h : 0 ≤ ⌊r-s⌋ + 1 - ⌈-r-s⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le (r-s), Int.le_ceil (-r-s)]
  rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]
  linarith

/-- Floor labels determine all integer coefficients by backwards substitution. -/
private theorem normSearch_decode (hv : LinearIndependent ℝ v) (m p : Fin n → ℤ)
    (h : ∀ i, ⌊normSearch_mu v i (∑ k, m k • v k)⌋ =
      ⌊normSearch_mu v i (∑ k, p k • v k)⌋) : m = p := by
  funext i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have he := h i
    rw [normSearch_expand hv, normSearch_expand hv, Int.floor_intCast_add,
      Int.floor_intCast_add, Finset.sum_congr (s₁ := Finset.Ioi i) (s₂ := Finset.Ioi i)
        (f := fun k => (m k : ℝ) * normSearch_mu v i (v k))
        (g := fun k => (p k : ℝ) * normSearch_mu v i (v k))
        rfl (fun k hk => by rw [ih k (Finset.mem_Ioi.mp hk)])] at he
    exact add_right_cancel he

/-- Back substitution also bounds the bit lengths of the intermediate choices. -/
private theorem normSearch_coefficients (hv : LinearIndependent ℝ v) (hr : normSearch_lll v)
    (m : Fin n → ℤ) {H : ℝ}
    (hm : ∀ i, |normSearch_mu v i (∑ k, m k • v k)| ≤ H) (i : Fin n) :
    |(m i : ℝ)| ≤ 2 ^ (n - 1 - i.val) * H := by
  have h (j : Fin n) : |(m j : ℝ)| ≤ H + ∑ k ∈ Finset.Ioi j, |(m k : ℝ)| := by
    have h₁ := hm j
    rw [normSearch_expand hv] at h₁
    let s := ∑ k ∈ Finset.Ioi j, (m k : ℝ) * normSearch_mu v j (v k)
    have h₂ : |s| ≤ ∑ k ∈ Finset.Ioi j, |(m k : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro k hk
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((hr.1 k j (Finset.mem_Ioi.mp hk)).trans
        (by norm_num))
    exact (show |(m j : ℝ)| ≤ |(m j : ℝ) + s| + |s| by
      simpa using abs_sub ((m j : ℝ) + s) s).trans (add_le_add h₁ h₂)
  refine (h i).trans ?_
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val+1, hi⟩
      have hj : i < j := Nat.lt_succ_self _
      have eq : Finset.Ioi i = insert j (Finset.Ioi j) := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_insert]
        have : j.val = i.val+1 := rfl
        omega
      have he : n - 1 - i.val = n - 1 - j.val + 1 := by
        have : j.val = i.val+1 := rfl
        omega
      rw [eq, Finset.sum_insert (by simp), he, pow_succ]
      linarith [ih j hj, h j]
    have he : Finset.Ioi i = ∅ := by
      ext j
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false]
      omega
    simp [he, show n - 1 - i.val = 0 by omega]

/-- The common label radius absorbs the initial separation, dimension and ball radius. -/
private theorem normSearch_radius (hn : n ≤ U) (hu : 2 ≤ U) :
    2 * Real.sqrt n * (2 : ℝ) ^ (20 * U ^ 5 + 1 + n) ≤ 2 ^ (24 * U ^ 5) := by
  have h : Real.sqrt n ≤ (2 : ℝ) ^ U := Real.sqrt_le_iff.mpr ⟨by positivity,
    (show (n : ℝ) ≤ 2 ^ U by exact_mod_cast hn.trans Nat.lt_two_pow_self.le).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity)).trans ?_
  rw [← pow_succ', ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := Nat.le_self_pow (by decide : 5 ≠ 0) U; omega)

/-- Uniform bound for every level and every basis satisfying the two LLL inequalities. -/
private theorem normSearch_level (hn : n ≤ U) (hu : 2 ≤ U)
    (hv : LinearIndependent ℝ v) (hr : normSearch_lll v)
    (hmin : ∀ i, 1 ≤ (2 : ℝ) ^ (20 * U ^ 5 + 1) * ‖v i‖) (i : Fin n) :
    2 * Real.sqrt n / ‖gramSchmidt ℝ v i‖ ≤ (2 : ℝ) ^ (24 * U ^ 5) := by
  rw [div_le_iff₀ (norm_pos_iff.mpr (gramSchmidt_ne_zero i hv))]
  have h := normSearch_lower hr (fun j _ => hmin j) i
  refine (le_mul_of_one_le_right (by positivity) h).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (normSearch_radius hn hu) (norm_nonneg _)

/-- A common scalar preserves projection coefficients and scales Gram–Schmidt vectors. -/
private theorem normSearch_rescale (v : Fin n → E) {a : ℝ} (ha : a ≠ 0) (i : Fin n) :
    gramSchmidt ℝ (fun j => a • v j) i = a • gramSchmidt ℝ v i ∧
    ∀ x, normSearch_mu (fun j => a • v j) i (a • x) = normSearch_mu v i x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he : gramSchmidt ℝ (fun j => a • v j) i = a • gramSchmidt ℝ v i := by
      rw [← normSearch_rem_eq i (fun _ _ => rfl), ← normSearch_rem_eq (w := v) i (fun _ _ => rfl)]
      unfold normSearch_rem
      rw [smul_sub, Finset.smul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hg, hm⟩ := ih j (Finset.mem_Iio.mp hj)
      rw [hg, hm, smul_comm]
    refine ⟨he, fun x => ?_⟩
    rw [normSearch_mu, normSearch_mu, he, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc, ← sq, mul_div_mul_left _ _
        (pow_ne_zero 2 ha)]

/-- Undoing the common denominator preserves both reduction inequalities. -/
private theorem normSearch_unscale (hr : normSearch_lll v) {a : ℝ} (ha : a ≠ 0) :
    normSearch_lll (fun i => a • v i) := by
  constructor
  · intro i j hj
    rw [(normSearch_rescale v ha j).2]
    exact hr.1 i j hj
  intro i j hij
  rw [(normSearch_rescale v ha i).1, (normSearch_rescale v ha j).1,
    (normSearch_rescale v ha i).2, norm_smul, norm_smul, mul_pow, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left (hr.2 i j hij) (sq_nonneg ‖a‖)]

/-- The real vector corresponding to an integer coordinate column. -/
private def normSearch_image (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin n) :=
  toEuclideanLin A (WithLp.toLp 2 (fun i => (c i : ℝ)))

/-- The dyadic lattice has unique original integer coordinates. -/
private theorem normSearch_image_inj {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : Function.Injective (toEuclideanLin A)) : Function.Injective (normSearch_image A) := by
  intro c d h
  have he := ha h
  funext i
  exact Int.cast_injective (α := ℝ) (congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) he)

/-- Integer combinations of the columns agree with Euclidean matrix multiplication. -/
private theorem normSearch_columns (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℤ) :
    ∑ i, c i • WithLp.toLp 2 (A.col i) = normSearch_image A c := by
  change _ = WithLp.toLp 2 (A *ᵥ (fun i => (c i : ℝ)))
  rw [show A *ᵥ (fun i => (c i : ℝ)) = ∑ i, c i • A.col i by
    funext j
    simp [mulVec, dotProduct, Finset.sum_apply, zsmul_eq_mul, mul_comm]]
  simp only [WithLp.toLp_sum, WithLp.toLp_smul]

/-- Reduce after clearing the denominator, then rescale. Both integer spans
are identified by equalities of actual vectors in Euclidean space. -/
private theorem normSearch_reduced {A : Matrix (Fin n) (Fin n) ℝ}
    (ha : Function.Injective (toEuclideanLin A)) (h : ℕ)
    (hd : ∀ i j, ∃ a : ℤ, (2 : ℝ) ^ h * A i j = a) :
    ∃ w : Fin n → EuclideanSpace ℝ (Fin n), LinearIndependent ℝ w ∧ normSearch_lll w ∧
      ∀ x, (∃ m : Fin n → ℤ, ∑ i, m i • w i = x) ↔ ∃ c, normSearch_image A c = x := by
  let C := (2 : ℝ) ^ h
  have hc : C ≠ 0 := by unfold C; positivity
  choose B hB using hd
  let u := fun i => WithLp.toLp 2 (A.col i)
  let z := fun i => WithLp.toLp 2 (fun j => (B j i : ℝ))
  have hz : z = fun i => C • u i := by
    funext i
    apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
    funext j
    exact (hB j i).symm
  have hi : Function.Injective A.mulVec := by
    intro x y hxy
    have he : toEuclideanLin A (WithLp.toLp 2 x) = toEuclideanLin A (WithLp.toLp 2 y) :=
      congrArg (WithLp.toLp 2) hxy
    exact congrArg WithLp.ofLp (ha he)
  have hu : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    exact Matrix.linearIndependent_cols_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hi)
  have hzi : LinearIndependent ℝ z := by
    rw [hz]
    exact hu.units_smul (fun _ => Units.mk0 C hc)
  let b := basisOfLinearIndependentOfCardEqFinrank' z hzi (finrank_euclideanSpace.symm)
  have hf (R : ℝ) : (closedBall 0 R ∩ (Submodule.span ℤ (Set.range z) :
      Set (EuclideanSpace ℝ (Fin n)))).Finite := by
    have he : ⇑b = z := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    rw [← he]
    exact ZSpan.setFinite_inter b isBounded_closedBall
  obtain ⟨w, hw, hs, hr⟩ := normSearch_basis hf hzi rfl
  refine ⟨fun i => C⁻¹ • w i, hw.units_smul (fun _ => Units.mk0 _ (inv_ne_zero hc)),
    normSearch_unscale hr (inv_ne_zero hc), fun x => ?_⟩
  have he (p : Fin n → EuclideanSpace ℝ (Fin n)) (m : Fin n → ℤ) (a : ℝ) :
      ∑ i, m i • a • p i = a • ∑ i, m i • p i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  have heq : (∃ m : Fin n → ℤ, ∑ i, m i • w i = C • x) ↔
      ∃ c : Fin n → ℤ, ∑ i, c i • z i = C • x := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Submodule.mem_span_range_iff_exists_fun, hs]
  rw [hz] at heq
  simp only [he, inv_smul_eq_iff₀ hc, smul_right_inj hc, u, normSearch_columns] at heq ⊢
  exact heq

/-- The squared-length form of the iterated LLL bound, before rounding exponents. -/
private theorem normSearch_squared (hr : normSearch_lll v) (i j : Fin n) (hi : i.val = 0) :
    ‖v i‖ ^ 2 ≤ (2 : ℝ) ^ j.val * ‖gramSchmidt ℝ v j‖ ^ 2 := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : j.val = 0
    · have he : Finset.Iio j = ∅ := by
        ext k
        simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
        omega
      rw [show i = j by omega, gramSchmidt_def, he, Finset.sum_empty, sub_zero,
        hj, pow_zero, one_mul]
    let k : Fin n := ⟨j.val-1, by omega⟩
    have hk : k.val+1 = j.val := Nat.sub_add_cancel (by omega)
    refine (ih k (by omega)).trans ?_
    rw [← hk, pow_succ (2 : ℝ) k.val, mul_assoc]
    exact mul_le_mul_of_nonneg_left (normSearch_decay hr k j hk) (by positivity)

end Reduction

/-- In the scaled matrix the norm identity holds for every trace-lattice vector. -/
private theorem normSearch_sq (V : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → InfinitePlace L)
    (x : L) (t : InfinitePlace L → ℤ) (c : Fin n → ℤ)
    (he : ∑ i, ((2 : ℝ) ^ (-t (w i)) * (V *ᵥ fun j => (c j : ℝ)) i) ^ 2 =
      ∑ u, ((2 : ℝ) ^ (-t u) * u x) ^ 2) :
    ‖normSearch_image (normSearch_scale (fun i => -t (w i)) * V) c‖ ^ 2 =
      ∑ u, ((2 : ℝ) ^ (-t u) * u x) ^ 2 := by
  rw [normSearch_image, normSearch_comp, EuclideanSpace.real_norm_sq_eq, ← he]
  apply Finset.sum_congr rfl
  intro i _
  change ((Matrix.diagonal _ *ᵥ (V *ᵥ fun j => (c j : ℝ))) i) ^ 2 = _
  rw [mulVec_diagonal]

/-- A common dyadic lattice works simultaneously for every element of one scale class. -/
private theorem normSearch_dyadic (pb : PowerBasis ℚ L) (hi : IsIntegral ℤ pb.gen)
    {d : ℤ} (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) (hm : 0 < d.natAbs)
    (hM : d.natAbs ≤ 2 ^ (12 * U ^ 4))
    (hc : ∀ (σ : L →+* ℂ) (i : Fin pb.dim), ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2))
    (hn : finrank ℚ L ≤ U) (hb : b ≤ U) (t : InfinitePlace L → ℤ)
    (ht : ∀ w, |t w| ≤ ((finrank ℚ L * 2 ^ b : ℕ) : ℤ))
    (hs : (∑ w, t w * w.mult) ≤ (finrank ℚ L : ℤ) + b) :
    let T := finrank ℚ L * 2 ^ b
    let P := 20 * U ^ 5
    ∃ A : Matrix (Fin pb.dim) (Fin pb.dim) ℝ, Function.Injective (toEuclideanLin A) ∧
      (∀ i j, ∃ a : ℤ, (2 : ℝ) ^ (2*T+P+2*U+1+T) * A i j = a) ∧
      (∀ c, normSearch_image A c ≠ 0 → 1 ≤ (2 : ℝ) ^ (P+1) * ‖normSearch_image A c‖) ∧
      ∀ x : L, (∀ w, (2 : ℝ) ^ (-t w) * w x ≤ 1) → ∀ c : Fin pb.dim → ℤ,
        ∑ i, c i • pb.gen ^ i.val = (d.natAbs : L) * x →
        ‖normSearch_image A c‖ ≤ 2 * Real.sqrt pb.dim := by
  intro T P
  obtain ⟨V, w, hdet, hv, he⟩ := normSearch_matrix pb hd hm hc
  have hq : nrComplexPlaces L ≤ pb.dim := by
    rw [← pb.finrank]
    exact (Fintype.card_subtype_le _).trans normSearch_places
  have hn' : pb.dim ≤ U := by rwa [← pb.finrank]
  have hu : 0 < U := (finrank_pos (R := ℚ) (M := L)).trans_le hn
  obtain ⟨hd₀, hcon⟩ := normSearch_condition hm hM hn' hu hq V hdet hv
  let u := fun i => -t (w i)
  have hu' (i) : |u i| ≤ (T : ℤ) := by rw [show u i = _ from rfl, abs_neg]; exact ht _
  let W := normSearch_scale u * V
  have hinv (x) : ‖x‖ ≤ (2 : ℝ) ^ (T+P) * ‖toEuclideanLin W x‖ :=
    (normSearch_scaled_condition hu' V hd₀ hcon x).2
  obtain ⟨V', ha, ha'⟩ := normSearch_round V (2*T+P+2*U+1)
  let A := normSearch_scale u * V'
  have hcomp (x) : ‖toEuclideanLin W x‖ ≤ 2 * ‖toEuclideanLin A x‖ ∧
      ‖toEuclideanLin A x‖ ≤ 2 * ‖toEuclideanLin W x‖ :=
    normSearch_compare (normSearch_precision hn' hu' hinv ha x).2
  have hinj : Function.Injective (toEuclideanLin A) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := (hinv x).trans (mul_le_mul_of_nonneg_left (hcomp x).1 (by positivity))
    rw [hx, norm_zero, mul_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hsq (x : L) (c : Fin pb.dim → ℤ)
      (hx : ∑ i, c i • pb.gen ^ i.val = (d.natAbs : L) * x) :
      ‖normSearch_image W c‖ ^ 2 = ∑ v, ((2 : ℝ) ^ (-t v) * v x) ^ 2 :=
    normSearch_sq V w x t c (he x c hx t)
  refine ⟨A, hinj, normSearch_clear hu' ha', ?_, ?_⟩
  · intro c hne
    let x := (∑ i, c i • pb.gen ^ i.val) / (d.natAbs : L)
    have hx : ∑ i, c i • pb.gen ^ i.val = (d.natAbs : L) * x :=
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')).symm
    have hx₀ : x ≠ 0 := by
      intro hz
      have huniq := (normSearch_coords pb hi d.natAbs x).mp (by rw [hz, mul_zero]; exact zero_mem _)
      have heq : c = 0 := huniq.unique hx (by simp [hz])
      apply hne
      rw [heq, normSearch_image, show WithLp.toLp 2 (fun i => ((0 : Fin pb.dim → ℤ) i : ℝ)) =
        (0 : EuclideanSpace ℝ (Fin pb.dim)) by ext; simp, map_zero]
    have hint : IsIntegral ℤ ((d.natAbs : L) * x) := by
      rw [← hx]
      exact IsIntegral.sum _ (fun i _ => (hi.pow _).zsmul _)
    have hl (v : InfinitePlace L) : (2 : ℝ) ^ (-t v) * v x ≤ ‖normSearch_image W c‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [hsq x c hx]
      exact Finset.single_le_sum (f := fun u => ((2 : ℝ) ^ (-t u) * u x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
    have h := normSearch_separation hm hM hn hb hs hx₀ hint (norm_nonneg _) hl
    rw [pow_succ, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (hcomp _).1 (by positivity))
  intro x hx c hcx
  refine (hcomp _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply Real.le_sqrt_of_sq_le
  change ‖normSearch_image W c‖ ^ 2 ≤ _
  rw [hsq x c hcx]
  have h (v : InfinitePlace L) : ((2 : ℝ) ^ (-t v) * v x) ^ 2 ≤ 1 := by
    exact pow_le_one₀ (by rw [← v.norm_embedding_eq]; positivity) (hx v)
  refine (Finset.sum_le_sum (fun v _ => h v)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← pb.finrank]
  exact_mod_cast (normSearch_places (L := L))

/-- The finite scale search uses both the coordinate box and the weighted sum. -/
private def normSearch_tuples (L : Type) [Field L] [NumberField L] (b : ℕ) :
    Set (InfinitePlace L → ℤ) :=
  {t | (∀ w, |t w| ≤ ((finrank ℚ L * 2 ^ b : ℕ) : ℤ)) ∧
    (∑ w, t w * w.mult) ≤ (finrank ℚ L : ℤ) + b}

/-- Fix one approximation and one reduced basis for the entire scale class. -/
private theorem normSearch_setup (pb : PowerBasis ℚ L) (hi : IsIntegral ℤ pb.gen)
    {d : ℤ} (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) (hm : 0 < d.natAbs)
    (hM : d.natAbs ≤ 2 ^ (12 * U ^ 4))
    (hc : ∀ (σ : L →+* ℂ) (i : Fin pb.dim), ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2))
    (hn : finrank ℚ L ≤ U) (hb : b ≤ U) (hu : 2 ≤ U) (t : normSearch_tuples L b) :
    ∃ (A : Matrix (Fin pb.dim) (Fin pb.dim) ℝ)
      (v : Fin pb.dim → EuclideanSpace ℝ (Fin pb.dim)),
      Function.Injective (normSearch_image A) ∧ LinearIndependent ℝ v ∧
      (∀ i, 2 * Real.sqrt pb.dim / ‖InnerProductSpace.gramSchmidt ℝ v i‖ ≤
        (2 : ℝ) ^ (24 * U ^ 5)) ∧
      ∀ x : L, IsIntegral ℤ x → (∀ w, (2 : ℝ) ^ (-t.val w) * w x ≤ 1) →
        ∃ (c m : Fin pb.dim → ℤ), ∑ i, c i • pb.gen ^ i.val = (d.natAbs : L) * x ∧
          normSearch_image A c = ∑ i, m i • v i ∧ ‖∑ i, m i • v i‖ ≤ 2 * Real.sqrt pb.dim := by
  obtain ⟨A, ha, hclear, hmin, hball⟩ :=
    normSearch_dyadic pb hi hd hm hM hc hn hb t.val t.property.1 t.property.2
  obtain ⟨v, hv, hr, he⟩ := normSearch_reduced ha _ hclear
  have hvmin (i) : 1 ≤ (2 : ℝ) ^ (20 * U ^ 5 + 1) * ‖v i‖ := by
    obtain ⟨c, hc'⟩ := (he (v i)).mp ((Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (Submodule.subset_span ⟨i, rfl⟩))
    rw [← hc']
    exact hmin c (by rw [hc']; exact hv.ne_zero _)
  refine ⟨A, v, normSearch_image_inj ha, hv,
    normSearch_level (by rwa [← pb.finrank]) hu hv hr hvmin, fun x hx htx => ?_⟩
  obtain ⟨c, hc', _⟩ := (normSearch_coords pb hi d.natAbs x).mp (normSearch_trace pb hi hd hx)
  obtain ⟨m, hm'⟩ := (he _).mpr ⟨c, rfl⟩
  exact ⟨c, m, hc', hm'.symm, hm'.symm ▸ hball x htx c hc'⟩

/-- Reverse closed intervals, ball test, integral change of basis and the exact filter. -/
private def normSearch_accept (D : Packet) (b M : ℕ) (pb : PowerBasis ℚ D.L)
    (A : Matrix (Fin pb.dim) (Fin pb.dim) ℝ)
    (v : Fin pb.dim → EuclideanSpace ℝ (Fin pb.dim)) (x : D.L) (m : Fin pb.dim → ℤ) : Prop :=
  (∀ i, |(m i : ℝ) + ∑ j ∈ Finset.Ioi i, (m j : ℝ) * normSearch_mu v i (v j)| ≤
    2 * Real.sqrt pb.dim / ‖InnerProductSpace.gramSchmidt ℝ v i‖) ∧
  ‖∑ i, m i • v i‖ ≤ 2 * Real.sqrt pb.dim ∧
  (∃ c : Fin pb.dim → ℤ, normSearch_image A c = ∑ i, m i • v i ∧
    ∑ i, c i • pb.gen ^ i.val = (M : D.L) * x) ∧ SmallNorm D b x

/-- Filtering the union of the dyadic searches gives exactly the desired set. -/
private theorem normSearch_exact (D : Packet) (b M : ℕ) (pb : PowerBasis ℚ D.L)
    (A : normSearch_tuples D.L b → Matrix (Fin pb.dim) (Fin pb.dim) ℝ)
    (v : normSearch_tuples D.L b → Fin pb.dim → EuclideanSpace ℝ (Fin pb.dim))
    (hv : ∀ t, LinearIndependent ℝ (v t))
    (hcov : ∀ t : normSearch_tuples D.L b, ∀ x : D.L, IsIntegral ℤ x →
      (∀ w, (2 : ℝ) ^ (-t.val w) * w x ≤ 1) →
        ∃ (c m : Fin pb.dim → ℤ), ∑ i, c i • pb.gen ^ i.val = (M : D.L) * x ∧
          normSearch_image (A t) c = ∑ i, m i • v t i ∧ ‖∑ i, m i • v t i‖ ≤ 2 * Real.sqrt pb.dim) :
    {x | SmallNorm D b x} = {x | ∃ t m, normSearch_accept D b M pb (A t) (v t) x m} := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hs, htx⟩ := normSearch_scales hx
    let u : normSearch_tuples D.L b := ⟨t, ht, hs⟩
    obtain ⟨c, m, hc, he, hb⟩ := hcov u x hx.2.1 htx
    refine ⟨u, m, fun i => ?_, hb, ⟨c, he, hc⟩, hx⟩
    rw [← normSearch_expand (hv u)]
    exact normSearch_interval (hv u) i hb
  rintro ⟨t, m, h⟩
  exact h.2.2.2

/-- Integer floor labels stay in the closed symmetric box, including its endpoints. -/
private theorem normSearch_floor {x : ℝ} {H : ℕ} (hx : |x| ≤ H) :
    ⌊x⌋ ∈ Set.Icc (-(H : ℤ)) (H : ℤ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  exact ⟨Int.le_floor.mpr (by push_cast; exact hl), (Int.floor_le_floor hu).trans_eq
    (Int.floor_natCast _)⟩

/-- Labels are injective on accepted outputs for a fixed scale and reduced basis. -/
private theorem normSearch_unique {D : Packet} {M : ℕ} (hm : 0 < M) (pb : PowerBasis ℚ D.L)
    {A : Matrix (Fin pb.dim) (Fin pb.dim) ℝ}
    {v : Fin pb.dim → EuclideanSpace ℝ (Fin pb.dim)}
    (ha : Function.Injective (normSearch_image A)) (hv : LinearIndependent ℝ v)
    {x y : D.L} {m p : Fin pb.dim → ℤ}
    (hx : normSearch_accept D b M pb A v x m) (hy : normSearch_accept D b M pb A v y p)
    (he : ∀ i, ⌊normSearch_mu v i (∑ j, m j • v j)⌋ =
      ⌊normSearch_mu v i (∑ j, p j • v j)⌋) : x = y := by
  obtain ⟨c, hc, hx'⟩ := hx.2.2.1
  obtain ⟨d, hd, hy'⟩ := hy.2.2.1
  have hmp := normSearch_decode hv m p he
  have hcd := ha (hc.trans (by rw [hmp, hd]))
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (M : D.L) ≠ 0)
  rw [← hx', ← hy', hcd]

/-- The signed alphabet of radius N has exactly 2N+1 entries. -/
private theorem normSearch_card (N : ℕ) :
    Fintype.card (Set.Icc (-(N : ℤ)) (N : ℤ)) = 2*N+1 := by
  rw [Fintype.card_Icc, Int.card_Icc]
  omega

/-- Encode the scale and n reversed choices together. This proves finiteness
independently of the convention for the natural cardinal of an infinite set. -/
private theorem normSearch_count (D : Packet) (pb : PowerBasis ℚ D.L) (hi : IsIntegral ℤ pb.gen)
    {d : ℤ} (hd : (d : ℚ) = Algebra.discr ℚ pb.basis) (hm : 0 < d.natAbs)
    (hM : d.natAbs ≤ 2 ^ (12 * U ^ 4))
    (hc : ∀ (σ : D.L →+* ℂ) (i : Fin pb.dim), ‖σ (pb.gen ^ i.val)‖ ≤ (2 : ℝ) ^ (2 * U ^ 2))
    (hn : finrank ℚ D.L ≤ U) (hb : b ≤ U) (hu : 2 ≤ U) :
    let n := finrank ℚ D.L
    let T := n * 2 ^ b
    let H := 2 ^ (24 * U ^ 5)
    bounded {x | SmallNorm D b x} ((2*T+1)^n * (2*H+1)^n) := by
  intro n T H
  choose A v ha hv hlev hcov using normSearch_setup pb hi hd hm hM hc hn hb hu
  have he := normSearch_exact D b d.natAbs pb A v hv hcov
  let S := {x | SmallNorm D b x}
  have hs (x : S) : ∃ t m, normSearch_accept D b d.natAbs pb (A t) (v t) x.val m := by
    have h := x.property
    change x.val ∈ {x | SmallNorm D b x} at h
    rw [he] at h
    exact h
  choose t m h using hs
  let labels := fun (u : normSearch_tuples D.L b) (p : Fin pb.dim → ℤ) (i : Fin pb.dim) =>
    ⌊normSearch_mu (v u) i (∑ j, p j • v u j)⌋
  have hl (x : S) (i : Fin pb.dim) : labels (t x) (m x) i ∈ Set.Icc (-(H : ℤ)) (H : ℤ) := by
    apply normSearch_floor
    rw [normSearch_expand (hv _)]
    refine ((h x).1 i).trans ((hlev _ _).trans ?_)
    unfold H
    push_cast
    exact le_rfl
  let code : S → (InfinitePlace D.L → Set.Icc (-(T : ℤ)) (T : ℤ)) ×
      (Fin pb.dim → Set.Icc (-(H : ℤ)) (H : ℤ)) :=
    fun x => (fun w => ⟨(t x).val w, abs_le.mp ((t x).property.1 w)⟩,
      fun i => ⟨labels (t x) (m x) i, hl x i⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have ht : t x = t y := by
      apply Subtype.ext
      funext w
      exact congrArg (fun z => (z.1 w).val) hxy
    have heq : labels (t x) (m x) = labels (t y) (m y) := by
      funext i
      exact congrArg (fun z => (z.2 i).val) hxy
    have hx := h x
    rw [ht] at hx heq
    exact Subtype.ext (normSearch_unique hm pb (ha _) (hv _) hx (h y) (congrFun heq))
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective code hinj), ?_⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective code hinj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    normSearch_card, normSearch_card, Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) normSearch_places)
    (le_of_eq (by rw [show pb.dim = n from pb.finrank.symm]))

/-- Both alphabets have polynomial bit length, uniformly over the input field. -/
private theorem normSearch_budget (hn : n ≤ U) (hb : b ≤ U) (hu : 2 ≤ U) :
    (2*(n*2^b)+1)^n * (2*2^(24*U^5)+1)^n ≤ 2^(30*U^6) := by
  have h₁ : 2*(n*2^b)+1 ≤ 2^(4*U) := by
    have h := Nat.mul_le_mul (hn.trans Nat.lt_two_pow_self.le)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    rw [← pow_add] at h
    refine le_trans (b := 2^(U+U+2)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add _ _ 2]
    have : 0 < 2^(U+U) := by positivity
    omega
  have h₂ : 2*2^(24*U^5)+1 ≤ 2^(26*U^5) := by
    have h : 0 < U^5 := by positivity
    refine le_trans (b := 2^(24*U^5+2)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add 2 (24*U^5) 2]
    have : 0 < 2^(24*U^5) := by positivity
    omega
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left h₁ n) (Nat.pow_le_pow_left h₂ n)).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h₃ : 4 * U * n ≤ 4 * U ^ 6 := by
    rw [show 6 = 1+5 from rfl, pow_add, pow_one, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (hn.trans (Nat.le_self_pow (by decide) U))
  have h₄ : 26 * U ^ 5 * n ≤ 26 * U ^ 6 :=
    (Nat.mul_le_mul_left _ hn).trans_eq (by ring)
  omega

end NormSearch

/-- pp. 40–41. Use the trace lattice, logarithmic size tuples and successive
coordinate bounds in the reduced basis. -/
theorem smallNormEnumeration (r j : ℕ) : NormBudget r j := by
  let m := max 6 (max r j)
  refine ⟨6 * m + 5, fun f D h => ?_⟩
  let s := denseSize f + 2
  let U := s ^ m
  have hs : 2 ≤ s := Nat.le_add_left _ _
  have hs' : 0 < s := by omega
  have hu : 2 ≤ U := hs.trans (Nat.le_self_pow (by unfold m; omega) s)
  have ha : budget f r ≤ U :=
    Nat.pow_le_pow_right hs' ((le_max_left r j).trans (le_max_right _ _))
  have hb : budget f j ≤ U :=
    Nat.pow_le_pow_right hs' ((le_max_right r j).trans (le_max_right _ _))
  have hn : Module.finrank ℚ D.L ≤ U := by
    have hd := (Elimination.denseBounds f).1
    have hds : f.totalDegree ≤ s := by unfold s; omega
    have h24 : 24 ≤ s ^ 5 :=
      (by decide : 24 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hs _)
    refine h.1.trans ((Nat.mul_le_mul h24 hds).trans ?_)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hs' (le_max_left _ _)
  have hN : 30 * U ^ 6 ≤ budget f (6 * m + 5) := by
    change 30 * (s ^ m) ^ 6 ≤ s ^ (6 * m + 5)
    rw [mul_comm 6 m, pow_add, pow_mul, mul_comm 30]
    exact Nat.mul_le_mul_left _ ((by decide : 30 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left hs _))
  obtain ⟨pb, hi, hc, _⟩ := h.2
  obtain ⟨d, hd, hm, hM, he⟩ := normSearch_discr pb (by rwa [← pb.finrank]) hi ha hc
  obtain ⟨hfin, hcard⟩ := normSearch_count D pb hi hd hm hM he hn hb hu
  exact ⟨hfin, hcard.trans ((normSearch_budget hn hb hu).trans
    (Nat.pow_le_pow_right (by decide) hN))⟩

def FibreBudget (r j : ℕ) : Prop :=
  ∃ l : ℕ, ∀ f D, Presented f (budget f r) D → ∀ x, coordinate D (budget f j) x →
    bounded (fibre f D x) (2 ^ budget f l) ∧
    ∀ P ∈ fibre f D x, ∀ i, (P i).natAbs < 2 ^ (2 ^ budget f l : ℕ)

section Recovery

variable {L : Type} [Field L] [NumberField L]

/-- Project each coefficient to the power basis. At integral points, vanishing is
equivalent to the simultaneous vanishing of the rational components. -/
private theorem power_components (pb : PowerBasis ℚ L) (G : MvPolynomial (Fin 2) L) :
    ∃ p : Fin pb.dim → MvPolynomial (Fin 2) ℚ,
      G = ∑ k, C (pb.basis k) * MvPolynomial.map (algebraMap ℚ L) (p k) ∧
      (∀ k, (MvPolynomial.map (algebraMap ℚ L) (p k)).support ⊆ G.support) ∧
      ∀ P : Point, eval (fun i => (P i : L)) G = 0 ↔
        ∀ k, eval (fun i => (P i : ℚ)) (p k) = 0 := by
  let p (k : Fin pb.dim) : MvPolynomial (Fin 2) ℚ :=
    AddMonoidAlgebra.map (pb.basis.coord k).toAddMonoidHom G
  have coeffs (k) (m) : (p k).coeff m = pb.basis.repr (G.coeff m) k := by
    rw [show p k = _ from rfl, coeff_addMonoidAlgebraMap]
    rfl
  have expand : G = ∑ k, C (pb.basis k) * MvPolynomial.map (algebraMap ℚ L) (p k) := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_sum, ← pb.basis.sum_repr (G.coeff m)]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_C_mul, coeff_map, coeffs, Algebra.smul_def, mul_comm]
  refine ⟨p, expand, ?_, ?_⟩
  · intro k m hm
    rw [mem_support_iff, coeff_map, coeffs] at hm
    exact mem_support_iff.mpr fun hz => hm (by simp [hz])
  intro P
  have ev (k) :
      eval (fun i => (P i : L)) (MvPolynomial.map (algebraMap ℚ L) (p k)) =
        algebraMap ℚ L (eval (fun i => (P i : ℚ)) (p k)) := by
    rw [MvPolynomial.map_eval]
    simp only [Function.comp_def, map_intCast]
  have he : eval (fun i => (P i : L)) G =
      ∑ k, eval (fun i => (P i : ℚ)) (p k) • pb.basis k := by
    rw [expand, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, eval_C, ev, Algebra.smul_def, mul_comm]
  rw [he]
  exact ⟨Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _,
    fun h => Finset.sum_eq_zero fun k _ => by rw [h, zero_smul]⟩

/-- On an irreducible curve use one component for elimination. Otherwise
the original linear combination is already coprime. Retest all components. -/
private theorem select_component {F G : MvPolynomial (Fin 2) L}
    (pb : PowerBasis ℚ L) (hfg : IsRelPrime F G) :
    ∃ (p : Fin pb.dim → MvPolynomial (Fin 2) ℚ) (Q : MvPolynomial (Fin 2) L),
      IsRelPrime F Q ∧ Q.totalDegree ≤ G.totalDegree ∧
      (Irreducible F → ∃ k, Q = MvPolynomial.map (algebraMap ℚ L) (p k)) ∧
      ∀ P : Point, (eval (fun i => (P i : L)) G = 0 ↔
        ∀ k, eval (fun i => (P i : ℚ)) (p k) = 0) ∧
        (eval (fun i => (P i : L)) G = 0 → eval (fun i => (P i : L)) Q = 0) := by
  obtain ⟨p, he, hs, hv⟩ := power_components pb G
  by_cases hi : Irreducible F
  · have hex : ∃ k, ¬ F ∣ MvPolynomial.map (algebraMap ℚ L) (p k) := by
      by_contra! hd
      apply hi.isRelPrime_iff_not_dvd.mp hfg
      rw [he]
      exact Finset.dvd_sum (fun k _ => dvd_mul_of_dvd_right (hd k) _)
    obtain ⟨k, hk⟩ := hex
    refine ⟨p, _, hi.isRelPrime_iff_not_dvd.mpr hk, totalDegree_le_of_support_subset (hs k),
      fun _ => ⟨k, rfl⟩, fun P => ⟨hv P, fun h => ?_⟩⟩
    have hz := congrArg (algebraMap ℚ L) ((hv P).mp h k)
    rw [MvPolynomial.map_eval, map_zero] at hz
    simpa only [Function.comp_def, map_intCast] using hz
  · exact ⟨p, G, hfg, le_rfl, fun h => (hi h).elim, fun P => ⟨hv P, id⟩⟩

open Polynomial in
/-- In either variable a single nonzero resultant works for all common zeros.
The Sylvester determinant has at most 2H factors of degree at most H per term. -/
private theorem projection_polynomial {K : Type} [Field K]
    {F Q : MvPolynomial (Fin 2) K} {H : ℕ} (hf : F ≠ 0) (hr : IsRelPrime F Q)
    (hF : F.totalDegree ≤ H) (hQ : Q.totalDegree ≤ H) (i : Fin 2) :
    ∃ R : K[X], R ≠ 0 ∧ R.natDegree ≤ 2 * H ^ 2 ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P F = 0 → MvPolynomial.eval P Q = 0 →
        R.IsRoot (P i) := by
  let e := Equiv.swap i (1 : Fin 2)
  obtain ⟨E, heval, he⟩ := split_vars K e
  have degrees (G : MvPolynomial (Fin 2) K) (hd : G.totalDegree ≤ H) :
      (E G).natDegree ≤ H ∧ ∀ k, ((E G).coeff k).natDegree ≤ H := by
    have hz (k j : ℕ) (h : H < k + j) : ((E G).coeff k).coeff j = 0 := by
      rw [he]
      by_contra hn
      have ht := (triangle (MvPolynomial.mem_support_iff.mpr hn)).trans
        ((MvPolynomial.totalDegree_rename_le _ G).trans hd)
      exact h.not_ge (by simpa [exponent] using ht)
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      ext j
      rw [hz k j (by omega), Polynomial.coeff_zero]
    · exact fun k => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hz k j (by omega)
  let f := E F
  let g := E Q
  have hn : f ≠ 0 := (map_ne_zero_iff E E.injective).mpr hf
  have hfg : IsRelPrime f g := by
    apply IsRelPrime.of_map E.symm
    simpa [f, g] using hr
  refine ⟨resultant f g, resultant_ne hn hfg, ?_, ?_⟩
  · let N := f.natDegree + g.natDegree
    let A := sylvester f g f.natDegree g.natDegree
    obtain ⟨hm, hf'⟩ := degrees F hF
    obtain ⟨hn', hg'⟩ := degrees Q hQ
    have hN : N ≤ 2 * H := by rw [two_mul]; exact Nat.add_le_add hm hn'
    have entries (r k : Fin N) : (A r k).natDegree ≤ H := by
      refine Fin.addCases (m := f.natDegree) (n := g.natDegree) (fun l => ?_) (fun l => ?_) k
      · simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left]
        split
        · exact hg' _
        · simp
      · simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right]
        split
        · exact hf' _
        · simp
    change A.det.natDegree ≤ _
    rw [Matrix.det_apply]
    apply natDegree_sum_le_of_forall_le
    intro π _
    have hp : (∏ k, A (π k) k).natDegree ≤ 2 * H ^ 2 := by
      refine (natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin N, H := Finset.sum_le_sum (fun k _ => entries _ _)
        _ = N * H := by simp
        _ ≤ 2 * H ^ 2 := by rw [pow_two, ← mul_assoc]; exact Nat.mul_le_mul_right _ hN
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;>
      simpa [h, Units.smul_def] using hp
  · intro P hp hq
    have h : e 1 = i := Equiv.swap_apply_right _ _
    rw [← h]
    exact resultant_root (b := P (e 0)) hfg ((heval P F).trans hp) ((heval P Q).trans hq)

/-- The two lists of distinct roots contain every integral preimage. Testing the
original equation and all components on the product gives precisely the fibre. -/
private theorem fibre_count {D : Packet} {f : Equation} {x : D.L} {H : ℕ}
    (pb : PowerBasis ℚ D.L) (hf : MvPolynomial.map (Int.castRingHom D.L) f ≠ 0)
    (hF : (MvPolynomial.map (Int.castRingHom D.L) f).totalDegree ≤ H)
    (hG : (D.A - C x * D.B).totalDegree ≤ H) :
    bounded (fibre f D x) ((2 * H ^ 2) ^ 2) := by
  classical
  let F := MvPolynomial.map (Int.castRingHom D.L) f
  let G := D.A - C x * D.B
  by_cases hr : IsRelPrime F G
  swap
  · have he : fibre f D x = ∅ := Set.eq_empty_of_forall_notMem (fun _ h => hr h.1)
    simp [bounded, he]
  obtain ⟨p, Q, hQ, hd, _, hv⟩ := select_component pb hr
  choose R hn hdeg hroot using projection_polynomial hf hQ hF (hd.trans hG)
  let s (i : Fin 2) := (R i).roots.toFinset
  let pairs := s 0 ×ˢ s 1
  let u (P : Point) : D.L × D.L := (P 0, P 1)
  have test (P : Point) : P ∈ fibre f D x ↔ u P ∈ pairs ∧ IsRelPrime F G ∧
      eval P f = 0 ∧ ∀ k, eval (fun i => (P i : ℚ)) (p k) = 0 := by
    constructor
    · rintro ⟨h, hp, hg⟩
      have hq := (hv P).2 hg
      have he := congrArg (Int.castRingHom D.L) hp
      rw [MvPolynomial.map_eval, map_zero] at he
      have hs (i) : (P i : D.L) ∈ s i :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hn i)).mpr
          (hroot i (fun j => (P j : D.L)) he hq))
      exact ⟨Finset.mem_product.mpr ⟨hs 0, hs 1⟩, h, hp, (hv P).1.mp hg⟩
    · rintro ⟨_, h, hp, ha⟩
      exact ⟨h, hp, (hv P).1.mpr ha⟩
  have hm : Set.MapsTo u (fibre f D x) (↑pairs) := fun P hp => ((test P).mp hp).1
  have hi : Set.InjOn u (fibre f D x) := by
    intro P _ P' _ h
    funext i
    fin_cases i
    · exact Int.cast_injective (α := D.L) (congrArg Prod.fst h)
    · exact Int.cast_injective (α := D.L) (congrArg Prod.snd h)
  have hc (i) : (s i).card ≤ 2 * H ^ 2 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg i))
  refine ⟨Set.Finite.of_injOn hm hi pairs.finite_toSet,
    (Set.ncard_le_ncard_of_injOn u hm hi pairs.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_product, pow_two (2 * H ^ 2)]
  exact Nat.mul_le_mul (hc 0) (hc 1)

variable {K : Type} [Field K] {a b : ℕ} {u v : K}

/-- Increasing a bit budget preserves both the denominator and conjugate bounds. -/
private theorem small.mono (hu : small a u) (hab : a ≤ b) : small b u := by
  obtain ⟨d, hd, he, hi, hn⟩ := hu
  exact ⟨d, hd, he.trans (Nat.pow_le_pow_right (by decide) hab), hi,
    fun σ => (hn σ).trans (pow_le_pow_right₀ (by norm_num) hab)⟩

/-- For an integral element, the conjugate bounds alone suffice. -/
private theorem small_integral (hi : IsIntegral ℤ u)
    (hn : ∀ σ : K →+* ℂ, ‖σ u‖ ≤ (2 : ℝ) ^ a) : small a u := by
  refine ⟨1, Nat.one_pos, Nat.one_le_pow _ _ (by decide), ?_⟩
  rw [Nat.cast_one, one_mul]
  exact ⟨hi, hn⟩

/-- Multiplication uses the product of the two clearing denominators. -/
private theorem small.mul (hu : small a u) (hv : small b v) : small (a + b) (u * v) := by
  obtain ⟨d, hd, hd', hi, hn⟩ := hu
  obtain ⟨e, he, he', hj, hm⟩ := hv
  refine ⟨d * e, Nat.mul_pos hd he, by rw [pow_add]; exact Nat.mul_le_mul hd' he', ?_⟩
  rw [Nat.cast_mul, mul_mul_mul_comm]
  refine ⟨hi.mul hj, fun σ => ?_⟩
  rw [map_mul, norm_mul, pow_add]
  exact mul_le_mul (hn σ) (hm σ) (norm_nonneg _) (by positivity)

/-- Clearing denominators for addition costs one extra bit for the two summands. -/
private theorem small.add (hu : small a u) (hv : small b v) : small (a + b + 1) (u + v) := by
  obtain ⟨d, hd, hd', hi, hn⟩ := hu
  obtain ⟨e, he, he', hj, hm⟩ := hv
  refine ⟨d * e, Nat.mul_pos hd he, ?_, ?_⟩
  · exact (Nat.mul_le_mul hd' he').trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [Nat.cast_mul, mul_add, mul_comm (d : K) (e : K), mul_assoc, mul_comm (e : K) (d : K),
    mul_assoc (d : K)]
  refine ⟨((isIntegral_natCast e).mul hi).add ((isIntegral_natCast d).mul hj), fun σ => ?_⟩
  rw [map_add]
  refine (norm_add_le _ _).trans ?_
  rw [map_mul, map_mul σ (d : K) ((e : K) * v), map_natCast, map_natCast, norm_mul, norm_mul (d : ℂ),
    Complex.norm_natCast, Complex.norm_natCast, pow_succ, mul_two, pow_add]
  apply add_le_add
  · rw [mul_comm ((2 : ℝ) ^ a)]
    exact mul_le_mul (by exact_mod_cast he') (hn σ) (norm_nonneg _) (by positivity)
  · exact mul_le_mul (by exact_mod_cast hd') (hm σ) (norm_nonneg _) (by positivity)

/-- Negation preserves the chosen denominator and its conjugate estimates. -/
private theorem small.sub (hu : small a u) (hv : small b v) : small (a + b + 1) (u - v) := by
  rw [sub_eq_add_neg]
  apply hu.add
  obtain ⟨d, hd, hd', hi, hn⟩ := hv
  refine ⟨d, hd, hd', ?_⟩
  rw [mul_neg]
  exact ⟨hi.neg, fun σ => by rw [map_neg, norm_neg]; exact hn σ⟩

/-- Repeated products add one copy of the bit budget per factor. -/
private theorem small.pow (hu : small a u) (n : ℕ) : small (n * a) (u ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact small_integral isIntegral_one (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hu

/-- Sum a finite family with a common budget, allowing one carry per addition. -/
private theorem small_sum {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, small a (g i)) :
    small (s.card * (a + 1)) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.card_empty, zero_mul]
    exact small_integral isIntegral_zero (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm (g i)]
    exact (ih.add (h i)).mono (by omega)

open Polynomial in
/-- The monic polynomial in a presentation bounds every conjugate of the
integral power-basis generator by Cauchy's root bound. -/
private theorem small_generator {θ : K} (hi : IsIntegral ℤ θ)
    (hc : ∀ n, ((minpoly ℤ θ).coeff n).natAbs ≤ 2 ^ b) : small (b + 1) θ := by
  apply small_integral hi
  intro σ
  let ι := σ.comp (algebraMap ℤ K)
  let p := (minpoly ℤ θ).map ι
  have hm : p.Monic := (minpoly.monic hi).map ι
  have hr : p.IsRoot (σ θ) := by
    have he := congrArg σ (minpoly.aeval ℤ θ)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at he
    rw [IsRoot.def, Polynomial.eval_map]
    exact he
  have hb : p.cauchyBound ≤ (2 : NNReal) ^ b + 1 := by
    rw [cauchyBound, hm.leadingCoeff, nnnorm_one, div_one]
    apply add_le_add_left
    apply Finset.sup_le
    intro n _
    apply NNReal.coe_le_coe.mp
    rw [coe_nnnorm, NNReal.coe_pow, show p = _ from rfl, Polynomial.coeff_map,
      show ι = Int.castRingHom ℂ from RingHom.ext_int _ _, Int.coe_castRingHom,
      Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hc n
  have he := NNReal.coe_le_coe.mpr ((hr.norm_lt_cauchyBound hm.ne_zero).le.trans hb)
  rw [coe_nnnorm, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_one] at he
  norm_num at he
  rw [pow_succ, mul_two]
  exact he.trans (add_le_add_right (one_le_pow₀ (by norm_num)) _)

/-- The denominator from a rational power-basis coordinate clears it in L. -/
private theorem small_rational (q : ℚ) (hn : q.num.natAbs ≤ 2 ^ b) (hd : q.den ≤ 2 ^ b) :
    small b (q : L) := by
  have he : (q.den : L) * (q : L) = (q.num : L) := by
    exact_mod_cast Rat.den_mul_eq_num q
  refine ⟨q.den, q.den_pos, hd, ?_⟩
  rw [he]
  refine ⟨isIntegral_intCast _, fun σ => ?_⟩
  rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast hn

/-- Reassemble the rational coefficients times powers of the generator. -/
private theorem small_coordinates {pb : PowerBasis ℚ L} {z : L}
    (hg : small (b + 1) pb.gen) (hz : shortCoordinates b pb z) :
    small (pb.dim * (b + pb.dim * (b + 1) + 1)) z := by
  obtain ⟨r, hr, rfl⟩ := hz
  have h (i : Fin pb.dim) : small (b + pb.dim * (b + 1)) ((r i : L) * pb.gen ^ i.val) :=
    (small_rational _ (hr i).1 (hr i).2).mul
      ((hg.pow i.val).mono (Nat.mul_le_mul_right _ i.isLt.le))
  simpa only [Finset.card_univ, Fintype.card_fin] using small_sum Finset.univ _ h

/-- Clear the division in (10.3) by 4α². For a branch value use denominator one. -/
private theorem coordinate_fraction {D : Packet} {x : D.L} {S : ℕ}
    (hs : 2 ≤ S) (hb : 2 ^ b ≤ S) (he : ∀ i, small S (D.e i)) (hx : coordinate D b x) :
    ∃ T : D.L, T ≠ 0 ∧ small (3 * S) T ∧ small (12 * S + 5) (T * x) := by
  rcases hx with ⟨i, rfl⟩ | ⟨α, ⟨ha, hi, _, hn⟩, rfl⟩
  · refine ⟨1, one_ne_zero, small_integral isIntegral_one ?_, ?_⟩
    · intro σ
      rw [map_one, norm_one]
      exact one_le_pow₀ (by norm_num)
    · rw [one_mul]
      exact (he i).mono (by omega)
  have hα : small S α := (small_integral hi hn).mono hb
  have h4 : small 2 (4 : D.L) := by
    rw [show (4 : D.L) = ((4 : ℕ) : D.L) by norm_num]
    apply small_integral (isIntegral_natCast _)
    intro σ
    rw [map_natCast, Complex.norm_natCast]
    norm_num
  let T := 4 * α ^ 2
  have hT : small (3 * S) T := (h4.mul (hα.pow 2)).mono (by omega)
  have hn' := (hT.mul (he 0)).add ((((hα.pow 2).add (he 1)).sub (he 0)).pow 2)
  refine ⟨T, mul_ne_zero (by norm_num) (pow_ne_zero 2 ha), hT, ?_⟩
  have heq : T * (D.e 0 + (α + (D.e 1 - D.e 0) / α) ^ 2 / 4) =
      T * D.e 0 + (α ^ 2 + D.e 1 - D.e 0) ^ 2 := by
    unfold T
    field_simp
    ring
  rw [heq]
  exact hn'.mono (by omega)

/-- Clearing a nonzero scalar preserves both the coprimality test and the zero set. -/
private theorem scale_equations {F G : MvPolynomial (Fin 2) K} {T : K} (ht : T ≠ 0) :
    (IsRelPrime F (C T * G) ↔ IsRelPrime F G) ∧
    ∀ P : Fin 2 → K, eval P (C T * G) = 0 ↔ eval P G = 0 := by
  refine ⟨isRelPrime_mul_unit_left_right ((isUnit_iff_ne_zero.mpr ht).map C), fun P => ?_⟩
  rw [map_mul, eval_C, mul_eq_zero, or_iff_right ht]

/-- Apply the two numerator bounds coefficientwise to TA − (Tx)B. -/
private theorem small_scaled_form {D : Packet} {x T : D.L} {S : ℕ} (hs : 2 ≤ S)
    (ht : small (3 * S) T) (hn : small (12 * S + 5) (T * x))
    (ha : ∀ m, small S (D.A.coeff m)) (hb : ∀ m, small S (D.B.coeff m)) (m) :
    small (32 * S) ((C T * (D.A - C x * D.B)).coeff m) := by
  rw [mul_sub, ← mul_assoc, ← map_mul, coeff_sub, coeff_C_mul, coeff_C_mul]
  exact ((ht.mul (ha m)).sub (hn.mul (hb m))).mono (by omega)

/-- Clear the remaining coefficient denominators and use the integral
resultant bound for either coordinate of any surviving point. -/
private theorem fibre_height {D : Packet} {f : Equation} {x : D.L} {H S U : ℕ}
    (hs : 2 ≤ S) (hb : 2 ^ b ≤ S) (hd : denseSize f ≤ U)
    (hu : H + 1 ≤ U) (hU : 32 * S * H ^ 2 ≤ U)
    (hf : MvPolynomial.map (Int.castRingHom D.L) f ≠ 0)
    (hF : (MvPolynomial.map (Int.castRingHom D.L) f).totalDegree ≤ H)
    (hG : (D.A - C x * D.B).totalDegree < H)
    (ha : ∀ m, small S (D.A.coeff m)) (hc : ∀ m, small S (D.B.coeff m))
    (he : ∀ i, small S (D.e i)) (hx : coordinate D b x) :
    ∀ P ∈ fibre f D x, ∀ i, (P i).natAbs ≤ 2 ^ (10 * H * U) := by
  obtain ⟨T, ht, hT, hn⟩ := coordinate_fraction hs hb he hx
  let F := MvPolynomial.map (Int.castRingHom D.L) f
  let G := D.A - C x * D.B
  have hdeg (z : D.L) : (C z * G).totalDegree < H := by
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    exact hG
  obtain ⟨c, hpos, hcg⟩ := clear_coeffs (hdeg T) (small_scaled_form hs hT hn ha hc) hU
  let z := (c : D.L) * T
  have hz : z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') ht
  have eq : C (c : D.L) * (C T * G) = C z * G := by rw [← mul_assoc, ← map_mul]
  rw [eq] at hcg
  have hcf (m) : IsIntegral ℤ (F.coeff m) ∧
      ∀ σ : D.L →+* ℂ, ‖σ (F.coeff m)‖ ≤ (2 : ℝ) ^ U := by
    unfold F
    rw [coeff_map, Int.coe_castRingHom]
    refine ⟨isIntegral_intCast _, fun σ => ?_⟩
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast ((Elimination.denseBounds f).2 m).trans (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨hr, hv⟩ := scale_equations (F := F) (G := G) hz
  rintro P ⟨hrel, hp, hg⟩ i
  have hf₀ : eval (fun j => (P j : D.L)) F = 0 := by
    have hh := congrArg (Int.castRingHom D.L) hp
    rw [MvPolynomial.map_eval, map_zero] at hh
    exact hh
  obtain ⟨R, hR, hroot, hcoeff⟩ := coordinate_resultant hu hf (hr.mpr hrel)
    hf₀ ((hv _).mpr hg) hF (hdeg z).le hcf hcg i
  exact integer_root_bound hR hroot hcoeff

/-- Absorb the sum of the bit budgets of the power-basis terms into W. -/
private theorem presentation_cost {t n r j : ℕ} (ht : 2 ≤ t) (hn : n ≤ t ^ 6) :
    n * (t ^ r + n * (t ^ r + 1) + 1) ≤ t ^ (r + j + 15) := by
  have ht' : 0 < t := by omega
  have h6 := Nat.one_le_pow 6 t ht'
  have hr := Nat.one_le_pow r t ht'
  have h3 : 4 ≤ t ^ 3 := (by decide : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left ht _)
  calc
    _ = n * ((n + 1) * (t ^ r + 1)) := by ring
    _ ≤ t ^ 6 * ((2 * t ^ 6) * (2 * t ^ r)) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul (by omega) (by omega))
    _ = 4 * t ^ (r + 12) := by rw [pow_add]; ring
    _ ≤ t ^ 3 * t ^ (r + 12) := Nat.mul_le_mul_right _ h3
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right ht' (by omega)

/-- One exponent dominates both the product of root counts and the strict
bit bound from the resultant with cleared coefficients. -/
private theorem recovery_cost {t W : ℕ} (ht : 2 ≤ t) (hw : t ^ 15 ≤ W) :
    let H := t ^ 2
    let S := 2 ^ W
    let U := 32 * S * H ^ 2
    2 ≤ S ∧ H + 1 ≤ U ∧ (2 * H ^ 2) ^ 2 ≤ 2 ^ (t * W) ∧
      10 * H * U < 2 ^ (t * W) := by
  intro H S U
  have ht' : 0 < t := by omega
  have hW : W < S := Nat.lt_two_pow_self
  have hs : 2 ≤ S := (ht.trans (Nat.le_self_pow (by decide) _)).trans (hw.trans hW.le)
  have hH : 0 < H := by unfold H; positivity
  have hU : H + 1 ≤ U := by
    have hh : H ≤ H ^ 2 := Nat.le_self_pow (by decide) _
    exact (show H + 1 ≤ 2 * H by omega).trans (Nat.mul_le_mul (by omega) hh)
  refine ⟨hs, hU, ?_, ?_⟩
  · calc
      (2 * H ^ 2) ^ 2 = 4 * t ^ 8 := by unfold H; ring
      _ ≤ t ^ 7 * t ^ 8 := Nat.mul_le_mul_right _
        ((by decide : 4 ≤ 2 ^ 7).trans (Nat.pow_le_pow_left ht _))
      _ = t ^ 15 := (pow_add t 7 8).symm
      _ ≤ W := hw
      _ ≤ S := hW.le
      _ ≤ 2 ^ (t * W) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ ht')
  · have h9 : 320 < t ^ 9 := (by decide : 320 < 2 ^ 9).trans_le (Nat.pow_le_pow_left ht _)
    have hlt : 320 * t ^ 6 < S :=
      (Nat.mul_lt_mul_of_pos_right h9 (by positivity : 0 < t ^ 6)).trans
        (by rw [← pow_add]; exact hw.trans_lt hW)
    calc
      10 * H * U = (320 * t ^ 6) * S := by unfold U H; ring
      _ < S * S := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ = 2 ^ (2 * W) := by rw [two_mul, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ht)

end Recovery

/-- p. 42. Resolve the power-basis coordinates of A − xB, use a coprime
component and both resultants, and bound the integer roots and their lengths. -/
theorem recoverPreimages (r j : ℕ) : FibreBudget r j := by
  refine ⟨r + j + 16, fun f D hD x hx => ?_⟩
  let t := denseSize f + 2
  let H := t ^ 2
  let W := t ^ (r + j + 15)
  let S := 2 ^ W
  let U := 32 * S * H ^ 2
  have ht : 2 ≤ t := Nat.le_add_left _ _
  have ht' : 0 < t := by omega
  have hw : t ^ 15 ≤ W := Nat.pow_le_pow_right ht' (by omega)
  have hbudget : budget f (r + j + 16) = t * W := pow_succ' t (r + j + 15)
  rw [hbudget]
  obtain ⟨hs, hu, hcount, hbits⟩ := recovery_cost ht hw
  obtain ⟨hd, pb, hi, hc, hforms, he⟩ := hD
  obtain ⟨ha, hA⟩ := hforms D.A (by simp)
  obtain ⟨hb, hB⟩ := hforms D.B (by simp)
  have hpos := Module.finrank_pos (R := ℚ) (M := D.L)
  have hdense := (Elimination.denseBounds f).1
  have hdt : denseSize f < H :=
    (show denseSize f < t by unfold t; omega).trans_le (Nat.le_self_pow (by decide) _)
  have hdeg : (MvPolynomial.map (Int.castRingHom D.L) f).totalDegree = f.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective _ (show Function.Injective (Int.castRingHom D.L) from
      Int.cast_injective)]
  have hf : MvPolynomial.map (Int.castRingHom D.L) f ≠ 0 := by
    intro hz
    rw [hz, totalDegree_zero] at hdeg
    omega
  have hF : (MvPolynomial.map (Int.castRingHom D.L) f).totalDegree ≤ H :=
    hdeg.le.trans ((Nat.le_of_succ_le hdense).trans hdt.le)
  have hG : (D.A - C x * D.B).totalDegree < H := by
    have hd' : 3 * (f.totalDegree - 2) < H := by
      unfold H t
      nlinarith [Nat.sub_le f.totalDegree 2]
    refine (totalDegree_sub _ _).trans_lt (max_lt (ha.trans_lt hd') ?_)
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C, zero_add]
    exact hb.trans_lt hd'
  constructor
  · obtain ⟨hfin, hcard⟩ := fibre_count pb hf hF hG.le
    exact ⟨hfin, hcard.trans hcount⟩
  have hn : pb.dim ≤ t ^ 6 := by
    rw [← pb.finrank]
    refine hd.trans ?_
    have h5 : 24 ≤ t ^ 5 := (by decide : 24 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left ht _)
    rw [pow_succ t 5]
    exact Nat.mul_le_mul h5 (by unfold t; omega)
  have hg := small_generator hi hc
  have short {z : D.L} (hz : shortCoordinates (budget f r) pb z) : small S z :=
    (small_coordinates hg hz).mono
      ((presentation_cost (r := r) (j := j) ht hn).trans Nat.lt_two_pow_self.le)
  have hj : 2 ^ budget f j ≤ S :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right ht' (by omega))
  have hdu : denseSize f ≤ U := hdt.le.trans (Nat.le_of_succ_le hu)
  have hroot := fibre_height hs hj hdu hu le_rfl hf hF hG
    (fun m => short (hA m)) (fun m => short (hB m)) (fun i => short (he i)) hx
  exact fun P hp i => (hroot P hp i).trans_lt (Nat.pow_lt_pow_right (by decide) hbits)

def PointBudget (r j : ℕ) : Prop :=
  ∃ l : ℕ, ∀ f, bounded (points r j f) (2 ^ budget f l) ∧
    ∀ P ∈ points r j f, ∀ i, (P i).natAbs < 2 ^ (2 ^ budget f l : ℕ)

section Counting

/-- Count a finite family of finite sets without requiring disjointness. -/
private theorem bounded_union {ι : Type} [Fintype ι] (s : ι → Set Point)
    {m n : ℕ} (hm : Fintype.card ι ≤ m) (hs : ∀ i, bounded (s i) n) :
    bounded (⋃ i, s i) (m * n) := by
  refine ⟨Set.finite_iUnion fun i => (hs i).1, (Set.ncard_iUnion_le_of_fintype s).trans ?_⟩
  calc
    ∑ i, (s i).ncard ≤ ∑ _i : ι, n := Finset.sum_le_sum fun i _ => (hs i).2
    _ = Fintype.card ι * n := by simp
    _ ≤ m * n := Nat.mul_le_mul_right _ hm

/-- For one packet, count the branch values and the image of (10.3), then
take the union of the corresponding proper fibres. -/
private theorem packet_bound {D : Packet} {b m n : ℕ} {f : Equation}
    (hn : bounded {α | SmallNorm D b α} m)
    (hp : ∀ x, coordinate D b x → bounded (fibre f D x) n) :
    bounded {P | ∃ x, coordinate D b x ∧ P ∈ fibre f D x} ((3 + m) * n) := by
  classical
  let X := {x | coordinate D b x}
  let u (α : D.L) := D.e 0 + (α + (D.e 1 - D.e 0) / α) ^ 2 / 4
  have hX : X = Set.range D.e ∪ u '' {α | SmallNorm D b α} := by
    ext x
    simp only [X, coordinate, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
      Set.mem_image, u, eq_comm (a := x)]
  have hfin : X.Finite := hX.symm ▸ (Set.finite_range D.e).union (hn.1.image u)
  let _ := hfin.fintype
  have hc : Fintype.card X ≤ 3 + m := by
    rw [Set.fintypeCard_eq_ncard, hX]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ((Set.ncard_image_le hn.1).trans hn.2))
    simpa only [Set.fintypeCard_eq_ncard, Fintype.card_fin] using Fintype.card_range_le D.e
  have hs : {P | ∃ x, coordinate D b x ∧ P ∈ fibre f D x} =
      ⋃ x : X, fibre f D x.val := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, X, exists_prop]
  rw [hs]
  exact bounded_union _ hc fun x => hp x.val x.property

/-- A field isomorphism respecting the ordered branch values transports both
coordinate tests, including the norm and all complex embedding bounds. -/
private theorem coordinate_map {D E : Packet} (φ : D.L ≃ₐ[ℚ] E.L)
    (he : ∀ i, φ (D.e i) = E.e i) {b : ℕ} {x : D.L} (hx : coordinate D b x) :
    coordinate E b (φ x) := by
  rcases hx with ⟨i, rfl⟩ | ⟨α, ⟨ha, hi, hn, hc⟩, rfl⟩
  · exact .inl ⟨i, he i⟩
  refine .inr ⟨φ α, ⟨(map_ne_zero_iff φ φ.injective).mpr ha, hi.map φ, ?_, ?_⟩, ?_⟩
  · rw [Algebra.norm_eq_of_algEquiv]
    exact hn
  · exact fun σ => hc (σ.comp φ.toRingEquiv.toRingHom)
  · simp only [map_add, map_div₀, map_pow, map_sub, map_ofNat, he]

/-- Polynomial transport preserves the proper-intersection test by applying
the inverse to common divisors. Integral evaluation commutes with the map. -/
private theorem fibre_map {D E : Packet} (φ : D.L ≃ₐ[ℚ] E.L)
    (hA : MvPolynomial.map (↑φ.toRingEquiv) D.A = E.A)
    (hB : MvPolynomial.map (↑φ.toRingEquiv) D.B = E.B)
    {f : Equation} {x : D.L} {P : Point} (hp : P ∈ fibre f D x) :
    P ∈ fibre f E (φ x) := by
  let e := MvPolynomial.mapEquiv (Fin 2) φ.toRingEquiv
  have hF : MvPolynomial.map (Int.castRingHom E.L) f =
      e (MvPolynomial.map (Int.castRingHom D.L) f) := by
    dsimp only [e]
    rw [mapEquiv_apply, MvPolynomial.map_map]
    exact congrArg (fun ρ : ℤ →+* E.L => MvPolynomial.map ρ f) (RingHom.ext_int _ _)
  have hG : E.A - C (φ x) * E.B = e (D.A - C x * D.B) := by
    dsimp only [e]
    rw [mapEquiv_apply, map_sub, map_mul, map_C, hA, hB]
    rfl
  rcases hp with ⟨hr, hf, hg⟩
  simp only [fibre, Set.mem_ofPred_eq, hF, hG]
  refine ⟨IsRelPrime.of_map e.symm ?_, hf, ?_⟩
  · rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hr
  · have hv := congrArg (φ.toRingEquiv : D.L →+* E.L) hg
    rw [MvPolynomial.map_eval, map_zero] at hv
    simpa only [Function.comp_def, map_intCast, e, mapEquiv_apply] using hv

/-- Pad the power-basis expansion with zeros, using the same finite alphabet
of rational numbers for every dimension at most N. -/
private theorem encode_expansion {L : Type} [Field L] [NumberField L] {b N : ℕ}
    {I : Type} (q : I → ℚ) (valid : I → Prop)
    (hq : ∀ r : ℚ, r.num.natAbs ≤ 2 ^ b → r.den ≤ 2 ^ b → ∃ a, valid a ∧ q a = r)
    {pb : PowerBasis ℚ L} (hd : pb.dim ≤ N) {z : L} (hz : shortCoordinates b pb z) :
    ∃ c : Fin N → I, (∀ k, valid (c k)) ∧ z = ∑ k, (q (c k) : L) * pb.gen ^ k.val := by
  obtain ⟨r, hr, rfl⟩ := hz
  let s (k : Fin N) : ℚ := if h : k.val < pb.dim then r ⟨k.val, h⟩ else 0
  have hs (k : Fin N) : ∃ a, valid a ∧ q a = s k := by
    apply hq <;> unfold s <;> split
    · exact (hr _).1
    · simp
    · exact (hr _).2
    · simpa using Nat.one_le_pow b 2 (by decide)
  choose c hv hc using hs
  refine ⟨c, hv, ?_⟩
  simp only [hc]
  refine Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd) _ _ ?_ ?_
  · intro k hk
    have h : ¬k.val < pb.dim := fun hlt => hk ⟨⟨k.val, hlt⟩, rfl⟩
    simp [s, h]
  · intro i
    simp [s, i.isLt]

/-- The integer coefficients through degree N determine the rational minimal
polynomial of either integral generator, hence an isomorphism matching them. -/
private theorem match_generators {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] {N : ℕ} (p : PowerBasis ℚ K) (q : PowerBasis ℚ L)
    (hp : p.dim ≤ N) (hq : q.dim ≤ N) (hi : IsIntegral ℤ p.gen) (hj : IsIntegral ℤ q.gen)
    (hc : ∀ i : Fin (N + 1), (minpoly ℤ p.gen).coeff i.val = (minpoly ℤ q.gen).coeff i.val) :
    ∃ φ : K ≃ₐ[ℚ] L, φ p.gen = q.gen := by
  have h : minpoly ℚ p.gen = minpoly ℚ q.gen := by
    apply (Polynomial.ext_iff_natDegree_le (p.natDegree_minpoly.le.trans hp)
      (q.natDegree_minpoly.le.trans hq)).mpr
    intro i hiN
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hj,
      Polynomial.coeff_map, Polynomial.coeff_map]
    exact congrArg (algebraMap ℤ ℚ) (hc ⟨i, Nat.lt_succ_of_le hiN⟩)
  exact ⟨p.equivOfMinpoly q h, p.equivOfMinpoly_gen q h⟩

/-- Matching the square of coefficients suffices since the degree triangles
of both forms lie inside it. -/
private theorem match_form {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (φ : K ≃ₐ[ℚ] L)
    {H : ℕ} {F : MvPolynomial (Fin 2) K} {G : MvPolynomial (Fin 2) L}
    (hF : F.totalDegree < H) (hG : G.totalDegree < H)
    (hc : ∀ m : Fin 2 → Fin H,
      φ (F.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i).val)) =
        G.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i).val)) :
    MvPolynomial.map (↑φ.toRingEquiv) F = G := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_map]
  by_cases h : a 0 + a 1 < H
  · have ha (i : Fin 2) : a i < H := by fin_cases i <;> simp <;> omega
    let m (i : Fin 2) : Fin H := ⟨a i, ha i⟩
    have he : (Finsupp.equivFunOnFinite.symm fun i => (m i).val) = a :=
      Finsupp.equivFunOnFinite.symm_apply_apply a
    have hv := hc m
    rw [he] at hv
    exact hv
  · have hf : F.coeff a = 0 :=
      notMem_support_iff.mp fun ha => h ((triangle ha).trans_lt hF)
    have hg : G.coeff a = 0 :=
      notMem_support_iff.mp fun ha => h ((triangle ha).trans_lt hG)
    rw [hf, hg, map_zero]

/-- A description has N+1 integer coefficients and N pairs of integers
for each of the three branch values and the two squares of coefficients. -/
private theorem description_cost {t : ℕ} (ht : 2 ≤ t) (r : ℕ) :
    (2 * 2 ^ (t ^ r) + 1) ^ (t ^ 6 + 1 + 2 * t ^ 6 * (3 + 2 * (t ^ 2) ^ 2)) ≤
      2 ^ (t ^ (r + 16)) := by
  have ht' : 0 < t := by omega
  have hb : 1 ≤ t ^ r := Nat.one_le_pow _ _ ht'
  have hi : 2 * 2 ^ (t ^ r) + 1 ≤ 2 ^ (3 * t ^ r) := by
    calc
      _ ≤ 2 ^ (t ^ r + 2) := by
        rw [pow_add]
        have h : 1 ≤ 2 ^ (t ^ r) := Nat.one_le_pow _ _ (by decide)
        omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : t ^ 6 + 1 + 2 * t ^ 6 * (3 + 2 * (t ^ 2) ^ 2) ≤ 12 * t ^ 10 := by
    have h6 : t ^ 6 ≤ t ^ 10 := Nat.pow_le_pow_right ht' (by decide)
    have h10 : 1 ≤ t ^ 10 := Nat.one_le_pow _ _ ht'
    nlinarith only [h6, h10]
  refine (Nat.pow_le_pow_left hi _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 3 * t ^ r * (12 * t ^ 10) := Nat.mul_le_mul_left _ hk
    _ = 36 * t ^ (r + 10) := by rw [pow_add]; ring
    _ ≤ t ^ 6 * t ^ (r + 10) := Nat.mul_le_mul_right _
      ((by decide : 36 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left ht _))
    _ = t ^ (r + 16) := by rw [← pow_add, show 6 + (r + 10) = r + 16 by omega]

/-- Index the packets by bounded integer data. A packet can have several
descriptions, but each description determines all its data up to isomorphism. -/
private theorem packet_codes {f : Equation} {N H : ℕ} (b : ℕ)
    (hd : 24 * f.totalDegree ≤ N) (hg : 3 * (f.totalDegree - 2) < H) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → Packet → Prop),
      Fintype.card ι = (2 * 2 ^ b + 1) ^ (N + 1 + 2 * N * (3 + 2 * H ^ 2)) ∧
      (∀ D, Presented f b D → ∃ c, R c D) ∧
      ∀ c D E, R c D → R c E → ∃ φ : D.L ≃ₐ[ℚ] E.L,
        (∀ i, φ (D.e i) = E.e i) ∧ MvPolynomial.map (↑φ.toRingEquiv) D.A = E.A ∧
          MvPolynomial.map (↑φ.toRingEquiv) D.B = E.B := by
  let M : ℕ := 2 ^ b
  let I := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let q (p : ↥I × ↥I) : ℚ := (p.1.val : ℚ) / (p.2.val : ℚ)
  let valid (p : ↥I × ↥I) := 0 < p.2.val
  let Box := Fin 2 → Fin H
  let J := Fin 3 ⊕ Box ⊕ Box
  let exp (m : Box) := Finsupp.equivFunOnFinite.symm fun i => (m i).val
  let value (D : Packet) : J → D.L :=
    Sum.elim D.e (Sum.elim (fun m => D.A.coeff (exp m)) (fun m => D.B.coeff (exp m)))
  let Code := (Fin (N + 1) → ↥I) × (J → Fin N → ↥I × ↥I)
  let R (c : Code) (D : Packet) : Prop :=
    D.A.totalDegree < H ∧ D.B.totalDegree < H ∧
    ∃ p : PowerBasis ℚ D.L, p.dim ≤ N ∧ IsIntegral ℤ p.gen ∧
      (∀ i : Fin (N + 1), (minpoly ℤ p.gen).coeff i.val = (c.1 i).val) ∧
      (∀ i k, valid (c.2 i k)) ∧
      ∀ i : J, value D i = ∑ k : Fin N, (q (c.2 i k) : D.L) * p.gen ^ k.val
  refine ⟨Code, inferInstance, R, ?_, ?_, ?_⟩
  · have hI : Fintype.card ↥I = 2 * M + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    simp only [Code, J, Box, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum,
      Fintype.card_fin, hI]
    rw [← pow_two (2 * M + 1), ← pow_mul, ← pow_mul, ← pow_add, ← two_mul,
      ← mul_assoc 2 N]
  · intro D hD
    obtain ⟨hn, p, hi, hc, hforms, he⟩ := hD
    obtain ⟨ha, hA⟩ := hforms D.A (by simp)
    obtain ⟨hb, hB⟩ := hforms D.B (by simp)
    have hdim : p.dim ≤ N := by rw [← p.finrank]; exact hn.trans hd
    have hI (z : ℤ) (hz : z.natAbs ≤ M) : z ∈ I := Finset.mem_Icc.mpr (by omega)
    have hq (r : ℚ) (hu : r.num.natAbs ≤ M) (hv : r.den ≤ M) :
        ∃ a, valid a ∧ q a = r := by
      refine ⟨(⟨r.num, hI _ hu⟩, ⟨r.den, hI _ (by simpa using hv)⟩), ?_, ?_⟩
      · change (0 : ℤ) < (r.den : ℤ)
        exact_mod_cast r.den_pos
      simpa only [q, Int.cast_natCast] using Rat.num_div_den r
    have hs (i : J) : shortCoordinates b p (value D i) := by
      rcases i with i | m | m
      · exact he i
      · exact hA (exp m)
      · exact hB (exp m)
    choose a hv ha' using fun i => encode_expansion q valid hq hdim (hs i)
    let w (i : Fin (N + 1)) : ↥I := ⟨(minpoly ℤ p.gen).coeff i.val, hI _ (hc _)⟩
    exact ⟨(w, a), ha.trans_lt hg, hb.trans_lt hg, p, hdim, hi, fun _ => rfl, hv, ha'⟩
  · rintro c D E ⟨ha, hb, p, hp, hi, hc, _, hs⟩ ⟨ha', hb', p', hp', hi', hc', _, hs'⟩
    obtain ⟨φ, hφ⟩ := match_generators p p' hp hp' hi hi' (fun i => (hc i).trans (hc' i).symm)
    have hv (i : J) : φ (value D i) = value E i := by
      rw [hs, hs', map_sum]
      simp only [map_mul, map_ratCast, map_pow, hφ]
    exact ⟨φ, fun i => hv (.inl i),
      match_form φ ha ha' (fun m => hv (.inr (.inl m))),
      match_form φ hb hb' (fun m => hv (.inr (.inr m)))⟩

/-- Count only descriptions. Every occupied description contributes exactly
the set of integral points from any one of its presented realizations. -/
private theorem points_bound (r j : ℕ) (f : Equation) {m n : ℕ}
    (hn : ∀ D, Presented f (budget f r) D → bounded {α | SmallNorm D (budget f j) α} m)
    (hp : ∀ D, Presented f (budget f r) D → ∀ x, coordinate D (budget f j) x →
      bounded (fibre f D x) n) :
    bounded (points r j f) (2 ^ budget f (r + 16) * ((3 + m) * n)) := by
  let t := denseSize f + 2
  have ht : 2 ≤ t := Nat.le_add_left _ _
  have hdense := (Elimination.denseBounds f).1
  have hd : 24 * f.totalDegree ≤ t ^ 6 := by
    have h5 : 24 ≤ t ^ 5 := (by decide : 24 ≤ 2 ^ 5).trans (Nat.pow_le_pow_left ht _)
    rw [pow_succ t 5]
    exact Nat.mul_le_mul h5 (by unfold t; omega)
  have hg : 3 * (f.totalDegree - 2) < t ^ 2 := by
    unfold t
    nlinarith [Nat.sub_le f.totalDegree 2]
  obtain ⟨ι, inst, R, hc, hcode, hiso⟩ := packet_codes (budget f r) hd hg
  let S (D : Packet) := {P | ∃ x, coordinate D (budget f j) x ∧ P ∈ fibre f D x}
  let T (c : ι) := {P | ∃ D, Presented f (budget f r) D ∧ R c D ∧ P ∈ S D}
  have sub {c : ι} {D E : Packet} (hD : R c D) (hE : R c E) : S D ⊆ S E := by
    obtain ⟨φ, he, hA, hB⟩ := hiso c D E hD hE
    rintro P ⟨x, hx, hP⟩
    exact ⟨φ x, coordinate_map φ he hx, fibre_map φ hA hB hP⟩
  have same {c : ι} {D E : Packet} (hD : R c D) (hE : R c E) : S D = S E :=
    Set.Subset.antisymm (sub hD hE) (sub hE hD)
  have hT (c : ι) : bounded (T c) ((3 + m) * n) := by
    by_cases h : ∃ D, Presented f (budget f r) D ∧ R c D
    · obtain ⟨D, hD, hr⟩ := h
      have hTD : T c = S D := by
        ext P
        constructor
        · rintro ⟨E, _, he, hP⟩
          rw [same hr he]
          exact hP
        · exact fun hP => ⟨D, hD, hr, hP⟩
      rw [hTD]
      exact packet_bound (hn D hD) (hp D hD)
    · have hempty : T c = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro P ⟨D, hD, hr, _⟩
        exact h ⟨D, hD, hr⟩
      simp [hempty, bounded]
  have hall : points r j f = ⋃ c, T c := by
    ext P
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨D, hD, hP⟩
      obtain ⟨c, hr⟩ := hcode D hD
      exact ⟨c, D, hD, hr, hP⟩
    · rintro ⟨c, D, hD, _, hP⟩
      exact ⟨D, hD, hP⟩
  rw [hall]
  exact bounded_union T (hc.le.trans (description_cost ht r)) hT

end Counting

/-- Count short polynomial and coordinate descriptions up to changing the
field presentation. The union is over the corresponding integral fibres. -/
theorem countPackets (r j : ℕ) (hn : NormBudget r j) (hp : FibreBudget r j) :
    PointBudget r j := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨c, hc⟩ := hp
  let m := max (r + 16) (max a c)
  refine ⟨m + 3, fun f => ?_⟩
  let t := denseSize f + 2
  let W := t ^ m
  have ht : 2 ≤ t := Nat.le_add_left _ _
  have ht' : 0 < t := by omega
  have hW : 1 ≤ W := Nat.one_le_pow _ _ ht'
  have mono {k l : ℕ} (h : k ≤ l) : 2 ^ budget f k ≤ 2 ^ budget f l :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right ht' h)
  constructor
  · obtain ⟨hfin, hcard⟩ := points_bound r j f (ha f) (fun D hD x hx => (hc f D hD x hx).1)
    refine ⟨hfin, hcard.trans ?_⟩
    have hs : 3 + 2 ^ W ≤ 2 ^ (W + 2) := by
      rw [pow_add]
      have h : 1 ≤ 2 ^ W := Nat.one_le_pow _ _ (by decide)
      omega
    have hw : 3 * W + 2 ≤ budget f (m + 3) := by
      change _ ≤ t ^ (m + 3)
      rw [pow_add]
      have h3 : 8 ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
      exact (show 3 * W + 2 ≤ W * 8 by omega).trans (Nat.mul_le_mul_left _ h3)
    calc
      _ ≤ 2 ^ W * ((3 + 2 ^ W) * 2 ^ W) :=
        Nat.mul_le_mul (mono (le_max_left _ _)) (Nat.mul_le_mul
          (Nat.add_le_add (Nat.le_refl 3) (mono ((le_max_left a c).trans (le_max_right _ _))))
          (mono ((le_max_right a c).trans (le_max_right _ _))))
      _ ≤ 2 ^ W * (2 ^ (W + 2) * 2 ^ W) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
      _ = 2 ^ (3 * W + 2) := by
        rw [← pow_add, ← pow_add, show W + (W + 2 + W) = 3 * W + 2 by omega]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hw
  · rintro P ⟨D, hD, x, hx, hP⟩ i
    have hcm : c ≤ m := (le_max_right a c).trans (le_max_right _ _)
    exact ((hc f D hD x hx).2 P hP i).trans_le
      (Nat.pow_le_pow_right (by decide) (mono (hcm.trans (Nat.le_add_right _ _))))

def pointOrder (a b : Point) : Prop := Encodable.encode a ≤ Encodable.encode b

instance : DecidableRel pointOrder := fun a b =>
  inferInstanceAs (Decidable (Encodable.encode a ≤ Encodable.encode b))

instance : IsTrans Point pointOrder := ⟨fun _ _ _ h h' => Nat.le_trans h h'⟩
instance : Std.Antisymm pointOrder :=
  ⟨fun _ _ h h' => Encodable.encode_injective (Nat.le_antisymm h h')⟩
instance : Std.Total pointOrder := ⟨fun _ _ => Nat.le_total _ _⟩

def candidates (r j : ℕ) (h : PointBudget r j) : CandidateList := fun f =>
  ((h.choose_spec f).1.1.toFinset).sort pointOrder

theorem mem_candidates (r j : ℕ) (h : PointBudget r j) (f : Equation) (P : Point) :
    P ∈ candidates r j h f ↔ P ∈ points r j f := by
  simp only [candidates, Finset.mem_sort, Set.Finite.mem_toFinset]

/-- Freeze the parameters before receiving any polynomial or point. -/
def modelPower := cubicModel.choose
def boxPower := (exceptionalBox modelPower).choose
def heightPower := (integralCubicHeight modelPower).choose
def fieldPower := (shortExtension modelPower heightPower).choose
def descriptionPower := (shortPresentation fieldPower).choose
theorem pointBound : PointBudget descriptionPower fieldPower :=
  countPackets _ _ (smallNormEnumeration _ _) (recoverPreimages _ _)

end GenusOne

open GenusOne

def genusOneCandidates : CandidateList := candidates descriptionPower fieldPower pointBound

def genusOneExponent : ℕ := boxPower

theorem genusOneBudget :
    ∃ l : ℕ, ∀ f, (genusOneCandidates f).length ≤ 2 ^ budget f l ∧
      ∀ P ∈ genusOneCandidates f, ∀ i, (P i).natAbs < 2 ^ (2 ^ budget f l : ℕ) := by
  refine ⟨pointBound.choose, fun f => ?_⟩
  have h := pointBound.choose_spec f
  constructor
  · unfold genusOneCandidates candidates
    simpa only [Finset.length_sort, Set.ncard_eq_toFinset_card _ h.1.1] using h.1.2
  · intro P hp
    exact h.2 P ((mem_candidates _ _ _ f P).mp hp)

/-- §10, p. 42. Only this proof uses the genus assumption. -/
theorem genusOneComplete :
    ∀ f : Equation, 2 ≤ f.totalDegree → AbsolutelyIrreducible f →
      cohomologicalGenus (normalizedPlaneMap f) = 1 →
      ∀ P : Fin 2 → ℤ, MvPolynomial.eval P f = 0 → ¬ SingularAt f P →
        (∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ genusOneExponent)) ∨
          ∃ Q ∈ genusOneCandidates f, MvPolynomial.eval Q f = 0 := by
  intro f hd ha hg P hp hs
  obtain ⟨M, hm⟩ := cubicModel.choose_spec f hd ha hg
  by_cases hb : MvPolynomial.eval (fun i => (P i : M.K)) M.B = 0
  · exact .inl ((exceptionalBox modelPower).choose_spec f ha _ hm P hp hb)
  obtain ⟨y, hxy⟩ := hm.atPoint P hp hs hb
  have ht := (integralCubicHeight modelPower).choose_spec f M hm _ _ hxy
  obtain ⟨D, ι, hA, hD, _, hl⟩ :=
    (shortExtension modelPower heightPower).choose_spec f M hm _ y hxy ht
  have hpr := (shortPresentation fieldPower).choose_spec f D _ hl
  refine .inr ⟨P, (mem_candidates _ _ pointBound f P).mpr ?_, hp⟩
  exact ⟨D, hpr, _, liftCoordinate hl, trueFibre ha hm hp hb ι hA hD⟩

end SmaleB.Paper.Decision
