import SmaleB.LocalEquations
import SmaleB.Paper.Geometry
import SmaleB.ConeBasis
import SmaleB.LocalizedRows
import Mathlib.Algebra.Algebra.Epi
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Zhang–Xuan v3, §§4–5, pp. 16–21

Homogeneous coordinates for the bundle on C_ℓ. A twist is encoded by the
degree of the numerator minus the power of the chart coordinate in the
denominator. Work on the punctured cone throughout §4. The full cone
coordinates enter only when comparing the representatives with a section.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper
open Filter MvPolynomial LocalChart

namespace Witt

abbrev IntegralForm := MvPolynomial (Fin 4) ℤ
abbrev Ambient (k : Type) [CommRing k] := MvPolynomial (Fin 4) k
abbrev Vector5 (k : Type) [CommRing k] := Option (Fin 4) → Ambient k

variable (M : Model) (p : ℕ)

/-- Integral equations of the **projected** model. This uses all homogeneous
equations vanishing on the generic cone, not just the two local equations. -/
def Equations : Set IntegralForm :=
  {f | (∃ n, f.IsHomogeneous n) ∧
    eval₂ (Int.castRingHom M.R)
      (M.project (fun i => M.classOf (X i))) f = 0}

variable (k : Type) [CommRing k]

def reduce (f : IntegralForm) : Ambient k := MvPolynomial.map (Int.castRingHom k) f

/-- I. The j-th thickening is cut out by the ordinary ideal power I^j. -/
def ideal : Ideal (Ambient k) := Ideal.span (reduce k '' Equations M)

/-- (4.1), including the integral division in the constant coordinate. -/
def vector (f : IntegralForm) : Vector5 k
  | none => reduce k (carry p f)
  | some i => reduce k (pderiv i f) ^ p

def radial (x : Vector5 k) : Ambient k := ∑ i, X i ^ p * x (some i)

def constantVector : Vector5 k
  | none => 1
  | some _ => 0

/-- Weight t in O ⊕ O(−p)^4. Negative degrees have only the zero element. -/
def weight (t : ℕ) (x : Vector5 k) : Prop :=
  (x none).IsHomogeneous t ∧ ∀ i,
    (x (some i) = 0 ∨ (p ≤ t ∧ (x (some i)).IsHomogeneous (t - p)))

/-- Relations of E on the j-th layer, also used after extending the base field. -/
def relations (j : ℕ) : Submodule (Ambient k) (Vector5 k) :=
  Submodule.span (Ambient k)
    ({x | ∀ i, x i ∈ ideal M k ^ j} ∪ vector p k '' Equations M)

/-- The inverse image of E' in the free coefficient module. -/
def radialKernel (j : ℕ) : Set (Vector5 k) := {x | radial p k x ∈ ideal M k ^ j}

/-- Local equality modulo an ideal. All uses below have P prime. -/
def vanishes (P J : Ideal (Ambient k)) (x : Ambient k) : Prop :=
  ∃ t ∉ P, t * x ∈ J

/-- A basis f,g of I/I², and the Frobenius-semilinear rule for (4.1).
The denominator u keeps the assertion local at P. -/
structure Conormal (P : Ideal (Ambient k)) (f g : IntegralForm) : Prop where
  independent : ∀ a b : Ambient k,
    vanishes k P (ideal M k ^ 2) (a * reduce k f + b * reduce k g) →
    vanishes k P (ideal M k) a ∧ vanishes k P (ideal M k) b
  generate : ∀ h ∈ Equations M, ∃ u ∉ P, ∃ a b : Ambient k,
    vanishes k P (ideal M k ^ 2) (u * reduce k h - a * reduce k f - b * reduce k g)
  pullback : ∀ h ∈ Equations M, ∀ u a b : Ambient k,
    vanishes k P (ideal M k ^ 2) (u * reduce k h - a * reduce k f - b * reduce k g) →
    ∀ i, vanishes k P (ideal M k ^ (p / 200))
      (u ^ p * vector p k h i - a ^ p * vector p k f i - b ^ p * vector p k g i)

/-- Euler/conormal presentation of the last line in (4.3).
After forgetting the constant entry, the radial kernel modulo the two
pulled-back gradients is free of rank one on θ. This is the presentation
of F* Ω¹_C when j = 1. On the thickening use the same frame condition. -/
def eulerFrame (P : Ideal (Ambient k)) (f g : IntegralForm)
    (j : ℕ) (θ : Vector5 k) : Prop :=
  let J := ideal M k ^ j
  vanishes k P J (radial p k θ) ∧
  (∀ x : Vector5 k, vanishes k P J (radial p k x) →
    ∃ u ∉ P, ∃ a b c : Ambient k, ∀ i : Fin 4, vanishes k P J
      (u * x (some i) - a * vector p k f (some i) -
        b * vector p k g (some i) - c * θ (some i))) ∧
  (∀ a b c : Ambient k, (∀ i : Fin 4, vanishes k P J
      (a * vector p k f (some i) + b * vector p k g (some i) + c * θ (some i))) →
    vanishes k P J a ∧ vanishes k P J b ∧ vanishes k P J c)

/-- Lemma 4.1 in local frames. The last two conditions express the
surjection E → O and its rank-two kernel. The free constant entry and θ
give a frame of E' modulo the conormal vectors. Dropping the constant
entry has kernel O and quotient given by the Euler presentation above. -/
def Bundle : Prop :=
  ∀ P : Ideal (Ambient k), P.IsPrime → ideal M k ≤ P → (∃ i, X i ∉ P) →
    ∃ f ∈ Equations M, ∃ g ∈ Equations M,
      Conormal M p k P f g ∧
      (∀ h ∈ Equations M,
        vanishes k P (ideal M k ^ (p / 200)) (radial p k (vector p k h))) ∧
      (∃ x : Vector5 k, radial p k x ∉ P) ∧
      ∃ θ : Vector5 k, eulerFrame M p k P f g (p / 200) θ ∧ eulerFrame M p k P f g 1 θ

/-- A graded quotient of E'|C is encoded by the inverse image N of its
zero section in the free graded module. Passing to large twists ignores
submodules supported at the vertex. -/
def QuotientKernel (N : Submodule (Ambient k) (Vector5 k)) : Prop :=
  relations M p k 1 ≤ N ∧
  (∀ x ∈ N, x ∈ radialKernel M p k 1) ∧
  N = Submodule.span (Ambient k) {x | x ∈ N ∧ ∃ t, weight p k t x}

/-- Dimension of the t-th homogeneous component of the quotient. -/
def quotientDimension (N : Submodule (Ambient k) (Vector5 k)) (t : ℕ) : ℕ :=
  Module.finrank k (Submodule.span k
    (N.mkQ '' {x | x ∈ radialKernel M p k 1 ∧ weight p k t x}))

/-- Hilbert polynomial convention for rank and degree on this embedded
smooth curve. A quotient with torsion has degree increased by its length. -/
def SlopeBound : Prop :=
  ∀ N : Submodule (Ambient k) (Vector5 k), QuotientKernel M p k N →
    ∃ r : ℕ, r ≤ 2 ∧ ∃ e : ℤ,
      (∀ᶠ t : ℕ in atTop, (quotientDimension M p k N t : ℤ) =
        (r : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + e) ∧
      (0 < r → (r : ℤ) * ((p : ℤ) - 1) * ((M.g : ℤ) - 1) ≤ e)

variable {M p} {a : ℕ} {d : PointOnCurve}

/-- The four projected coordinates on the full reduced cone. -/
def projectP (M : Model) (p : ℕ) (i : Fin 4) : ConeBasis.RingP M p :=
  M.project (fun j => ConeBasis.classP M p (X j)) i

/-- Good reduction at the end of §3 and the beginning of §4. Saturation
modulo p² is the flatness criterion for a module over ℤ/p²ℤ. The inverse
on each chart is expressed by clearing denominators in a homogeneous
polynomial in the four projected coordinates. -/
structure Reduction (M : Model) (p : ℕ) : Prop where
  prime : p.Prime
  pLarge : 200 ≤ p
  fullCone : (ConeBasis.idealP M p).IsPrime
  projected : RingHom.ker (aeval (projectP M p)).toRingHom = ideal M (ZMod p)
  inverse : ∀ i : Fin 4, ∀ j : M.Index, ∃ n : ℕ, ∃ f : Ambient (ZMod p),
    f.IsHomogeneous (n+1) ∧
    aeval (projectP M p) f = (projectP M p i)^n * ConeBasis.classP M p (X j)
  pencil : ∀ P : Ideal (Ambient (ZMod p)), P.IsPrime → ideal M (ZMod p) ≤ P →
      (∃ i, X i ∉ P) → X 0 ∉ P ∨ X 1 ∉ P
  jacobian : ∀ P : Ideal (Ambient (ZMod p)), P.IsPrime → ideal M (ZMod p) ≤ P →
      (∃ i, X i ∉ P) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
        reduce (ZMod p) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P
  lift : ∀ f : Ambient (ZMod (p^2)), (p : Ambient (ZMod (p^2))) * f ∈
      ideal M (ZMod (p^2)) → ∃ g, f - (p : Ambient (ZMod (p^2))) * g ∈ ideal M (ZMod (p^2))
  target : eval (point M p) (lambda M p) ≠ 0
  equations : ∀ i, M.eqn i ∈ Equations M
  generate : ∀ P : Ideal (Ambient (ZMod p)), P.IsPrime → ideal M (ZMod p) ≤ P →
    reduce (ZMod p) M.minor ∉ P → ∀ h ∈ ideal M (ZMod p),
      vanishes (ZMod p) P (Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))) h

/-- A polynomial in the kernel of coefficient reduction is divisible by p
over the integers. This includes all signs of the coefficients. -/
lemma divideReduction (p : ℕ) (f : IntegralForm) (hf : reduce (ZMod p) f = 0) :
    ∃ g : IntegralForm, f = p * g := by
  have hd (m) : (p : ℤ) ∣ f.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change Int.castRingHom (ZMod p) (f.coeff m) = 0
    rw [← coeff_map]
    change (reduce (ZMod p) f).coeff m = 0
    simp [hf]
  refine ⟨∑ m ∈ f.support, monomial m (f.coeff m / (p : ℤ)), ?_⟩
  conv_lhs => rw [f.as_sum]
  rw [Finset.mul_sum, ← map_natCast (C : ℤ →+* IntegralForm)]
  exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, Int.mul_ediv_cancel' (hd m)]

/-- Substitution of the four integral linear forms in the full rational
polynomial ring, before imposing its homogeneous ideal. -/
def inFull (M : Model) : IntegralForm →+* M.Poly :=
  SixStep.ev (M.project (X : M.Index → M.Poly))

/-- Taking the cone class after substitution is precisely the defining
test for a projected equation. -/
lemma classInFull (M : Model) (f : IntegralForm) :
    M.classOf (inFull M f) = SixStep.ev (LocalizedRows.projected M) f := by
  change M.classOf.toRingHom (SixStep.ev _ f) = _
  rw [SixStep.evMap]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Model.project, map_sum, map_mul, map_intCast]
  rfl

/-- Vanishing on all scalar multiples of the generic tuple is radical,
since the values are in a field. -/
lemma fullRadical (hm : M.Valid d a) : M.ideal.IsRadical := by
  obtain ⟨C,x,y,q,s,hs⟩ := hm.series
  let : Algebra ℚ C.K := ((algebraMap Qbar C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have he : ∀ r : M.Poly, r ∈ M.ideal ↔
      ∀ t : C.K, aeval (fun i => t * s i) r = 0 := hs.2.2.2.2.2.2.2.2.2.2
  rintro f ⟨n, hn⟩
  apply (he _).mpr
  intro t
  have h := (he _).mp hn t
  rw [map_pow] at h
  exact eq_zero_of_pow_eq_zero h

/-- The chosen equations vanish in the rational full cone, by the
Nullstellensatz over the algebraic closure and the generic kernel test. -/
lemma chosenEquations (hm : M.Valid d a) (i : Fin 2) : M.eqn i ∈ Equations M := by
  refine ⟨⟨_, (hm.localEquations.1 i).1⟩, ?_⟩
  change SixStep.ev (LocalizedRows.projected M) _ = 0
  rw [← classInFull]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [← (fullRadical hm).radical, ← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  have h (r) (hr : r ∈ M.relations) : eval₂ (Int.castRingHom Qbar) z r = 0 := by
    have he := mem_zeroLocus_iff.mp hz _ (Ideal.subset_span ⟨r,hr,rfl⟩)
    rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)] at he
    exact he
  change (aeval (R := ℚ) z).toRingHom (SixStep.ev _ _) = 0
  rw [SixStep.evMap]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Model.project, map_sum,
    map_mul, map_intCast, aeval_X]
  exact (hm.localEquations.1 i).2.2.2 z h

/-- The nonvanishing requirements on p at the fixed lift are met
after excluding the divisors of two nonzero integers. -/
lemma eventuallyTarget (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], eval (point M p) (lambda M p) ≠ 0 := by
  have hx₀ : M.X 0 ≠ 0 := by
    intro he
    have h := hm.bounds.2.2.2.2.1
    rw [he, Int.cast_zero, abs_zero] at h
    exact (Real.exp_pos _).not_ge h
  filter_upwards [eventually_gt_atTop (M.X 0).natAbs,
    eventually_gt_atTop (eval M.X M.minor).natAbs] with p h₀ hΔ
  intro _
  have nz (x : ℤ) (hx : x ≠ 0) (hb : x.natAbs < p) : (x : ZMod p) ≠ 0 := by
    intro he
    have h := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he) hx
    exact hb.not_ge (by simpa using h)
  have hY (i) : eval (point M p) (Y M p i) = (M.X i : ZMod p) := by
    simp [hm.bounds.2.2.2.1, Model.project, Y, point]
  rw [lambda, map_mul, hY]
  refine mul_ne_zero (nz _ hx₀ h₀) ?_
  change eval (point M p) (SixStep.ev _ _) ≠ 0
  rw [SixStep.evMap]
  simp only [hY]
  have h := nz _ hm.localEquations.2.1 hΔ
  change Int.castRingHom (ZMod p) (eval M.X M.minor) ≠ 0 at h
  rw [eval₂_comp] at h
  exact h

/-- Projected linear substitution respects the entire homogeneous
decomposition over the integers and the rationals. -/
lemma componentFull (M : Model) (f : IntegralForm) (n : ℕ) :
    inFull M (homogeneousComponent n f) = homogeneousComponent n (inFull M f) := by
  have h (m) : (inFull M (homogeneousComponent m f)).IsHomogeneous m := by
    let y := M.project (X : M.Index → M.Poly)
    have hy (j) : (y j).IsHomogeneous 1 := by
      apply IsHomogeneous.sum
      intro l _
      simpa using (isHomogeneous_C M.Index (M.proj j l : ℚ)).mul (isHomogeneous_X ℚ l)
    have H := ((homogeneousComponent_isHomogeneous m f).map (Int.castRingHom ℚ)).aeval y hy
    rw [one_mul, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap ℚ M.Poly).comp _) (Int.castRingHom _)] at H
    exact H
  rw [← sum_homogeneousComponent f]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem m f),
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (h m))]
  split <;> simp

section IntegralKernel
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The integer span of *all* homogeneous projected equations equals
the integral kernel in the rational cone. This is a two-sided test. -/
lemma integralKernel (hm : M.Valid d a) :
    Ideal.span (Equations M) = RingHom.ker (SixStep.ev (LocalizedRows.projected M)) := by
  refine le_antisymm (Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr hf.2) ?_
  intro f hf
  have h : inFull M f ∈ M.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change M.classOf (inFull M f) = 0
    rw [classInFull]
    exact hf
  rw [← sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro n _
  apply Ideal.subset_span
  refine ⟨⟨n, homogeneousComponent_isHomogeneous n f⟩, ?_⟩
  change SixStep.ev (LocalizedRows.projected M) _ = 0
  rw [← classInFull, componentFull]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (homogeneousComponent_mem_of_mem (ConeBasis.idealHomogeneous hm.bounds) h n)

end IntegralKernel

/-- Reduction of the projected integral ideal, with coefficients in any
commutative ring, is the declared span of reduced equations. -/
lemma idealMap (M : Model) (K : Type) [CommRing K] :
    Ideal.map (MvPolynomial.map (Int.castRingHom K)) (Ideal.span (Equations M)) = ideal M K :=
  Ideal.map_span _ _

/-- Saturation of the integral kernel by p gives the required flatness
modulo p² by division in ℤ[U]. This step requires no prime exclusions. -/
lemma flatLift (hm : M.Valid d a) (hp : p.Prime) (f : Ambient (ZMod (p^2)))
    (hf : (p : Ambient (ZMod (p^2))) * f ∈ ideal M (ZMod (p^2))) :
    ∃ g, f - (p : Ambient (ZMod (p^2))) * g ∈ ideal M (ZMod (p^2)) := by
  let π := MvPolynomial.map (σ := Fin 4) (Int.castRingHom (ZMod (p^2)))
  have hs : Function.Surjective π := MvPolynomial.map_surjective _ ZMod.intCast_surjective
  obtain ⟨F,rfl⟩ := hs f
  rw [← idealMap, Ideal.mem_map_iff_of_surjective π hs] at hf
  obtain ⟨H,hH,he⟩ := hf
  obtain ⟨G,hg⟩ := divideReduction (p^2) ((p : IntegralForm)*F-H) (by
    change π _ = 0
    rw [map_sub, map_mul, map_natCast, he, sub_self])
  have hQ : (p : IntegralForm) * (F - p * G) = H := by
    rw [Nat.cast_pow] at hg
    linear_combination hg
  have hmem : F - p * G ∈ Ideal.span (Equations M) := by
    rw [integralKernel hm, RingHom.mem_ker] at hH ⊢
    let E := SixStep.ev (LocalizedRows.projected M)
    have H' := congrArg E hQ
    rw [map_mul, map_natCast] at H'
    have hu : IsUnit (p : M.R) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
        (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0)).map (algebraMap ℚ M.R)
    exact hu.mul_right_eq_zero.mp (H'.trans hH)
  refine ⟨π G, ?_⟩
  rw [← idealMap, Ideal.mem_map_iff_of_surjective π hs]
  exact ⟨_,hmem,by rw [map_sub,map_mul,map_natCast]⟩

section LocalVanishing

variable {K : Type} [CommRing K] {P : Ideal (Ambient K)}

/-- The ideal of polynomials vanishing modulo J near the prime P.
Membership is definitionally the chart condition in Lemma 4.1. -/
def near (hp : P.IsPrime) (J : Ideal (Ambient K)) : Ideal (Ambient K) where
  carrier := {x | vanishes K P J x}
  zero_mem' := ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h), by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s*t, hp.mul_notMem hs ht, ?_⟩
    rw [mul_add, mul_comm s t, mul_assoc, mul_comm t s, mul_assoc]
    exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ hy)
  smul_mem' := by
    rintro a x ⟨s, hs, hx⟩
    refine ⟨s, hs, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact J.mul_mem_left _ hx

end LocalVanishing

section ProjectedReduction
open ConeBasis

/-- Reduction of a full integral polynomial which vanishes rationally.
One good table handles the whole kernel. -/
lemma reduceFull {T : M.Table} {P : ℝ} {h : M.tables T P} [Fact p.Prime]
    (hg : Good h p) (F : MvPolynomial M.Index ℤ)
    (hf : MvPolynomial.map (Int.castRingHom ℚ) F ∈ M.ideal) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) F ∈ idealP M p := by
  obtain ⟨w,hw,hw'⟩ := matchesIntegral hg F
  have he : M.classOf (MvPolynomial.map (Int.castRingHom ℚ) F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hf
  rw [he,map_zero] at hw
  have hw₀ : w = 0 := by
    ext i
    simpa using (hw i).2.symm
  rw [hw₀,map_zero] at hw'
  exact Ideal.Quotient.eq_zero_iff_mem.mp hw'.symm

variable {T : M.Table} {P : ℝ} {h : M.tables T P} [Fact p.Prime]

/-- All integral equations reduce to zero after projection in the full
cone, simultaneously, since the good table reads every integral input. -/
lemma equationsReduce (hg : Good h p) :
    ideal M (ZMod p) ≤ RingHom.ker (aeval (projectP M p)).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  let F := SixStep.ev (M.project (X : M.Index → MvPolynomial M.Index ℤ)) f
  have he : M.classOf (MvPolynomial.map (Int.castRingHom ℚ) F) = 0 := by
    have e : MvPolynomial.map (Int.castRingHom ℚ) F = inFull M f := by
      unfold F inFull
      rw [SixStep.evMap]
      simp only [Model.project, map_sum, map_mul, map_intCast, map_X]
      rfl
    rw [e, classInFull]
    exact hf.2
  obtain ⟨w, hw, hw'⟩ := matchesIntegral hg F
  rw [he, map_zero] at hw
  have hw₀ : w = 0 := by
    ext i
    simpa using (hw i).2.symm
  rw [hw₀, map_zero] at hw'
  change aeval (projectP M p) (reduce (ZMod p) f) = 0
  rw [reduce, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    RingHom.ext_int ((algebraMap (ZMod p) (RingP M p)).comp _) (Int.castRingHom _)]
  unfold F at hw'
  rw [SixStep.evMap] at hw'
  change 0 = (classP M p).toRingHom _ at hw'
  rw [SixStep.evMap] at hw'
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Model.project, map_sum,
    map_mul, map_intCast, map_X] at hw'
  exact hw'.symm

/-- On one chart, the inverse formulas extend to every class on the
full cone, with a possibly larger denominator. -/
lemma inverseClass (r : Fin 4)
    (hi : ∀ j : M.Index, ∃ n : ℕ, ∃ f : Ambient (ZMod p),
      f.IsHomogeneous (n+1) ∧ aeval (projectP M p) f =
        (projectP M p r)^n * classP M p (X j)) (x : RingP M p) :
    ∃ n : ℕ, ∃ f : Ambient (ZMod p), aeval (projectP M p) f = projectP M p r ^ n * x := by
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective x
  change ∃ n : ℕ, ∃ f : Ambient (ZMod p), aeval (projectP M p) f =
    projectP M p r ^ n * classP M p F
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_⟩
    rw [pow_zero, one_mul, aeval_C]
    rfl
  | add F G hF hG =>
    obtain ⟨n,f,hf⟩ := hF
    obtain ⟨m,g,hg⟩ := hG
    refine ⟨n+m,X r ^ m * f + X r ^ n * g,?_⟩
    rw [map_add, map_mul, map_mul, hf, hg, map_pow, map_pow, aeval_X, map_add, pow_add]
    ring
  | mul_X F j hF =>
    obtain ⟨n,f,hf⟩ := hF
    obtain ⟨m,g,_,hg⟩ := hi j
    refine ⟨n+m,f*g,?_⟩
    rw [map_mul, hf, hg, map_mul, pow_add]
    ring

/-- Cubics in the full cone belong to the pencil ideal. Every standard
degree-three vector has at least one positive pencil index. -/
lemma cubicPencil (hg : Good h p) (hl : M.liftBounds P) (r : Fin 4) :
    projectP M p r ^ 3 ∈ Ideal.span ({projectP M p 0, projectP M p 1} : Set (RingP M p)) := by
  let J := Ideal.span ({projectP M p 0, projectP M p 1} : Set (RingP M p))
  let F := M.project (X : M.Index → MvPolynomial M.Index (ZMod p)) r
  have hF : F.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro j _
    simpa using (isHomogeneous_C M.Index (M.proj r j : ZMod p)).mul (isHomogeneous_X (ZMod p) j)
  have he : projectP M p r ^ 3 = classP M p (F^3) := by
    simp only [F, projectP, Model.project, map_pow, map_sum, map_mul, map_intCast]
  let x := classP M p (F^3)
  have hex : x = ∑ v ∈ ((basisP hg).repr x).support,
      (basisP hg).repr x v • basisP hg v := ((basisP hg).linearCombination_repr _).symm
  rw [he]
  change x ∈ J
  rw [hex]
  apply Ideal.sum_mem
  intro v hv
  have hd := degreeP hg hl (hF.pow 3) (Finsupp.mem_support_iff.mp hv)
  have h₀ : projectP M p 0 ∈ J := Ideal.subset_span (by simp)
  have h₁ : projectP M p 1 ∈ J := Ideal.subset_span (by simp)
  have hd' := (h.2.1 v.2.2).1
  have hfac : projectP M p 0 ^ v.1 * projectP M p 1 ^ v.2.1 ∈ J := by
    unfold degree at hd
    by_cases hv₀ : v.1 = 0
    · exact J.mul_mem_left _ (J.pow_mem_of_mem h₁ _ (by omega))
    · exact Ideal.mul_mem_right _ _ (J.pow_mem_of_mem h₀ _ (by omega))
  have heq (i : Fin 2) : classP M p (MvPolynomial.map (Int.castRingHom (ZMod p))
      (pencilForm M i)) = projectP M p (i.castLE (by decide)) := by
    simp only [pencilForm, projectP, Model.project, map_sum, map_mul, map_X, map_intCast]
  apply J.smul_of_tower_mem
  rw [basisP_apply]
  simp only [standardP, standardPolyP, map_mul, map_pow, heq]
  exact Ideal.mul_mem_right _ _ hfac

/-- Clear the two coefficients of the cubic pencil identity on any
nonvertex chart. The reverse projected-kernel inclusion then gives the cover. -/
lemma pencilCover (hg : Good h p) (hl : M.liftBounds P)
    (hk : RingHom.ker (aeval (projectP M p)).toRingHom ≤ ideal M (ZMod p))
    (hi : ∀ r : Fin 4, ∀ j : M.Index, ∃ n : ℕ, ∃ f : Ambient (ZMod p),
      f.IsHomogeneous (n+1) ∧ aeval (projectP M p) f =
        (projectP M p r)^n * classP M p (X j))
    (Q : Ideal (Ambient (ZMod p))) (hq : Q.IsPrime) (hle : ideal M (ZMod p) ≤ Q)
    (away : ∃ i, X i ∉ Q) : X 0 ∉ Q ∨ X 1 ∉ Q := by
  obtain ⟨r,hr⟩ := away
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp (cubicPencil hg hl r)
  obtain ⟨n,f,hf⟩ := inverseClass r (hi r) a
  obtain ⟨m,g,hg'⟩ := inverseClass r (hi r) b
  let w : Ambient (ZMod p) := (X r ^ m * f) * X 0 + (X r ^ n * g) * X 1
  have hw : X r ^ (n + m + 3) - w ∈ Q := by
    apply hle
    apply hk
    change aeval (projectP M p) _ = 0
    simp only [w, map_sub, map_add, map_mul, map_pow, aeval_X, hf, hg', pow_add]
    rw [← he]
    ring
  by_contra! hh
  apply hr
  apply hq.mem_of_pow_mem (n + m + 3)
  have hw' : w ∈ Q := Q.add_mem (Q.mul_mem_left _ hh.1) (Q.mul_mem_left _ hh.2)
  simpa only [sub_add_cancel] using Q.add_mem hw hw'

omit [Fact p.Prime] in
/-- A finite module over the projected polynomial ring has a single
integer killing all integer torsion modulo a given submodule. -/
lemma finiteTorsion {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (L J : Submodule R A) (hl : IsNoetherian R L) :
    ∃ b : ℕ, 0 < b ∧ ∀ x ∈ L, (∃ n : ℕ, 0 < n ∧ (n : A)*x ∈ J) → (b : A)*x ∈ J := by
  classical
  have hmul (n : ℕ) {x : A} (hx : x ∈ J) : (n : A)*x ∈ J := by
    simpa only [Algebra.smul_def,map_natCast] using J.smul_mem (n : R) hx
  let S : Submodule R A := {
    carrier := {x | x ∈ L ∧ ∃ n : ℕ, 0 < n ∧ (n : A)*x ∈ J}
    zero_mem' := ⟨L.zero_mem,1,by decide,by simp⟩
    add_mem' := by
      rintro x y ⟨hl,n,hn,hx⟩ ⟨hl',m,hm,hy⟩
      refine ⟨L.add_mem hl hl',n*m,Nat.mul_pos hn hm,?_⟩
      rw [Nat.cast_mul,mul_add,mul_assoc,mul_left_comm,mul_assoc]
      exact J.add_mem (hmul m hx) (hmul n hy)
    smul_mem' := by
      rintro r x ⟨hl,n,hn,hx⟩
      refine ⟨L.smul_mem _ hl,n,hn,?_⟩
      rw [mul_smul_comm]
      exact J.smul_mem _ hx }
  obtain ⟨s,hs⟩ := isNoetherian_submodule.mp hl S (fun x hx => hx.1)
  have hx : ∀ x : A, ∃ n : ℕ, 0 < n ∧ (x ∈ s → (n : A)*x ∈ J) := by
    intro x
    by_cases h : x ∈ s
    · have hh : x ∈ S := hs ▸ Submodule.subset_span (show x ∈ (s : Set A) from h)
      obtain ⟨n,hn,hn'⟩ := hh.2
      exact ⟨n,hn,fun _ => hn'⟩
    · exact ⟨1,by decide,fun hh => (h hh).elim⟩
  choose n hn hn' using hx
  refine ⟨∏ x ∈ s, n x,Finset.prod_pos (fun x _ => hn x),?_⟩
  intro x hx ht
  have h : x ∈ S := ⟨hx,ht⟩
  clear hx ht
  rw [← hs] at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem n (show y ∈ s from hy)
    rw [hc,Nat.cast_mul,mul_comm (n y : A) (c : A),mul_assoc]
    exact hmul c (hn' y hy)
  | zero => simp
  | add x y _ _ ha hb => rw [mul_add]; exact J.add_mem ha hb
  | smul r x _ ha => rw [mul_smul_comm]; exact J.smul_mem _ ha

/-- The integral full coordinates viewed inside the rational full cone. -/
def fullClass (M : Model) : MvPolynomial M.Index ℤ →+* M.R :=
  M.classOf.toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ))

omit [Fact p.Prime] in
/-- Integral projected substitution in the rational full ring. -/
lemma fullSubst (M : Model) (f : IntegralForm) :
    fullClass M (SixStep.ev (M.project (X : M.Index → MvPolynomial M.Index ℤ)) f) =
      SixStep.ev (LocalizedRows.projected M) f := by
  rw [SixStep.evMap]
  simp only [Model.project,map_sum,map_mul,map_intCast,fullClass,RingHom.comp_apply,map_X]
  rfl

omit [Fact p.Prime] in
/-- The finite table spans a module containing a denominator multiple
of every full integral class. Only the exponent depends on the class. -/
lemma tableModule (h : M.tables T P) :
    letI : Algebra IntegralForm M.R := (SixStep.ev (LocalizedRows.projected M)).toAlgebra
    let L := Submodule.span IntegralForm (Set.range fun i => M.classOf (T.u i))
    ∀ H : MvPolynomial M.Index ℤ, ∃ n : ℕ, (T.den : M.R)^n * fullClass M H ∈ L := by
  let : Algebra IntegralForm M.R := (SixStep.ev (LocalizedRows.projected M)).toAlgebra
  intro L
  obtain ⟨⟨i,hi⟩,_,_,_,_,_,_,_,_,_,_,hc,hm,_⟩ := h
  have h₁ : (1 : M.R) ∈ L := by
    have hx : M.classOf (T.u i) ∈ L := Submodule.subset_span ⟨i,rfl⟩
    rwa [hi,map_one] at hx
  have hA (a : IntegralForm) {x : M.R} (hx : x ∈ L) :
      SixStep.ev (LocalizedRows.projected M) a * x ∈ L := L.smul_mem a hx
  have hZ (a : ℤ) {x : M.R} (hx : x ∈ L) : (a : M.R)*x ∈ L := by
    simpa only [map_intCast] using hA (a : IntegralForm) hx
  have hN (a : ℕ) {x : M.R} (hx : x ∈ L) : (a : M.R)*x ∈ L := by
    simpa only [map_natCast] using hA (a : IntegralForm) hx
  have hstd (v : M.StdIndex) : M.standard T v ∈ L := by
    have hv : M.classOf (T.u v.2.2) ∈ L := Submodule.subset_span ⟨_,rfl⟩
    have hh := hA (X 0 ^ v.1 * X 1 ^ v.2.1) hv
    rw [map_mul,map_pow,map_pow,eval₂Hom_X',eval₂Hom_X'] at hh
    exact hh
  have hctl {x : M.R} (h : M.controlled T P x) : (T.den : M.R)*x ∈ L := by
    obtain ⟨w,hw,_⟩ := h
    rw [hw]
    exact L.sum_mem fun v _ => hZ _ (hstd v)
  have hmul {x y : M.R} (hx : x ∈ L) (hy : y ∈ L) : (T.den : M.R)*(x*y) ∈ L := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        exact hctl (hm i j)
      | zero => simp
      | add x y _ _ ha hb => rw [mul_add,mul_add]; exact L.add_mem ha hb
      | smul r x _ ha => rw [mul_smul_comm,mul_smul_comm]; exact L.smul_mem r ha
    | zero => simp
    | add x y _ _ ha hb => rw [add_mul,mul_add]; exact L.add_mem ha hb
    | smul r x _ ha => rw [smul_mul_assoc,mul_smul_comm]; exact L.smul_mem r ha
  intro H
  induction H using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul,show C z = (z : MvPolynomial M.Index ℤ) by simp,map_intCast]
    simpa using hZ z h₁
  | add F G hF hG =>
    obtain ⟨n,hn⟩ := hF
    obtain ⟨m,hm⟩ := hG
    refine ⟨n+m,?_⟩
    rw [map_add,mul_add,pow_add,mul_assoc,mul_left_comm,mul_assoc]
    exact L.add_mem (by simpa only [Nat.cast_pow] using hN (T.den^m) hn)
      (by simpa only [Nat.cast_pow] using hN (T.den^n) hm)
  | mul_X F j hF =>
    obtain ⟨n,hn⟩ := hF
    refine ⟨n+2,?_⟩
    have hj : (T.den : M.R)*fullClass M (X j) ∈ L := by
      simpa [fullClass] using hctl (hc j)
    rw [map_mul]
    convert hmul hn hj using 1
    ring

/-- Lift a reduced projected relation. The full substitution differs
from an integral relation by p times another integral polynomial. -/
lemma liftProjectedKernel (f : IntegralForm)
    (hf : aeval (projectP M p) (reduce (ZMod p) f) = 0) :
    ∃ H : MvPolynomial M.Index ℤ, SixStep.ev (LocalizedRows.projected M) f =
      (p : M.R) * fullClass M H := by
  let F := SixStep.ev (M.project (X : M.Index → MvPolynomial M.Index ℤ)) f
  let π := MvPolynomial.map (σ := M.Index) (Int.castRingHom (ZMod p))
  have hF : π F ∈ idealP M p := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (classP M p).toRingHom (π F) = 0
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (ZMod p) (RingP M p)).comp _) (Int.castRingHom _)] at hf
    unfold F π
    rw [SixStep.evMap,SixStep.evMap]
    simp only [Model.project,map_sum,map_mul,map_intCast,map_X]
    exact hf
  obtain ⟨G,hG,hg⟩ := liftIdeal hF
  have hzero : fullClass M G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  have hd : ∀ m, (p : ℤ) ∣ (F-G).coeff m := by
    intro m
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change Int.castRingHom (ZMod p) _ = 0
    rw [← coeff_map,map_sub,hG,sub_self]
    simp
  let H := ∑ m ∈ (F-G).support, monomial m ((F-G).coeff m / (p : ℤ))
  have he : F-G = p * H := by
    conv_lhs => rw [(F-G).as_sum]
    rw [← map_natCast (C : ℤ →+* MvPolynomial M.Index ℤ)]
    unfold H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial,Int.mul_ediv_cancel' (hd m)]
  have hh := congrArg (fullClass M) he
  rw [map_sub,hzero,sub_zero,map_mul,map_natCast] at hh
  exact ⟨H,(fullSubst M f).symm.trans hh⟩

omit [Fact p.Prime] in
/-- §3.5. After excluding the table denominator and one torsion
annihilator, every relation after reduction lifts into the projected ideal. -/
lemma eventuallyProjected (hm : M.Valid d a) (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      RingHom.ker (aeval (projectP M p)).toRingHom ≤ ideal M (ZMod p) := by
  let φ := SixStep.ev (LocalizedRows.projected M)
  let : Algebra IntegralForm M.R := φ.toAlgebra
  let L := Submodule.span IntegralForm (Set.range fun i => M.classOf (T.u i))
  let J := Submodule.span IntegralForm ({1} : Set M.R)
  have hL : IsNoetherian IntegralForm L :=
    isNoetherian_span_of_finite _ (Set.finite_range _)
  obtain ⟨b,hb,hkill⟩ := finiteTorsion L J hL
  have hden : 0 < T.den := h.2.2.2.2.2.2.2.2.1
  filter_upwards [eventually_gt_atTop b,eventually_gt_atTop T.den] with p hpb hpd
  intro hp x hx
  let π := MvPolynomial.map (σ := Fin 4) (Int.castRingHom (ZMod p))
  obtain ⟨f,rfl⟩ := (show Function.Surjective π from
    MvPolynomial.map_surjective _ ZMod.intCast_surjective) x
  obtain ⟨H,hH⟩ := liftProjectedKernel (p := p) f hx
  obtain ⟨n,hn⟩ := tableModule h H
  have hJ : (p : M.R)*((T.den : M.R)^n * fullClass M H) ∈ J := by
    rw [mul_left_comm,← hH]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(T.den : IntegralForm)^n * f,?_⟩
    change φ _ * 1 = _
    rw [mul_one,map_mul,map_pow,map_natCast]
  obtain ⟨g,hg⟩ := Submodule.mem_span_singleton.mp (hkill _ hn ⟨p,hp.out.pos,hJ⟩)
  change φ g * 1 = _ at hg
  rw [mul_one] at hg
  let c := b * T.den^n
  have hker : (c : IntegralForm)*f - p*g ∈ Ideal.span (Equations M) := by
    rw [integralKernel hm,RingHom.mem_ker]
    change φ _ = _
    rw [map_sub,map_mul,map_mul,map_natCast,map_natCast,hg]
    change _ * SixStep.ev (LocalizedRows.projected M) f - _ = _
    rw [hH,show (c : M.R) = b * (T.den : M.R)^n by simp [c]]
    ring
  have hm' := Ideal.mem_map_of_mem π hker
  rw [show Ideal.map π (Ideal.span (Equations M)) = _ from idealMap M (ZMod p),
    map_sub,map_mul,map_mul,map_natCast,map_natCast,CharP.cast_eq_zero _ p,
    zero_mul,sub_zero] at hm'
  have hu : IsUnit (c : ZMod p) := by
    rw [show (c : ZMod p) = b * (T.den : ZMod p)^n by simp [c]]
    have hnz (k : ℕ) (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 :=
      fun e => hlt.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp e))
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (hnz _ hb hpb) (pow_ne_zero _ (hnz _ hden hpd)))
  have hu' : IsUnit (c : Ambient (ZMod p)) := by simpa using hu.map (C (σ := Fin 4))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (hu'.map (Ideal.Quotient.mk (ideal M (ZMod p)))).mul_right_eq_zero.mp
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hm'


omit [Fact p.Prime] in
/-- A system of linear conditions on polynomial coefficients stable
under conjugation has a rational solution if it has a geometric solution.
Eliminate a nonfixed coefficient in a solution of minimal support. -/
lemma rationalSolution (P : Ambient Qbar → Prop) (hex : ∃ r, P r)
    (hconj : ∀ r, P r → ∀ σ : Qbar ≃ₐ[ℚ] Qbar, P (MvPolynomial.map σ.toRingEquiv.toRingHom r))
    (hlin : ∀ r s, P r → P s → ∀ c, P (r - C c * (s-r))) :
    ∃ r : Ambient ℚ, P (MvPolynomial.map (algebraMap ℚ Qbar) r) := by
  classical
  have h : ∃ n, ∃ r, P r ∧ r.support.card = n := by
    obtain ⟨r,hr⟩ := hex
    exact ⟨_,r,hr,rfl⟩
  obtain ⟨r,hr,hn⟩ := Nat.find_spec h
  suffices r ∈ Set.range (MvPolynomial.map (σ := Fin 4) (algebraMap ℚ Qbar)) by
    obtain ⟨g,hg⟩ := this
    exact ⟨g,hg.symm ▸ hr⟩
  apply mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨m,hm,rfl⟩ := mem_coeffs_iff.mp hx
  apply IntermediateField.mem_bot.mp
  apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
  intro σ
  let τ := σ.toRingEquiv.toRingHom
  let s := MvPolynomial.map τ r
  by_contra hne
  have hh : s.coeff m - r.coeff m ≠ 0 := by rw [sub_ne_zero,show s = MvPolynomial.map τ r from rfl,coeff_map]; exact hne
  let c := r.coeff m / (s.coeff m - r.coeff m)
  let t := r - C c * (s-r)
  have ht : P t := hlin _ _ hr (hconj _ hr σ) c
  have hlt : t.support ⊂ r.support := by
    constructor
    · intro n hn
      contrapose! hn
      have hz := notMem_support_iff.mp hn
      simp [t,s,coeff_C_mul,coeff_map,hz]
    · intro hsub
      have hz := mem_support_iff.mp (hsub hm)
      rw [show t = r - C c * (s-r) from rfl,coeff_sub,coeff_C_mul,coeff_sub,
        show c * (s.coeff m - r.coeff m) = _ from div_mul_cancel₀ _ hh,sub_self] at hz
      contradiction
  exact (Nat.find_min h (show t.support.card < Nat.find h by
    rw [← hn]; exact Finset.card_lt_card hlt)) ⟨t,ht,rfl⟩

omit [Fact p.Prime] in
/-- Descend the inverse coordinate ratios in the two pencil charts
over the rationals using the integral equations and projection matrix. -/
lemma rationalRatio (hm : M.Valid d a) (i : Fin 2) (j : M.Index) :
    let k : Fin 4 := i.castLE (by decide)
    ∃ r : Ambient ℚ, ∀ z : M.Index → Qbar,
      (∀ f ∈ M.relations, eval₂ (Int.castRingHom Qbar) z f = 0) →
      M.project z k ≠ 0 → eval₂ (algebraMap ℚ Qbar)
        (fun l => M.project z l / M.project z k) r = z j / M.project z k := by
  intro k
  let S (r : Ambient Qbar) := ∀ z : M.Index → Qbar,
      (∀ f ∈ M.relations, eval₂ (Int.castRingHom Qbar) z f = 0) →
      M.project z k ≠ 0 → eval (fun l => M.project z l / M.project z k) r =
        z j / M.project z k
  have he : ∃ r, S r := by
    obtain ⟨r,hr⟩ := hm.immersion.2 i j
    exact ⟨r,fun z hz ht => (hr z hz ht).symm⟩
  suffices ∃ r : Ambient ℚ, S (MvPolynomial.map (algebraMap ℚ Qbar) r) by
    obtain ⟨r,hr⟩ := this
    exact ⟨r,fun z hz ht => by rw [eval₂_eq_eval_map]; exact hr z hz ht⟩
  apply rationalSolution S he
  · intro r hr σ z hz ht
    let τ := σ.toRingEquiv.toRingHom
    let x := fun l => σ.symm (z l)
    have hx (f) (hf : f ∈ M.relations) : eval₂ (Int.castRingHom Qbar) x f = 0 := by
      have hh := SixStep.evMap σ.symm.toRingEquiv.toRingHom z f
      change σ.symm (eval₂ _ z f) = _ at hh
      rw [hz f hf,map_zero] at hh
      exact hh.symm
    have hy (l) : τ (M.project x l) = M.project z l := by
      simp [τ,Model.project,x]
    have hxk : M.project x k ≠ 0 := fun e => ht (by rw [← hy,e,map_zero])
    have hh := congrArg τ (hr x hx hxk)
    rw [map_eval,map_div₀,hy] at hh
    have heq : τ ∘ (fun l => M.project x l / M.project x k) =
        fun l => M.project z l / M.project z k := by
      funext l
      simp only [Function.comp_apply,map_div₀,hy]
    rw [heq,show τ (x j) = z j from σ.apply_symm_apply _] at hh
    exact hh
  · intro r s hr hs c z hz ht
    rw [map_sub,map_mul,map_sub,hr z hz ht,hs z hz ht,sub_self,mul_zero,sub_zero]

omit [Fact p.Prime] in
/-- Clear a rational polynomial in ratios over the integers.
The exponent and scalar depend only on the polynomial and chart. -/
lemma clearRatio (i : Fin 4) (r : Ambient ℚ) :
    ∃ (n b : ℕ) (F : IntegralForm), b ≠ 0 ∧ ∀ x : Fin 4 → Qbar, x i ≠ 0 →
      SixStep.ev x F = (b : Qbar) * x i ^ n *
        eval₂ (algebraMap ℚ Qbar) (fun l => x l / x i) r := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,c.den,C c.num,c.den_ne_zero,fun x _ => ?_⟩
    simp only [SixStep.ev,eval₂Hom_C,Int.coe_castRingHom,pow_zero,mul_one,eval₂_C]
    simpa only [map_mul,map_intCast,map_natCast] using
      (congrArg (algebraMap ℚ Qbar) (Rat.den_mul_eq_num c)).symm
  | add r s hr hs =>
    obtain ⟨n,b,F,hb,hF⟩ := hr
    obtain ⟨m,c,G,hc,hG⟩ := hs
    refine ⟨n+m,b*c,(c : IntegralForm)*X i ^ m * F + (b : IntegralForm)*X i ^ n * G,
      mul_ne_zero hb hc,fun x hx => ?_⟩
    simp only [map_add,map_mul,hF x hx,hG x hx,eval₂_add,map_pow,map_natCast,
      eval₂Hom_X',Nat.cast_mul,pow_add]
    ring
  | mul_X r l hr =>
    obtain ⟨n,b,F,hb,hF⟩ := hr
    refine ⟨n+1,b,F*X l,hb,fun x hx => ?_⟩
    rw [map_mul,hF x hx,eval₂Hom_X',eval₂_mul,eval₂_X,pow_succ]
    field_simp

omit [Fact p.Prime] in
/-- Spread a pencil-chart inverse from the geometric ratios. The two
extra factors of the denominator make the identity hold on its zero locus too. -/
lemma pencilInverse (hm : M.Valid d a) (h : M.tables T P) (i : Fin 2) (j : M.Index) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∃ (n : ℕ) (f : Ambient (ZMod p)), aeval (projectP M p) f =
        projectP M p (i.castLE (by decide)) ^ n * classP M p (X j) := by
  let k : Fin 4 := i.castLE (by decide)
  obtain ⟨r,hr⟩ := rationalRatio hm i j
  obtain ⟨n,b,F,hb,hF⟩ := clearRatio k r
  let Z := M.project (X : M.Index → MvPolynomial M.Index ℤ)
  let G := Z k ^ 2 * SixStep.ev Z F - (b : MvPolynomial M.Index ℤ) * Z k ^ (n+1) * X j
  have hg : MvPolynomial.map (Int.castRingHom ℚ) G ∈ M.ideal := by
    rw [← (fullRadical hm).radical,← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have hh (f) (hf : f ∈ M.relations) : eval₂ (Int.castRingHom Qbar) z f = 0 := by
      have he := mem_zeroLocus_iff.mp hz _ (Ideal.subset_span ⟨f,hf,rfl⟩)
      rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
        RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)] at he
      exact he
    rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)]
    have he (l) : SixStep.ev z (Z l) = M.project z l := by
      simp only [Z,Model.project,map_sum,map_mul,map_intCast,eval₂Hom_X']
    change SixStep.ev z G = 0
    simp only [G,map_sub,map_mul,map_pow,map_natCast,he,SixStep.evMap,eval₂Hom_X']
    by_cases ht : M.project z k = 0
    · simp [ht]
    rw [hF _ ht,hr z hh ht,sub_eq_zero,pow_succ]
    unfold k at *
    field_simp
    ring
  filter_upwards [eventually_gt_atTop b] with p hp
  intro _ hg'
  have hn : (b : ZMod p) ≠ 0 :=
    fun e => hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) ((ZMod.natCast_eq_zero_iff _ _).mp e))
  let ρ := (classP M p).toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))
  have hG : ρ G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (reduceFull hg' G hg)
  have hZ (l) : ρ (Z l) = projectP M p l := by
    simp [ρ,Z,projectP,Model.project]
  have hx : ρ (X j) = classP M p (X j) := by simp [ρ]
  simp only [G,map_sub,map_mul,map_pow,hZ,hx,map_natCast,SixStep.evMap,sub_eq_zero] at hG
  refine ⟨n+1, C (b : ZMod p)⁻¹ * (X k ^ 2 * reduce (ZMod p) F),?_⟩
  have he : aeval (projectP M p) (reduce (ZMod p) F) = SixStep.ev (projectP M p) F := by
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (ZMod p) (RingP M p)).comp _) (Int.castRingHom _)]
  rw [map_mul,map_mul,he,map_pow,aeval_X,aeval_C,hG,← mul_assoc,← mul_assoc,
    ← map_natCast (algebraMap (ZMod p) (RingP M p)),← map_mul,inv_mul_cancel₀ hn,map_one,one_mul]

/-- The standard vectors are generated over the projected coordinates
by the finite table, since the two pencil factors are already scalars. -/
lemma finiteProjection (hg : Good h p) :
    letI : Algebra (Ambient (ZMod p)) (RingP M p) := (aeval (projectP M p)).toRingHom.toAlgebra
    Module.Finite (Ambient (ZMod p)) (RingP M p) := by
  let φ := (aeval (R := ZMod p) (projectP M p)).toRingHom
  let : Algebra (Ambient (ZMod p)) (RingP M p) := φ.toAlgebra
  let S := Set.range (fun i => classP M p (residuePoly p (T.u i)))
  let L := Submodule.span (Ambient (ZMod p)) S
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro x hx
    clear hx
    have hx : x ∈ Submodule.span (ZMod p) (Set.range (standardP T p)) := by rw [spanP hg]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      have hv : classP M p (residuePoly p (T.u v.2.2)) ∈ L := Submodule.subset_span ⟨_,rfl⟩
      have hh := L.smul_mem (X 0 ^ v.1 * X 1 ^ v.2.1) hv
      rw [Algebra.smul_def] at hh
      change aeval (projectP M p) _ * _ ∈ L at hh
      rw [map_mul,map_pow,map_pow,aeval_X,aeval_X] at hh
      have heq (i : Fin 2) : classP M p (MvPolynomial.map (Int.castRingHom (ZMod p))
          (pencilForm M i)) = projectP M p (i.castLE (by decide)) := by
        simp only [pencilForm,projectP,Model.project,map_sum,map_mul,map_X,map_intCast]
      simp only [standardP,standardPolyP,map_mul,map_pow,heq]
      exact hh
    | zero => exact L.zero_mem
    | add _ _ _ _ hx hy => exact L.add_mem hx hy
    | smul r x _ hx =>
      have hh := L.smul_mem (C r) hx
      rw [Algebra.smul_def] at hh
      change aeval (projectP M p) _ * x ∈ L at hh
      rw [aeval_C,← Algebra.smul_def] at hh
      exact hh
  apply Module.Finite.of_fg_top
  rw [← htop]
  exact Submodule.fg_span (Set.finite_range _)

/-- Powers of both pencil coordinates in an ideal containing the
projected kernel force powers of every coordinate to lie in the ideal. -/
lemma pencilRadical (hg : Good h p) (hl : M.liftBounds P) (J : Ideal (Ambient (ZMod p)))
    (hk : RingHom.ker (aeval (projectP M p)).toRingHom ≤ J)
    (hp : ∀ i : Fin 2, X (i.castLE (by decide) : Fin 4) ∈ J.radical) (r : Fin 4) :
    X r ∈ J.radical := by
  let : Algebra (Ambient (ZMod p)) (RingP M p) := (aeval (projectP M p)).toRingHom.toAlgebra
  let : Module.Finite (Ambient (ZMod p)) (RingP M p) := finiteProjection hg
  let : Algebra.IsIntegral (Ambient (ZMod p)) (RingP M p) := Algebra.IsIntegral.of_finite _ _
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro Q hQ
  have hq : Q.IsPrime := hQ.2
  obtain ⟨W,_,hw,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (RingP M p))
    (by
      intro f hf
      apply hQ.1 (hk _)
      exact Ideal.mem_bot.mp hf)
  have he' (i : Fin 4) : X i ∈ Q ↔ projectP M p i ∈ W := by
    rw [← he,Ideal.mem_under]
    change aeval (projectP M p) (X i) ∈ W ↔ _
    rw [aeval_X]
  have hmem (i : Fin 2) : projectP M p (i.castLE (by decide)) ∈ W := by
    apply (he' _).mp
    obtain ⟨n,hn⟩ := hp i
    exact hq.mem_of_pow_mem n (hQ.1 hn)
  apply (he' _).mpr
  apply hw.mem_of_pow_mem 3
  refine (Ideal.span_le.mpr ?_ : Ideal.span ({projectP M p 0,projectP M p 1} : Set _) ≤ W)
    (cubicPencil hg hl r)
  rintro _ (rfl | h')
  · exact hmem 0
  · rw [Set.mem_singleton_iff] at h'
    subst_vars
    exact hmem 1

section HomogeneousInverse
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Extract the required homogeneous component of any cleared inverse.
The full ideal is homogeneous even before its primality is established. -/
lemma homogeneousInverse (hl : M.liftBounds P) (i : Fin 4) (j : M.Index) (n : ℕ)
    (f : Ambient (ZMod p)) (hf : aeval (projectP M p) f =
      projectP M p i ^ n * classP M p (X j)) :
    aeval (projectP M p) (homogeneousComponent (n+1) f) =
      projectP M p i ^ n * classP M p (X j) := by
  let Y := M.project (X : M.Index → MvPolynomial M.Index (ZMod p))
  have hy (l) : (Y l).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_C M.Index (M.proj l k : ZMod p)).mul (isHomogeneous_X _ k)
  have he (g : Ambient (ZMod p)) : classP M p (aeval Y g) = aeval (projectP M p) g := by
    have h : (classP M p).comp (aeval (R := ZMod p) Y) = aeval (projectP M p) := by
      ext k
      simp [Y,projectP,Model.project]
    exact DFunLike.congr_fun h g
  have hd : (Y i ^ n * X j).IsHomogeneous (n+1) := by
    simpa using ((hy i).pow n).mul (isHomogeneous_X _ j)
  have hz : aeval Y f - Y i ^ n * X j ∈ idealP M p := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change classP M p _ = 0
    rw [map_sub,he,hf,map_mul,map_pow]
    simp [projectP,Y,Model.project]
  have hhom : (idealP M p).IsHomogeneous (homogeneousSubmodule M.Index (ZMod p)) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨e,he⟩ := (hl.2.1 g hg).1
    exact ⟨e,(mem_homogeneousSubmodule _ _).mpr (he.map _)⟩
  have hcomp : homogeneousComponent (n+1) (aeval Y f) =
      aeval Y (homogeneousComponent (n+1) f) := by
    rw [← sum_homogeneousComponent f]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hd' := (homogeneousComponent_isHomogeneous m f).aeval Y hy
    rw [one_mul] at hd'
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd'),
      homogeneousComponent_of_mem (homogeneousComponent_mem m f)]
    split <;> simp
  have hh := homogeneousComponent_mem_of_mem hhom hz (n+1)
  rw [map_sub,hcomp,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd),
    ite_eq_left rfl] at hh
  have hc : classP M p _ = classP M p _ := Ideal.Quotient.eq.mpr hh
  rw [he,map_mul,map_pow] at hc
  simpa [Y,projectP,Model.project] using hc

end HomogeneousInverse

omit [Fact p.Prime] in
/-- §3.5. The ideal of denominators for each full coordinate contains
powers of the two pencil variables. Lying over then supplies all four charts. -/
lemma eventuallyInverse (hm : M.Valid d a) (h : M.tables T P) (hl : M.liftBounds P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∀ i : Fin 4, ∀ j : M.Index, ∃ n : ℕ, ∃ f : Ambient (ZMod p),
        f.IsHomogeneous (n+1) ∧ aeval (projectP M p) f =
          (projectP M p i)^n * classP M p (X j) := by
  have hi := eventually_all.mpr (fun i => eventually_all.mpr (pencilInverse hm h i))
  filter_upwards [hi] with p hp
  intro _ hg i j
  let φ := aeval (R := ZMod p) (projectP M p)
  let x := classP M p (X j)
  let J : Ideal (Ambient (ZMod p)) := {
    carrier := {f | ∃ g, φ g = φ f * x}
    zero_mem' := ⟨0,by simp⟩
    add_mem' := by
      rintro f g ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [map_add,ha,hb,map_add,add_mul]⟩
    smul_mem' := by
      rintro r f ⟨a,ha⟩
      exact ⟨r*a,by rw [smul_eq_mul,map_mul,ha,map_mul,mul_assoc]⟩ }
  have hk : RingHom.ker φ.toRingHom ≤ J := by
    intro f hf
    have he : φ f = 0 := hf
    exact ⟨0,by rw [he,zero_mul,map_zero]⟩
  have hr (l : Fin 2) : X (l.castLE (by decide) : Fin 4) ∈ J.radical := by
    obtain ⟨n,g,he⟩ := hp l j hg
    exact ⟨n,g,by rw [map_pow,aeval_X]; exact he⟩
  obtain ⟨n,g,he⟩ := pencilRadical hg hl J hk hr i
  rw [map_pow,aeval_X] at he
  exact ⟨n,_,homogeneousComponent_isHomogeneous (n+1) g,homogeneousInverse hm.bounds i j n g he⟩

omit [Fact p.Prime] in
/-- Clear all rational coefficients with one positive integer. -/
lemma clearPolynomial {ι : Type} (f : MvPolynomial ι ℚ) :
    ∃ (n : ℕ) (g : MvPolynomial ι ℤ), 0 < n ∧
      MvPolynomial.map (Int.castRingHom ℚ) g = (n : MvPolynomial ι ℚ) * f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den,C c.num,c.den_pos,?_⟩
    rw [map_C,← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),← map_mul,Rat.den_mul_eq_num]
    rfl
  | add f g hf hg =>
    obtain ⟨n,F,hn,hF⟩ := hf
    obtain ⟨m,G,hm,hG⟩ := hg
    refine ⟨n*m,(m : MvPolynomial ι ℤ)*F + (n : MvPolynomial ι ℤ)*G,Nat.mul_pos hn hm,?_⟩
    simp only [map_add,map_mul,map_natCast,hF,hG,Nat.cast_mul]
    ring
  | mul_X f i hf =>
    obtain ⟨n,F,hn,hF⟩ := hf
    exact ⟨n,F*X i,hn,by rw [map_mul,hF,map_X,mul_assoc]⟩

/-- Apply a rational linear form to all geometric coefficients. -/
def rationalPart (L : Qbar →ₗ[ℚ] ℚ) (f : Ambient Qbar) : Ambient ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L (map_zero L) f.coeff)

omit [Fact p.Prime] in
/-- An integral right factor commutes with coefficient projection. -/
lemma rationalPartMul (L : Qbar →ₗ[ℚ] ℚ) (g : Ambient Qbar) (f : IntegralForm) :
    rationalPart L (g * reduce Qbar f) = rationalPart L g * reduce ℚ f := by
  ext m
  have he (g : Ambient Qbar) (i) : (rationalPart L g).coeff i = L (g.coeff i) := rfl
  rw [he,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,reduce,reduce,coeff_map,coeff_map]
  simp only [Int.coe_castRingHom]
  rw [mul_comm,mul_comm _ (f.coeff i.2 : ℚ),← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

omit [Fact p.Prime] in
/-- If a geometric multiplier is nonzero at a point, some rational
coordinate of the multiplier is nonzero there. -/
lemma rationalPartNonzero (x : Fin 4 → Qbar) (t : Ambient Qbar) (ht : eval x t ≠ 0) :
    ∃ L : Qbar →ₗ[ℚ] ℚ, aeval x (rationalPart L t) ≠ 0 := by
  classical
  let B := Module.Free.chooseBasis ℚ Qbar
  let s := t.support.biUnion (fun m => (B.repr (t.coeff m)).support)
  have he : t = ∑ i ∈ s, C (B i) *
      MvPolynomial.map (algebraMap ℚ Qbar) (rationalPart (B.coord i) t) := by
    ext m
    rw [coeff_sum]
    have hs : (B.repr (t.coeff m)).support ⊆ s := by
      by_cases hm : m ∈ t.support
      · exact fun i hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
      · simp [notMem_support_iff.mp hm]
    rw [← Finset.sum_subset hs (fun i _ hi => by
      rw [coeff_C_mul,coeff_map]
      change _ * algebraMap ℚ Qbar (B.repr (t.coeff m) i) = _
      rw [Finsupp.notMem_support_iff.mp hi,map_zero,mul_zero])]
    conv_lhs => rw [← B.linearCombination_repr (t.coeff m)]
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul,coeff_map,Algebra.smul_def,mul_comm]
    rfl
  by_contra! h
  apply ht
  rw [he,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [map_mul,← eval₂_eq_eval_map]
    change _ * aeval x (rationalPart (B.coord i) t) = 0
    rw [h,mul_zero]

omit [Fact p.Prime] in
/-- Descend an individual local generation identity to integral
polynomials without losing nonvanishing at the given geometric point. -/
lemma integralMultiplier (x : Fin 4 → Qbar) (f a b : IntegralForm)
    (t u v : Ambient Qbar) (ht : eval x t ≠ 0)
    (he : u * reduce Qbar a + v * reduce Qbar b = t * reduce Qbar f) :
    ∃ T : IntegralForm, SixStep.ev x T ≠ 0 ∧ T*f ∈ Ideal.span ({a,b} : Set IntegralForm) := by
  obtain ⟨L,hL⟩ := rationalPartNonzero x t ht
  have h := congrArg (rationalPart L) he
  have hadd (r s) : rationalPart L (r+s) = rationalPart L r + rationalPart L s := by
    ext m
    change L (r.coeff m + s.coeff m) = L (r.coeff m) + L (s.coeff m)
    exact map_add _ _ _
  rw [hadd,rationalPartMul,rationalPartMul,rationalPartMul] at h
  obtain ⟨n,T,hn,hT⟩ := clearPolynomial (rationalPart L t)
  obtain ⟨k,U,hk,hU⟩ := clearPolynomial (rationalPart L u)
  obtain ⟨l,V,hl,hV⟩ := clearPolynomial (rationalPart L v)
  refine ⟨(k : IntegralForm)*l*T,?_,Ideal.mem_span_pair.mpr
    ⟨(n : IntegralForm)*l*U,(n : IntegralForm)*k*V,?_⟩⟩
  · have hv : aeval x (MvPolynomial.map (Int.castRingHom ℚ) T) = SixStep.ev x T := by
      rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
        RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)]
    rw [map_mul,map_mul,map_natCast,map_natCast,← hv,hT,map_mul,map_natCast]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (Nat.cast_ne_zero.mpr hl.ne'))
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hL)
  apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_mul,map_natCast,map_add,hT,hU,hV]
  unfold reduce at h
  linear_combination (n : Ambient ℚ)*k*l*h

omit [Fact p.Prime] in
/-- Clear the finitely many rational multipliers of an ideal membership. -/
lemma clearSpan {ι : Type} (S : Set (MvPolynomial ι ℤ)) {F : MvPolynomial ι ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) F ∈
      Ideal.span (MvPolynomial.map (Int.castRingHom ℚ) '' S)) :
    ∃ n : ℕ, 0 < n ∧ (n : MvPolynomial ι ℤ)*F ∈ Ideal.span S := by
  let φ := MvPolynomial.map (σ := ι) (Int.castRingHom ℚ)
  have lift (x) (hx : x ∈ Ideal.span (φ '' S)) :
      ∃ n : ℕ, 0 < n ∧ ∃ y ∈ Ideal.span S, φ y = n*x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f,hf,rfl⟩ := hx
      exact ⟨1,by decide,f,Ideal.subset_span hf,by simp⟩
    | zero => exact ⟨1,by decide,0,Ideal.zero_mem _,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn,u,hu,he⟩ := hx
      obtain ⟨m,hm,v,hv,hf⟩ := hy
      refine ⟨n*m,Nat.mul_pos hn hm,_,(Ideal.span S).add_mem
        ((Ideal.span S).mul_mem_left (m : MvPolynomial ι ℤ) hu)
        ((Ideal.span S).mul_mem_left (n : MvPolynomial ι ℤ) hv),?_⟩
      simp only [map_mul,map_add,map_natCast,he,hf,Nat.cast_mul]
      ring
    | smul a x _ hx =>
      obtain ⟨n,hn,u,hu,he⟩ := hx
      obtain ⟨m,v,hm,hv⟩ := clearPolynomial a
      refine ⟨m*n,Nat.mul_pos hm hn,v*u,(Ideal.span S).mul_mem_left v hu,?_⟩
      rw [map_mul,he,show φ v = _ from hv,smul_eq_mul,Nat.cast_mul]
      ring
  obtain ⟨n,hn,y,hy,he⟩ := lift _ h
  have h' : y = n * F := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_mul,map_natCast]
    exact he
  exact ⟨n,hn,h' ▸ hy⟩

omit [Fact p.Prime] in
/-- A fixed projected open covered on the geometric full cone is
covered at every prime of the projected ring for all large p. The
Nullstellensatz gives one integral identity for this entire open. -/
lemma spreadCover (h : M.tables T P) (f : IntegralForm) (S : Set IntegralForm)
    (hc : ∀ z : M.Index → Qbar, (∀ r ∈ M.relations, SixStep.ev z r = 0) →
      SixStep.ev (M.project z) f ≠ 0 → ∃ g ∈ S, SixStep.ev (M.project z) g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime →
      RingHom.ker (aeval (projectP M p)).toRingHom ≤ Q →
      reduce (ZMod p) f ∉ Q → ∃ g ∈ S, reduce (ZMod p) g ∉ Q := by
  let Z := SixStep.ev (M.project (X : M.Index → MvPolynomial M.Index ℤ))
  let U : Set (MvPolynomial M.Index ℤ) := (M.relations : Set _) ∪ (Z '' S)
  let π := MvPolynomial.map (σ := M.Index) (Int.castRingHom ℚ)
  have hrad : π (Z f) ∈ (Ideal.span (π '' U)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    have he (r) : aeval z (π r) = SixStep.ev z r := by
      rw [show π = MvPolynomial.map (Int.castRingHom ℚ) from rfl,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
        RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)]
    have hzero (r) (hr : r ∈ U) : SixStep.ev z r = 0 := by
      rw [← he]
      exact mem_zeroLocus_iff.mp hz _ (Ideal.subset_span ⟨r,hr,rfl⟩)
    have hp (g) : SixStep.ev z (Z g) = SixStep.ev (M.project z) g := by
      unfold Z
      rw [SixStep.evMap]
      simp only [Model.project,map_sum,map_mul,map_intCast,eval₂Hom_X']
      rfl
    rw [he,hp]
    by_contra hf
    obtain ⟨g,hg,hn⟩ := hc z (fun r hr => hzero r (.inl hr)) hf
    exact hn ((hp g).symm.trans (hzero _ (.inr ⟨g,hg,rfl⟩)))
  obtain ⟨n,hn⟩ := hrad
  rw [← map_pow] at hn
  obtain ⟨b,hb,hm⟩ := clearSpan U hn
  filter_upwards [eventually_gt_atTop b] with p hbp
  intro hp hg Q hQ hk hf
  let : Algebra (Ambient (ZMod p)) (RingP M p) := (aeval (projectP M p)).toRingHom.toAlgebra
  let : Module.Finite (Ambient (ZMod p)) (RingP M p) := finiteProjection hg
  let : Algebra.IsIntegral (Ambient (ZMod p)) (RingP M p) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨W,_,hw,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (RingP M p))
    (fun _ hx => hk (Ideal.mem_bot.mp hx))
  let ρ := (classP M p).toRingHom.comp (MvPolynomial.map (Int.castRingHom (ZMod p)))
  have hρ (g) : ρ (Z g) ∈ W ↔ reduce (ZMod p) g ∈ Q := by
    rw [← he,Ideal.mem_under]
    change _ ↔ aeval (projectP M p) (reduce (ZMod p) g) ∈ W
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (ZMod p) (RingP M p)).comp _) (Int.castRingHom _)]
    unfold Z
    rw [SixStep.evMap]
    simp only [Model.project,map_sum,map_mul,map_intCast,ρ,RingHom.comp_apply,
      map_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    rfl
  by_contra! bad
  have hle : Ideal.span U ≤ Ideal.comap ρ W := by
    apply Ideal.span_le.mpr
    rintro r (hr | ⟨g,hg,rfl⟩)
    · have hz : ρ r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨r,hr,rfl⟩)
      change ρ r ∈ W
      rw [hz]
      exact W.zero_mem
    · exact (hρ g).mpr (bad g hg)
  have hb' : IsUnit (b : ZMod p) := isUnit_iff_ne_zero.mpr fun e =>
    hbp.not_ge (Nat.le_of_dvd hb ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have hnb : (b : RingP M p) ∉ W := fun he =>
    hw.ne_top (Ideal.eq_top_of_isUnit_mem W he (by
      simpa using hb'.map (algebraMap (ZMod p) (RingP M p))))
  have hz : ρ ((b : MvPolynomial M.Index ℤ) * Z f ^ n) ∈ W := hle hm
  rw [map_mul,map_natCast,map_pow] at hz
  exact hf ((hρ f).mp (hw.mem_of_pow_mem n ((hw.mem_or_mem hz).resolve_left hnb)))

omit [Fact p.Prime] in
/-- §3.5. A projected integral equation vanishes at every geometric
point of the full cone by its rational ideal membership. -/
lemma geometricEquation {w : IntegralForm} (hf : w ∈ Equations M) (z : M.Index → Qbar)
    (hz : ∀ f ∈ M.relations, SixStep.ev z f = 0) :
    SixStep.ev (M.project z) w = 0 := by
  have he : inFull M w ∈ M.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [show Ideal.Quotient.mk M.ideal (inFull M w) = _ from classInFull M w]
    exact hf.2
  have hz' : M.ideal ≤ RingHom.ker (aeval (R := ℚ) z).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change aeval (R := ℚ) z _ = 0
    rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap ℚ Qbar).comp _) (Int.castRingHom _)]
    exact hz f hf
  have hh : (aeval (R := ℚ) z).toRingHom (inFull M w) = 0 := hz' he
  rw [inFull,SixStep.evMap] at hh
  simp only [Model.project,map_sum,map_mul,map_intCast,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,aeval_X] at hh
  exact hh

omit [Fact p.Prime] in
/-- Spread local generation on the specified minor open. Finitely
many integral equations suffice by Noetherianity before reduction. -/
lemma eventuallyGenerate (hm : M.Valid d a) (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      RingHom.ker (aeval (projectP M p)).toRingHom ≤ ideal M (ZMod p) →
      ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime → ideal M (ZMod p) ≤ Q →
      reduce (ZMod p) M.minor ∉ Q → ∀ g ∈ ideal M (ZMod p),
        vanishes (ZMod p) Q (Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))) g := by
  let J := Ideal.span ({M.eqn 0,M.eqn 1} : Set IntegralForm)
  let S (f : IntegralForm) := {t : IntegralForm | t*f ∈ J}
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (Equations M)).mp (Ideal.span (Equations M)).fg_of_isNoetherianRing
  have hcov : ∀ᶠ p : ℕ in atTop, ∀ f ∈ s, ∀ [Fact p.Prime], Good h p →
      ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime →
        RingHom.ker (aeval (projectP M p)).toRingHom ≤ Q →
        reduce (ZMod p) M.minor ∉ Q → ∃ t ∈ S f, reduce (ZMod p) t ∉ Q := by
    apply (eventually_all_finset s).mpr
    intro f hf
    apply spreadCover h M.minor (S f)
    intro z hz hd
    have hv (y) (hy : ∀ r ∈ M.relations, SixStep.ev y r = 0) :
        eval (M.project y) (reduce Qbar f) = 0 := by
      rw [reduce,← eval₂_eq_eval_map]
      exact geometricEquation (hs hf) y hy
    obtain ⟨t,ht,he⟩ := hm.localEquations.2.2 (reduce Qbar f) hv z hz hd
    have hp : Set.range (fun i => MvPolynomial.map (Int.castRingHom Qbar) (M.eqn i)) =
        ({reduce Qbar (M.eqn 0),reduce Qbar (M.eqn 1)} : Set (Ambient Qbar)) := by
      ext g
      simp [Fin.exists_fin_two,reduce,eq_comm]
    rw [hp,Ideal.mem_span_pair] at he
    obtain ⟨u,v,he⟩ := he
    obtain ⟨T,hT,hmem⟩ := integralMultiplier _ f (M.eqn 0) (M.eqn 1) t u v ht he
    exact ⟨T,hmem,hT⟩
  filter_upwards [hcov] with p hp
  intro _ hg hk Q hQ hle hd
  let I := Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))
  have hmap : Ideal.map (MvPolynomial.map (Int.castRingHom (ZMod p))) J ≤ I := by
    unfold J
    rw [Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    rcases hg with rfl | h'
    · exact Ideal.subset_span ⟨0,rfl⟩
    · rw [Set.mem_singleton_iff] at h'
      subst g
      exact Ideal.subset_span ⟨1,rfl⟩
  change ideal M (ZMod p) ≤ near hQ I
  have he' : Ideal.span (Equations M) = Ideal.span (s : Set IntegralForm) := he
  rw [← idealMap,he',Ideal.map_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨t,ht,hout⟩ := hp f hf hg Q hQ (hk.trans hle) hd
  refine ⟨_,hout,?_⟩
  unfold reduce
  rw [← map_mul]
  exact hmap (Ideal.mem_map_of_mem _ ht)

omit [Fact p.Prime] in
/-- Spread a geometric Jacobian cover on the four projected opens.
Only the characteristic-zero smoothness assertion is needed here. -/
lemma spreadJacobian (h : M.tables T P)
    (hs : ∀ z : M.Index → Qbar, (∀ r ∈ M.relations, SixStep.ev z r = 0) →
      (∃ i, M.project z i ≠ 0) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
        SixStep.ev (M.project z) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      RingHom.ker (aeval (projectP M p)).toRingHom ≤ ideal M (ZMod p) →
      ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime → ideal M (ZMod p) ≤ Q →
        (∃ i, X i ∉ Q) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
          reduce (ZMod p) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ Q := by
  let S := {w | ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
    w = pderiv i f * pderiv j g - pderiv j f * pderiv i g}
  have hcov := eventually_all.mpr fun i => spreadCover h (X i) S (by
    intro z hz hne
    rw [eval₂Hom_X'] at hne
    obtain ⟨f,hf,g,hg,j,k,hd⟩ := hs z hz ⟨i,hne⟩
    exact ⟨_,⟨f,hf,g,hg,j,k,rfl⟩,hd⟩)
  filter_upwards [hcov] with p hp
  rintro _ hg hk Q hQ hle ⟨i,hi⟩
  have hi' : reduce (ZMod p) (X i) ∉ Q := by simpa [reduce] using hi
  obtain ⟨_,⟨f,hf,g,hg,j,k,rfl⟩,hd⟩ := hp i hg Q hQ (hk.trans hle) hi'
  exact ⟨f,hf,g,hg,j,k,hd⟩

end ProjectedReduction

section ConeRegularity
open ConeBasis

/-- A single nonzero integer kills all integer torsion in the quotient
by J. Take a finite generating set of the saturation in the Noetherian ring. -/
lemma torsionBound {R : Type} [CommRing R] [IsNoetherianRing R] (J : Ideal R) :
    ∃ D : ℕ, 0 < D ∧ ∀ x : R, (∃ n : ℕ, 0 < n ∧ (n : R)*x ∈ J) → (D : R)*x ∈ J := by
  classical
  let S : Ideal R := {
    carrier := {x | ∃ n : ℕ, 0 < n ∧ (n : R)*x ∈ J}
    zero_mem' := ⟨1, by decide, by simp⟩
    add_mem' := by
      rintro x y ⟨n,hn,hx⟩ ⟨m,hm,hy⟩
      refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
      rw [Nat.cast_mul, mul_add, mul_assoc, mul_left_comm, mul_assoc]
      exact J.add_mem (J.mul_mem_left (m : R) hx) (J.mul_mem_left (n : R) hy)
    smul_mem' := by
      rintro r x ⟨n,hn,hx⟩
      refine ⟨n,hn,?_⟩
      rw [smul_eq_mul,mul_left_comm]
      exact J.mul_mem_left _ hx }
  obtain ⟨s,hs⟩ := S.fg_of_isNoetherianRing
  have hx : ∀ x : R, ∃ n : ℕ, 0 < n ∧ (x ∈ s → (n : R)*x ∈ J) := by
    intro x
    by_cases h : x ∈ s
    · have hh : x ∈ S := hs ▸ Submodule.subset_span (show x ∈ (s : Set R) from h)
      obtain ⟨n,hn,hn'⟩ := hh
      exact ⟨n,hn,fun _ => hn'⟩
    · exact ⟨1,by decide,fun hh => (h hh).elim⟩
  choose n hn hn' using hx
  refine ⟨∏ x ∈ s, n x, Finset.prod_pos (fun x _ => hn x), ?_⟩
  intro x h
  change x ∈ S at h
  rw [← hs] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem n (show x ∈ s from hx)
    rw [hc,Nat.cast_mul,mul_comm (n x : R) (c : R),mul_assoc]
    exact J.mul_mem_left _ (hn' x hx)
  | zero => simp
  | add x y _ _ ha hb => rw [mul_add]; exact J.add_mem ha hb
  | smul r x _ ha => rw [smul_eq_mul,mul_left_comm]; exact J.mul_mem_left _ ha

/-- All scalar multiples of the generic section tuple are obtained by
specializing one polynomial parameter. This proves primality over ℚ. -/
lemma rationalConePrime (hm : M.Valid d a) : M.ideal.IsPrime := by
  obtain ⟨C,x,y,q,s,hs⟩ := hm.series
  let : Algebra ℚ C.K := ((algebraMap Qbar C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have he : ∀ r : M.Poly, r ∈ M.ideal ↔
      ∀ t : C.K, aeval (fun i => t * s i) r = 0 := hs.2.2.2.2.2.2.2.2.2.2
  let φ : M.Poly →+* Polynomial C.K :=
    eval₂Hom ((Polynomial.C).comp (algebraMap ℚ C.K))
      (fun i => Polynomial.X * Polynomial.C (s i))
  have hv (t : C.K) (r : M.Poly) :
      Polynomial.eval t (φ r) = aeval (fun i => t * s i) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add f g hf hg => rw [map_add,Polynomial.eval_add,hf,hg,map_add]
    | mul_X f i hf =>
      rw [map_mul,Polynomial.eval_mul,hf,map_mul,aeval_X]
      simp [φ]
      exact Or.inl (mul_comm _ _)
  let : Infinite C.K := Infinite.of_injective (algebraMap ℚ C.K) (algebraMap ℚ C.K).injective
  have hk : M.ideal = RingHom.ker φ := by
    ext r
    rw [he, RingHom.mem_ker]
    constructor
    · intro hr
      exact Polynomial.funext fun t => by rw [hv,hr,Polynomial.eval_zero]
    · intro hr t
      rw [← hv,hr,Polynomial.eval_zero]
  rw [hk]
  exact RingHom.ker_isPrime _


/-- Regularity of a fixed integral form spreads outside finitely many
primes. For λx = py in the rational cone, the torsion bound gives
Dy = λz there. Cancel λ over ℚ before reducing Dx = pz. -/
lemma regularReduction (hm : M.Valid d a) {T : M.Table} {P : ℝ} (h : M.tables T P)
    (L : MvPolynomial M.Index ℤ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      MvPolynomial.map (Int.castRingHom (ZMod p)) L ∉ idealP M p →
      ∀ x : RingP M p, classP M p (MvPolynomial.map (Int.castRingHom (ZMod p)) L) * x = 0 →
        x = 0 := by
  let ρ := MvPolynomial.map (σ := M.Index) (Int.castRingHom ℚ)
  let I := M.ideal.comap ρ
  let J := I ⊔ Ideal.span {L}
  obtain ⟨D,hD,hkill⟩ := torsionBound J
  filter_upwards [eventually_gt_atTop D] with p large
  intro _ hg hl x hx
  let π := MvPolynomial.map (σ := M.Index) (Int.castRingHom (ZMod p))
  have hL : ρ L ∉ M.ideal := fun h0 => hl (reduceFull hg _ h0)
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨F,rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective f
  change classP M p (π L) * classP M p (π F) = 0 at hx
  rw [← map_mul, ← map_mul] at hx
  obtain ⟨H,hH,hH'⟩ := liftIdeal (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  let K := L*F-H
  have hK : π K = 0 := by unfold K π; rw [map_sub, hH,sub_self]
  have hdiv (m) : (p : ℤ) ∣ K.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change Int.castRingHom (ZMod p) (K.coeff m) = 0
    rw [← coeff_map]
    change (π K).coeff m = 0
    simp [hK]
  let G := ∑ m ∈ K.support, monomial m (K.coeff m / (p : ℤ))
  have he : L*F-H = (p : MvPolynomial M.Index ℤ) * G := by
    change K = _
    conv_lhs => rw [K.as_sum]
    unfold G
    rw [Finset.mul_sum, ← map_natCast (C : ℤ →+* MvPolynomial M.Index ℤ)]
    exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, Int.mul_ediv_cancel' (hdiv m)]
  have hHJ : H ∈ I := hH'
  have hG := hkill G ⟨p, by omega, by
    rw [← he]
    exact J.sub_mem ((show Ideal.span {L} ≤ J from le_sup_right)
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))) ((show I ≤ J from le_sup_left) hHJ)⟩
  obtain ⟨R,hR,Z,hZ,he'⟩ := Submodule.mem_sup.mp hG
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hZ
  have hi : L*((D : MvPolynomial M.Index ℤ)*F - p*z) ∈ I := by
    have hid : L*((D : MvPolynomial M.Index ℤ)*F - p*z) = D*H + p*R := by
      linear_combination (D : MvPolynomial M.Index ℤ) * he -
        (p : MvPolynomial M.Index ℤ) * he'
    rw [hid]
    exact I.add_mem (I.mul_mem_left _ hHJ) (I.mul_mem_left _ hR)
  change ρ _ ∈ M.ideal at hi
  rw [map_mul] at hi
  have hz := reduceFull hg _ (((rationalConePrime hm).mem_or_mem hi).resolve_left hL)
  have hu : IsUnit (D : RingP M p) := by
    have hd : (D : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun hdp => large.not_ge (Nat.le_of_dvd hD hdp)
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hd).map (algebraMap (ZMod p) (RingP M p))
  have hp : (p : MvPolynomial M.Index (ZMod p)) = 0 := by
    rw [← map_natCast (C : ZMod p →+* MvPolynomial M.Index (ZMod p)), ZMod.natCast_self, map_zero]
  rw [map_sub, map_mul, map_mul, map_natCast, map_natCast, hp, zero_mul, sub_zero] at hz
  apply hu.mul_right_eq_zero.mp
  simpa only [map_mul,map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hz

end ConeRegularity

section SuppliedSeries

open AlgebraicGeometry

/-- The data of the supplied series used on the original normalization.
The basis of Lemma 3.2 will be used only to compare spans. -/
structure SeriesData {F : Equation} (M : Model) (B : Chart F) (s : M.Index → B.C.K) : Prop where
  rational : letI : Algebra ℚ B.C.K :=
    ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
    ∀ i, s i ∈ IntermediateField.adjoin ℚ {B.x,B.y}
  independent : LinearIndependent Qbar s
  spans : ∀ u, u ∈ Submodule.span Qbar (Set.range s) ↔ regularTensor B 3 u
  kernel : letI : Algebra ℚ B.C.K :=
    ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
    ∀ r : M.Poly, r ∈ M.ideal ↔ ∀ t : B.C.K, aeval (fun i => t * s i) r = 0

/-- Recover the chart without changing the functions or marking in §3.5. -/
lemma suppliedSeries (hm : M.Valid d a) :
    ∃ (B : Chart d.F) (q : B.C.X) (s : M.Index → B.C.K),
      SeriesData M B s ∧ B.C.genus = M.g ∧
      ∃ f lam : B.C.K, Model.localGenerator B.C q (KaehlerDifferential.D Qbar B.C.K B.x) f ∧
        lam ≠ 0 ∧ ∀ i, Model.hasValue B.C q (s i / f ^ 3) (lam * M.Y i) := by
  obtain ⟨C,x,y,q,s,hg,hx,hxy,hF,_,_,hr,hl,hs,⟨f,l,hf,hn,hv,_⟩,hk⟩ := hm.series
  let B : Chart d.F := ⟨C,normalizationOfChart d.irreducible C x y hx hxy hF,
    hg.symm ▸ hm.genus,x,y,hx,hxy,hF⟩
  exact ⟨B,q,s,⟨hr,hl,hs,hk⟩,hg,f,l,hf,hn,hv⟩

/-- Clear two rational polynomials by the same positive integer. -/
lemma clearPair {J : Type} (f g : MvPolynomial J ℚ) :
    ∃ (n : ℕ) (F G : MvPolynomial J ℤ), 0 < n ∧
      MvPolynomial.map (Int.castRingHom ℚ) F = (n : MvPolynomial J ℚ) * f ∧
      MvPolynomial.map (Int.castRingHom ℚ) G = (n : MvPolynomial J ℚ) * g := by
  obtain ⟨k,F,hk,hF⟩ := clearPolynomial f
  obtain ⟨l,G,hl,hG⟩ := clearPolynomial g
  exact ⟨k*l,l*F,k*G,Nat.mul_pos hk hl,by rw [map_mul,map_natCast,hF,Nat.cast_mul]; ring,
    by rw [map_mul,map_natCast,hG,Nat.cast_mul,mul_assoc]⟩

variable {F : Equation} {B : Chart F} {s : M.Index → B.C.K}

/-- §3.5, p. 15. Integral coordinates for the given system, with one
common denominator nonzero at the original generic point. -/
lemma seriesNumerators (h : SeriesData M B s) :
    ∃ (D : Equation) (A : M.Index → Equation), SixStep.ev ![B.x,B.y] D ≠ 0 ∧
      ∀ j, SixStep.ev ![B.x,B.y] (A j) = SixStep.ev ![B.x,B.y] D * s j := by
  classical
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have : CharZero B.C.K := charZero_of_injective_algebraMap (algebraMap Qbar B.C.K).injective
  let v := ![B.x,B.y]
  let e := SixStep.ev v
  have ev (r : Equation) : e r = aeval v (MvPolynomial.map (Int.castRingHom ℚ) r) := by
    rw [aeval_def,eval₂_map,Subsingleton.elim ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ))
      (Int.castRingHom B.C.K)]
    rfl
  have pair (i) : ∃ D A : Equation, e D ≠ 0 ∧ e A = e D * s i := by
    by_cases hi : s i = 0
    · exact ⟨1,0,by simp,by simp [hi]⟩
    have hr := h.rational i
    rw [← Matrix.range_cons_cons_empty B.x B.y ![],IntermediateField.mem_adjoin_range_iff] at hr
    obtain ⟨f,g,he⟩ := hr
    have hn : aeval v g ≠ 0 := fun hz => hi (he.trans (by rw [show aeval v g = 0 from hz,div_zero]))
    obtain ⟨n,A,D,hp,hA,hD⟩ := clearPair f g
    refine ⟨D,A,?_,?_⟩
    · rw [ev,hD,map_mul,map_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hn
    · rw [ev,ev,hD,hA,map_mul,map_mul,he,mul_assoc,mul_div_cancel₀ _ hn]
  choose D A hn he using pair
  refine ⟨∏ i, D i,fun j => (∏ i ∈ Finset.univ.erase j, D i)*A j,?_,fun j => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  change e _ = e _ * s j
  rw [map_mul,he,← mul_assoc,← map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

/-- Rational linear projection preserves the plane kernel because its
generator has integral coefficients. -/
lemma planeProjection (B : Chart F) (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (L : Qbar →ₗ[ℚ] ℚ) (f : MvPolynomial (Fin 2) Qbar) (hf : aeval ![B.x,B.y] f = 0) :
    letI : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
    aeval ![B.x,B.y] (conePart L f) = 0 := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have hm : f ∈ RingHom.ker (aeval (R := Qbar) ![B.x,B.y]) := hf
  rw [SmaleB.Paper.chartKernel hi B.C B.x B.y B.transcendence B.equation,
    Ideal.mem_span_singleton] at hm
  obtain ⟨g,rfl⟩ := hm
  let G := MvPolynomial.map (Int.castRingHom ℚ) F
  have e : MvPolynomial.map (Int.castRingHom Qbar) F =
      MvPolynomial.map (algebraMap ℚ Qbar) G := by
    unfold G
    rw [MvPolynomial.map_map,Subsingleton.elim
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)]
  have hG : aeval ![B.x,B.y] G = 0 := by
    unfold G
    rw [aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ)) (Int.castRingHom B.C.K)]
    exact B.equation
  rw [e,mul_comm,conePart_mul,map_mul,hG,mul_zero]

/-- Cancel the common denominator in each homogeneous relation after
projecting its coefficients. -/
lemma seriesPart (h : SeriesData M B s) (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (L : Qbar →ₗ[ℚ] ℚ) (f : MvPolynomial M.Index Qbar) (m : ℕ) (hf : f.IsHomogeneous m)
    (hz : aeval s f = 0) : conePart L f ∈ M.ideal := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have : IsScalarTower ℚ Qbar B.C.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D,A,hd,ha⟩ := seriesNumerators h
  let v := ![B.x,B.y]
  let u := fun j => MvPolynomial.map (Int.castRingHom ℚ) (A j)
  have hu : (fun j => aeval v (u j)) = fun j => SixStep.ev v D * s j := by
    funext j
    unfold u
    rw [aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ)) (Int.castRingHom B.C.K)]
    exact ha j
  have he : aeval v (aeval (fun j => MvPolynomial.map (algebraMap ℚ Qbar) (u j)) f) = 0 := by
    rw [aeval_eq_bind₁,aeval_bind₁]
    simp only [aeval_map_algebraMap]
    rw [hu,coneScale _ _ hf,hz,zero_mul]
  have hh := planeProjection B hi L _ he
  change aeval v _ = 0 at hh
  rw [conePart_subst,aeval_eq_bind₁ u,aeval_bind₁,hu,coneScale _ _ (conePart_degree L f m hf)] at hh
  apply (h.kernel _).mpr
  intro t
  rw [coneScale _ _ (conePart_degree L f m hf),
    (mul_eq_zero.mp hh).resolve_right (pow_ne_zero m hd),zero_mul]

/-- The full cone after scalar extension is the kernel of graded
evaluation, for the original basis in the model. -/
lemma seriesKernel (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F)) :
    Ideal.span (MvPolynomial.map (Int.castRingHom Qbar) '' (M.relations : Set _)) =
      RingHom.ker (cubicGradedMap s) := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have : IsScalarTower ℚ Qbar B.C.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Infinite B.C.K := Infinite.of_injective _ (algebraMap Qbar B.C.K).injective
  have he : M.ideal.map (MvPolynomial.map (algebraMap ℚ Qbar)) =
      Ideal.span (MvPolynomial.map (Int.castRingHom Qbar) '' (M.relations : Set _)) := by
    rw [Model.ideal,Ideal.map_span,Set.image_image]
    simp only [MvPolynomial.map_map,Subsingleton.elim
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)]
  rw [← he]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) ?_
  · intro f hf
    apply RingHom.mem_ker.mpr
    apply Polynomial.funext
    intro t
    rw [cubicGradedMap_eval,aeval_map_algebraMap,Polynomial.eval_zero]
    exact (h.kernel _).mp hf t
  intro f hf
  have he := RingHom.mem_ker.mp hf
  rw [← sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro m _
  have hz : aeval s (homogeneousComponent m f) = 0 := by
    rw [← cubicGradedMap_coeff,he,Polynomial.coeff_zero]
  obtain ⟨t,b,l,hf⟩ := conePart_sum (homogeneousComponent m f)
  rw [hf]
  apply Ideal.sum_mem
  intro i _
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
    (seriesPart h hi _ _ _ (homogeneousComponent_isHomogeneous m f) hz))

/-- Descent commutes with the four integral rows, in the rational cone itself. -/
lemma seriesRowsPart (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (L : Qbar →ₗ[ℚ] ℚ) (f : Ambient Qbar) (m : ℕ) (hf : f.IsHomogeneous m)
    (hz : aeval (M.project s) f = 0) :
    aeval (M.project (fun i => M.classOf (X i))) (conePart L f) = 0 := by
  let r := fun i => cubicRowForm (M.proj i)
  let r' := fun i => cubicRowQ (M.proj i)
  have hrow : (fun i => MvPolynomial.map (algebraMap ℚ Qbar) (r' i)) = r := by
    funext i
    simp [r,r',cubicRowQ,cubicRowForm]
  have hm : (aeval r f).IsHomogeneous m :=
    by simpa [r] using hf.aeval r (fun i => cubicRowForm_degree (M.proj i))
  have h0 := seriesPart h hi L _ m hm ((cubicRowsEval s M.proj f).trans hz)
  rw [← hrow,conePart_subst] at h0
  have he : M.classOf (aeval r' (conePart L f)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h0
  have e : M.classOf.comp (aeval r') = aeval (M.project (fun i => M.classOf (X i))) := by
    ext i
    simp [r',cubicRowQ,Model.project]
  rw [← e]
  exact he

/-- The two rows on the supplied system are independent over the
geometric constants. Test rational projections against two distinct
standard basis indices with the same lift of one. -/
lemma seriesRowsIndependent (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) :
    LinearIndependent Qbar ![M.project s 0, M.project s 1] := by
  obtain ⟨T,hT⟩ := hm.freeBasis
  obtain ⟨j,hj⟩ := hT.1
  let v : Fin 2 → M.StdIndex := ![(1,0,j),(0,1,j)]
  have hv : Function.Injective v := by
    intro i k
    fin_cases i <;> fin_cases k <;> simp [v]
  have hlin : LinearIndependent ℚ ![M.pencil 0,M.pencil 1] := by
    have he : M.standard T ∘ v = ![M.pencil 0,M.pencil 1] := by
      funext i
      fin_cases i <;> simp [v,Model.standard,hj]
    rw [← he]
    exact hT.2.2.1.comp _ hv
  apply LinearIndependent.pair_iff.mpr
  intro u w he
  have step (L : Qbar →ₗ[ℚ] ℚ) : L u = 0 ∧ L w = 0 := by
    let f : Ambient Qbar := C u * X 0 + C w * X 1
    have hf : f.IsHomogeneous 1 := ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _)).add
      ((isHomogeneous_C _ _).mul (isHomogeneous_X _ _))
    have hz : aeval (M.project s) f = 0 := by simpa [f,Algebra.smul_def] using he
    have hp := seriesRowsPart h d.irreducible L f 1 hf hz
    have hc (c : Qbar) (i : Fin 4) :
        conePartAdd L (C c * X i) = C (L c) * X i := by
      change conePart L _ = _
      have hc' : conePart L (C c : Ambient Qbar) = C (L c) := by
        ext m
        change L ((C c : Ambient Qbar).coeff m) = _
        simp [coeff_C,apply_ite L]
      rw [← map_X (algebraMap ℚ Qbar) i,conePart_mul,hc']
    change aeval _ (conePartAdd L (C u * X 0 + C w * X 1)) = 0 at hp
    rw [map_add,hc,hc,map_add,map_mul,map_mul,aeval_C,aeval_C,aeval_X,aeval_X] at hp
    apply LinearIndependent.pair_iff.mp hlin
    rw [← Algebra.smul_def,← Algebra.smul_def] at hp
    exact hp
  have zero (x : Qbar) (hx : ∀ L : Qbar →ₗ[ℚ] ℚ, L x = 0) : x = 0 := by
    apply (Module.Free.chooseBasis ℚ Qbar).eval_injective
    rw [map_zero]
    exact LinearMap.ext hx
  exact ⟨zero u fun L => (step L).1,zero w fun L => (step L).2⟩

/-- §3.5, pp. 15–16. A comparison basis supplies the nonvanishing
differential, while the given germs and cone cover supply the pencil. -/
lemma seriesPencil (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) {S : MonicChart B} {b : ℕ} (V : PluriBasis S 3 b) :
    CubicPencil B (M.project s 0) (M.project s 1) := by
  have hδ := S.originalDifferential d.irreducible V.w V.form
  have hl := seriesRowsIndependent hm h
  have hx : M.project s 0 ≠ 0 := hl.ne_zero 0
  have ht : Transcendental Qbar (M.project s 1 / M.project s 0) := by
    intro ha
    obtain ⟨z,hz⟩ := ha.isIntegral.mem_range_algebraMap_of_minpoly_splits
      (K := Qbar) (IsAlgClosed.splits _)
    have he : (-z) • M.project s 0 + (1 : Qbar) • M.project s 1 = 0 := by
      rw [neg_smul,one_smul,Algebra.smul_def,(eq_div_iff hx).mp hz,neg_add_cancel]
    exact one_ne_zero (LinearIndependent.pair_iff.mp hl _ _ he).2
  refine ⟨hx,ht,fun q f hf => ?_⟩
  let T := B.C.X.presheaf.stalk q
  let _ := stalkConstants B.C q
  have := stalkConstants_tower B.C q
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  let ι := algebraMap T B.C.K
  choose v hv using fun i => (regularTensor_frames hδ 3 (s i)).mp
    ((h.spans _).mp (Submodule.subset_span (Set.mem_range_self i))) q f hf
  have hw (i) : M.project s i = ι (M.project v i) * f^3 := by
    unfold Model.project
    rw [map_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_intCast,hv,mul_assoc]
  refine ⟨_,_,hw 0,hw 1,?_⟩
  by_cases hu : IsUnit (M.project v 0)
  · exact Or.inl hu
  have hn : M.project v 0 ≠ 0 := fun he => hx (by rw [hw,he,map_zero,zero_mul])
  have hq := (stalkJetCriterion B.C q ⟨_,hn,hu⟩).1
  let k := IsLocalRing.ResidueField T
  let ρ := IsLocalRing.residue T
  let j := algebraMap Qbar k
  choose z hz using fun i => closedPointScalar B.C q hq (v i)
  have he (i) : ρ (v i) = j (z i) := sub_eq_zero.mp (by
    change ρ (v i) - ρ (algebraMap Qbar T (z i)) = 0
    rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr (hz i))
  have hz₀ : z ≠ 0 := by
    choose w hw using fun i => (regularTensor_frames hδ 3 (V.s i)).mp
      ((V.spans _).mp (Submodule.subset_span (Set.mem_range_self i))) q f hf
    obtain ⟨i,hi⟩ := cubicUnitColumn hδ V q f hf w hw
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp
      ((h.spans _).mpr ((V.spans _).mp (Submodule.subset_span (Set.mem_range_self i))))
    have e : w i = ∑ l, algebraMap Qbar T (c l) * v l := by
      apply IsFractionRing.injective T B.C.K
      apply mul_right_cancel₀ (pow_ne_zero 3 hf.1)
      rw [← hw,← hc,map_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_mul,← IsScalarTower.algebraMap_apply,Algebra.smul_def,hv,mul_assoc]
    intro h₀
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hi
    change ρ (w i) = 0
    simp [e,he,h₀]
  have hrel (r) (hr : r ∈ M.relations) : eval₂ (Int.castRingHom Qbar) z r = 0 := by
    have hr' := (h.kernel _).mp (Ideal.subset_span (Set.mem_image_of_mem
      (MvPolynomial.map (Int.castRingHom ℚ)) hr)) (f^3)⁻¹
    rw [aeval_def,eval₂_map] at hr'
    have hw' : eval₂ (Int.castRingHom T) v r = 0 := by
      apply IsFractionRing.injective T B.C.K
      rw [hom_eval₂,map_zero]
      refine (eval₂Hom_congr (Subsingleton.elim _ _) (funext fun i => ?_) rfl).trans hr'
      rw [hv,mul_comm _ (f^3),inv_mul_cancel_left₀ (pow_ne_zero _ hf.1)]
    apply j.injective
    rw [hom_eval₂,map_zero]
    have hh := congrArg ρ hw'
    rw [hom_eval₂,map_zero] at hh
    exact (eval₂Hom_congr (Subsingleton.elim _ _) (funext fun i => (he i).symm) rfl).trans hh
  have hunit (i) (hi : M.project z i ≠ 0) : IsUnit (M.project v i) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (M.project v i) ≠ 0
    have hval : ρ (M.project v i) = j (M.project z i) := by
      simp only [Model.project,map_sum,map_mul,map_intCast,he]
    rw [hval]
    exact (map_ne_zero_iff j j.injective).mpr hi
  exact (hm.immersion.1 z hrel hz₀).imp (hunit 0) (hunit 1)

/-- Homogenization with a further chart factor tests the whole cone,
including points on the missing hyperplane. -/
lemma seriesRatio_iff (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (i : Fin 2) (hn : M.project s (i.castLE (by decide)) ≠ 0)
    (f : MvPolynomial M.Index Qbar) :
    aeval (sourceRatio M i) f = 0 ↔
      aeval (fun j => s j / M.project s (i.castLE (by decide))) f = 0 := by
  let l := i.castLE (show 2 ≤ 4 by decide)
  let H := cubicRowForm (M.proj l)
  have hH := cubicRowForm_degree (M.proj l)
  obtain ⟨m,g,hg,he⟩ := cubicHomogenize H hH f
  let I := RingHom.ker (cubicGradedMap s)
  have hp : I.IsPrime := RingHom.ker_isPrime _
  have hz (z : M.Index → Qbar) : z ∈ zeroLocus Qbar I ↔
      ∀ f ∈ M.relations, eval₂ (Int.castRingHom Qbar) z f = 0 := by
    rw [mem_zeroLocus_iff]
    change (I ≤ RingHom.ker (aeval z)) ↔ _
    unfold I
    rw [← seriesKernel h hi,Ideal.span_le,Set.image_subset_iff]
    simp only [Set.subset_def,Set.mem_preimage,SetLike.mem_coe,RingHom.mem_ker,aeval_eq_eval,
      eval_map]
  have hs : aeval s H = M.project s l := by
    simp [H,cubicRowForm,Model.project]
  have hv (z : M.Index → Qbar) : eval z H = M.project z l := by
    simp [H,cubicRowForm,Model.project]
  have hh : H*g ∈ I ↔ aeval (fun j => s j / M.project s l) f = 0 := by
    change cubicGradedMap s (H*g) = 0 ↔ _
    rw [cubicGradedMap_homogeneous _ _ _ (hH.mul hg),map_mul,he _ _ (hs ▸ hn : aeval s H ≠ 0),hs]
    simp only [mul_eq_zero,Polynomial.C_eq_zero,pow_ne_zero _ Polynomial.X_ne_zero,
      show M.project s l ≠ 0 from hn,pow_ne_zero m (show M.project s l ≠ 0 from hn),or_false,false_or]
  refine Iff.trans ?_ hh
  rw [← hp.radical,← vanishingIdeal_zeroLocus_eq_radical (K := Qbar),mem_vanishingIdeal_iff]
  have ev (z : pencilOpen M i) :
      aeval (sourceRatio M i) f z = eval (fun j => z.val j / M.project z.val l) f := by
    let e := Pi.evalRingHom (fun _ : pencilOpen M i => Qbar) z
    change e (eval₂ (algebraMap Qbar _) (sourceRatio M i) f) = _
    rw [eval₂_comp_left]
    rfl
  have val (z : M.Index → Qbar) (hnz : M.project z l ≠ 0) :
      aeval z (H*g) = 0 ↔ eval (fun j => z j / M.project z l) f = 0 := by
    rw [map_mul,he _ _ (by rwa [aeval_eq_eval,hv])]
    simp only [aeval_eq_eval,hv,mul_eq_zero,hnz,pow_ne_zero m hnz,or_false,false_or]
  constructor
  · intro h₀ z h₁
    by_cases h₂ : M.project z l = 0
    · rw [map_mul,aeval_eq_eval,hv,h₂,zero_mul]
    let w : pencilOpen M i := ⟨z,(hz z).mp h₁,h₂⟩
    exact (val z h₂).mpr ((ev w).symm.trans (congrFun h₀ w))
  intro h₀
  funext z
  exact (ev z).trans ((val _ z.property.2).mp (h₀ z.val ((hz _).mpr z.property.1)))

/-- Changing the spanning family of regular cubes leaves the full
ratio algebra unchanged. -/
lemma seriesSpan (h : SeriesData M B s) {S : MonicChart B} {b : ℕ} (V : PluriBasis S 3 b)
    (x : B.C.K) : Algebra.adjoin Qbar (Set.range fun j => s j / x) =
      Algebra.adjoin Qbar (Set.range fun j => V.s j / x) := by
  have le {I J : Type} [Fintype J] (v : I → B.C.K) (w : J → B.C.K)
      (hv : ∀ u, u ∈ Submodule.span Qbar (Set.range v) ↔ regularTensor B 3 u)
      (hw : ∀ u, u ∈ Submodule.span Qbar (Set.range w) ↔ regularTensor B 3 u) :
      Algebra.adjoin Qbar (Set.range fun j => v j / x) ≤
        Algebra.adjoin Qbar (Set.range fun j => w j / x) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j,rfl⟩
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp
      ((hw _).mpr ((hv _).mp (Submodule.subset_span (Set.mem_range_self j))))
    change v j / x ∈ Algebra.adjoin Qbar (Set.range fun j => w j / x)
    rw [← hc,Finset.sum_div]
    exact Subalgebra.sum_mem _ fun k _ => by
      rw [Algebra.smul_def,mul_div_assoc]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨k,rfl⟩)
  exact le_antisymm (le _ _ h.spans V.spans) (le _ _ V.spans h.spans)

/-- §3.5, p. 15. The pointwise inverse condition, generation of the
generic ratios and closed immersion on the actual affine open agree. -/
lemma seriesChart_iff (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    {S : MonicChart B} {b : ℕ} (V : PluriBasis S 3 b)
    (i : Fin 2) (y : B.C.K) (p : CubicPencil B (M.project s (i.castLE (by decide))) y) :
    let x := M.project s (i.castLE (by decide))
    let u := fun j => M.project s j / x
    let R := Algebra.adjoin Qbar (Set.range fun j => s j / x)
    ((aeval (projectedRatio M i) : Ambient Qbar →ₐ[Qbar] _).range =
        Algebra.adjoin Qbar (Set.range (sourceRatio M i)) ↔
      (aeval u : Ambient Qbar →ₐ[Qbar] _).range = R) ∧
    (CubicChartImmersion B (y/x) u ↔ (aeval u : Ambient Qbar →ₐ[Qbar] _).range = R) ∧
    (let U := parameterOpen B.C (y/x)
     letI := openConstants B.C.π U
     ∃ E : Γ(B.C.X,U) ≃ₐ[Qbar] R, ∀ a, (E a).val = B.C.X.germToFunctionField U a) := by
  intro x u R
  have hδ := S.originalDifferential hi V.w V.form
  refine ⟨?_,?_,?_⟩
  · let r := fun k => cubicRowForm (M.proj k)
    let t := fun j => s j / x
    have ha : (fun k => aeval (sourceRatio M i) (r k)) = projectedRatio M i := by
      funext k z
      simp [r,cubicRowForm,projectedRatio,sourceRatio,Model.project,
        Finset.sum_apply,Finset.sum_div,mul_div_assoc]
    have hb : (fun k => aeval t (r k)) = u := by
      funext k
      simp [r,t,u,cubicRowForm,Model.project,Finset.sum_div,mul_div_assoc]
    have e := cubicRangeTransfer (sourceRatio M i) t (seriesRatio_iff h hi i p.1) r
    rw [ha,hb] at e
    exact e
  · unfold R
    rw [seriesSpan h V]
    exact cubicEmbedding_iff V hδ p u
  · unfold R
    rw [seriesSpan h V]
    exact cubicPencilChart hδ V p

/-- On either pencil open the two ratio algebras give the same
Dedekind domain, with the original function field as fraction field. -/
lemma seriesChart (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (i : Fin 2) :
    let x := M.project s (i.castLE (by decide))
    let y := M.project s ((1-i : Fin 2).castLE (by decide))
    let t := y / x
    letI := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
    let A := parameterRing t
    x ≠ 0 ∧ IsDedekindDomain A ∧ IsFractionRing A B.C.K ∧
      (∀ z, z ∈ A ↔ z ∈ Algebra.adjoin Qbar (Set.range fun j => s j / x)) ∧
      (∀ z, z ∈ A ↔ z ∈ (aeval (fun j => M.project s j / x) : Ambient Qbar →ₐ[Qbar] _).range) ∧
      CubicChartImmersion B t (fun j => M.project s j / x) := by
  intro x y t
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  intro A
  obtain ⟨S⟩ := monicChart d.irreducible B
  obtain ⟨b,hb⟩ := lemma32
  obtain ⟨V⟩ := hb d.F d.irreducible B S 3 (by decide)
  have hδ := S.originalDifferential d.irreducible V.w V.form
  have hp := seriesPencil hm h V
  have p : CubicPencil B x y := by
    unfold x y
    fin_cases i
    · exact hp
    · exact hp.swap
  obtain ⟨w,hw,hf⟩ := curveParameter B.C
  have ht : Transcendental Qbar t := p.2.1
  obtain ⟨_,_,hd,hk⟩ := parameterClosure t ht (parameterFiniteOfTranscendental w t hw hf ht)
  obtain ⟨hr,he,_⟩ := seriesChart_iff h d.irreducible V i y p
  have eq := hr.mp (((embedding_iff_chartRings M).mp hm.immersion).2 i)
  have ha (z) : z ∈ A ↔ z ∈ Algebra.adjoin Qbar (Set.range fun j => s j / x) := by
    rw [seriesSpan h V]
    exact (parameterOpen_sections B.C t z).symm.trans (cubicChart_iff hδ V p z).symm
  exact ⟨p.1,hd,hk,ha,fun z => by rw [eq]; exact ha z,he.mpr eq⟩

/-- A normalized projected point defines a character of the affine
Dedekind chart. The presentation preserves all polynomial relations. -/
lemma ratioPoint (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (i : Fin 2) (z : pencilOpen M i) :
    let x := M.project s (i.castLE (by decide))
    let b := fun j => M.project s j / x
    let c := fun j => projectedRatio M i j z
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra Qbar A) (_ : IsDedekindDomain A)
      (φ : Ambient Qbar →ₐ[Qbar] A) (ψ : A →ₐ[Qbar] Qbar),
      Function.Surjective φ ∧ (∀ f, φ f = 0 ↔ aeval b f = 0) ∧
      ∀ f, ψ (φ f) = eval c f := by
  intro x b c
  let t := b ((1-i : Fin 2).castLE (by decide))
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  let A := parameterRing t
  let _ := Algebra.compHom A (algebraMap Qbar (Polynomial Qbar))
  obtain ⟨hx,hd,_,_,ha,_⟩ := seriesChart hm h i
  let j : A →ₐ[Qbar] B.C.K := {
    toRingHom := A.val.toRingHom
    commutes' c := Polynomial.aeval_C t c }
  have hj : Function.Injective j := Subtype.val_injective
  let v : Fin 4 → A := fun k => ⟨b k,(ha _).mpr ⟨X k,aeval_X _ _⟩⟩
  let φ := aeval (R := Qbar) v
  have he (f : Ambient Qbar) : j (φ f) = aeval b f := by
    have e : j.comp φ = aeval b := by ext k; rw [AlgHom.comp_apply,aeval_X,aeval_X]; rfl
    exact DFunLike.congr_fun e f
  have hφ : Function.Surjective φ := by
    intro r
    obtain ⟨f,hf⟩ := (ha _).mp r.property
    exact ⟨f,hj ((he f).trans hf)⟩
  have hk (f) : φ f = 0 ↔ aeval b f = 0 := by rw [← he,← map_zero j,hj.eq_iff]
  have hc : RingHom.ker φ.toRingHom ≤ RingHom.ker (aeval (R := Qbar) c).toRingHom := by
    intro f hf
    have hg := (hk f).mp hf
    let r := fun k => cubicRowForm (M.proj k)
    have h₀ : aeval (fun j => s j / x) (aeval r f) = 0 := by
      rw [cubicRowsEval]
      simpa only [b,Model.project,Finset.sum_div,mul_div_assoc] using hg
    have h₁ := congrFun ((seriesRatio_iff h d.irreducible i hx _).mpr h₀) z
    change aeval c f = 0
    have e : (fun k => aeval (sourceRatio M i) (r k) z) = c := by
      funext k
      simp [r,c,cubicRowForm,projectedRatio,sourceRatio,Model.project,
        Finset.sum_apply,Finset.sum_div,mul_div_assoc]
    rw [← e]
    rw [aeval_eq_bind₁ r,aeval_bind₁] at h₁
    let ev := Pi.evalRingHom (fun _ : pencilOpen M i => Qbar) z
    change ev (eval₂ (algebraMap Qbar _) _ f) = 0 at h₁
    rw [eval₂_comp_left] at h₁
    exact h₁
  refine ⟨A,inferInstance,inferInstance,hd,φ,φ.liftOfSurjective hφ _ hc,hφ,hk,fun f => ?_⟩
  rw [AlgHom.liftOfSurjective_apply,aeval_eq_eval]

/-- A nonzero cotangent class generates modulo the square. Factor the
intermediate ideal as P times another ideal and use maximality. -/
lemma cotangentGenerator {A : Type} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) (hp : P.IsMaximal) (x : A) (hx : x ∈ P) (hn : x ∉ P^2) :
    Ideal.span {x} ⊔ P^2 = P := by
  let W := Ideal.span {x} ⊔ P^2
  have hw : W ≤ P := sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    (Ideal.pow_le_self (by decide))
  obtain ⟨K,hk⟩ := Ideal.dvd_iff_le.mpr hw
  by_cases h : K = ⊤
  · exact hk.trans (by rw [h,← Ideal.one_eq_top,mul_one])
  obtain ⟨Q,hq,hle⟩ := Ideal.exists_le_maximal K h
  have e : P = Q := hp.eq_of_le hq.ne_top (by
    intro y hy
    apply hq.isPrime.mem_of_pow_mem 2
    have hy' : y^2 ∈ W := (show P^2 ≤ W from le_sup_right)
      (by rw [sq,sq]; exact Ideal.mul_mem_mul hy hy)
    rw [hk] at hy'
    exact hle (Ideal.mul_le_right hy'))
  have hh : x ∈ W := (show Ideal.span {x} ≤ W from le_sup_left) (Ideal.subset_span rfl)
  rw [← e] at hle
  rw [hk] at hh
  exact (hn (by rw [sq]; exact Ideal.mul_mono le_rfl hle hh)).elim

/-- Lift two independent cotangent relations on a normalized chart.
A free coordinate can be chosen anew at every point. -/
lemma twoRatioRelations {A : Type} [CommRing A] [Algebra Qbar A] [IsDedekindDomain A]
    (c : Fin 4 → Qbar) (i : Fin 4) (hi : c i = 1)
    (φ : Ambient Qbar →ₐ[Qbar] A) (ψ : A →ₐ[Qbar] Qbar)
    (hs : Function.Surjective φ) (hv : ∀ f, ψ (φ f) = eval c f) (hx : φ (X i) = 1) :
    ∃ j k : Fin 4, j ≠ i ∧ k ≠ i ∧ ∃ f g : Ambient Qbar,
      φ f = 0 ∧ φ g = 0 ∧ eval c (pderiv j f) = 1 ∧ eval c (pderiv k f) = 0 ∧
      eval c (pderiv j g) = 0 ∧ eval c (pderiv k g) = 1 := by
  let P := RingHom.ker ψ
  have hp : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ (fun a =>
    ⟨φ (C a),by rw [hv,eval_C]⟩)
  let D (j) : Ambient Qbar := X j - C (c j)
  have hd (j) : φ (D j) ∈ P := by
    change ψ (φ (D j)) = 0
    rw [hv]; simp [D]
  have hh : ∃ h : Fin 4, h ≠ i ∧ ∀ j, ∃ u : A, φ (D j) - φ (D h) * u ∈ P^2 := by
    by_cases ht : ∀ j, φ (D j) ∈ P^2
    · obtain ⟨h,hn⟩ := exists_ne i
      exact ⟨h,hn,fun j => ⟨0,by simpa using ht j⟩⟩
    push Not at ht
    obtain ⟨h,hn⟩ := ht
    refine ⟨h,fun e => hn (by simp [D,e,hi,hx]),fun j => ?_⟩
    have hj := hd j
    rw [← cotangentGenerator P hp _ (hd h) hn] at hj
    obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hj
    obtain ⟨u,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact ⟨u,by rw [← he,add_sub_cancel_left]; exact hw⟩
  obtain ⟨h,_,hh⟩ := hh
  obtain ⟨j,k,hj,hk,hjh,hkh,hjk⟩ := (show ∀ a b : Fin 4,
    ∃ j k : Fin 4, j ≠ a ∧ k ≠ a ∧ j ≠ b ∧ k ≠ b ∧ j ≠ k by decide) i h
  have lift (l : Fin 4) : ∃ f : Ambient Qbar, φ f = 0 ∧
      ∀ r, r ≠ h → eval c (pderiv r f) = if l = r then 1 else 0 := by
    obtain ⟨u,hu⟩ := hh l
    have hz : u - φ (C (ψ u)) ∈ P := by
      change ψ _ = 0
      rw [map_sub,hv,eval_C,sub_self]
    have hm : φ (D l) - φ (D h) * φ (C (ψ u)) ∈ P^2 := by
      convert (P^2).add_mem hu (show φ (D h) * (u - φ (C (ψ u))) ∈ P^2 from
        by rw [sq]; exact Ideal.mul_mem_mul (hd h) hz) using 1
      ring
    rw [← Ideal.map_comap_of_surjective φ hs P,← Ideal.map_pow] at hm
    obtain ⟨E,hE,he⟩ := (Ideal.mem_map_iff_of_surjective φ hs).mp hm
    refine ⟨D l - D h * C (ψ u) - E,by rw [map_sub,map_sub,map_mul,he,sub_self],fun r hr => ?_⟩
    let I : Ideal (Ambient Qbar) := {
      carrier := {f | eval c f = 0 ∧ eval c (pderiv r f) = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp [ha.1,hb.1,ha.2,hb.2]
      smul_mem' := fun a b hb => by simp [smul_eq_mul,hb.1,hb.2] }
    have hi : (P.comap φ)^2 ≤ I := by
      rw [sq,Ideal.mul_le]
      intro a ha b hb
      have ea : eval c a = 0 := (hv a).symm.trans ha
      have eb : eval c b = 0 := (hv b).symm.trans hb
      exact ⟨by rw [map_mul,ea,zero_mul],by simp [ea,eb]⟩
    rw [map_sub,map_sub,(hi hE).2]
    by_cases e : l = r
    · simp [D,pderiv_X_of_ne hr.symm,e]
    · simp [D,pderiv_X_of_ne hr.symm,pderiv_X_of_ne e,e]
  obtain ⟨f,hf,ef⟩ := lift j
  obtain ⟨g,hg,eg⟩ := lift k
  exact ⟨j,k,hj,hk,f,g,hf,hg,by simp [ef _ hjh],by simp [ef _ hkh,hjk],
    by simp [eg _ hjh,hjk.symm],by simp [eg _ hkh]⟩

/-- Pad with the normalized coordinate. All derivatives transverse to
that coordinate are unchanged at the normalized point. -/
lemma ratioPad {K : Type} [Field K] [Algebra Qbar K] (b : Fin 4 → K) (c : Fin 4 → Qbar)
    (i : Fin 4) (hb : b i = 1) (hc : c i = 1) (f : Ambient Qbar) :
    ∃ m g, IsHomogeneous g m ∧ aeval b g = aeval b f ∧ eval c g = eval c f ∧
      ∀ j, j ≠ i → eval c (pderiv j g) = eval c (pderiv j f) := by
  induction f using MvPolynomial.induction_on with
  | C x => exact ⟨0,C x,isHomogeneous_C _ _,rfl,rfl,fun _ _ => rfl⟩
  | add f g hf hg =>
    obtain ⟨m,u,hu,he,he',he''⟩ := hf
    obtain ⟨n,v,hv,hv₁,hv₂,hv₃⟩ := hg
    refine ⟨m+n,u*X i^n + v*X i^m,?_,by simp [hb,he,hv₁],by simp [hc,he',hv₂],fun j hj => ?_⟩
    · exact (show (u*X i^n).IsHomogeneous (m+n) by
        simpa using hu.mul ((isHomogeneous_X _ _).pow n)).add
        (by simpa [add_comm] using hv.mul ((isHomogeneous_X _ _).pow m))
    have hpow (l : ℕ) : pderiv j (X i ^ l : Ambient Qbar) = 0 := by
      induction l with
      | zero => simp
      | succ l ih => simp [pow_succ,ih,pderiv_X_of_ne hj.symm]
    simp [hpow,hc,he'' j hj,hv₃ j hj]
  | mul_X f j hf =>
    obtain ⟨m,u,hu,he,he',he''⟩ := hf
    exact ⟨m+1,u*X j,hu.mul (isHomogeneous_X _ _),by simp [he],by simp [he'],
      fun k hk => by simp [he',he'' k hk]⟩

/-- §3.5. Undoing normalization only multiplies each transverse
derivative by a nonzero power of the chart coordinate. -/
lemma ratioHomogeneousMinor (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (i : Fin 2) (z : pencilOpen M i) :
    let u := M.project z.val
    ∃ (j k : Fin 4) (m n : ℕ) (f g : Ambient Qbar),
      f.IsHomogeneous m ∧ g.IsHomogeneous n ∧ aeval (M.project s) f = 0 ∧
      aeval (M.project s) g = 0 ∧
      eval u (pderiv j f) * eval u (pderiv k g) - eval u (pderiv k f) * eval u (pderiv j g) ≠ 0 := by
  intro u
  let l := i.castLE (show 2 ≤ 4 by decide)
  let x := M.project s
  let b := fun j => x j / x l
  let c := fun j => u j / u l
  have hx : x l ≠ 0 := (seriesChart hm h i).1
  have hu : u l ≠ 0 := z.property.2
  have hb : b l = 1 := div_self hx
  have hc : c l = 1 := div_self hu
  obtain ⟨A,_,_,_,φ,ψ,hs,hk,hv⟩ := ratioPoint hm h i z
  have he : φ (X l) = 1 := sub_eq_zero.mp (by
    rw [← map_one φ,← map_sub,hk,map_sub,aeval_X,map_one]
    exact sub_eq_zero.mpr hb)
  obtain ⟨j,k,hj,hk',f,g,hf,hg,h₁,h₂,h₃,h₄⟩ := twoRatioRelations c l hc φ ψ hs hv he
  obtain ⟨m,F,hF,eF,_,dF⟩ := ratioPad b c l hb hc f
  obtain ⟨n,G,hG,eG,_,dG⟩ := ratioPad b c l hb hc g
  have ex : x = fun j => x l * b j := funext fun j => (mul_div_cancel₀ _ hx).symm
  have eu : u = fun j => u l * c j := funext fun j => (mul_div_cancel₀ _ hu).symm
  refine ⟨j,k,m,n,F,G,hF,hG,?_,?_,?_⟩
  · change aeval x F = 0
    rw [ex,coneScale _ _ hF,eF,(hk f).mp hf,zero_mul]
  · change aeval x G = 0
    rw [ex,coneScale _ _ hG,eG,(hk g).mp hg,zero_mul]
  have scale (r : Fin 4) (w : Ambient Qbar) {a : ℕ} (hw : w.IsHomogeneous a) :
      eval u (pderiv r w) = eval c (pderiv r w) * u l ^ (a-1) := by
    conv_lhs => rw [eu,← aeval_eq_eval,coneScale _ _ hw.pderiv,aeval_eq_eval]
  rw [scale _ _ hF,scale _ _ hG,scale _ _ hF,scale _ _ hG,dF j hj,dF k hk',dG j hj,
    dG k hk',h₁,h₂,h₃,h₄,one_mul,one_mul,zero_mul,zero_mul,sub_zero]
  exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hu)

/-- Preserve a nonzero linear test on two derivatives by selecting one
rational coefficient projection and clearing it to a primitive equation. -/
lemma integralDerivative (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (u : Fin 4 → Qbar) (j k : Fin 4) (v w : Qbar) (f : Ambient Qbar)
    (m : ℕ) (hf : f.IsHomogeneous m) (hz : aeval (M.project s) f = 0)
    (hn : eval u (pderiv j f) * v - eval u (pderiv k f) * w ≠ 0) :
    ∃ g ∈ Equations M, SixStep.ev u (pderiv j g) * v - SixStep.ev u (pderiv k g) * w ≠ 0 := by
  obtain ⟨t,b,L,he⟩ := conePart_sum f
  let q := MvPolynomial.map (σ := Fin 4) (algebraMap ℚ Qbar)
  have hs : ∃ l ∈ t, eval u (pderiv j (q (conePart (L l) f))) * v -
      eval u (pderiv k (q (conePart (L l) f))) * w ≠ 0 := by
    by_contra! hh
    apply hn
    rw [he,map_sum,map_sum,map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro l hl
    rw [pderiv_C_mul,pderiv_C_mul,map_mul,map_mul,mul_assoc,mul_assoc,← mul_sub]
    exact mul_eq_zero_of_right _ (hh l hl)
  obtain ⟨l,_,hl⟩ := hs
  have hn' : conePart (L l) f ≠ 0 := fun e => hl (by simp [e])
  obtain ⟨g,a,ha,hg,_,eg⟩ := cubicPrimitiveEquation _ m (conePart_degree _ _ _ hf) hn'
  refine ⟨g,⟨⟨m,hg⟩,?_⟩,?_⟩
  · have e := seriesRowsPart h hi (L l) f m hf hz
    rw [eg,map_mul,aeval_C,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      Subsingleton.elim ((algebraMap ℚ M.R).comp (Int.castRingHom ℚ)) (Int.castRingHom M.R)] at e
    exact (isUnit_iff_ne_zero.mpr ha |>.map (algebraMap ℚ M.R)).mul_right_eq_zero.mp e
  intro h₀
  apply hl
  unfold q
  rw [eg,map_mul,map_C,MvPolynomial.map_map,Subsingleton.elim
    ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar),
    pderiv_C_mul,pderiv_C_mul,pderiv_map,pderiv_map,map_mul,map_mul,eval_map,eval_map,
    mul_assoc,mul_assoc,← mul_sub]
  exact mul_eq_zero_of_right _ h₀

/-- Zhang–Xuan v3 §3.5, pp. 15–16. On the punctured projected cone
choose a pencil open, then descend the two rows of its nonzero minor
separately. No unramifiedness away from the marked point is needed. -/
lemma seriesJacobian (hm : M.Valid d a) (z : M.Index → Qbar)
    (hz : ∀ r ∈ M.relations, SixStep.ev z r = 0) (hne : ∃ i, M.project z i ≠ 0) :
    ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
      SixStep.ev (M.project z) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ≠ 0 := by
  obtain ⟨B,_,s,h,_⟩ := suppliedSeries hm
  have h₀ : z ≠ 0 := by
    obtain ⟨k,hk⟩ := hne
    exact fun e => hk (by simp [e,Model.project])
  have hh : ∃ i : Fin 2, M.project z (i.castLE (by decide)) ≠ 0 := by
    rcases hm.immersion.1 z hz h₀ with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  obtain ⟨i,hi⟩ := hh
  obtain ⟨j,k,m,n,f,g,hf,hg,ef,eg,hd⟩ := ratioHomogeneousMinor hm h i ⟨z,hz,hi⟩
  let u := M.project z
  obtain ⟨r,hr,er⟩ := integralDerivative h d.irreducible u j k _ _ f m hf ef hd
  obtain ⟨t,ht,et⟩ := integralDerivative h d.irreducible u k j
    (SixStep.ev u (pderiv j r)) (SixStep.ev u (pderiv k r)) g n hg eg
    (by rw [mul_comm,mul_comm (eval u (pderiv j g))]; exact er)
  refine ⟨r,hr,t,ht,j,k,?_⟩
  rw [map_sub,map_mul,map_mul,mul_comm,mul_comm _ (SixStep.ev _ (pderiv j t))]
  exact et

/-- Homogenize numerator and denominator in the same pencil row.
The whole function field is obtained because the chart ring is the
integral closure for this very pencil. -/
lemma seriesFractions (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (v : B.C.K) :
    ∃ (m : ℕ) (P Q : MvPolynomial M.Index Qbar),
      P.IsHomogeneous m ∧ Q.IsHomogeneous m ∧ aeval s Q ≠ 0 ∧ aeval s P = aeval s Q * v := by
  let x := M.project s 0
  let t := M.project s 1 / x
  let _ := (Polynomial.aeval (R := Qbar) t).toRingHom.toAlgebra
  let A := parameterRing t
  obtain ⟨hx,_,hk,ha,_⟩ := seriesChart hm h 0
  have : IsFractionRing A B.C.K := hk
  obtain ⟨r,w,hw,he⟩ := IsFractionRing.div_surjective A v
  have hn : w.val ≠ 0 := fun e => nonZeroDivisors.ne_zero hw (Subtype.ext e)
  change r.val / w.val = v at he
  let H := cubicRowForm (M.proj 0)
  have hH : H.IsHomogeneous 1 := cubicRowForm_degree _
  have hX : aeval s H = x := by simp [H,x,cubicRowForm,Model.project]
  have lift (a : A) : ∃ (m : ℕ) (f : MvPolynomial M.Index Qbar),
      IsHomogeneous f m ∧ aeval s f = a.val * x^m := by
    have hmem : a.val ∈ (aeval (fun j => s j / x) : MvPolynomial M.Index Qbar →ₐ[Qbar] _).range := by
      rw [aeval_range]; exact (ha _).mp a.property
    obtain ⟨g,hg⟩ := hmem
    change aeval (fun j => s j / x) g = a.val at hg
    obtain ⟨m,f,hf,hf'⟩ := cubicHomogenize H hH g
    exact ⟨m,f,hf,by rw [hf' _ _ (by rw [hX]; exact hx),hX,hg]⟩
  obtain ⟨m,f,hf,hf'⟩ := lift r
  obtain ⟨n,g,hg,hg'⟩ := lift w
  refine ⟨m+n,f*H^n,g*H^m,by simpa using hf.mul (hH.pow n),
    by simpa [add_comm] using hg.mul (hH.pow m),?_,?_⟩
  · rw [map_mul,map_pow,hX,hg']
    exact mul_ne_zero (mul_ne_zero hn (pow_ne_zero n hx)) (pow_ne_zero m hx)
  rw [map_mul,map_mul,map_pow,map_pow,hX,hf',hg',(div_eq_iff hn).mp he]; ring

/-- If a homogeneous quotient gives a plane coordinate, the same
rational projection on both terms preserves the cleared identity. -/
lemma projectFraction (h : SeriesData M B s)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (i : Fin 2) (L : Qbar →ₗ[ℚ] ℚ) (m : ℕ) (P Q : MvPolynomial M.Index Qbar)
    (hp : P.IsHomogeneous m) (hq : Q.IsHomogeneous m)
    (he : aeval s P = aeval s Q * ![B.x,B.y] i) :
    letI : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
    aeval s (conePart L P) = aeval s (conePart L Q) * ![B.x,B.y] i := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have : IsScalarTower ℚ Qbar B.C.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨D,A,hd,ha⟩ := seriesNumerators h
  let v := ![B.x,B.y]
  let u := fun j => MvPolynomial.map (Int.castRingHom ℚ) (A j)
  let U := fun j => MvPolynomial.map (algebraMap ℚ Qbar) (u j)
  have hu : (fun j => aeval v (u j)) = fun j => SixStep.ev v D * s j := by
    funext j
    unfold u
    rw [aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ)) (Int.castRingHom B.C.K)]
    exact ha j
  have eq : aeval v (aeval U P - aeval U Q * X i) = 0 := by
    rw [map_sub,map_mul,aeval_X,aeval_eq_bind₁ U,aeval_bind₁,aeval_bind₁]
    simp only [U,aeval_map_algebraMap]
    rw [hu,coneScale _ _ hp,coneScale _ _ hq,he]
    unfold v; ring
  have hh := planeProjection B hi L _ eq
  have hh' : conePart L (aeval U P - aeval U Q * X i) =
      aeval u (conePart L P) - aeval u (conePart L Q) * X i := by
    change conePartAdd L (_ - _) = _
    rw [map_sub]
    change conePart L _ - conePart L _ = _
    rw [← map_X (algebraMap ℚ Qbar) i,conePart_mul]
    unfold U
    rw [conePart_subst,conePart_subst]
  change aeval v _ = 0 at hh
  rw [hh',map_sub,map_mul,aeval_X,aeval_eq_bind₁ u,aeval_bind₁,aeval_bind₁,hu,
    coneScale _ _ (conePart_degree L P m hp),coneScale _ _ (conePart_degree L Q m hq),
    sub_eq_zero,mul_right_comm (aeval s (conePart L Q))] at hh
  exact mul_right_cancel₀ (pow_ne_zero _ hd) hh

/-- §3.5. Recover the original plane coordinates at all generic
scales by integral polynomials. Each denominator survives at scale one. -/
lemma seriesInverse (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (i : Fin 2) :
    ∃ P Q : MvPolynomial M.Index ℤ, SixStep.ev s Q ≠ 0 ∧
      ∀ t, SixStep.ev (fun j => t*s j) P = SixStep.ev (fun j => t*s j) Q * ![B.x,B.y] i := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  have : IsScalarTower ℚ Qbar B.C.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero B.C.K := charZero_of_injective_algebraMap (algebraMap Qbar B.C.K).injective
  obtain ⟨m,f,g,hf,hg,hn,he⟩ := seriesFractions hm h (![B.x,B.y] i)
  have hL : ∃ L : Qbar →ₗ[ℚ] ℚ, aeval s (conePart L g) ≠ 0 := by
    by_contra! hall
    obtain ⟨t,b,L,hg⟩ := conePart_sum g
    apply hn
    rw [hg,map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul,aeval_map_algebraMap,hall,mul_zero]
  obtain ⟨L,hL⟩ := hL
  obtain ⟨n,P,Q,hp,hP,hQ⟩ := clearPair (conePart L f) (conePart L g)
  have ev (x : M.Index → B.C.K) (r : MvPolynomial M.Index ℤ) :
      SixStep.ev x r = aeval x (MvPolynomial.map (Int.castRingHom ℚ) r) := by
    rw [aeval_def,eval₂_map,Subsingleton.elim ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ))
      (Int.castRingHom B.C.K)]
    rfl
  refine ⟨P,Q,?_,fun t => ?_⟩
  · rw [ev,hQ,map_mul,map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') hL
  rw [ev,ev,hP,hQ,map_mul,map_mul,coneScale _ _ (conePart_degree L f m hf),
    coneScale _ _ (conePart_degree L g m hg),projectFraction h d.irreducible i L m f g hf hg he]
  ring

/-- Clear a polynomial expression in two fractions functorially over
every commutative ring, including the possibly nonreduced special fibre. -/
lemma scalePlane {J : Type} (D : MvPolynomial J ℤ) (P : Fin 2 → MvPolynomial J ℤ)
    (f : Equation) :
    ∃ (n : ℕ) (G : MvPolynomial J ℤ), ∀ (R : Type) [CommRing R]
      (y : J → R) (x : Fin 2 → R), (∀ i, SixStep.ev y (P i) = SixStep.ev y D * x i) →
      SixStep.ev y G = SixStep.ev y D ^ n * SixStep.ev x f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by intros; simp [SixStep.ev]⟩
  | add f g hf hg =>
    obtain ⟨m,U,hu⟩ := hf
    obtain ⟨n,V,hv⟩ := hg
    refine ⟨m+n,D^n*U + D^m*V,fun R _ y x h => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,hu _ y x h,hv _ y x h,map_add,pow_add]; ring
  | mul_X f i hf =>
    obtain ⟨m,U,hu⟩ := hf
    refine ⟨m+1,U*P i,fun R _ y x h => ?_⟩
    rw [map_mul,hu _ y x h,h,map_mul,eval₂Hom_X',pow_succ]; ring

/-- The integral form of the generic vanishing test. -/
lemma seriesIntegral_iff (h : SeriesData M B s) (f : MvPolynomial M.Index ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) f ∈ M.ideal ↔
      ∀ t, SixStep.ev (fun j => t*s j) f = 0 := by
  let _ : Algebra ℚ B.C.K := ((algebraMap Qbar B.C.K).comp (algebraMap ℚ Qbar)).toAlgebra
  rw [h.kernel]
  exact forall_congr' fun t => by
    rw [aeval_def,eval₂_map,Subsingleton.elim ((algebraMap ℚ B.C.K).comp (Int.castRingHom ℚ))
      (Int.castRingHom B.C.K)]; rfl

/-- §3.5, p. 15. Fix a single full denominator before reduction.
Instead of an explicit numerator for the dilation variable, use the
equivalent cross-products with a fixed nonvanishing column. They solve
for that variable whenever the denominator is a unit. -/
lemma coneInverseData (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (A : M.Index → Equation)
    (b : B.C.K) (hb : b ≠ 0) (ha : ∀ j, SixStep.ev ![B.x,B.y] (A j) = b * s j) :
    ∃ L : MvPolynomial M.Index ℤ, MvPolynomial.map (Int.castRingHom ℚ) L ∉ M.ideal ∧
      ∀ (R : Type) [CommRing R] (y : M.Index → R),
        (∀ f, MvPolynomial.map (Int.castRingHom ℚ) f ∈ M.ideal → SixStep.ev y f = 0) →
        IsUnit (SixStep.ev y L) → ∃ (x : Fin 2 → R) (z : R),
          SixStep.ev x d.F = 0 ∧ ∀ j, z * SixStep.ev x (A j) = y j := by
  let v := ![B.x,B.y]
  let w (t : B.C.K) := fun j => t * s j
  obtain ⟨P₀,Q₀,h₀,e₀⟩ := seriesInverse hm h 0
  obtain ⟨P₁,Q₁,h₁,e₁⟩ := seriesInverse hm h 1
  let D := Q₀ * Q₁
  let P := ![P₀ * Q₁,Q₀ * P₁]
  have hd : SixStep.ev s D ≠ 0 := by rw [show D = Q₀*Q₁ from rfl,map_mul]; exact mul_ne_zero h₀ h₁
  have e (t : B.C.K) (i : Fin 2) : SixStep.ev (w t) (P i) = SixStep.ev (w t) D * v i := by
    fin_cases i
    · change SixStep.ev (w t) (P₀*Q₁) = SixStep.ev (w t) (Q₀*Q₁) * v 0
      unfold w v
      rw [map_mul,map_mul,e₀ t]; ring
    · change SixStep.ev (w t) (Q₀*P₁) = SixStep.ev (w t) (Q₀*Q₁) * v 1
      unfold w v
      rw [map_mul,map_mul,e₁ t,mul_assoc]
  obtain ⟨m,H,hH⟩ := scalePlane D P d.F
  choose n G hG using fun j => scalePlane D P (A j)
  let l : M.Index := ⟨0,by have := hm.genus; omega⟩
  have hl : SixStep.ev s (G l) ≠ 0 := by
    have hs : w 1 = s := by funext j; simp [w]
    have he := hG l B.C.K (w 1) v (e 1)
    rw [hs,show SixStep.ev v (A l) = _ from ha l] at he
    rw [he]; exact mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero hb (h.independent.ne_zero l))
  refine ⟨D * G l,?_,fun R _ y hy hu => ?_⟩
  · rw [seriesIntegral_iff h]
    intro he
    exact mul_ne_zero hd hl (by simpa using he 1)
  rw [map_mul,IsUnit.mul_iff] at hu
  obtain ⟨r,hr⟩ := hu.1.exists_right_inv
  let x := fun i => r * SixStep.ev y (P i)
  have hx (i) : SixStep.ev y (P i) = SixStep.ev y D * x i := by
    unfold x
    rw [← mul_assoc,hr,one_mul]
  have hf : SixStep.ev x d.F = 0 := by
    apply (hu.1.pow m).mul_right_eq_zero.mp
    rw [← hH R y x hx]
    apply hy
    rw [seriesIntegral_iff h]
    intro t
    rw [hH B.C.K (w t) v (e t),show SixStep.ev v d.F = 0 from B.equation,mul_zero]
  have hu' := hu.2
  rw [hG l R y x hx,IsUnit.mul_iff] at hu'
  obtain ⟨u,huu⟩ := hu'.2.exists_right_inv
  refine ⟨x,y l * u,hf,fun j => ?_⟩
  let T (j k : M.Index) := G j * X k * D ^ n k
  have he (j k) : SixStep.ev y (T j k) =
      SixStep.ev y D ^ (n j + n k) * (y k * SixStep.ev x (A j)) := by
    unfold T
    rw [map_mul,map_mul,map_pow,eval₂Hom_X',hG _ R y x hx,pow_add]; ring
  have hrel : SixStep.ev y (T j l - T l j) = 0 := by
    apply hy
    rw [seriesIntegral_iff h]
    intro t
    change SixStep.ev (w t) _ = 0
    unfold T
    simp only [map_sub,map_mul,map_pow,eval₂Hom_X',hG _ B.C.K (w t) v (e t),
      show ∀ j, SixStep.ev v (A j) = b * s j from ha]
    unfold w; ring
  rw [map_sub,he,he,add_comm (n l),sub_eq_zero] at hrel
  have hh := (hu.1.pow _).mul_left_cancel hrel
  rw [mul_right_comm,hh,mul_assoc,huu,mul_one]

end SuppliedSeries

section PlaneReduction

open ConeBasis

/-- A unit-ideal identity over ℚ excludes simultaneous solutions over
all fields of sufficiently large prime characteristic. -/
lemma emptySystem {J : Type} [Finite J] (E : Set (MvPolynomial J ℤ))
    (h : ∀ z : J → Qbar, ¬ ∀ f ∈ E, SixStep.ev z f = 0) :
    ∀ᶠ p : ℕ in atTop, ∀ (K : Type) [Field K] [CharP K p] (z : J → K),
      ¬ ∀ f ∈ E, SixStep.ev z f = 0 := by
  let ρ := MvPolynomial.map (σ := J) (Int.castRingHom ℚ)
  have h₁ : (1 : MvPolynomial J ℚ) ∈ (Ideal.span (ρ '' E)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    exfalso
    apply h z
    intro f hf
    have he := mem_zeroLocus_iff.mp hz _ (Ideal.subset_span ⟨f,hf,rfl⟩)
    unfold ρ at he
    rw [aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)] at he
    exact he
  obtain ⟨m,hm⟩ := h₁
  rw [one_pow,← map_one ρ] at hm
  obtain ⟨n,hn,hmem⟩ := clearSpan E hm
  rw [mul_one] at hmem
  filter_upwards [eventually_gt_atTop n] with p hp
  intro K _ _ z hz
  have he : Ideal.span E ≤ RingHom.ker (SixStep.ev z) := Ideal.span_le.mpr fun f hf => hz f hf
  have hh := RingHom.mem_ker.mp (he hmem)
  rw [map_natCast] at hh
  exact hp.not_ge (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff K p n).mp hh))

/-- Nonzero nonunits of a polynomial ring over a field have a
nonconstant monomial, and conversely such a monomial suffices. -/
lemma nonconstant_iff {J K : Type} [Field K] (f : MvPolynomial J K) :
    (∃ m, m ≠ 0 ∧ f.coeff m ≠ 0) ↔ f ≠ 0 ∧ ¬ IsUnit f := by
  classical
  constructor
  · rintro ⟨m,hm,hf⟩
    refine ⟨fun e => hf (by simp [e]),fun hu => hf ?_⟩
    have he := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    rw [he,coeff_C]; simp [hm.symm]
  rintro ⟨hn,hu⟩
  by_contra! h
  have he : f = C (f.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    simp [coeff_C,Ne.symm hm,h m hm]
  have hf : f.coeff 0 ≠ 0 := fun e => hn (by rw [he,e,map_zero])
  exact hu (he.symm ▸ (isUnit_iff_ne_zero.mpr hf).map C)

/-- Encode factorization by matching the coefficients of the product
of two universal polynomials on a finite monomial set. A single extra
variable certifies both selected nonzero coefficients. -/
lemma excludeFactors (F : Equation)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (T : Finset (Fin 2 →₀ ℕ)) (r s : Fin 2 →₀ ℕ) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ (K : Type) [Field K] [CharP K p] (f g : MvPolynomial (Fin 2) K),
      f.support ⊆ T → g.support ⊆ T → f.coeff r ≠ 0 → g.coeff s ≠ 0 →
      MvPolynomial.map (Int.castRingHom K) F ≠ f*g := by
  classical
  let J := Option (Bool × ↥T)
  let R := MvPolynomial J ℤ
  let U (b : Bool) : MvPolynomial (Fin 2) R := ∑ m : ↥T, monomial m.val (X (some (b,m)))
  let H := MvPolynomial.map (Int.castRingHom R) F - U false * U true
  let N : R := X none * ((U false).coeff r * (U true).coeff s) - 1
  let E : Set R := insert N (Set.range fun m => H.coeff m)
  have he {K : Type} [Field K] (z : J → K) :
      (∀ f ∈ E, SixStep.ev z f = 0) ↔
      z none * ((MvPolynomial.map (SixStep.ev z) (U false)).coeff r *
        (MvPolynomial.map (SixStep.ev z) (U true)).coeff s) = 1 ∧
      MvPolynomial.map (Int.castRingHom K) F =
        MvPolynomial.map (SixStep.ev z) (U false) * MvPolynomial.map (SixStep.ev z) (U true) := by
    have hH : (∀ m, SixStep.ev z (H.coeff m) = 0) ↔ MvPolynomial.map (SixStep.ev z) H = 0 := by
      simp [MvPolynomial.ext_iff,coeff_map]
    rw [show E = _ from (rfl : E = insert N (Set.range fun m => H.coeff m)),
      Set.forall_mem_insert,Set.forall_mem_range,hH]
    simp only [N,H,map_sub,map_mul,map_one,eval₂Hom_X',sub_eq_zero,coeff_map,
      MvPolynomial.map_map,Subsingleton.elim ((SixStep.ev z).comp (Int.castRingHom R))
        (Int.castRingHom K)]
  have h : ∀ z : J → Qbar, ¬ ∀ f ∈ E, SixStep.ev z f = 0 := by
    intro z hz
    obtain ⟨hn,hm⟩ := (he z).mp hz
    have hn' := right_ne_zero_of_mul (hn ▸ one_ne_zero : z none *
      ((MvPolynomial.map (SixStep.ev z) (U false)).coeff r *
        (MvPolynomial.map (SixStep.ev z) (U true)).coeff s) ≠ 0)
    rcases hi.isUnit_or_isUnit hm with hu | hu
    · exact ((nonconstant_iff _).mp ⟨r,hr,left_ne_zero_of_mul hn'⟩).2 hu
    · exact ((nonconstant_iff _).mp ⟨s,hs,right_ne_zero_of_mul hn'⟩).2 hu
  filter_upwards [emptySystem E h] with p hp
  intro K _ _ f g hf hg hf' hg' hfg
  let v (b : Bool) := if b then g else f
  let z : J → K
    | none => (f.coeff r * g.coeff s)⁻¹
    | some (b,m) => (v b).coeff m.val
  have ev (b : Bool) (hb : (v b).support ⊆ T) : MvPolynomial.map (SixStep.ev z) (U b) = v b := by
    unfold U
    rw [map_sum]
    simp only [map_monomial,eval₂Hom_X']
    change ∑ m : ↥T, monomial m.val ((v b).coeff m.val) = v b
    refine (Finset.sum_attach T (fun m => monomial m ((v b).coeff m))).trans ?_
    exact (Finset.sum_subset hb (fun m _ hm => by rw [notMem_support_iff.mp hm,map_zero])).symm.trans
      (v b).as_sum.symm
  apply hp K z
  apply (he z).mpr
  rw [ev false hf,ev true hg]
  exact ⟨inv_mul_cancel₀ (mul_ne_zero hf' hg'),hfg⟩

/-- §3.5, p. 15. Geometric primality of the plane equation spreads.
A finite square containing the degree triangle bounds both factors.
The same excluded primes work for every extension of the prime field. -/
lemma planePrimeEventually (F : Equation)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F)) :
    ∀ᶠ p : ℕ in atTop, ∀ (K : Type) [Field K] [CharP K p],
      (Ideal.span {MvPolynomial.map (Int.castRingHom K) F}).IsPrime := by
  classical
  obtain ⟨m,hm,hc⟩ := (nonconstant_iff _).mpr ⟨hi.ne_zero,hi.not_isUnit⟩
  rw [coeff_map] at hc
  have hc' : F.coeff m ≠ 0 := fun e => hc (by rw [e,map_zero])
  let T := Finset.univ.image (fun v : Fin 2 → Fin (F.totalDegree+1) =>
    Finsupp.equivFunOnFinite.symm (fun j => (v j).val))
  have bound {K : Type} [Field K] (f : MvPolynomial (Fin 2) K)
      (hf : f.totalDegree ≤ F.totalDegree) : f.support ⊆ T := by
    intro e he
    let v : Fin 2 → Fin (F.totalDegree+1) := fun j =>
      ⟨e j,Nat.lt_succ_of_le (degreeOf_le_iff.mp ((degreeOf_le_totalDegree f j).trans hf) _ he)⟩
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,Finsupp.equivFunOnFinite.symm_apply_apply e⟩
  let U := T.erase 0
  have tail := (eventually_all_finset U).mpr fun r hr =>
    (eventually_all_finset U).mpr fun s hs =>
      excludeFactors F hi T r s (Finset.mem_erase.mp hr).1 (Finset.mem_erase.mp hs).1
  filter_upwards [eventually_gt_atTop (F.coeff m).natAbs,tail] with p hp ht
  intro K _ _
  let G := MvPolynomial.map (Int.castRingHom K) F
  have hn : G.coeff m ≠ 0 := by
    rw [show G = MvPolynomial.map (Int.castRingHom K) F from rfl,coeff_map]
    intro e
    have hd := (CharP.intCast_eq_zero_iff K p (F.coeff m)).mp e
    exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hc')
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd))
  obtain ⟨hg,hu⟩ := (nonconstant_iff G).mp ⟨m,hm,hn⟩
  apply (Ideal.span_singleton_prime hg).mpr
  apply Irreducible.prime
  refine ⟨hu,fun f g e => ?_⟩
  by_contra! h
  have hf : f ≠ 0 := left_ne_zero_of_mul (e ▸ hg : f*g ≠ 0)
  have hg' : g ≠ 0 := right_ne_zero_of_mul (e ▸ hg : f*g ≠ 0)
  have hd : G.totalDegree ≤ F.totalDegree := Finset.sup_mono (support_map_subset _ _)
  rw [e,totalDegree_mul_of_isDomain hf hg'] at hd
  have h₁ := bound f (by omega)
  have h₂ := bound g (by omega)
  obtain ⟨r,hr,hf'⟩ := (nonconstant_iff f).mpr ⟨hf,h.1⟩
  obtain ⟨s,hs,hg''⟩ := (nonconstant_iff g).mpr ⟨hg',h.2⟩
  exact ht r (Finset.mem_erase.mpr ⟨hr,h₁ (mem_support_iff.mpr hf')⟩) s
    (Finset.mem_erase.mpr ⟨hs,h₂ (mem_support_iff.mpr hg'')⟩) K f g h₁ h₂ hf' hg'' e

/-- One nonzero coordinate of a fixed class stays nonzero. The bound
depends only on this class and the fixed table. -/
lemma fixedSurvives {T : M.Table} {P : ℝ} (h : M.tables T P)
    (L : MvPolynomial M.Index ℤ) (hl : MvPolynomial.map (Int.castRingHom ℚ) L ∉ M.ideal) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      MvPolynomial.map (Int.castRingHom (ZMod p)) L ∉ idealP M p := by
  let b := (basisQ h).repr (M.classOf (MvPolynomial.map (Int.castRingHom ℚ) L))
  have hn : b ≠ 0 := fun e => hl (Ideal.Quotient.eq_zero_iff_mem.mp
    ((basisQ h).repr.injective (e.trans (map_zero _).symm)))
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hn
  have hi' := Finsupp.mem_support_iff.mp hi
  filter_upwards [eventually_gt_atTop (b i).num.natAbs] with p hp
  intro _ hg hm
  have hr : Red (b i) (readP h p (MvPolynomial.map (Int.castRingHom (ZMod p)) L) i) :=
    readRed hg (redPolyInt L) i
  rw [readIdeal hg hm,Finsupp.zero_apply] at hr
  have hzero := hr.2
  rw [Rat.cast_def,div_eq_zero_iff] at hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hzero.resolve_right hr.1)
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hi'))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd))

/-- A fixed integral plane identity is an integral multiple of the
equation after multiplication by one positive integer. -/
lemma integralPlane {F : Equation} (B : Chart F)
    (hi : Irreducible (MvPolynomial.map (Int.castRingHom Qbar) F))
    (f : Equation) (hf : SixStep.ev ![B.x,B.y] f = 0) :
    ∃ n : ℕ, 0 < n ∧ (n : Equation) * f ∈ Ideal.span {F} := by
  obtain ⟨L,hL⟩ := (Algebra.linearMap ℚ Qbar).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ Qbar).injective)
  let ρ := MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℚ)
  let ι := MvPolynomial.map (σ := Fin 2) (algebraMap ℚ Qbar)
  have e (g : Equation) : ι (ρ g) = MvPolynomial.map (Int.castRingHom Qbar) g := by
    unfold ι ρ
    rw [MvPolynomial.map_map,Subsingleton.elim
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)]
  have hk : ι (ρ f) ∈ RingHom.ker (aeval (R := Qbar) ![B.x,B.y]) := by
    rw [e,RingHom.mem_ker,aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap Qbar B.C.K).comp (Int.castRingHom Qbar)) (Int.castRingHom B.C.K)]
    exact hf
  rw [SmaleB.Paper.chartKernel hi B.C B.x B.y B.transcendence B.equation,
    Ideal.mem_span_singleton,← e] at hk
  obtain ⟨g,hg⟩ := hk
  apply clearSpan
  rw [Set.image_singleton,Ideal.mem_span_singleton]
  have h : conePart L (ι (ρ f)) = ρ f := by
    ext m
    change L ((ι (ρ f)).coeff m) = _
    unfold ι
    rw [coeff_map]
    exact DFunLike.congr_fun hL _
  rw [hg,mul_comm,show ι = MvPolynomial.map (σ := Fin 2) (algebraMap ℚ Qbar) from rfl,
    conePart_mul,mul_comm] at h
  exact ⟨_,h.symm⟩

/-- The scaling identity for integral polynomials also holds over a
commutative ring, in particular over the polynomial ring in the dilation. -/
lemma scaleIntegral {J R : Type} [Fintype J] [CommRing R] (x : J → R) (t : R)
    {f : MvPolynomial J ℤ} {n : ℕ} (hf : f.IsHomogeneous n) :
    SixStep.ev (fun i => t * x i) f = SixStep.ev x f * t ^ n := by
  rw [f.as_sum,map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ i, e i = n := by
    simpa [Finsupp.weight_eq_sum] using hf (mem_support_iff.mp he)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul,map_prod,map_pow,eval₂Hom_X',eval₂Hom_C,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hd]
  ring

/-- Only the finite list of full relations needs to spread. Their
homogeneity separates the dilation without introducing extra denominators. -/
lemma coneSubstitution (hm : M.Valid d a) {B : Chart d.F} {s : M.Index → B.C.K}
    (h : SeriesData M B s) (A : M.Index → Equation)
    (b : B.C.K) (ha : ∀ j, SixStep.ev ![B.x,B.y] (A j) = b * s j) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (R : Type) [CommRing R] [Algebra (ZMod p) R]
      (x : Fin 2 → R) (t : R), SixStep.ev x d.F = 0 →
      idealP M p ≤ RingHom.ker (aeval (R := ZMod p) (fun j => t * SixStep.ev x (A j))) := by
  have tail : ∀ᶠ p : ℕ in atTop, ∀ f ∈ M.relations,
      ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : Equation) * SixStep.ev A f ∈ Ideal.span {d.F} := by
    apply (eventually_all_finset M.relations).mpr
    intro f hf
    have he : SixStep.ev ![B.x,B.y] (SixStep.ev A f) = 0 := by
      rw [SixStep.evMap,funext ha]
      exact (seriesIntegral_iff h f).mp (Ideal.subset_span ⟨f,hf,rfl⟩) b
    obtain ⟨n,hn,hm⟩ := integralPlane B d.irreducible _ he
    filter_upwards [eventually_gt_atTop n] with p hp
    exact ⟨n,hn,hp,hm⟩
  filter_upwards [tail] with p hp
  intro _ R _ _ x t hx
  apply Ideal.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨n,hn,hp',he⟩ := hp f hf
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp he
  obtain ⟨m,hm⟩ := (hm.bounds.2.1 f hf).1
  have hu : IsUnit (n : R) := by
    have h₀ : (n : ZMod p) ≠ 0 := fun e => hp'.not_ge
      (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp e))
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr h₀).map (algebraMap (ZMod p) R)
  have hz := congrArg (SixStep.ev x) hg
  rw [map_mul,map_natCast,SixStep.evMap,map_mul,hx,zero_mul] at hz
  rw [SetLike.mem_coe,RingHom.mem_ker,aeval_def,eval₂_map,Subsingleton.elim
    ((algebraMap (ZMod p) R).comp (Int.castRingHom (ZMod p))) (Int.castRingHom R)]
  exact (scaleIntegral _ t hm).trans (mul_eq_zero_of_left (hu.mul_right_eq_zero.mp hz) _)

/-- The plane coordinate ring over a coefficient field. -/
abbrev PlaneRing (F : Equation) (K : Type) [Field K] :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {MvPolynomial.map (Int.castRingHom K) F}

/-- Universal plane point in the polynomial extension by the dilation variable. -/
def planePoint (F : Equation) (K : Type) [Field K] (i : Fin 2) : Polynomial (PlaneRing F K) :=
  Polynomial.C (Ideal.Quotient.mk _ (X i))

/-- The universal point satisfies the given plane equation. -/
lemma planePoint_eq (F : Equation) (K : Type) [Field K] :
    SixStep.ev (planePoint F K) F = 0 := by
  let I := Ideal.span {MvPolynomial.map (Int.castRingHom K) F}
  let ρ := (Polynomial.C : PlaneRing F K →+* _).comp
    ((Ideal.Quotient.mk I).comp (MvPolynomial.map (Int.castRingHom K)))
  have e : SixStep.ev (planePoint F K) = ρ := by
    apply MvPolynomial.ringHom_ext
    · exact fun r => DFunLike.congr_fun (Subsingleton.elim
        ((SixStep.ev (planePoint F K)).comp C) (ρ.comp C)) r
    · intro i
      simp only [ρ,RingHom.comp_apply,eval₂Hom_X',map_X]
      rfl
  rw [e]
  have h : Ideal.Quotient.mk I (MvPolynomial.map (Int.castRingHom K) F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  simp [ρ,h]

/-- Substitution into the polynomial ring over the plane curve. -/
def coneParam {J : Type} (F : Equation) (A : J → Equation) (K : Type) [Field K] :
    MvPolynomial J K →ₐ[K] Polynomial (PlaneRing F K) :=
  aeval (fun j => Polynomial.X * SixStep.ev (planePoint F K) (A j))

/-- Specialize a polynomial identity on the plane with dilation in any
algebra, without any integrality assumption on that algebra. -/
lemma coneParam_specialize {J K R : Type} [Field K] [CommRing R] [Algebra K R]
    (F : Equation) (A : J → Equation) (x : Fin 2 → R) (t : R)
    (hx : SixStep.ev x F = 0) (f : MvPolynomial J K) (hf : coneParam F A K f = 0) :
    aeval (fun j => t * SixStep.ev x (A j)) f = 0 := by
  let I := Ideal.span {MvPolynomial.map (Int.castRingHom K) F}
  have hi : I ≤ RingHom.ker (aeval (R := K) x) := by
    rw [show I = Ideal.span {MvPolynomial.map (Int.castRingHom K) F} from rfl,
      Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,aeval_def,eval₂_map,
      Subsingleton.elim ((algebraMap K R).comp (Int.castRingHom K)) (Int.castRingHom R)]
    exact hx
  let φ := Ideal.Quotient.liftₐ I (aeval x) (fun _ h => hi h)
  let ψ := Polynomial.eval₂RingHom φ.toRingHom t
  have hψ (i) : ψ (planePoint F K i) = x i := by
    rw [planePoint,show ψ = Polynomial.eval₂RingHom φ.toRingHom t from rfl,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
    exact aeval_X x i
  have e : ψ.comp (coneParam F A K).toRingHom =
      (aeval (R := K) (fun j => t * SixStep.ev x (A j))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        coneParam,aeval_C,Polynomial.algebraMap_apply,ψ,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      exact φ.commutes c
    · intro j
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        coneParam,aeval_X,map_mul]
      rw [show ψ Polynomial.X = t from Polynomial.eval₂_X _ _]
      exact congrArg (t * ·) ((SixStep.evMap ψ (planePoint F K) (A j)).trans
        (by rw [funext hψ]))
  change (aeval (R := K) _).toRingHom f = 0
  rw [← e,RingHom.comp_apply]
  exact (congrArg ψ hf).trans (map_zero ψ)

/-- An inverse on one principal open gives the reverse kernel
inclusion provided its denominator acts injectively. This uses no
domain hypothesis on the ring cut out by the full equations. -/
lemma coneKernelReverse {K : Type} [Field K] (F : Equation) (A : M.Index → Equation)
    (I : Ideal (MvPolynomial M.Index K)) (L : MvPolynomial M.Index ℤ)
    (hinv : ∀ (R : Type) [CommRing R] (y : M.Index → R),
        (∀ f, MvPolynomial.map (Int.castRingHom ℚ) f ∈ M.ideal → SixStep.ev y f = 0) →
        IsUnit (SixStep.ev y L) → ∃ (x : Fin 2 → R) (z : R),
          SixStep.ev x F = 0 ∧ ∀ j, z * SixStep.ev x (A j) = y j)
    (hi : ∀ f, MvPolynomial.map (Int.castRingHom ℚ) f ∈ M.ideal →
      MvPolynomial.map (Int.castRingHom K) f ∈ I)
    (hreg : ∀ f, MvPolynomial.map (Int.castRingHom K) L * f ∈ I → f ∈ I) :
    RingHom.ker (coneParam F A K) ≤ I := by
  let B := MvPolynomial M.Index K ⧸ I
  let π := Ideal.Quotient.mkₐ K I
  let D := π (MvPolynomial.map (Int.castRingHom K) L)
  let R := Localization.Away D
  let ι := algebraMap B R
  have hd : D ∈ nonZeroDivisors B := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective x
    change π _ * π w = 0 → _
    rw [← map_mul]
    exact fun e => Ideal.Quotient.eq_zero_iff_mem.mpr (hreg _ (Ideal.Quotient.eq_zero_iff_mem.mp e))
  have inj : Function.Injective ι := IsLocalization.injective R (Submonoid.powers_le.mpr hd)
  let ρ : MvPolynomial M.Index K →ₐ[K] R := (IsScalarTower.toAlgHom K B R).comp π
  let y (j) := ρ (X j)
  have e : aeval (R := K) y = ρ := by ext j; rw [aeval_X]
  have ev (f : MvPolynomial M.Index ℤ) :
      SixStep.ev y f = ι (π (MvPolynomial.map (Int.castRingHom K) f)) := by
    change _ = ρ _
    rw [← e,aeval_def,eval₂_map,Subsingleton.elim
      ((algebraMap K R).comp (Int.castRingHom K)) (Int.castRingHom R)]
    rfl
  obtain ⟨x,t,hx,ht⟩ := hinv R y (fun f hf => by
    rw [ev,show π _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hi f hf),map_zero])
    (by rw [ev]; exact IsLocalization.Away.algebraMap_isUnit D)
  intro f hf
  have hh := coneParam_specialize F A x t hx f hf
  rw [funext ht,e] at hh
  exact Ideal.Quotient.eq_zero_iff_mem.mp (inj (hh.trans (map_zero ι).symm))

/-- Cancellation by a fixed polynomial persists after any field
extension. Project the multiples in the extended ideal to each basis
coordinate, cancel over the base, and sum the finite expansion. -/
lemma extendRegular {J k K : Type} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial J k)) (u : MvPolynomial J k)
    (hr : ∀ f, u * f ∈ I → f ∈ I) :
    let ι := MvPolynomial.map (σ := J) (algebraMap k K)
    ∀ f, ι u * f ∈ I.map ι → f ∈ I.map ι := by
  classical
  intro ι f hf
  let P (L : K →ₗ[k] k) : MvPolynomial J K →+ MvPolynomial J k := {
    toFun g := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L (map_zero L) g.coeff)
    map_zero' := by ext e; change L ((0 : MvPolynomial J K).coeff e) = _; simp
    map_add' a b := by ext e; exact map_add L (a.coeff e) (b.coeff e) }
  have coeffP (L : K →ₗ[k] k) (g : MvPolynomial J K) (e) :
      (P L g).coeff e = L (g.coeff e) := rfl
  have mulP (L : K →ₗ[k] k) (g : MvPolynomial J K) (a : MvPolynomial J k) :
      P L (g * ι a) = P L g * a := by
    ext m
    rw [coeffP,coeff_mul,coeff_mul,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ι
    rw [coeffP,coeff_map,mul_comm,mul_comm _ (a.coeff i.2),← Algebra.smul_def,map_smul,smul_eq_mul]
  have part (L : K →ₗ[k] k) : P L f ∈ I := by
    have aux (g) (hg : g ∈ I.map ι) : ∀ a, P L (a*g) ∈ I := by
      rw [Ideal.map] at hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨b,hb,rfl⟩ := hg
        intro a
        rw [mulP]
        exact I.mul_mem_left _ hb
      | zero => simp
      | add a b _ _ ha hb =>
        intro c
        rw [mul_add,map_add]; exact I.add_mem (ha _) (hb _)
      | smul a b _ hb =>
        intro c
        rw [smul_eq_mul,← mul_assoc]; exact hb _
    have hm := aux _ hf 1
    rw [one_mul,mul_comm,mulP,mul_comm] at hm
    exact hr _ hm
  let D := Module.Free.chooseBasis k K
  let s := f.support.biUnion (fun m => (D.repr (f.coeff m)).support)
  have he : f = ∑ i ∈ s, C (D i) * ι (P (D.coord i) f) := by
    ext m
    rw [coeff_sum]
    have hs : (D.repr (f.coeff m)).support ⊆ s := by
      by_cases hm : m ∈ f.support
      · exact fun i hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
      · simp [notMem_support_iff.mp hm]
    unfold ι
    rw [← Finset.sum_subset hs (fun i _ hi => by
      rw [coeff_C_mul,coeff_map]
      change _ * algebraMap k K (D.repr (f.coeff m) i) = _
      rw [Finsupp.notMem_support_iff.mp hi,map_zero,mul_zero])]
    conv_lhs => rw [← D.linearCombination_repr (f.coeff m)]
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul,coeff_map,Algebra.smul_def,mul_comm]
    rfl
  rw [he]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (part _))

/-- §3.5. The whole reduced cone embeds in the plane ring with the
dilation variable. The exceptional set depends on the fixed inverse
and the finite relation list, never on the test polynomial. -/
lemma coneKernel_iff (hm : M.Valid d a) {T : M.Table} {P : ℝ} (h : M.tables T P) :
    ∃ A : M.Index → Equation, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∀ (K : Type) [Field K] [Algebra (ZMod p) K] f,
        f ∈ Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p) ↔
          coneParam d.F A K f = 0 := by
  obtain ⟨B,_,s,hs,_⟩ := suppliedSeries hm
  obtain ⟨D,A,hd,ha⟩ := seriesNumerators hs
  obtain ⟨L,hl,hinv⟩ := coneInverseData hm hs A _ hd ha
  refine ⟨A,?_⟩
  filter_upwards [coneSubstitution hm hs A _ ha,regularReduction hm h L,
    fixedSurvives h L hl] with p hf hr hn
  intro _ hg K _ _ f
  have hreg (g) (he : MvPolynomial.map (Int.castRingHom (ZMod p)) L * g ∈ idealP M p) :
      g ∈ idealP M p := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply hr hg (hn hg)
    change classP M p _ * classP M p _ = 0
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr he
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  have hi (g : MvPolynomial M.Index ℤ) : ι (MvPolynomial.map (Int.castRingHom (ZMod p)) g) =
      MvPolynomial.map (Int.castRingHom K) g := by
    unfold ι
    rw [MvPolynomial.map_map,Subsingleton.elim
      ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p))) (Int.castRingHom K)]
  have hr' := extendRegular (K := K) _ _ hreg
  change ∀ g, ι _ * g ∈ Ideal.map ι (idealP M p) → g ∈ Ideal.map ι (idealP M p) at hr'
  rw [hi] at hr'
  have hmem (g) (hg' : MvPolynomial.map (Int.castRingHom ℚ) g ∈ M.ideal) :
      MvPolynomial.map (Int.castRingHom K) g ∈ Ideal.map ι (idealP M p) :=
    hi g ▸ Ideal.mem_map_of_mem ι (reduceFull hg _ hg')
  refine ⟨?_,fun he => coneKernelReverse d.F A _ L hinv hmem hr' he⟩
  suffices hle : Ideal.map ι (idealP M p) ≤ RingHom.ker (coneParam d.F A K) from fun he => hle he
  apply Ideal.map_le_iff_le_comap.mpr
  intro g hg'
  let R := Polynomial (PlaneRing d.F K)
  let _ := Algebra.compHom R (algebraMap (ZMod p) K)
  have : IsScalarTower (ZMod p) K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change coneParam d.F A K (ι g) = 0
  unfold coneParam ι
  rw [aeval_map_algebraMap]
  exact hf R _ Polynomial.X (planePoint_eq _ _) hg'

/-- §3.5. Primality over the prime field and its algebraic closure
follow from the exact kernel identity on the same tail. -/
lemma fullPrimeEventually (hm : M.Valid d a) {T : M.Table} {P : ℝ} (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p → (idealP M p).IsPrime ∧
      (Ideal.map (MvPolynomial.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))))
        (idealP M p)).IsPrime := by
  obtain ⟨A,hA⟩ := coneKernel_iff hm h
  filter_upwards [hA,planePrimeEventually d.F d.irreducible] with p he hp
  intro _ hg
  have prime (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] :
      (Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p)).IsPrime := by
    have := hp K
    have e : Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p) =
        RingHom.ker (coneParam d.F A K) := Ideal.ext fun f => he hg K f
    rw [e]
    exact RingHom.ker_isPrime _
  refine ⟨?_,prime _⟩
  have e : MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) (ZMod p)) = RingHom.id _ := by
    ext i <;> simp
  simpa only [e,Ideal.map_id] using prime (ZMod p)

end PlaneReduction

/-- Spreading the fixed model. In particular p is not quantified before M. -/
theorem eventuallyReduced (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Reduction M p := by
  -- §§3.5–4, pp. 15–16. Spread the covering family of minors, and
  -- use a cleared plane parametrization to control the entire cone.
  obtain ⟨T,hT⟩ := hm.freeBasis
  suffices rest :
      (∀ z : M.Index → Qbar, (∀ r ∈ M.relations, SixStep.ev z r = 0) →
        (∃ i, M.project z i ≠ 0) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
          SixStep.ev (M.project z) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ≠ 0) ∧
      (∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ConeBasis.Good hT p →
        (ConeBasis.idealP M p).IsPrime) by
    obtain ⟨smooth,full⟩ := rest
    filter_upwards [full, ConeBasis.eventuallyGood hT, eventuallyTarget hm,
      eventually_ge_atTop 200, eventuallyProjected hm hT, eventuallyInverse hm hT hm.bounds,
      eventuallyGenerate hm hT, spreadJacobian hT smooth] with
        p hp good target large ker inv gen jac
    intro prime
    let : Fact p.Prime := ⟨prime⟩
    have hi := inv good
    have hk := @ker ‹Fact p.Prime›
    exact ⟨prime, large, hp good, le_antisymm hk (equationsReduce good), hi,
      pencilCover good hm.bounds hk hi, jac good hk, flatLift hm prime, target,
      chosenEquations hm, gen good hk⟩
  refine ⟨seriesJacobian hm,?_⟩
  filter_upwards [fullPrimeEventually hm hT] with p hp
  intro _ hg
  exact (hp hg).1

section Frames

variable {K : Type} [CommRing K] {P : Ideal (Ambient K)}


/-- Elements of the original ideal vanish on every such chart. -/
lemma memNear (hp : P.IsPrime) {J : Ideal (Ambient K)} {x} (hx : x ∈ J) :
    x ∈ near hp J :=
  ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h), by rwa [one_mul]⟩

/-- Local vanishing permits cancellation of a factor outside the prime. -/
lemma cancelNear (hp : P.IsPrime) {J : Ideal (Ambient K)} {u x} (hu : u ∉ P)
    (hx : u * x ∈ near hp J) : x ∈ near hp J := by
  obtain ⟨s, hs, h⟩ := hx
  exact ⟨s*u, hp.mul_notMem hs hu, by rwa [mul_assoc]⟩

/-- Cramer's rule for two columns over a chart, modulo an arbitrary ideal. -/
lemma cancelMinor (hp : P.IsPrime) {J : Ideal (Ambient K)} {a b c d u v : Ambient K}
    (hd : a * d - b * c ∉ P)
    (hi : u * a + v * c ∈ near hp J) (hj : u * b + v * d ∈ near hp J) :
    u ∈ near hp J ∧ v ∈ near hp J := by
  constructor
  · apply cancelNear hp hd
    convert (near hp J).sub_mem ((near hp J).mul_mem_left d hi)
      ((near hp J).mul_mem_left c hj) using 1
    ring
  · apply cancelNear hp hd
    convert (near hp J).sub_mem ((near hp J).mul_mem_left a hj)
      ((near hp J).mul_mem_left b hi) using 1
    ring

/-- Differentiation of a local combination in I² gives the corresponding
combination of gradients modulo I. -/
lemma differentiateNear (hp : P.IsPrime) (J : Ideal (Ambient K)) (i : Fin 4)
    {f g a b : Ambient K} (hf : f ∈ J) (hg : g ∈ J)
    (he : vanishes K P (J ^ 2) (a * f + b * g)) :
    a * pderiv i f + b * pderiv i g ∈ near hp J := by
  obtain ⟨s, hs, h⟩ := he
  have hd : ∀ x ∈ J ^ 2, pderiv i x ∈ J := by
    rw [pow_two]
    intro x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro u hu v hv
      rw [pderiv_mul]
      exact J.add_mem (J.mul_mem_left _ hv) (Ideal.mul_mem_right _ _ hu)
    · intro u v hu hv
      rw [map_add]; exact J.add_mem hu hv
  have HH := hd _ h
  rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul] at HH
  refine ⟨s, hs, ?_⟩
  convert J.sub_mem (J.sub_mem HH (J.mul_mem_left (pderiv i s)
    (J.add_mem (J.mul_mem_left a hf) (J.mul_mem_left b hg))))
    (J.mul_mem_left s (J.add_mem (J.mul_mem_left (pderiv i a) hf)
      (J.mul_mem_left (pderiv i b) hg))) using 1
  ring

/-- An invertible Jacobian minor proves conormal independence at once. -/
lemma independentNear (hp : P.IsPrime) {f g : IntegralForm}
    (hf : f ∈ Equations M) (hg : g ∈ Equations M) {i j}
    (hd : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P)
    (a b : Ambient K)
    (he : vanishes K P (ideal M K ^ 2) (a * reduce K f + b * reduce K g)) :
    vanishes K P (ideal M K) a ∧ vanishes K P (ideal M K) b := by
  have h (l) := differentiateNear hp (ideal M K) l (Ideal.subset_span ⟨f, hf, rfl⟩)
    (Ideal.subset_span ⟨g, hg, rfl⟩) he
  simp only [reduce, pderiv_map] at h
  rw [reduce, map_sub, map_mul, map_mul] at hd
  exact cancelMinor hp hd (h i) (h j)

/-- Euler's homogeneous identity after Frobenius puts every relation vector
in the radial kernel for all layers of order at most p. -/
lemma radialEquation [Fact p.Prime] [CharP K p] {f : IntegralForm}
    (hf : f ∈ Equations M) {n} (hn : n ≤ p) :
    radial p K (vector p K f) ∈ ideal M K ^ n := by
  obtain ⟨m, hm⟩ := hf.1
  have he : radial p K (vector p K f) = (m • reduce K f) ^ p := by
    rw [reduce, ← (hm.map (Int.castRingHom K)).sum_X_mul_pderiv, sum_pow_char]
    simp only [radial, vector, reduce, pderiv_map, mul_pow]
  rw [he]
  apply Ideal.pow_le_pow_right hn
  apply Ideal.pow_mem_pow
  rw [nsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨f, hf, rfl⟩)

/-- Some radial coefficient outside the two pivot columns is a unit at P.
Otherwise the two radial equations and the minor force all four into P. -/
lemma radialPivot (hp : P.IsPrime) (away : ∃ i, X i ∉ P)
    (p : ℕ) (F G : Vector5 K) (hF : radial p K F ∈ P) (hG : radial p K G ∈ P)
    {i j : Fin 4}
    (hd : F (some i) * G (some j) - F (some j) * G (some i) ∉ P) :
    ∃ r : Fin 4, r ≠ i ∧ r ≠ j ∧ (X r : Ambient K) ^ p ∉ P := by
  have hij : i ≠ j := by rintro rfl; simp at hd
  by_contra! hn
  have h (V : Vector5 K) (hv : radial p K V ∈ P) :
      X i ^ p * V (some i) + X j ^ p * V (some j) ∈ near hp P := by
    have he : ∑ l ∈ Finset.univ \ {i,j}, X l ^ p * V (some l) ∈ P := by
      apply Ideal.sum_mem
      intro l hl
      simp at hl
      exact Ideal.mul_mem_right _ _ (hn l hl.1 hl.2)
    apply memNear
    have hsum := Finset.sum_sdiff (Finset.subset_univ ({i,j} : Finset (Fin 4)))
      (f := fun l => X l ^ p * V (some l))
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hsum
    rw [eq_sub_of_add_eq' hsum]
    exact P.sub_mem hv he
  have hminor : F (some i) * G (some j) - G (some i) * F (some j) ∉ P := by
    rw [mul_comm (G (some i))]; exact hd
  obtain ⟨hi,hj⟩ := cancelMinor hp hminor (h F hF) (h G hG)
  have hle : near hp P ≤ P := by
    rintro x ⟨s, hs, hx⟩
    exact (hp.mem_or_mem hx).resolve_left hs
  obtain ⟨l, hl⟩ := away
  apply hl
  apply hp.mem_of_pow_mem p
  by_cases hli : l = i
  · subst l; exact hle hi
  by_cases hlj : l = j
  · subst l; exact hle hj
  exact hn l hli hlj

/-- The fourth index after selecting two pivots and the radial unit. -/
lemma fourthIndex {i j r : Fin 4} (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j) :
    ∃ m : Fin 4, m ≠ i ∧ m ≠ j ∧ m ≠ r ∧
      ({i,j,r,m} : Finset (Fin 4)) = Finset.univ := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i,j,r}) (t := Finset.univ) (by simp [hij, hri.symm, hrj.symm])
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  obtain ⟨hmi, hmj, hmr⟩ := hm
  refine ⟨m,hmi,hmj,hmr, ?_⟩
  apply Finset.eq_univ_of_card
  simp [hij, hri.symm, hrj.symm, Ne.symm hmi, Ne.symm hmj, Ne.symm hmr]

/-- The extra radial vector is supported on the last two columns. -/
def frameVector (K : Type) [CommRing K] (p : ℕ) (r m : Fin 4) : Vector5 K
  | none => 0
  | some i => if i = m then X r ^ p else if i = r then -(X m ^ p) else 0

/-- The powered gradient minor is the p-th power of the ordinary minor. -/
lemma poweredMinor [Fact p.Prime] [CharP K p] {f g : IntegralForm} {i j : Fin 4}
    (hp : P.IsPrime)
    (hd : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P) :
    vector p K f (some i) * vector p K g (some j) -
      vector p K f (some j) * vector p K g (some i) ∉ P := by
  have h := mt (hp.mem_of_pow_mem p) hd
  simpa only [vector, reduce, map_sub, map_mul, sub_pow_char, mul_pow] using h

set_option maxHeartbeats 600000 in
/-- Solve for the two pivot coordinates by Cramer's rule. The remaining
component is determined by radial vanishing. The single vector displayed
here works simultaneously on the curve and every layer up to p. -/
lemma buildFrame [Fact p.Prime] [CharP K p] (hp : P.IsPrime)
    {f g : IntegralForm} (hf : f ∈ Equations M) (hg : g ∈ Equations M)
    {i j r m : Fin 4} (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (hmr : m ≠ r)
    (hall : ({i,j,r,m} : Finset (Fin 4)) = Finset.univ)
    (hr : (X r : Ambient K) ^ p ∉ P)
    (hd : vector p K f (some i) * vector p K g (some j) -
      vector p K f (some j) * vector p K g (some i) ∉ P)
    (n : ℕ) (hn : n ≤ p) :
    eulerFrame M p K P f g n (frameVector K p r m) := by
  let F (l) := vector p K f (some l)
  let G (l) := vector p K g (some l)
  let d := F i * G j - F j * G i
  let R (l : Fin 4) := (X l : Ambient K) ^ p
  let J := near hp (ideal M K ^ n)
  have hs (t : Fin 4 → Ambient K) : ∑ l, t l = t i + (t j + (t r + t m)) := by
    rw [← hall]
    simp [hij, hri.symm, hrj.symm, hmi.symm, hmj.symm, hmr.symm]
  have hi : frameVector K p r m (some i) = 0 := by simp [frameVector, hmi.symm, hri.symm]
  have hj : frameVector K p r m (some j) = 0 := by simp [frameVector, hmj.symm, hrj.symm]
  have hr' : frameVector K p r m (some r) = -R m := by simp [frameVector, hmr.symm, R]
  have hm' : frameVector K p r m (some m) = R r := by simp [frameVector, R]
  refine ⟨?_, ?_, ?_⟩
  · have he : radial p K (frameVector K p r m) = 0 := by
      rw [radial, hs, hi, hj, hr', hm']
      unfold R
      ring
    rw [he]
    exact J.zero_mem
  · intro x hx
    let a := x (some i) * G j - x (some j) * G i
    let b := F i * x (some j) - F j * x (some i)
    let z (l) := d * x (some l) - a * F l - b * G l
    have zi : z i = 0 := by unfold z d a b; ring
    have zj : z j = 0 := by unfold z d a b; ring
    have hz : ∑ l, R l * z l ∈ J := by
      have H := J.sub_mem (J.sub_mem (J.mul_mem_left d hx)
        (J.mul_mem_left a (memNear hp (radialEquation hf hn))))
        (J.mul_mem_left b (memNear hp (radialEquation hg hn)))
      simp only [radial, Finset.mul_sum, ← Finset.sum_sub_distrib] at H
      convert H using 1
      apply Finset.sum_congr rfl
      intro l _
      unfold z F G R
      ring
    rw [hs, zi, zj, mul_zero, mul_zero, zero_add, zero_add] at hz
    refine ⟨R r * d, hp.mul_notMem hr hd, R r * a, R r * b, z m, fun l => ?_⟩
    change R r * d * x (some l) - R r * a * F l - R r * b * G l -
      z m * frameVector K p r m (some l) ∈ J
    suffices R r * z l - z m * frameVector K p r m (some l) ∈ J by
      convert this using 1
      unfold z F G
      ring
    have hl : l ∈ ({i,j,r,m} : Finset (Fin 4)) := by rw [hall]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simp [hi, zi]
    · simp [hj, zj]
    · rw [hr', mul_neg, sub_neg_eq_add, mul_comm (z m)]
      exact hz
    · rw [hm', mul_comm (z _), sub_self]
      exact J.zero_mem
  · intro a b c hab
    have h₁ := hab i
    have h₂ := hab j
    rw [hi, mul_zero, add_zero] at h₁
    rw [hj, mul_zero, add_zero] at h₂
    obtain ⟨ha,hb⟩ := cancelMinor hp hd h₁ h₂
    refine ⟨ha,hb, cancelNear hp hr ?_⟩
    have h₃ := hab m
    rw [hm', mul_comm c] at h₃
    exact (J.add_mem_iff_right (J.add_mem (Ideal.mul_mem_right _ _ ha)
      (Ideal.mul_mem_right _ _ hb))).mp h₃

/-- From a local conormal pair with a nonzero minor construct the radial
surjection and one common frame on both layers of Lemma 4.1. -/
lemma bundleFromPairs [Fact p.Prime] [CharP K p] (hr : Reduction M p)
    (pairs : ∀ P : Ideal (Ambient K), P.IsPrime → ideal M K ≤ P → (∃ i, X i ∉ P) →
      ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
        reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P ∧
          Conormal M p K P f g) :
    Bundle M p K := by
  intro P hp hle away
  obtain ⟨f,hf,g,hg,i,j,hd,hc⟩ := pairs P hp hle away
  have hd' := poweredMinor (p := p) hp hd
  have hF (q) (hq : q ∈ Equations M) : radial p K (vector p K q) ∈ P := by
    apply hle
    simpa using radialEquation (K := K) hq hr.prime.pos
  obtain ⟨r,hri,hrj,hr⟩ := radialPivot hp away p _ _ (hF f hf) (hF g hg) hd'
  have hij : i ≠ j := by rintro rfl; simp at hd'
  obtain ⟨m,hmi,hmj,hmr,hall⟩ := fourthIndex hij hri hrj
  have frames := buildFrame hp hf hg hij hri hrj hmi hmj hmr hall hr hd'
  have hn : p / 200 ≤ p := by omega
  refine ⟨f,hf,g,hg,hc,
    fun q hq => memNear hp (radialEquation hq hn), ?_, frameVector K p r m,
    frames _ hn, frames _ (Fact.out : p.Prime).pos⟩
  refine ⟨fun l => if l = some r then 1 else 0, ?_⟩
  simpa [radial, mul_ite] using hr

/-- Integral carry identities used in Lemma 4.1. Cancellation takes place
in ℤ[U] before evaluation on the minor open. -/
lemma carryLaws (p : ℕ) [Fact p.Prime] (f g : IntegralForm) :
    carry p (f + g) = carry p f + carry p g - SixStep.cross p f g ∧
    carry p (f * g) = f ^ p * carry p g +
      bind₁ (fun i => X i ^ p) g * carry p f := by
  have hp : (p : IntegralForm) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  constructor
  · apply mul_left_cancel₀ hp
    rw [mul_sub, mul_add, SixStep.carryExact, SixStep.carryExact, SixStep.carryExact,
      map_add, SixStep.crossIdentity]
    ring
  · apply mul_left_cancel₀ hp
    rw [mul_add, mul_left_comm (p : IntegralForm) (f ^ p),
      mul_left_comm (p : IntegralForm) (bind₁ _ g),
      SixStep.carryExact, SixStep.carryExact, SixStep.carryExact, map_mul, mul_pow]
    ring

/-- The flatness clause modulo p² sends a divided relation back to I. -/
lemma dividedRelation (hr : Reduction M p) (g : IntegralForm)
    (hg : reduce (ZMod (p^2)) (p * g) ∈ ideal M (ZMod (p^2))) :
    reduce (ZMod p) g ∈ ideal M (ZMod p) := by
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let θ := MvPolynomial.map (σ := Fin 4) π
  have he (f : IntegralForm) : θ (reduce (ZMod (p^2)) f) = reduce (ZMod p) f := by
    rw [reduce, reduce, show θ = MvPolynomial.map π from rfl, MvPolynomial.map_map,
      RingHom.ext_int (π.comp _) (Int.castRingHom _)]
  have hle : ideal M (ZMod (p^2)) ≤ Ideal.comap θ (ideal M (ZMod p)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    change θ (reduce (ZMod (p^2)) f) ∈ ideal M (ZMod p)
    rw [he]
    exact Ideal.subset_span ⟨f, hf, rfl⟩
  rw [reduce, map_mul, map_natCast] at hg
  obtain ⟨b, hb⟩ := hr.lift (reduce (ZMod (p^2)) g) hg
  have H := Ideal.mem_comap.mp (hle hb)
  rw [map_sub, map_mul, map_natCast, he, CharP.cast_eq_zero _ p, zero_mul, sub_zero] at H
  exact H

/-- A projected relation modulo p admits an integral lift which is also
a relation modulo p², using the same generating equations. -/
lemma liftProjected {x : Ambient (ZMod p)} (hx : x ∈ ideal M (ZMod p)) :
    ∃ f : IntegralForm, reduce (ZMod p) f = x ∧
      reduce (ZMod (p^2)) f ∈ ideal M (ZMod (p^2)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f,hf,rfl⟩ := hy
    exact ⟨f,rfl,Ideal.subset_span ⟨_,hf,rfl⟩⟩
  | zero => exact ⟨0, map_zero _, by simp [reduce]⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,rfl,hf⟩ := hx
    obtain ⟨g,rfl,hg⟩ := hy
    refine ⟨f+g,map_add _ _ _, ?_⟩
    rw [reduce,map_add]
    exact Ideal.add_mem _ hf hg
  | smul a x _ hx =>
    obtain ⟨f,rfl,hf⟩ := hx
    obtain ⟨b,rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
      ZMod.intCast_surjective a
    refine ⟨b*f,map_mul _ _ _, ?_⟩
    rw [reduce,map_mul]
    exact Ideal.mul_mem_left _ _ hf

/-- Quotient map for the ordinary layer in Lemma 4.1. -/
abbrev layerMap (M : Model) (p : ℕ) :=
  Ideal.Quotient.mk (ideal M (ZMod p) ^ (p / 200))

/-- A p-th power from I vanishes on the ordinary layer. -/
lemma layerPower {x : Ambient (ZMod p)} (hx : x ∈ ideal M (ZMod p)) :
    layerMap M p (x ^ p) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_le_pow_right (by omega : p / 200 ≤ p) (Ideal.pow_mem_pow hx p))

/-- All five components are additive on lifts of projected relations. -/
lemma vectorAdd [Fact p.Prime] {f g : IntegralForm}
    (hf : reduce (ZMod p) f ∈ ideal M (ZMod p)) (hg : reduce (ZMod p) g ∈ ideal M (ZMod p))
    (i : Option (Fin 4)) :
    layerMap M p (vector p (ZMod p) (f+g) i) =
      layerMap M p (vector p (ZMod p) f i) + layerMap M p (vector p (ZMod p) g i) := by
  cases i with
  | some j => simp only [vector, reduce, map_add, add_pow_char]
  | none =>
    have hc : layerMap M p (reduce (ZMod p) (SixStep.cross p f g)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.pow_le_pow_right (by omega : p / 200 ≤ p)
      rw [SixStep.cross, reduce, map_sum]
      apply Ideal.sum_mem
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).2
      rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
      apply Ideal.mul_mem_left
      have H := Ideal.mul_mem_mul (Ideal.pow_mem_pow hf (p-i)) (Ideal.pow_mem_pow hg i)
      rw [← pow_add, Nat.sub_add_cancel hi'.le] at H
      exact H
    simp only [vector, (carryLaws p f g).1, reduce, map_sub, map_add] at hc ⊢
    rw [hc, sub_zero]

/-- In the conormal pullback the entire vector scales by the Frobenius
of the multiplier, including the constant component. -/
lemma vectorMul [Fact p.Prime] (b : IntegralForm) {f : IntegralForm}
    (hf : reduce (ZMod p) f ∈ ideal M (ZMod p)) (i : Option (Fin 4)) :
    layerMap M p (vector p (ZMod p) (b*f) i) =
      layerMap M p (reduce (ZMod p) b ^ p) * layerMap M p (vector p (ZMod p) f i) := by
  let φ := MvPolynomial.map (σ := Fin 4) (Int.castRingHom (ZMod p))
  have hz : layerMap M p (φ f ^ p) = 0 := layerPower hf
  cases i with
  | none =>
    have he : φ (bind₁ (fun i => X i ^ p) f) = φ f ^ p := by
      rw [SixStep.evBind, SixStep.evFrob, SixStep.evVars]
    change layerMap M p (φ (carry p (b*f))) =
      layerMap M p (φ b ^ p) * layerMap M p (φ (carry p f))
    rw [(carryLaws p b f).2, map_add, map_mul, map_mul, he, map_pow,
      map_add, map_mul, map_mul, hz, zero_mul, add_zero]
  | some j =>
    change layerMap M p (φ (pderiv j (b*f)) ^ p) =
      layerMap M p (φ b ^ p) * layerMap M p (φ (pderiv j f) ^ p)
    rw [pderiv_mul, map_add, map_mul, map_mul, add_pow_char, mul_pow, mul_pow, map_add,
      map_mul, map_mul, hz, mul_zero, zero_add]

/-- Independence of the integral lift on the flat model modulo p². -/
lemma vectorCongr [Fact p.Prime] (hr : Reduction M p) {f g : IntegralForm}
    (hf : reduce (ZMod (p^2)) f ∈ ideal M (ZMod (p^2)))
    (hg : reduce (ZMod (p^2)) g ∈ ideal M (ZMod (p^2)))
    (hg' : reduce (ZMod p) g ∈ ideal M (ZMod p))
    (he : reduce (ZMod p) f = reduce (ZMod p) g) (i : Option (Fin 4)) :
    layerMap M p (vector p (ZMod p) f i) = layerMap M p (vector p (ZMod p) g i) := by
  obtain ⟨q,hq⟩ := divideReduction p (f - g)
    (by rw [reduce, map_sub]; exact sub_eq_zero.mpr he)
  have hq' := dividedRelation hr q (by
    rw [← hq, reduce, map_sub]; exact Ideal.sub_mem _ hf hg)
  have hp : reduce (ZMod p) (p * q) = 0 := by
    rw [reduce, map_mul, map_natCast, CharP.cast_eq_zero _ p, zero_mul]
  rw [sub_eq_iff_eq_add.mp hq, vectorAdd (by rw [hp]; exact Ideal.zero_mem _) hg',
    vectorMul _ hq', reduce, map_natCast, CharP.cast_eq_zero _ p,
    zero_pow hr.prime.ne_zero, map_zero, zero_mul, zero_add]

/-- Every element of I² lifts to a sum of products of integral relations,
whose five-vector is zero on the ordinary layer. -/
lemma squareLift [Fact p.Prime] {x : Ambient (ZMod p)}
    (hx : x ∈ ideal M (ZMod p) ^ 2) :
    ∃ f : IntegralForm, reduce (ZMod p) f = x ∧ reduce (ZMod p) f ∈ ideal M (ZMod p) ∧
      reduce (ZMod (p^2)) f ∈ ideal M (ZMod (p^2)) ∧
      ∀ i, layerMap M p (vector p (ZMod p) f i) = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro y hy z hz
    obtain ⟨f,rfl,hf⟩ := liftProjected hy
    obtain ⟨g,rfl,hg⟩ := liftProjected hz
    refine ⟨f*g,map_mul _ _ _, ?_, ?_, fun i => ?_⟩
    · rw [reduce, map_mul]; exact Ideal.mul_mem_left _ _ hz
    · rw [reduce, map_mul]; exact Ideal.mul_mem_left _ _ hg
    · rw [vectorMul _ hz, layerPower hy, zero_mul]
  · rintro y z ⟨f,rfl,hf,hf',hf''⟩ ⟨g,rfl,hg,hg',hg''⟩
    refine ⟨f+g,map_add _ _ _, ?_, ?_, fun i => ?_⟩
    · rw [reduce, map_add]; exact Ideal.add_mem _ hf hg
    · rw [reduce, map_add]; exact Ideal.add_mem _ hf' hg'
    · rw [vectorAdd hf hg, hf'', hg'', zero_add]

/-- Lemma 4.1 over the prime field, with the cleared conormal equation
before localization. The Witt coordinate depends only on the class in I/I². -/
lemma primePullback [Fact p.Prime] (hr : Reduction M p)
    {f g h : IntegralForm} (hf : f ∈ Equations M) (hg : g ∈ Equations M)
    (hh : h ∈ Equations M) (u a b : Ambient (ZMod p))
    (he : u * reduce (ZMod p) h - a * reduce (ZMod p) f - b * reduce (ZMod p) g ∈
      ideal M (ZMod p) ^ 2) (i : Option (Fin 4)) :
    u ^ p * vector p (ZMod p) h i - a ^ p * vector p (ZMod p) f i -
      b ^ p * vector p (ZMod p) g i ∈ ideal M (ZMod p) ^ (p / 200) := by
  obtain ⟨U,rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective u
  obtain ⟨A,rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective a
  obtain ⟨B,rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective b
  obtain ⟨q,hq,hq₁,hq₂,hq₃⟩ := squareLift he
  have hm (k : Type) [CommRing k] (c : IntegralForm) {l} (hl : l ∈ Equations M) :
      reduce k (c * l) ∈ ideal M k := by
    rw [reduce, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l,hl,rfl⟩)
  have hadd (k : Type) [CommRing k] (hq' : reduce k q ∈ ideal M k) :
      reduce k (A*f + B*g + q) ∈ ideal M k := by
    rw [reduce, map_add, map_add]
    exact Ideal.add_mem _ (Ideal.add_mem _ (hm k _ hf) (hm k _ hg)) hq'
  have eq : reduce (ZMod p) (U*h) = reduce (ZMod p) (A*f + B*g + q) := by
    simp only [reduce, map_mul, map_add] at hq ⊢
    rw [hq]
    ring
  have H := vectorCongr hr (hm _ U hh) (hadd _ hq₂) (hadd _ hq₁) eq i
  have hj (l) (hl : l ∈ Equations M) : reduce (ZMod p) l ∈ ideal M (ZMod p) :=
    Ideal.subset_span ⟨_,hl,rfl⟩
  have hab : reduce (ZMod p) (A*f + B*g) ∈ ideal M (ZMod p) := by
    rw [reduce, map_add]
    exact Ideal.add_mem _ (hm _ A hf) (hm _ B hg)
  rw [vectorMul _ (hj h hh), vectorAdd hab hq₁, hq₃, add_zero,
    vectorAdd (hm _ A hf) (hm _ B hg), vectorMul _ (hj f hf), vectorMul _ (hj g hg)] at H
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  unfold layerMap reduce at H
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, H]
  abel

/-- A locally vanishing coefficient from I has p-th power zero on the
specified layer, with the denominator raised to the same power. -/
lemma nearPower (hp : P.IsPrime) (p : ℕ) {x : Ambient K}
    (hx : vanishes K P (ideal M K) x) :
    x ^ p ∈ near hp (ideal M K ^ (p / 200)) := by
  obtain ⟨s,hs,he⟩ := hx
  refine ⟨s ^ p, fun h => hs (hp.mem_of_pow_mem p h), ?_⟩
  rw [← mul_pow]
  exact Ideal.pow_le_pow_right (by omega : p / 200 ≤ p) (Ideal.pow_mem_pow he p)

/-- Once one conormal expression and its Frobenius pullback are known,
independence proves the pullback rule for every local expression, including
those with coefficients in an extension field. -/
lemma conormalOfExpressions [Fact p.Prime] [CharP K p] (hp : P.IsPrime)
    {f g : IntegralForm} (hf : f ∈ Equations M) (hg : g ∈ Equations M)
    {i j} (hd : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P)
    (expr : ∀ h ∈ Equations M, ∃ v ∉ P, ∃ c d : Ambient K,
      (v * reduce K h - c * reduce K f - d * reduce K g ∈ ideal M K ^ 2) ∧
      ∀ l, v ^ p * vector p K h l - c ^ p * vector p K f l - d ^ p * vector p K g l ∈
        ideal M K ^ (p / 200)) :
    Conormal M p K P f g := by
  refine ⟨independentNear hp hf hg hd, ?_, ?_⟩
  · intro h hh
    obtain ⟨v,hv,c,d,he,_⟩ := expr h hh
    exact ⟨v,hv,c,d,memNear hp he⟩
  intro h hh u a b hu l
  obtain ⟨v,hv,c,d,he,hw⟩ := expr h hh
  let J := near hp (ideal M K ^ 2)
  have hrel : (v*a-u*c) * reduce K f + (v*b-u*d) * reduce K g ∈ J := by
    convert J.sub_mem (J.mul_mem_left u (memNear hp he)) (J.mul_mem_left v hu) using 1
    ring
  obtain ⟨ha,hb⟩ := independentNear hp hf hg hd _ _ hrel
  have h₁ := nearPower hp p ha
  have h₂ := nearPower hp p hb
  rw [sub_pow_char, mul_pow, mul_pow] at h₁ h₂
  let L := near hp (ideal M K ^ (p / 200))
  apply cancelNear hp (show v ^ p ∉ P from fun H => hv (hp.mem_of_pow_mem p H))
  convert L.sub_mem (L.sub_mem (L.mul_mem_left (u ^ p) (memNear hp (hw l)))
    (Ideal.mul_mem_right (vector p K f l) _ h₁))
    (Ideal.mul_mem_right (vector p K g l) _ h₂) using 1
  ring

/-- Extension of scalars takes all projected ideal powers into the
corresponding ideal powers, and preserves the lifted equations and vectors. -/
lemma extendIdeal [CharP K p] (φ : ZMod p →+* K) (n : ℕ)
    {x : Ambient (ZMod p)} (hx : x ∈ ideal M (ZMod p) ^ n) :
    MvPolynomial.map φ x ∈ ideal M K ^ n := by
  have hle : Ideal.map (MvPolynomial.map φ) (ideal M (ZMod p)) ≤ ideal M K := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change MvPolynomial.map φ (reduce (ZMod p) f) ∈ ideal M K
    rw [reduce, MvPolynomial.map_map, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact Ideal.subset_span ⟨_,hf,rfl⟩
  have h := Ideal.mem_map_of_mem (MvPolynomial.map φ) hx
  rw [Ideal.map_pow] at h
  exact pow_le_pow_left' hle n h

/-- A single generating calculation over the prime field suffices at all
primes of the extended coefficient ring. No lift of arbitrary algebraic
coefficients to the integers is used. -/
lemma conormalBaseChange [Fact p.Prime] [CharP K p] (hr : Reduction M p)
    (hp : P.IsPrime) {f g : IntegralForm} (hf : f ∈ Equations M) (hg : g ∈ Equations M)
    {i j} (hd : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P)
    (gen : ∀ h ∈ Equations M, ∃ v : Ambient (ZMod p),
      MvPolynomial.map (ZMod.castHom (dvd_refl p) K) v ∉ P ∧ ∃ a b : Ambient (ZMod p),
      v * reduce (ZMod p) h - a * reduce (ZMod p) f - b * reduce (ZMod p) g ∈
        ideal M (ZMod p) ^ 2) :
    Conormal M p K P f g := by
  let φ := ZMod.castHom (dvd_refl p) K
  have hφ (F : IntegralForm) : MvPolynomial.map φ (reduce (ZMod p) F) = reduce K F := by
    rw [reduce, reduce, MvPolynomial.map_map, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
  have hD (F : IntegralForm) (l) :
      MvPolynomial.map φ (vector p (ZMod p) F l) = vector p K F l := by
    cases l <;> simp only [vector, map_pow, hφ]
  apply conormalOfExpressions hp hf hg hd
  intro h hh
  obtain ⟨v,hv,a,b,he⟩ := gen h hh
  refine ⟨MvPolynomial.map φ v, hv, MvPolynomial.map φ a, MvPolynomial.map φ b, ?_, fun l => ?_⟩
  · simpa only [map_sub, map_mul, hφ] using extendIdeal φ 2 he
  · simpa only [map_sub, map_mul, map_pow, hD] using
      extendIdeal φ (p / 200) (primePullback hr hf hg hh v a b he l)

/-- The prime-field generation assertion needed before passing to either
coefficient field in Lemma 4.1. The equation is cleared modulo I². -/
def generatesConormal (M : Model) (p : ℕ) (P : Ideal (Ambient (ZMod p)))
    (f g : IntegralForm) : Prop :=
  ∀ h ∈ Equations M, ∃ v ∉ P, ∃ a b : Ambient (ZMod p),
    v * reduce (ZMod p) h - a * reduce (ZMod p) f - b * reduce (ZMod p) g ∈
      ideal M (ZMod p) ^ 2

/-- On the specified minor open local generation follows from reduction.
Here the cleared combination is already an equality before taking I². -/
lemma generatesOnMinor (hr : Reduction M p) {Q : Ideal (Ambient (ZMod p))}
    (hq : Q.IsPrime) (hle : ideal M (ZMod p) ≤ Q) (hd : reduce (ZMod p) M.minor ∉ Q) :
    generatesConormal M p Q (M.eqn 0) (M.eqn 1) := by
  intro h hh
  obtain ⟨v,hv,he⟩ := hr.generate Q hq hle hd (reduce (ZMod p) h)
    (Ideal.subset_span ⟨_,hh,rfl⟩)
  have hs : Set.range (fun i => reduce (ZMod p) (M.eqn i)) =
      {reduce (ZMod p) (M.eqn 0), reduce (ZMod p) (M.eqn 1)} := by
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  rw [hs, Ideal.mem_span_pair] at he
  obtain ⟨a,b,hab⟩ := he
  refine ⟨v,hv,a,b,?_⟩
  rw [← hab, add_sub_cancel_left, sub_self]
  exact Ideal.zero_mem _

/-- Contract the prime to the prime field. A generating pair there gives
both field versions of the same common frame. -/
lemma bundleOfGeneration [Fact p.Prime] [CharP K p] (hr : Reduction M p)
    (gen : ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime → ideal M (ZMod p) ≤ Q →
      (∃ i, X i ∉ Q) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
      reduce (ZMod p) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ Q ∧
        generatesConormal M p Q f g) :
    Bundle M p K := by
  apply bundleFromPairs hr
  intro P hp hle away
  let ρ := ZMod.castHom (dvd_refl p) K
  let φ := MvPolynomial.map (σ := Fin 4) ρ
  have hφ (f : IntegralForm) : φ (reduce (ZMod p) f) = reduce K f := by
    rw [reduce, reduce, show φ = MvPolynomial.map ρ from rfl, MvPolynomial.map_map,
      RingHom.ext_int (ρ.comp _) (Int.castRingHom _)]
  have ht : ideal M (ZMod p) ≤ P.comap φ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    change φ (reduce (ZMod p) f) ∈ P
    rw [hφ]
    exact hle (Ideal.subset_span ⟨_, hf, rfl⟩)
  obtain ⟨l,hl⟩ := away
  obtain ⟨f,hf,g,hg,i,j,hd,he⟩ := gen _ (Ideal.comap_isPrime φ P) ht
    ⟨l, fun hx => hl (by simpa [φ] using (show φ (X l) ∈ P from hx))⟩
  have hm : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P := by
    rwa [← hφ]
  refine ⟨f,hf,g,hg,i,j,hm,conormalBaseChange hr hp hf hg hm ?_⟩
  intro h hh
  obtain ⟨v,hv,a,b,hab⟩ := he h hh
  exact ⟨v,hv,a,b,hab⟩

end Frames

/-- All projected equations vanish integrally at the lift, by evaluation on
the rational full cone followed by injectivity of the integer inclusion. -/
lemma equationAtLift (hm : M.Valid d a) {f : IntegralForm} (hf : f ∈ Equations M) :
    eval M.X f = 0 := by
  have h : SixStep.ev (LocalizedRows.projected M) f = 0 := hf.2
  have he := congrArg (ConeTaylor.atLift hm.bounds).toRingHom h
  rw [SixStep.evMap, map_zero] at he
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    LocalizedRows.projectedValue] at he
  have hz : (Int.castRingHom ℚ) (eval M.X f) = 0 := by
    rw [eval₂_comp]
    exact he
  exact_mod_cast (show (eval M.X f : ℚ) = 0 from hz)

section LocalParameters
open scoped TensorProduct

/-- Finite epimorphism descent. If agreement on a subalgebra forces two
maps out of A to agree, its inclusion is surjective. -/
lemma finiteDescent {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    [Module.Finite S A] (B : Subalgebra S A)
    (h : ∀ {D : Type} [CommRing D] (f g : A →+* D),
      (∀ x ∈ B, f x = g x) → ∀ x, f x = g x) :
    ∀ x : A, x ∈ B := by
  let : Module.Finite B A := Module.Finite.of_restrictScalars_finite S B A
  have he : Algebra.IsEpi B A := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    let f : A →+* A ⊗[B] A := Algebra.TensorProduct.includeRight.toRingHom
    let g : A →+* A ⊗[B] A := Algebra.TensorProduct.includeLeftRingHom
    apply h f g
    intro x hx
    change (1 : A) ⊗ₜ[B] algebraMap B A ⟨x, hx⟩ = algebraMap B A ⟨x, hx⟩ ⊗ₜ[B] (1 : A)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  intro x
  obtain ⟨a, rfl⟩ := Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp he x
  exact a.2

variable [Fact p.Prime]

/-- Adjoin a single parameter by polynomial evaluation. -/
def joinParam (T : Subring (Ambient (ZMod p))) (x : Ambient (ZMod p)) :=
  (Polynomial.aeval (R := T) x).toRingHom.range

/-- Old coefficients and the new parameter lie in this subring. -/
lemma joinContains (T : Subring (Ambient (ZMod p))) (x : Ambient (ZMod p)) :
    T ≤ joinParam T x ∧ x ∈ joinParam T x := by
  refine ⟨fun a ha => ⟨Polynomial.C ⟨a,ha⟩, ?_⟩,Polynomial.X,Polynomial.aeval_X x⟩
  exact Polynomial.aeval_C x (⟨a,ha⟩ : T)

/-- Reduce the parameter exponent modulo p over any subring containing
all p-th powers. This is purely monic polynomial division. -/
lemma paramExpansion (T : Subring (Ambient (ZMod p))) (x : Ambient (ZMod p))
    (hx : x^p ∈ T) {y : Ambient (ZMod p)} (hy : y ∈ joinParam T x) :
    ∃ c : ℕ → Ambient (ZMod p), (∀ n, c n ∈ T) ∧ y = ∑ n ∈ Finset.range p, c n * x^n := by
  obtain ⟨f,rfl⟩ := hy
  let q : Polynomial T := Polynomial.X ^ p - Polynomial.C (⟨x^p,hx⟩ : T)
  let r := f %ₘ q
  have hq : q.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  have hn : q ≠ 1 := by
    intro he
    rw [he,Polynomial.natDegree_one] at hq
    exact (Fact.out : p.Prime).ne_zero hq.symm
  have hd : r.natDegree < p := (Polynomial.natDegree_modByMonic_lt f
    (Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero) hn).trans_eq hq
  refine ⟨fun n => r.coeff n, fun n => (r.coeff n).property, ?_⟩
  have he : Polynomial.aeval x q = 0 := by
    rw [show q = _ from rfl, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self _
  change Polynomial.aeval x f = _
  calc
    _ = Polynomial.aeval x r := by
      have hh := congrArg (Polynomial.aeval x) (Polynomial.modByMonic_add_div f q)
      rw [map_add,map_mul,he,zero_mul,add_zero] at hh
      exact hh.symm
    _ = _ := by
      rw [Polynomial.aeval_eq_sum_range' hd]
      apply Finset.sum_congr rfl
      intro n _
      rw [Algebra.smul_def]
      rfl

/-- A transverse derivation preserves I and kills the coefficient
subring. Successive differentiation separates the coefficients up to p−1. -/
lemma paramIndependent {I : Ideal (Ambient (ZMod p))} (hi : I.IsPrime)
    (D : Derivation (ZMod p) (Ambient (ZMod p)) (Ambient (ZMod p)))
    (hD : ∀ a ∈ I, D a ∈ I) (x : Ambient (ZMod p)) (hx : D x ∉ I)
    (N : ℕ) (hn : N ≤ p) (c : ℕ → Ambient (ZMod p)) (hc : ∀ i, D (c i) = 0)
    (hs : ∑ i ∈ Finset.range N, c i * x^i ∈ I) : ∀ i < N, c i ∈ I := by
  induction N generalizing c with
  | zero => simp
  | succ n ih =>
    let b (i : ℕ) := ((i+1 : ℕ) : Ambient (ZMod p)) * c (i+1)
    have hb (i) : D (b i) = 0 := by simp [b,Derivation.leibniz,hc]
    have he : D (∑ i ∈ Finset.range (n+1), c i * x^i) =
        D x * ∑ i ∈ Finset.range n, b i * x^i := by
      rw [Finset.sum_range_succ', map_add, pow_zero, mul_one, hc, add_zero,
        map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Derivation.leibniz, Derivation.leibniz_pow,hc,smul_eq_mul,nsmul_eq_mul,
        Nat.add_sub_cancel, b, mul_zero, add_zero]
      ring
    have hh := hD _ hs
    rw [he] at hh
    have hb' := ih (by omega) b hb ((hi.mem_or_mem hh).resolve_left hx)
    have ht (i : ℕ) (hi' : i < n) : c (i+1) ∈ I := by
      have hu : IsUnit ((i+1 : ℕ) : Ambient (ZMod p)) := by
        have hz : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne,ZMod.natCast_eq_zero_iff]
          exact fun hh => (show i+1 < p by omega).not_ge (Nat.le_of_dvd (by omega) hh)
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hz).map
          (C : ZMod p →+* Ambient (ZMod p))
      exact (hi.mem_or_mem (show ((i+1 : ℕ) : Ambient (ZMod p)) * c (i+1) ∈ I from
        hb' i hi')).resolve_left (fun h => hi.ne_top (Ideal.eq_top_of_isUnit_mem _ h hu))
    rintro (_|i) h
    · rw [Finset.sum_range_succ', pow_zero,mul_one] at hs
      have hh : ∑ i ∈ Finset.range n, c (i+1) * x^(i+1) ∈ I :=
        I.sum_mem fun i hi => Ideal.mul_mem_right _ _ (ht i (Finset.mem_range.mp hi))
      simpa using I.sub_mem hs hh
    · exact ht i (by omega)

/-- Adjoining a parameter transverse to the derivation introduces no
new relations modulo the comparison ideal J. -/
lemma paramStep {I J : Ideal (Ambient (ZMod p))} (hi : I.IsPrime)
    {T : Subring (Ambient (ZMod p))} {x : Ambient (ZMod p)} (hx : x^p ∈ T)
    (D : Derivation (ZMod p) (Ambient (ZMod p)) (Ambient (ZMod p)))
    (hD : ∀ a ∈ I, D a ∈ I) (hd : D x ∉ I) (hz : ∀ a ∈ T, D a = 0)
    (hT : ∀ a ∈ T, a ∈ I → a ∈ J) :
    ∀ a ∈ joinParam T x, a ∈ I → a ∈ J := by
  intro y hy
  obtain ⟨c,hc,rfl⟩ := paramExpansion T x hx hy
  intro hs
  have he := paramIndependent hi D hD x hd p le_rfl c (fun i => hz _ (hc i)) hs
  exact J.sum_mem fun i h => Ideal.mul_mem_right _ _ (hT _ (hc i) (he i (Finset.mem_range.mp h)))

/-- The two defining equations themselves already lie in the comparison
ideal, so adjoining them preserves the relation test. -/
lemma equationStep {I J : Ideal (Ambient (ZMod p))} {T : Subring (Ambient (ZMod p))}
    {x : Ambient (ZMod p)} (hx : x^p ∈ T) (hi : x ∈ I) (hj : x ∈ J)
    (hT : ∀ a ∈ T, a ∈ I → a ∈ J) :
    ∀ a ∈ joinParam T x, a ∈ I → a ∈ J := by
  intro y hy
  obtain ⟨c,hc,rfl⟩ := paramExpansion T x hx hy
  have he (K : Ideal (Ambient (ZMod p))) (h : x ∈ K) :
      (∑ i ∈ Finset.range p, c i * x^i) - c 0 ∈ K := by
    have hp := (Fact.out : p.Prime).pos
    rw [show Finset.range p = Finset.range (p-1+1) by congr; omega,
      Finset.sum_range_succ',pow_zero,mul_one,add_sub_cancel_right]
    exact K.sum_mem fun i _ => K.mul_mem_left _ (K.pow_mem_of_mem h _ (by omega))
  intro hs
  have h₀ := hT _ (hc 0) (by simpa using I.sub_mem hs (he I hi))
  simpa using J.add_mem (he J hj) h₀

/-- A subring containing all Frobenius powers becomes the whole ring
after inverting δ if equality of maps is detected on the subring there.
Finiteness follows from integrality and finite type over the prime field. -/
lemma paramDescent (T : Subring (Ambient (ZMod p))) (ht : ∀ x, x^p ∈ T)
    (δ : Ambient (ZMod p)) (hd : δ ≠ 0)
    (detect : ∀ {R : Type} [CommRing R] (f g : Ambient (ZMod p) →+* R),
      IsUnit (g δ) → (∀ x ∈ T, f x = g x) → f = g) (x : Ambient (ZMod p)) :
    ∃ n : ℕ, δ^n*x ∈ T := by
  let A := Localization.Away δ
  let π := algebraMap (Ambient (ZMod p)) A
  let S : Subalgebra (ZMod p) A := {
    carrier := {z | ∃ n : ℕ, ∃ a ∈ T, z * (π δ ^ p)^n = π a}
    mul_mem' := by
      rintro x y ⟨n,a,ha,hx⟩ ⟨m,b,hb,hy⟩
      refine ⟨n+m,a*b,T.mul_mem ha hb,?_⟩
      rw [map_mul,← hx,← hy,pow_add]
      ring
    add_mem' := by
      rintro x y ⟨n,a,ha,hx⟩ ⟨m,b,hb,hy⟩
      refine ⟨n+m,a*(δ^p)^m+b*(δ^p)^n,
        T.add_mem (T.mul_mem ha (T.pow_mem (ht δ) m)) (T.mul_mem hb (T.pow_mem (ht δ) n)),?_⟩
      rw [map_add,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,← hx,← hy,pow_add]
      ring
    zero_mem' := ⟨0,0,T.zero_mem,by simp⟩
    one_mem' := ⟨0,1,T.one_mem,by simp⟩
    algebraMap_mem' := by
      intro r
      rw [← ZMod.natCast_zmod_val r]
      exact ⟨0,r.val,natCast_mem T _,by rw [pow_zero,mul_one,map_natCast,map_natCast]⟩ }
  have hpow (z : A) : z^p ∈ S := by
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj δ z
    refine ⟨n,a^p,ht a,?_⟩
    change z * π δ ^ n = π a at ha
    rw [map_pow,← ha,mul_pow,← pow_mul,← pow_mul,mul_comm p n]
  let : Algebra.IsIntegral S A := ⟨fun z =>
    IsIntegral.of_pow (Fact.out : p.Prime).pos
      (show IsIntegral S (algebraMap S A (⟨z^p,hpow z⟩ : S)) from isIntegral_algebraMap)⟩
  let : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType (ZMod p) S A
  let : Module.Finite S A := Algebra.IsIntegral.finite
  have H : π x ∈ (⊥ : Subalgebra S A) := by
    apply finiteDescent
    intro R _ f g h y
    have he : f.comp π = g.comp π := by
      apply detect
      · exact (IsLocalization.Away.algebraMap_isUnit δ (S := A)).map g
      intro a ha
      have hh : π a ∈ S := ⟨0,a,ha,by simp⟩
      exact h _ ((⊥ : Subalgebra S A).algebraMap_mem (⟨π a,hh⟩ : S))
    rw [IsLocalization.ringHom_ext (Submonoid.powers δ) he]
  obtain ⟨s,hs⟩ := H
  have hx : π x ∈ S := hs ▸ s.property
  obtain ⟨n,a,ha,he⟩ := hx
  have hinj : Function.Injective π := IsLocalization.injective A
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hd))
  refine ⟨p*n,?_⟩
  have hy : δ^(p*n)*x = a := hinj (by rw [map_mul,map_pow,pow_mul,mul_comm,he])
  rwa [hy]

/-- First-order Taylor comparison in any two pivot variables. -/
lemma paramTaylor {R : Type} [CommRing R] (u v : Ambient (ZMod p) →+* R)
    {i j : Fin 4} (hij : i ≠ j)
    (hfix : ∀ l, l ≠ i → l ≠ j → u (X l) = v (X l))
    (J : Ideal R) (hx : ∀ l, u (X l) - v (X l) ∈ J) (f : Ambient (ZMod p)) :
    u f - v f - (v (pderiv i f) * (u (X i) - v (X i)) +
      v (pderiv j f) * (u (X j) - v (X j))) ∈ J^2 := by
  let L (F : Ambient (ZMod p)) := v (pderiv i F) * (u (X i) - v (X i)) +
      v (pderiv j F) * (u (X j) - v (X j))
  have hm (F) : L F ∈ J :=
    J.add_mem (J.mul_mem_left _ (hx i)) (J.mul_mem_left _ (hx j))
  change u f - v f - L f ∈ J ^ 2
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : u (C c) = v (C c) := by
      rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast]
    simp [L,hc]
  | add f g hf hg =>
    have ha : L (f + g) = L f + L g := by
      simp only [L, map_add, add_mul]
      ring
    rw [map_add, map_add, ha]
    convert (J ^ 2).add_mem hf hg using 1
    ring
  | mul_X f l hf =>
    have hL : L (f * X l) = v (X l) * L f + v f * (u (X l) - v (X l)) := by
      by_cases hli : l = i
      · subst l; simp [L, pderiv_X_of_ne hij]; ring
      by_cases hlj : l = j
      · subst l; simp [L, pderiv_X_of_ne hij.symm]; ring
      simp [L, pderiv_X_of_ne hli, pderiv_X_of_ne hlj, hfix l hli hlj]; ring
    have he : (u (X l) - v (X l)) * L f ∈ J ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hx l) (hm f)
    rw [map_mul, map_mul, hL]
    convert (J ^ 2).add_mem ((J ^ 2).mul_mem_left (u (X l)) hf) he using 1
    ring

/-- Jacobian detection for any pair and any pivot columns. Agreement
on p-th powers makes the difference ideal nilpotent. -/
lemma paramDetect (T : Subring (Ambient (ZMod p))) (ht : ∀ x, x^p ∈ T)
    {f g : Ambient (ZMod p)} (hf : f ∈ T) (hg : g ∈ T)
    {i j : Fin 4} (hij : i ≠ j) (hfix : ∀ l, l ≠ i → l ≠ j → X l ∈ T)
    {R : Type} [CommRing R] (u v : Ambient (ZMod p) →+* R)
    (hu : IsUnit (v (pderiv i f * pderiv j g - pderiv j f * pderiv i g)))
    (he : ∀ x ∈ T, u x = v x) : u = v := by
  let J := Ideal.span (Set.range fun l : Fin 4 => u (X l) - v (X l))
  have hx (l) : u (X l) - v (X l) ∈ J := Ideal.subset_span ⟨l, rfl⟩
  have hc (l) (h : l ≠ i) (h' : l ≠ j) := he _ (hfix l h h')
  have h₁ := paramTaylor u v hij hc J hx f
  have h₂ := paramTaylor u v hij hc J hx g
  rw [he _ hf, sub_self, zero_sub, neg_mem_iff] at h₁
  rw [he _ hg, sub_self, zero_sub, neg_mem_iff] at h₂
  have hsq : J ≤ J ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l, rfl⟩
    change u (X l) - v (X l) ∈ J ^ 2
    suffices v (pderiv i f * pderiv j g - pderiv j f * pderiv i g) *
        (u (X l) - v (X l)) ∈ J ^ 2 by
      obtain ⟨t, ht⟩ := hu
      rw [← ht] at this
      simpa using (J ^ 2).mul_mem_left (↑t⁻¹ : R) this
    rw [map_sub, map_mul, map_mul]
    by_cases hli : l = i
    · subst l
      convert (J ^ 2).sub_mem ((J ^ 2).mul_mem_left (v (pderiv j g)) h₁)
        ((J ^ 2).mul_mem_left (v (pderiv j f)) h₂) using 1
      ring
    by_cases hlj : l = j
    · subst l
      convert (J ^ 2).sub_mem ((J ^ 2).mul_mem_left (v (pderiv i f)) h₂)
        ((J ^ 2).mul_mem_left (v (pderiv i g)) h₁) using 1
      ring
    simp [hc l hli hlj]
  have hr : J ≤ (⊥ : Ideal R).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l, rfl⟩
    have hp : (p : R) = 0 := by rw [← map_natCast u, CharP.cast_eq_zero _ p, map_zero]
    have hh := SixStep.crossIdentity (p := p) (u (X l) - v (X l)) (v (X l))
    rw [sub_add_cancel,hp,zero_mul,add_zero,← map_pow v,← map_pow u,he _ (ht _)] at hh
    exact ⟨p, add_right_cancel (hh.symm.trans (zero_add _).symm)⟩
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr
    (Submodule.fg_span (Set.finite_range _))
  have hall (m : ℕ) : J ≤ J ^ (m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      exact hsq.trans (by rw [pow_two, pow_succ J (m+1)]; exact mul_le_mul' ih le_rfl)
  have hz := (hall n).trans ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn)
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => sub_eq_zero.mp (hz (hx l)))
  rw [← ZMod.natCast_zmod_val c, map_natCast, map_natCast, map_natCast]

/-- The generic point of the projection lies in the specified minor open.
Use equality of the projected kernel and evaluate equations at the lift. -/
lemma projectedGeneric (hm : M.Valid d a) (hr : Reduction M p) :
    (ideal M (ZMod p)).IsPrime ∧ reduce (ZMod p) M.minor ∉ ideal M (ZMod p) := by
  constructor
  · have : (ConeBasis.idealP M p).IsPrime := hr.fullCone
    rw [← hr.projected]
    exact RingHom.ker_isPrime _
  let z : Fin 4 → ZMod p := fun i => M.X i
  have hk : ideal M (ZMod p) ≤ RingHom.ker (eval z) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,rfl⟩
    change eval z (reduce (ZMod p) f) = 0
    rw [reduce,← eval₂_eq_eval_map]
    exact (eval₂_comp (Int.castRingHom (ZMod p)) M.X f).symm.trans
      (by rw [equationAtLift hm hf,map_zero])
  intro he
  have hz := RingHom.mem_ker.mp (hk he)
  rw [reduce,← eval₂_eq_eval_map] at hz
  have hy (i) : eval (point M p) (Y M p i) = z i := by
    simp [z,hm.bounds.2.2.2.1,Y,point,Model.project]
  apply hr.target
  change eval (point M p) (Y M p 0 * SixStep.ev (Y M p) M.minor) = 0
  rw [map_mul,SixStep.evMap]
  simp only [hy,SixStep.ev]
  rw [show eval₂Hom (Int.castRingHom (ZMod p)) z M.minor = 0 from hz,mul_zero]

/-- At the prime I a local relation of gradients can be tested directly
in I because its clearing factor is outside that same prime. -/
lemma tangentTest {I : Ideal (Ambient (ZMod p))} (hi : I.IsPrime)
    {f g A B : Ambient (ZMod p)} (hA : A ∈ I) (hB : B ∈ I)
    (gen : ∀ t ∈ I, ∃ u ∉ I, ∃ a b, u*t = a*A + b*B)
    (hf : f ∈ I) (hg : g ∈ I)
    (hind : ∀ u v, u*f+v*g ∈ I^2 → u ∈ I ∧ v ∈ I)
    (D : Derivation (ZMod p) (Ambient (ZMod p)) (Ambient (ZMod p)))
    (hDf : D f = 0) (hDg : D g = 0) : ∀ t ∈ I, D t ∈ I := by
  obtain ⟨u,hu,a,b,he⟩ := gen f hf
  obtain ⟨v,hv,c,d,he'⟩ := gen g hg
  have hdet : a*d-b*c ∉ I := by
    intro h
    have h₁ : d*u*f + (-(b*v))*g ∈ I^2 := by
      rw [show d*u*f + (-(b*v))*g = (a*d-b*c)*A by
        linear_combination d*he - b*he',pow_two]
      exact Ideal.mul_mem_mul h hA
    have h₂ : (-c)*u*f + (a*v)*g ∈ I^2 := by
      rw [show (-c)*u*f + (a*v)*g = (a*d-b*c)*B by
        linear_combination -c*he + a*he',pow_two]
      exact Ideal.mul_mem_mul h hB
    have hb : b ∈ I := (hi.mem_or_mem (I.neg_mem_iff.mp (hind _ _ h₁).2)).resolve_right hv
    have ha : a ∈ I := (hi.mem_or_mem (hind _ _ h₂).2).resolve_right hv
    apply hu
    apply (hind u 0 ?_).1
    rw [zero_mul,add_zero,he,pow_two]
    exact (I*I).add_mem (Ideal.mul_mem_mul ha hA) (Ideal.mul_mem_mul hb hB)
  have hdiff (t s r l : Ambient (ZMod p)) (ht : t ∈ I) (h : s*t = r*A+l*B) :
      s*D t - (r*D A+l*D B) ∈ I := by
    have heq := congrArg D h
    simp only [Derivation.leibniz, smul_eq_mul, map_add] at heq
    convert I.sub_mem (I.add_mem (Ideal.mul_mem_right _ _ hA : A * D r ∈ I)
      (Ideal.mul_mem_right _ _ hB : B * D l ∈ I)) (Ideal.mul_mem_right _ _ ht : t * D s ∈ I) using 1
    linear_combination heq
  have h₁ := hdiff _ _ _ _ hf he
  have h₂ := hdiff _ _ _ _ hg he'
  rw [hDf,mul_zero,zero_sub,neg_mem_iff] at h₁
  rw [hDg,mul_zero,zero_sub,neg_mem_iff] at h₂
  have hle : near hi I ≤ I := by
    rintro y ⟨z,hz,hy⟩
    exact (hi.mem_or_mem hy).resolve_left hz
  have H := cancelMinor hi (a := a) (b := c) (c := b) (d := d)
    (u := D A) (v := D B) (by rw [mul_comm c]; exact hdet)
    (memNear hi (by rw [mul_comm (D A),mul_comm (D B)]; exact h₁ : D A*a + D B*b ∈ I))
    (memNear hi (by rw [mul_comm (D A),mul_comm (D B)]; exact h₂ : D A*c + D B*d ∈ I))
  intro t ht
  obtain ⟨s,hs,r,l,h⟩ := gen t ht
  have hh := I.add_mem (hdiff _ _ _ _ ht h)
    (I.add_mem (I.mul_mem_left r (hle H.1)) (I.mul_mem_left l (hle H.2)))
  rw [sub_add_cancel] at hh
  exact (hi.mem_or_mem hh).resolve_left hs

/-- Cramer's rule gives a polynomial tangent derivation for either of
the two nonpivot coordinates. Its value there is the unpowered minor. -/
lemma tangentDirection (f g : Ambient (ZMod p)) (i j k : Fin 4)
    (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ D : Derivation (ZMod p) (Ambient (ZMod p)) (Ambient (ZMod p)),
      D f = 0 ∧ D g = 0 ∧
      D (X k) = pderiv i f * pderiv j g - pderiv j f * pderiv i g ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ k → D (X l) = 0 := by
  refine ⟨(pderiv i f * pderiv j g - pderiv j f * pderiv i g) • pderiv k -
    (pderiv k f * pderiv j g - pderiv j f * pderiv k g) • pderiv i -
    (pderiv i f * pderiv k g - pderiv k f * pderiv i g) • pderiv j, ?_, ?_, ?_, ?_⟩
  · simp only [Derivation.sub_apply, Derivation.smul_apply,smul_eq_mul]
    ring
  · simp only [Derivation.sub_apply, Derivation.smul_apply,smul_eq_mul]
    ring
  · simp [Derivation.sub_apply, Derivation.smul_apply, pderiv_X_of_ne hki, pderiv_X_of_ne hkj]
  · intro l hli hlj hlk
    simp [Derivation.sub_apply, Derivation.smul_apply, pderiv_X_of_ne hli,
      pderiv_X_of_ne hlj, pderiv_X_of_ne hlk]

/-- Over a prime projected ideal, adjoin the two free parameters to the
p-th powers and then the two equations. Descent is finite after the minor
is inverted. Tangent differentiation detects every remaining relation. -/
lemma localGeneration {I : Ideal (Ambient (ZMod p))} (hi : I.IsPrime)
    {f g A B : Ambient (ZMod p)} (hA : A ∈ I) (hB : B ∈ I)
    (gen : ∀ t ∈ I, ∃ u ∉ I, ∃ a b, u*t = a*A + b*B)
    (hf : f ∈ I) (hg : g ∈ I)
    (hind : ∀ u v, u*f+v*g ∈ I^2 → u ∈ I ∧ v ∈ I)
    {i j : Fin 4} (hd : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ I)
    (w : Ambient (ZMod p)) (hw : w ∈ I) :
    ∃ n : ℕ, (pderiv i f * pderiv j g - pderiv j f * pderiv i g)^n*w ∈
      I^2 ⊔ Ideal.span {f,g} := by
  let δ := pderiv i f * pderiv j g - pderiv j f * pderiv i g
  let J := I^2 ⊔ Ideal.span {f,g}
  have hij : i ≠ j := by rintro rfl; simp at hd
  obtain ⟨r,hr⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i,j}) (t := Finset.univ) (by simp [hij])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  obtain ⟨_,hri,hrj⟩ := hr
  obtain ⟨m,hmi,hmj,hmr,hall⟩ := fourthIndex hij hri hrj
  let T₀ := (frobenius (Ambient (ZMod p)) p).range
  let T₁ := joinParam T₀ (X r)
  let T₂ := joinParam T₁ (X m)
  let T₃ := joinParam T₂ f
  let T := joinParam T₃ g
  have hp (y : Ambient (ZMod p)) : y^p ∈ T₀ := ⟨y,rfl⟩
  obtain ⟨h₁,hr⟩ := joinContains T₀ (X r)
  obtain ⟨h₂,hm⟩ := joinContains T₁ (X m)
  obtain ⟨h₃,hf'⟩ := joinContains T₂ f
  obtain ⟨h₄,hg'⟩ := joinContains T₃ g
  have ht (y) : y^p ∈ T := h₄ (h₃ (h₂ (h₁ (hp y))))
  have hfix (l : Fin 4) (hli : l ≠ i) (hlj : l ≠ j) : X l ∈ T := by
    have hh : l ∈ ({i,j,r,m} : Finset (Fin 4)) := hall.symm ▸ Finset.mem_univ _
    simp [hli,hlj] at hh
    rcases hh with rfl | rfl
    · exact h₄ (h₃ (h₂ hr))
    · exact h₄ (h₃ hm)
  obtain ⟨n,hn⟩ := paramDescent T ht δ (fun h => hd (show δ ∈ I by rw [h]; exact I.zero_mem))
    (fun u v => paramDetect T ht (h₄ hf') hg' hij hfix u v) w
  refine ⟨n,?_⟩
  have hbase : ∀ y ∈ T₀, y ∈ I → y ∈ J := by
    rintro _ ⟨y,rfl⟩ hy
    apply (show I^2 ≤ J from le_sup_left)
    apply Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le
    exact Ideal.pow_mem_pow (hi.mem_of_pow_mem p hy) p
  have hzero (D : Derivation (ZMod p) (Ambient (ZMod p)) (Ambient (ZMod p))) :
      ∀ y ∈ T₀, D y = 0 := by
    rintro _ ⟨y,rfl⟩
    rw [frobenius_def, Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero _ p,zero_mul]
  obtain ⟨Dr,hrf,hrg,hdr,_⟩ := tangentDirection f g i j r hri hrj
  obtain ⟨Dm,hmf,hmg,hdm,hkill⟩ := tangentDirection f g i j m hmi hmj
  have htan := tangentTest hi hA hB gen hf hg hind
  have he₁ := paramStep hi (hp (X r)) Dr (htan Dr hrf hrg) (hdr.symm ▸ hd) (hzero Dr) hbase
  have hz : ∀ y ∈ T₁, Dm y = 0 := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := paramExpansion T₀ (X r) (hp _) hy
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [Derivation.leibniz,hzero Dm _ (hc l),Derivation.leibniz_pow,hkill r hri hrj hmr.symm]
    simp
  have he₂ := paramStep hi (h₁ (hp (X m))) Dm (htan Dm hmf hmg) (hdm.symm ▸ hd) hz he₁
  have hle : Ideal.span {f,g} ≤ J := le_sup_right
  have he₃ := equationStep (h₂ (h₁ (hp f))) hf (hle (Ideal.subset_span (by simp))) he₂
  exact equationStep (h₃ (h₂ (h₁ (hp g)))) hg (hle (Ideal.subset_span (by simp))) he₃ _ hn
    (I.mul_mem_left _ hw)

/-- Transfer generic generation from the chosen pair to every Jacobian
chart. The resulting denominator is a power of the new minor. -/
lemma generatesAtJacobian (hm : M.Valid d a) (hr : Reduction M p)
    {Q : Ideal (Ambient (ZMod p))} (hq : Q.IsPrime) (hle : ideal M (ZMod p) ≤ Q)
    {f g : IntegralForm} (hf : f ∈ Equations M) (hg : g ∈ Equations M) {i j : Fin 4}
    (hd : reduce (ZMod p) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ Q) :
    generatesConormal M p Q f g := by
  obtain ⟨hi,hmn⟩ := projectedGeneric hm hr
  let I := ideal M (ZMod p)
  let A := reduce (ZMod p) (M.eqn 0)
  let B := reduce (ZMod p) (M.eqn 1)
  have hgen : ∀ t ∈ I, ∃ u ∉ I, ∃ a b, u*t = a*A+b*B := by
    intro t ht
    obtain ⟨u,hu,he⟩ := hr.generate I hi le_rfl hmn t ht
    have hs : Set.range (fun i => reduce (ZMod p) (M.eqn i)) = {A,B} := by
      ext x
      simp [Fin.exists_fin_two,A,B,eq_comm]
    rw [hs, Ideal.mem_span_pair] at he
    obtain ⟨a,b,hab⟩ := he
    exact ⟨u,hu,a,b,hab.symm⟩
  have he (h : IntegralForm) (hh : h ∈ Equations M) : reduce (ZMod p) h ∈ I :=
    Ideal.subset_span ⟨_,hh,rfl⟩
  have hind (u v : Ambient (ZMod p)) (huv : u*reduce (ZMod p) f + v*reduce (ZMod p) g ∈ I^2) :
      u ∈ I ∧ v ∈ I := by
    obtain ⟨⟨x,hx,hxu⟩,⟨y,hy,hyv⟩⟩ := independentNear hi hf hg
      (fun h => hd (hle h)) u v (memNear hi huv)
    exact ⟨(hi.mem_or_mem hxu).resolve_left hx,(hi.mem_or_mem hyv).resolve_left hy⟩
  have hd' : pderiv i (reduce (ZMod p) f) * pderiv j (reduce (ZMod p) g) -
      pderiv j (reduce (ZMod p) f) * pderiv i (reduce (ZMod p) g) ∉ Q := by
    simpa only [reduce,pderiv_map,map_sub,map_mul] using hd
  intro w hw
  obtain ⟨n,hn⟩ := localGeneration hi (he _ (hr.equations 0)) (he _ (hr.equations 1))
    hgen (he _ hf) (he _ hg) hind (fun h => hd' (hle h)) _ (he w hw)
  obtain ⟨r,hr',s,hs,hrs⟩ := Submodule.mem_sup.mp hn
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hs
  refine ⟨_ ^ n,fun h => hd' (hq.mem_of_pow_mem n h),a,b,?_⟩
  rw [← hrs,← hab]
  convert hr' using 1
  ring

end LocalParameters

/-- Lemma 4.1, pp. 16–17. The excluded primes may depend on the model. -/
theorem lemma41 (hm : M.Valid d a) :
    ∀ {p} [Fact p.Prime], Reduction M p →
      Bundle M p (ZMod p) ∧ Bundle M p (AlgebraicClosure (ZMod p)) := by
  intro p _ hr
  suffices gen : ∀ Q : Ideal (Ambient (ZMod p)), Q.IsPrime → ideal M (ZMod p) ≤ Q →
      (∃ i, X i ∉ Q) → ∃ f ∈ Equations M, ∃ g ∈ Equations M, ∃ i j,
      reduce (ZMod p) (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ Q ∧
        generatesConormal M p Q f g from
    ⟨bundleOfGeneration hr gen, bundleOfGeneration hr gen⟩
  intro Q hq hle away
  by_cases hminor : reduce (ZMod p) M.minor ∈ Q
  · obtain ⟨f,hf,g,hg,i,j,hd⟩ := hr.jacobian Q hq hle away
    exact ⟨f,hf,g,hg,i,j,hd,generatesAtJacobian hm hr hq hle hf hg hd⟩
  · exact ⟨_,hr.equations 0,_,hr.equations 1,2,3,hminor, generatesOnMinor hr hq hle hminor⟩

/-- Chain rule for the integral substitution of p-th powers. -/
lemma powerDerivative (p : ℕ) (i : Fin 4) (f : IntegralForm) :
    pderiv i (bind₁ (fun j => X j ^ p) f) =
      (p : IntegralForm) * X i ^ (p-1) * bind₁ (fun j => X j ^ p) (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg, mul_add]
  | mul_X f j hf =>
    rw [map_mul, bind₁_X_right, pderiv_mul, hf, pderiv_pow, pderiv_mul, map_add,
      map_mul, map_mul, bind₁_X_right, pderiv_X, Pi.single_apply]
    split
    next h => subst j; simp only [map_one]; ring
    next => simp only [map_zero]; ring

/-- Integral primitive for the difference between the top logarithmic
term and its Frobenius pullback. Differentiate (4.1) and cancel p in ℤ[U]. -/
lemma carryDerivative (p : ℕ) [Fact p.Prime] (i : Fin 4) (f : IntegralForm) :
    pderiv i (carry p f) = X i ^ (p-1) * bind₁ (fun j => X j ^ p) (pderiv i f) -
      f ^ (p-1) * pderiv i f := by
  have he := congrArg (pderiv i) (SixStep.carryExact (p := p) f)
  rw [pderiv_mul, Derivation.map_natCast, zero_mul, zero_add, map_sub, powerDerivative,
    pderiv_pow] at he
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero :
    (p : IntegralForm) ≠ 0)
  rw [he]
  ring

section SlopeCalculations

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- Differentiate an integral polynomial evaluated on the chart. -/
lemma chartDerivative (D : Derivation k K K) (u : Fin 4 → K) (f : IntegralForm) :
    D (SixStep.ev u f) = ∑ i, SixStep.ev u (pderiv i f) * D (u i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg,add_mul,Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [map_mul,eval₂Hom_X',Derivation.leibniz,smul_eq_mul,hf,
      pderiv_X,Pi.single_apply,map_add,add_mul,Finset.sum_add_distrib]
    simp [apply_ite,ite_mul,Finset.mul_sum,mul_left_comm,mul_comm]

variable [Fact p.Prime] [CharP K p]

/-- Lemma 4.2, p. 18. The differential rule respects (4.4). Use the
integral carry derivative before killing the p-th power derivatives. -/
lemma slopeRelation (D : Derivation k K K) (u w : Fin 4 → K) (f : IntegralForm)
    (hf : SixStep.ev u f = 0)
    (hw : SixStep.ev u (carry p f) + ∑ i, SixStep.ev u (pderiv i f)^p * w i = 0) :
    ∑ i, SixStep.ev u (pderiv i f)^p * (u i ^ (p-1) * D (u i) + D (w i)) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have he := congrArg D hw
  rw [map_add,map_zero,chartDerivative,map_sum,← Finset.sum_add_distrib] at he
  refine (Finset.sum_congr rfl fun i _ => ?_).trans he
  rw [carryDerivative,map_sub,map_mul,map_mul,map_pow,map_pow,hf,zero_pow (by omega : p-1 ≠ 0),
    zero_mul,sub_zero,eval₂Hom_X',SixStep.evBind,Derivation.leibniz,Derivation.leibniz_pow,
    nsmul_eq_mul,CharP.cast_eq_zero _ p,zero_mul,smul_zero,add_zero,smul_eq_mul]
  simp only [eval₂Hom_X',SixStep.evFrob]
  ring

/-- Under a denominator change the second component changes by the
Witt quotient rule, and the resulting differential by its Frobenius pullback. -/
lemma slopeTransition (D : Derivation k K K) (u v w z : K) (hv : v ≠ 0) :
    (u/v) ^ (p-1) * D (u/v) + D (w/v^p - u^p*z/(v^p)^2) =
      (u^(p-1)*D u + D w)/v^p - u^p*(v^(p-1)*D v + D z)/(v^p)^2 := by
  have hp := (Fact.out : p.Prime).pos
  have h (x : K) : D (x^p) = 0 := by
    rw [Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero _ p,zero_mul]
  have hh : D ((v^p)^2) = 0 := by rw [sq,Derivation.leibniz,h]; simp
  rw [map_sub,Derivation.leibniz_div,Derivation.leibniz_div,Derivation.leibniz_div,
    Derivation.leibniz,h,h,hh]
  simp only [smul_eq_mul,div_pow]
  rw [show v^p = v^(p-1)*v from by rw [← pow_succ,Nat.sub_add_cancel hp],
    show u^p = u^(p-1)*u from by rw [← pow_succ,Nat.sub_add_cancel hp]]
  field_simp
  ring

/-- The coefficient of order p−1 can be detected by p−1 differentiations.
With a normalized parameter derivation whose p-th iterate kills w, the
correction term cannot cancel the logarithmic term, even for a field element. -/
lemma slopeNonzero (D : Derivation k K K) (u w : K) (hu : D u = 1)
    (hw : D^[p] w = 0) : u^(p-1) * D u + D w ≠ 0 := by
  have hpow (n : ℕ) : D^[n] (u^n) = (n.factorial : K) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm (m : ℕ) (x : K) : D^[m] ((↑(n+1 : ℕ) : K)*x) = ↑(n+1 : ℕ)*D^[m] x := by
        induction m with
        | zero => rfl
        | succ m h =>
          rw [Function.iterate_succ_apply',h,Derivation.leibniz,Derivation.map_natCast,
            smul_zero,add_zero,smul_eq_mul,Function.iterate_succ_apply']
      rw [Function.iterate_succ_apply,Derivation.leibniz_pow,hu,smul_eq_mul,mul_one,
        nsmul_eq_mul,Nat.add_sub_cancel,hm,ih,Nat.factorial_succ,Nat.cast_mul]
  have hneg (n : ℕ) (x : K) : D^[n] (-x) = -D^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_neg,Function.iterate_succ_apply']
  intro hz
  rw [hu,mul_one,← eq_neg_iff_add_eq_zero] at hz
  have hp := (Fact.out : p.Prime)
  have hc := congrArg (D^[p-1]) hz
  rw [hpow,hneg,← Function.iterate_succ_apply,show (p-1).succ = p from Nat.sub_add_cancel hp.pos,
    hw,neg_zero,
    CharP.cast_eq_zero_iff K p,hp.dvd_factorial] at hc
  have := hp.pos
  omega

end SlopeCalculations

section LaurentParameter

open HahnSeries

-- Use the coefficientwise scalar action of k, as in LaurentSeries.derivative.
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type} [Field k]

/-- In a Laurent parameter, the coefficient of degree n is read at n+1. -/
lemma laurentCoeff (f : LaurentSeries k) (n : ℤ) :
    (LaurentSeries.derivative k f).coeff n = ((n : k)+1) * f.coeff (n+1) := by
  rw [LaurentSeries.derivative_apply,LaurentSeries.hasseDeriv_coeff,
    Ring.choose_one_right,zsmul_eq_mul]
  simp

/-- Product rule for the formal Laurent derivative. Multiplication by the
parameter first keeps the support inside the original convolution. -/
lemma laurentProduct (f g : LaurentSeries k) :
    LaurentSeries.derivative k (f*g) =
      f * LaurentSeries.derivative k g + g * LaurentSeries.derivative k f := by
  let t := HahnSeries.single (1 : ℤ) (1 : k)
  let E (x : LaurentSeries k) := t * LaurentSeries.derivative k x
  have he (x : LaurentSeries k) (n : ℤ) : (E x).coeff n = (n : k)*x.coeff n := by
    simp [E,t,coeff_single_mul]
  have hs (x : LaurentSeries k) : (E x).support ⊆ x.support := by
    intro n hn
    rw [mem_support,he] at hn
    exact (mem_support x n).mpr (right_ne_zero_of_mul hn)
  apply mul_left_cancel₀ (show t ≠ 0 from single_ne_zero one_ne_zero)
  rw [mul_add,mul_left_comm t f, mul_left_comm t g, mul_comm g (E f)]
  change E (f*g) = f * E g + E f * g
  ext n
  let s := Finset.antidiagonal f.isPWO_support g.isPWO_support n
  have hc (x y : LaurentSeries k) (hx : x.support ⊆ f.support)
      (hy : y.support ⊆ g.support) :
      (x*y).coeff n = ∑ ij ∈ s, x.coeff ij.1 * y.coeff ij.2 := by
    rw [HahnSeries.coeff_mul]
    apply Finset.sum_subset
    · intro ij hij
      obtain ⟨h₁,h₂,h₃⟩ := Finset.mem_antidiagonal.mp hij
      exact Finset.mem_antidiagonal.mpr ⟨hx h₁,hy h₂,h₃⟩
    · intro ij hij hn
      by_contra h
      exact hn (Finset.mem_antidiagonal.mpr ⟨(mem_support _ _).mpr (left_ne_zero_of_mul h),
        (mem_support _ _).mpr (right_ne_zero_of_mul h),(Finset.mem_antidiagonal.mp hij).2.2⟩)
  rw [he,HahnSeries.coeff_add,hc f g le_rfl le_rfl,hc f (E g) le_rfl (hs g),hc (E f) g (hs f) le_rfl,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [he,he,← (Finset.mem_antidiagonal.mp hij).2.2,Int.cast_add]
  ring

/-- The Laurent derivative as a field derivation for (4.4). -/
def laurentD (k : Type) [Field k] : Derivation k (LaurentSeries k) (LaurentSeries k) :=
  Derivation.mk' (LaurentSeries.derivative k (V := k)) fun f g => by
    rw [smul_eq_mul,smul_eq_mul,laurentProduct]

/-- At a point of multiplicity e the derivative adds at most one to
a pole, and preserves regularity when e is zero. -/
lemma laurentPole (w : LaurentSeries k) (e : ℕ)
    (hw : ∀ n : ℤ, n < -(e : ℤ) → w.coeff n = 0) :
    ∀ n : ℤ, n < -(e : ℤ) - (if e = 0 then 0 else 1) →
      (laurentD k w).coeff n = 0 := by
  intro n hn
  change (LaurentSeries.derivative k w).coeff n = 0
  rw [laurentCoeff]
  by_cases h : n = -1
  · simp [h]
  rw [hw _ (by split at hn <;> omega),mul_zero]

/-- In the completed local field the p-th derivative is zero, even
for polar w. For u=t+a this proves the nonvanishing in Lemma 4.2. -/
lemma laurentNonzero {p : ℕ} [Fact p.Prime] [CharP k p] (a : k) (w : LaurentSeries k) :
    let u := HahnSeries.single (1 : ℤ) (1 : k) + algebraMap k (LaurentSeries k) a
    u^(p-1) * laurentD k u + laurentD k w ≠ 0 := by
  let : CharP (LaurentSeries k) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k (LaurentSeries k)) p (Fact.out : p.Prime).ne_zero
  intro u
  apply slopeNonzero (laurentD k)
  · unfold u
    rw [map_add,Derivation.map_algebraMap,add_zero]
    change LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1
    ext n
    rw [laurentCoeff,coeff_single,HahnSeries.coeff_one]
    simp
    split <;> simp [*]
  · change (LaurentSeries.derivative k (V := k))^[p] w = 0
    rw [LaurentSeries.derivative_iterate,nsmul_eq_mul,
      (CharP.cast_eq_zero_iff _ p _).mpr (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl),
      zero_mul]

/-- The local homomorphism in the proof of Lemma 4.2. The four
derivatives satisfy every conormal relation, have poles bounded by
E + E_red, and a parameter among the uᵢ detects a nonzero entry. -/
lemma localDifferential {p : ℕ} [Fact p.Prime] [CharP k p] (u w : Fin 4 → LaurentSeries k)
    (hu : ∀ i (n : ℤ), n < 0 → (u i).coeff n = 0)
    (e : ℕ) (hw : ∀ i (n : ℤ), n < -(e : ℤ) → (w i).coeff n = 0)
    (j : Fin 4) (a : k)
    (hj : u j = HahnSeries.single (1 : ℤ) (1 : k) + algebraMap k (LaurentSeries k) a) :
    let v := fun i => u i ^ (p-1) * laurentD k (u i) + laurentD k (w i)
    v j ≠ 0 ∧
    (∀ i (n : ℤ), n < -(e : ℤ) - (if e = 0 then 0 else 1) → (v i).coeff n = 0) ∧
    ∀ f : IntegralForm, SixStep.ev u f = 0 →
      SixStep.ev u (carry p f) + ∑ i, SixStep.ev u (MvPolynomial.pderiv i f)^p * w i = 0 →
      ∑ i, SixStep.ev u (MvPolynomial.pderiv i f)^p * v i = 0 := by
  let : CharP (LaurentSeries k) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k (LaurentSeries k)) p (Fact.out : p.Prime).ne_zero
  intro v
  refine ⟨?_,?_,fun f hf hf' => slopeRelation (laurentD k) u w f hf hf'⟩
  · unfold v
    rw [hj]
    exact laurentNonzero (p := p) a (w j)
  · intro i n hn
    have hmul {x y : LaurentSeries k} (hx : ∀ m : ℤ, m < 0 → x.coeff m = 0)
        (hy : ∀ m : ℤ, m < 0 → y.coeff m = 0) (m : ℤ) (hm : m < 0) :
        (x*y).coeff m = 0 := by
      rw [HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro ij hij
      have he := (Finset.mem_antidiagonal.mp hij).2.2
      by_cases h : ij.1 < 0
      · rw [hx _ h,zero_mul]
      rw [hy _ (by omega),mul_zero]
    have hpow (r : ℕ) : ∀ m : ℤ, m < 0 → (u i ^ r).coeff m = 0 := by
      induction r with
      | zero =>
        intro m hm
        simp [HahnSeries.coeff_one,hm.ne]
      | succ r ih =>
        rw [pow_succ]
        exact hmul ih (hu i)
    have hd := laurentPole (u i) 0 (by simpa using hu i)
    simp only [Nat.cast_zero,neg_zero,↓reduceIte,sub_zero] at hd
    unfold v
    rw [HahnSeries.coeff_add,laurentPole _ e (hw i) n hn,add_zero]
    exact hmul (hpow _) hd _ (by split at hn <;> omega)

end LaurentParameter

section SpecialFibre

open ConeBasis
variable {k K J : Type} [Field k] [Field K] [Algebra k K]

/-- Coefficientwise projection along a linear functional on the
extension field, used also for descending the lifting equations. -/
def fibrePart (L : K →ₗ[k] k) : MvPolynomial J K →+ MvPolynomial J k where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L (map_zero L) f.coeff)
  map_zero' := by ext e; change L ((0 : MvPolynomial J K).coeff e) = _; simp
  map_add' a b := by ext e; exact map_add L (a.coeff e) (b.coeff e)

/-- Projected coefficients still have the prescribed degree. -/
lemma fibrePart_degree (L : K →ₗ[k] k) {g : MvPolynomial J K} {t : ℕ}
    (hg : g.IsHomogeneous t) : (fibrePart L g).IsHomogeneous t :=
  fun d hd => hg (show g.coeff d ≠ 0 from fun e => hd (by change L _ = _; rw [e,map_zero]))

/-- Projection is linear over the original polynomial ring. -/
lemma fibrePart_mul (L : K →ₗ[k] k) (a : MvPolynomial J k) (g : MvPolynomial J K) :
    fibrePart L (MvPolynomial.map (algebraMap k K) a * g) = a * fibrePart L g := by
  classical
  have he (g : MvPolynomial J K) (i) : (fibrePart L g).coeff i = L (g.coeff i) := rfl
  ext m
  rw [he,coeff_mul,coeff_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,coeff_map,← Algebra.smul_def,map_smul,smul_eq_mul]

/-- Polynomial substitution over the base commutes with descent. -/
lemma fibrePart_subst {I : Type} (L : K →ₗ[k] k) (x : J → MvPolynomial I k)
    (f : MvPolynomial J K) :
    fibrePart L (aeval (fun j => MvPolynomial.map (algebraMap k K) (x j)) f) =
      aeval x (fibrePart L f) := by
  have hc {ι : Type} (c) : fibrePart L (C c : MvPolynomial ι K) = C (L c) := by
    classical
    ext m
    change L ((C c).coeff m) = _
    simp only [coeff_C]
    split <;> simp
  induction f using MvPolynomial.induction_on with
  | C c => rw [hc,aeval_C,aeval_C]; exact hc _
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f j hf =>
    rw [mul_comm,map_mul,aeval_X,fibrePart_mul,hf,← map_X (algebraMap k K) j,
      fibrePart_mul,map_mul,aeval_X]

/-- Membership in an extended ideal is equivalent to membership of
all coefficient projections in the original ideal. -/
lemma fibrePart_mem_iff (I : Ideal (MvPolynomial J k)) (f : MvPolynomial J K) :
    f ∈ I.map (MvPolynomial.map (algebraMap k K)) ↔
      ∀ L : K →ₗ[k] k, fibrePart L f ∈ I := by
  classical
  let ι := MvPolynomial.map (σ := J) (algebraMap k K)
  constructor
  · intro hf L
    have aux (g) (hg : g ∈ I.map ι) : ∀ a, fibrePart L (a*g) ∈ I := by
      rw [Ideal.map] at hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨b,hb,rfl⟩ := hg
        intro a
        unfold ι
        rw [mul_comm,fibrePart_mul]
        exact Ideal.mul_mem_right _ I hb
      | zero => simp
      | add a b _ _ ha hb =>
        intro c
        rw [mul_add,map_add]; exact I.add_mem (ha _) (hb _)
      | smul a b _ hb =>
        intro c
        rw [smul_eq_mul,← mul_assoc]; exact hb _
    simpa only [one_mul] using aux _ hf 1
  intro hall
  let D := Module.Free.chooseBasis k K
  let s := f.support.biUnion (fun m => (D.repr (f.coeff m)).support)
  have he : f = ∑ i ∈ s, C (D i) * ι (fibrePart (D.coord i) f) := by
    ext m
    rw [coeff_sum]
    have hs : (D.repr (f.coeff m)).support ⊆ s := by
      by_cases hm : m ∈ f.support
      · exact fun i hi => Finset.mem_biUnion.mpr ⟨m,hm,hi⟩
      · simp [notMem_support_iff.mp hm]
    unfold ι
    rw [← Finset.sum_subset hs (fun i _ hi => by
      rw [coeff_C_mul,coeff_map]
      change _ * algebraMap k K (D.repr (f.coeff m) i) = _
      rw [Finsupp.notMem_support_iff.mp hi,map_zero,mul_zero])]
    conv_lhs => rw [← D.linearCombination_repr (f.coeff m)]
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_C_mul,coeff_map,Algebra.smul_def,mul_comm]
    rfl
  rw [he]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hall _))

/-- Base change of the projected equations, including every ordinary
power of their ideal. -/
lemma fibreIdeal (M : Model) (j : ℕ) :
    Ideal.map (MvPolynomial.map (algebraMap k K)) (ideal M k ^ j) = ideal M K ^ j := by
  rw [Ideal.map_pow,ideal,ideal,Ideal.map_span,Set.image_image]
  simp only [reduce,MvPolynomial.map_map,
    Subsingleton.elim ((algebraMap k K).comp (Int.castRingHom k)) (Int.castRingHom K)]
  rfl

variable [Fact p.Prime]

/-- Over every field extension the projected ideal is exactly the
inverse image of the full ideal. Projecting coefficients commutes
with substitution by all four rows. -/
lemma geometricProjection (hr : Reduction M p) (K : Type) [Field K] [Algebra (ZMod p) K] :
    ideal M K = Ideal.comap (aeval (M.project (X : M.Index → MvPolynomial M.Index K)))
      (Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p)) := by
  let r := M.project (X : M.Index → MvPolynomial M.Index (ZMod p))
  have e : (classP M p).comp (aeval r) = aeval (projectP M p) := by
    ext i
    simp [r,projectP,Model.project]
  have hr' : ideal M (ZMod p) = Ideal.comap (aeval r) (idealP M p) := by
    rw [← hr.projected,← e]
    ext f
    exact Ideal.Quotient.eq_zero_iff_mem
  have he := fibreIdeal (k := ZMod p) (K := K) M 1
  rw [pow_one,pow_one] at he
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  have hs : M.project (X : M.Index → MvPolynomial M.Index K) = fun i => ι (r i) := by
    funext i
    simp [r,ι,Model.project]
  rw [← he,hs,hr']
  ext f
  rw [fibrePart_mem_iff,Ideal.mem_comap,fibrePart_mem_iff]
  exact forall_congr' fun L => by rw [Ideal.mem_comap,fibrePart_subst]

/-- §4, p. 16. The geometric projected cone is integral on the same
tail of primes on which the given table is good. -/
lemma geometricProjectedPrime (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Reduction M p →
      (ideal M (AlgebraicClosure (ZMod p))).IsPrime := by
  obtain ⟨T,hT⟩ := hm.freeBasis
  filter_upwards [eventuallyGood hT,fullPrimeEventually hm hT] with p hg hf
  intro _ hr
  rw [geometricProjection hr]
  have := (hf hg).2
  exact Ideal.IsPrime.comap _

/-- The reduced chart inverse identifies the two ratio algebras in
every algebra in which the chart coordinate has been inverted. This
includes the actual localization and its further restrictions. -/
lemma reducedRatioAlgebras (hr : Reduction M p) {R : Type} [CommRing R]
    [Algebra (ZMod p) R] (y : M.Index → R)
    (hy : ∀ f ∈ idealP M p, aeval y f = 0) (i : Fin 4)
    (u : R) (hu : u * M.project y i = 1) :
    Algebra.adjoin (ZMod p) (Set.range fun j => u * M.project y j) =
      Algebra.adjoin (ZMod p) (Set.range fun j => u * y j) := by
  let φ := Ideal.Quotient.liftₐ (idealP M p) (aeval (R := ZMod p) y) hy
  have e : φ.comp (aeval (projectP M p)) = aeval (M.project y) := by
    ext l
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    unfold projectP Model.project
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul,map_intCast]; exact congrArg (_ * ·) (aeval_X y j)
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j,rfl⟩
    simp only [Model.project,Finset.mul_sum]
    apply Subalgebra.sum_mem
    intro k _
    rw [mul_left_comm]
    exact Subalgebra.mul_mem _ (intCast_mem _ _) (Algebra.subset_adjoin ⟨k,rfl⟩)
  rw [Algebra.adjoin_le_iff,← aeval_range]
  rintro _ ⟨j,rfl⟩
  obtain ⟨n,f,hf,he⟩ := hr.inverse i j
  have hj : φ (classP M p (X j)) = y j := aeval_X y j
  have hi : φ (projectP M p i) = M.project y i := by
    rw [← aeval_X (R := ZMod p) (projectP M p) i,← AlgHom.comp_apply,e,aeval_X]
  have h : aeval (M.project y) f = M.project y i ^ n * y j := by
    rw [← e,AlgHom.comp_apply,he,map_mul,map_pow,hj,hi]
  have hs : aeval (fun j => u * M.project y j) f = aeval (M.project y) f * u^(n+1) := by
    rw [f.as_sum,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hd : ∑ i, m i = n+1 := by
      simpa [Finsupp.weight_eq_sum] using hf (mem_support_iff.mp hm)
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_mul,map_prod,map_pow,aeval_X,aeval_C,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,hd]
    ring
  refine ⟨f,?_⟩
  change aeval _ f = u * y j
  rw [hs,h,pow_succ]
  calc
    _ = (u * M.project y i)^n * (u*y j) := by rw [mul_pow]; ring
    _ = _ := by rw [hu,one_pow,one_mul]

end SpecialFibre

section HilbertComparison

open ConeBasis

/-- Count a homogeneous piece of the full ring after a field
extension. The output may also be the image of an evaluation whose
kernel agrees with the extended ideal in just this degree. -/
lemma degreeCount {k K R : Type} [Field k] [Field K] [Algebra k K] [CommRing R] [Algebra K R]
    (T : M.Table) (I : Ideal (MvPolynomial M.Index k))
    (b : Module.Basis M.StdIndex k (MvPolynomial M.Index k ⧸ I))
    (v : M.StdIndex → MvPolynomial M.Index k)
    (hb : ∀ i, Ideal.Quotient.mkₐ k I (v i) = b i)
    (hd : ∀ i, (v i).IsHomogeneous (degree T i))
    (m : ℕ) (hs : ∀ (f : MvPolynomial M.Index k), f.IsHomogeneous m → ∀ i,
      b.repr (Ideal.Quotient.mkₐ k I f) i ≠ 0 → degree T i = m)
    (φ : MvPolynomial M.Index K →ₐ[K] R)
    (hk : ∀ f, f.IsHomogeneous m →
      (φ f = 0 ↔ f ∈ I.map (MvPolynomial.map (algebraMap k K)))) :
    Module.finrank K ((homogeneousSubmodule M.Index K m).map φ.toLinearMap) =
      ∑ j, (m + 1 - T.degree j) := by
  classical
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap k K)
  let W := cubicIndices T.degree m
  let _ : Fintype W := Fintype.ofEquiv _ (cubicIndicesEquiv T.degree m).symm
  let a (i : W) := φ (ι (v i.val))
  let U := Submodule.span K (Set.range a)
  have hd' (i : W) : (ι (v i.val)).IsHomogeneous m := by
    have e : degree T i.val = m := i.property
    have h := (hd i.val).map (algebraMap k K)
    rw [e] at h
    exact h
  have hl : LinearIndependent K a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let g := ∑ j : W, C (c j) * ι (v j.val)
    have hg : g.IsHomogeneous m := IsHomogeneous.sum _ _ _ fun j _ =>
      by simpa using (isHomogeneous_C _ (c j)).mul (hd' j)
    have hg' : φ g = 0 := by
      simp only [g,map_sum,← smul_eq_C_mul,map_smul]
      exact hc
    have he := (fibrePart_mem_iff I g).mp ((hk g hg).mp hg')
    apply (Module.Free.chooseBasis k K).eval_injective
    rw [map_zero]
    apply LinearMap.ext
    intro L
    have eq : fibrePart L g = ∑ j : W, L (c j) • v j.val := by
      unfold g
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hC : fibrePart L (C (c j) : MvPolynomial M.Index K) = C (L (c j)) := by
        ext d
        change L ((C (c j)).coeff d) = _
        simp only [coeff_C]
        split <;> simp
      unfold ι
      rw [mul_comm,fibrePart_mul,hC,mul_comm,smul_eq_C_mul]
    have h₀ : Ideal.Quotient.mkₐ k I (fibrePart L g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (he L)
    rw [eq,map_sum] at h₀
    simp only [map_smul,hb] at h₀
    have hl' : LinearIndependent k (fun j : W => b j.val) :=
      b.linearIndependent.comp _ Subtype.val_injective
    exact Fintype.linearIndependent_iff.mp hl' (fun j => L (c j)) h₀ i
  have hu : (homogeneousSubmodule M.Index K m).map φ.toLinearMap = U := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨f,hf,rfl⟩
      have hfm := (mem_homogeneousSubmodule m f).mp hf
      change φ f ∈ U
      rw [f.as_sum,map_sum]
      apply Submodule.sum_mem
      intro d hd₀
      let g := monomial d (1 : k)
      have hg : g.IsHomogeneous m := isWeightedHomogeneous_monomial 1 d 1
        (hfm (mem_support_iff.mp hd₀))
      let c := b.repr (Ideal.Quotient.mkₐ k I g)
      have hdeg (j) (hj : j ∈ c.support) := hs g hg j (Finsupp.mem_support_iff.mp hj)
      let q := ∑ j ∈ c.support, C (c j) * v j
      have hq : q.IsHomogeneous m := by
        apply IsHomogeneous.sum
        intro j hj
        simpa only [zero_add,hdeg j hj] using (isHomogeneous_C _ (c j)).mul (hd j)
      have hm : g-q ∈ I := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change Ideal.Quotient.mkₐ k I (g-q) = 0
        simp only [q,map_sub,map_sum,← smul_eq_C_mul,map_smul,hb,sub_eq_zero]
        exact (b.linearCombination_repr _).symm
      have hz := (hk _ ((hg.sub hq).map (algebraMap k K))).mpr
        (Ideal.mem_map_of_mem _ hm)
      rw [map_sub,map_sub,sub_eq_zero] at hz
      rw [show monomial d (f.coeff d) = f.coeff d • ι g by
        simp [ι,g,smul_monomial],map_smul]
      apply U.smul_mem
      unfold ι
      rw [hz,show q = ∑ j ∈ c.support, C (c j) * v j from rfl,map_sum,map_sum]
      apply Submodule.sum_mem
      intro j hj
      rw [map_mul,map_C,← smul_eq_C_mul,map_smul]
      exact U.smul_mem _ (Submodule.subset_span ⟨⟨j,hdeg _ hj⟩,rfl⟩)
    rintro _ ⟨i,rfl⟩
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hd' i),rfl⟩
  rw [hu,finrank_span_eq_card hl,Fintype.card_congr (cubicIndicesEquiv T.degree m)]
  simp [Fintype.card_sigma]

/-- Homogeneous images in equal spans of cubics agree in every
degree. Linear substitution in both directions preserves the grading. -/
lemma equalSeriesImages {I J K : Type} [Fintype I] [Fintype J] [Field K] [Algebra Qbar K]
    (s : I → K) (v : J → K) (h : Submodule.span Qbar (Set.range s) =
      Submodule.span Qbar (Set.range v)) (m : ℕ) :
    (homogeneousSubmodule I Qbar m).map (aeval s).toLinearMap =
      (homogeneousSubmodule J Qbar m).map (aeval v).toLinearMap := by
  have le {A D : Type} [Fintype D] (x : A → K) (y : D → K)
      (he : Submodule.span Qbar (Set.range x) = Submodule.span Qbar (Set.range y)) :
      (homogeneousSubmodule A Qbar m).map (aeval x).toLinearMap ≤
        (homogeneousSubmodule D Qbar m).map (aeval y).toLinearMap := by
    have hl (i) : ∃ f : MvPolynomial D Qbar, f.IsHomogeneous 1 ∧ aeval y f = x i := by
      have hx : x i ∈ Submodule.span Qbar (Set.range y) := by
        rw [← he]; exact Submodule.subset_span (Set.mem_range_self _)
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp hx
      refine ⟨∑ j, C (c j) * X j,IsHomogeneous.sum _ _ _ (fun j _ =>
        (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)),?_⟩
      simpa only [map_sum,map_mul,aeval_C,aeval_X,← Algebra.smul_def] using hc
    choose f hf hy using hl
    rintro _ ⟨g,hg,rfl⟩
    have hd := ((mem_homogeneousSubmodule _ _).mp hg).aeval f hf
    rw [one_mul] at hd
    refine ⟨_,(mem_homogeneousSubmodule _ _).mpr hd,?_⟩
    change aeval y (aeval f g) = aeval x g
    rw [aeval_eq_bind₁ f,aeval_bind₁,funext hy]
  exact le_antisymm (le s v h) (le v s h.symm)

/-- The fixed table has the Hilbert function of the original full
tricanonical series. Compare the actual supplied basis with Lemma 3.2
and count using the rank theorem on the same normalization. -/
lemma tableSeriesCount (hm : M.Valid d a) {T : M.Table}
    (h : M.tables T (((d.size : ℝ)+2)^a)) (m : ℕ) :
    ∑ j, (m+1-T.degree j) = if m = 0 then 1 else (6*m-1)*(M.g-1) := by
  obtain ⟨B,_,s,hs,hg,_⟩ := suppliedSeries hm
  obtain ⟨S⟩ := monicChart d.irreducible B
  obtain ⟨b,hb⟩ := lemma32
  obtain ⟨V⟩ := hb d.F d.irreducible B S 3 (by decide)
  have hδ := S.originalDifferential d.irreducible V.w V.form
  have hk (f : MvPolynomial M.Index Qbar) (hf : f.IsHomogeneous m) :
      aeval s f = 0 ↔ f ∈ M.ideal.map (MvPolynomial.map (algebraMap ℚ Qbar)) := by
    rw [Model.ideal,Ideal.map_span,Set.image_image]
    simp only [MvPolynomial.map_map,Subsingleton.elim
      ((algebraMap ℚ Qbar).comp (Int.castRingHom ℚ)) (Int.castRingHom Qbar)]
    rw [seriesKernel hs d.irreducible,RingHom.mem_ker,cubicGradedMap_homogeneous s f m hf]
    simp only [mul_eq_zero,Polynomial.C_eq_zero,pow_ne_zero _ Polynomial.X_ne_zero,or_false]
  have hc := degreeCount T M.ideal (basisQ h) (standardPoly T)
    (fun i => (classStandard T i).trans (basisQ_apply h i).1.symm)
    (standardHomogeneous h) m (fun _ hf _ he => degreeQ h hm.bounds hf he) (aeval s) hk
  have he : Submodule.span Qbar (Set.range s) = Submodule.span Qbar (Set.range V.s) :=
    Submodule.ext fun z => (hs.spans z).trans (V.spans z).symm
  have ht : (homogeneousSubmodule _ Qbar m).map (aeval V.s).toLinearMap =
      tensorSpace B hδ (3*m) := by
    ext z
    rw [Submodule.mem_map]
    exact (cubicSectionRing_iff hδ V m z).symm
  rw [← hc,equalSeriesImages s V.s he,ht]
  split
  · subst m
    exact (cubicPencilQuotients hδ (seriesPencil hm hs V)).1
  rw [(tensorSpace_rank hδ (3*m) (by omega)).2,hg,← mul_assoc]
  rfl

/-- §4, p. 16. All homogeneous pieces of the geometric full cone
retain the same dimensions on one tail. In particular the Hilbert
polynomial has degree coefficient D and constant coefficient 1−g. -/
lemma reducedHilbert (hm : M.Valid d a) {T : M.Table}
    (h : M.tables T (((d.size : ℝ)+2)^a)) [Fact p.Prime] (hg : Good h p)
    (K : Type) [Field K] [Algebra (ZMod p) K] (m : ℕ) :
    let I := Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p)
    Module.finrank K ((homogeneousSubmodule M.Index K m).map (Ideal.Quotient.mkₐ K I).toLinearMap) =
      if m = 0 then 1 else (6*m-1)*(M.g-1) := by
  intro I
  have hd (i) : (standardPolyP T p i).IsHomogeneous (degree T i) := by
    intro e he
    exact standardHomogeneous h i (Finsupp.mem_support_iff.mp
      ((RedVec.eq (standardRed hg.1 i)).2 (Finsupp.mem_support_iff.mpr he)))
  rw [← tableSeriesCount hm h m]
  exact degreeCount T (idealP M p) (basisP hg) (standardPolyP T p)
    (fun i => (basisP_apply hg i).symm) hd m
    (fun _ hf _ he => degreeP hg hm.bounds hf he) (Ideal.Quotient.mkₐ K I)
    (fun _ _ => Ideal.Quotient.eq_zero_iff_mem)

/-- The three possible shifts of the free pencil basis have
multiplicities 1, D−g−1 and g. In particular the negative Laurent
coefficients left by shift two are indexed by a set of size g. -/
lemma tableMultiplicities (hm : M.Valid d a) {T : M.Table}
    (h : M.tables T (((d.size : ℝ)+2)^a)) :
    let count := fun n => (Finset.univ.filter fun j => T.degree j = n).card
    count 0 = 1 ∧ count 1 = M.D-M.g-1 ∧ count 2 = M.g := by
  intro count
  have hc (n : ℕ) : count n = ∑ j, if T.degree j = n then 1 else 0 := by
    simp [count]
  have he (m : ℕ) : ∑ j, (m+1-T.degree j) =
      (m+1)*count 0 + m*count 1 + (m-1)*count 2 := by
    simp only [hc,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hj := (h.2.1 j).1
    interval_cases T.degree j <;> simp
  have h₀ := tableSeriesCount hm h 0
  have h₁ := tableSeriesCount hm h 1
  have h₂ := tableSeriesCount hm h 2
  rw [he] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have := hm.genus
  unfold Model.D
  omega


/-- On the full cone every cube of a variable belongs to the pencil
ideal, since a degree-three basis vector must have a pencil factor. -/
lemma pencilCubes (hm : M.Valid d a) {T : M.Table}
    {h : M.tables T (((d.size : ℝ)+2)^a)} [Fact p.Prime] (hg : Good h p) (j : M.Index) :
    classP M p (X j) ^ 3 ∈ Ideal.span {projectP M p 0,projectP M p 1} := by
  let J : Ideal (RingP M p) := Ideal.span {projectP M p 0,projectP M p 1}
  have he (i : Fin 2) : classP M p (MvPolynomial.map (Int.castRingHom (ZMod p))
      (pencilForm M i)) = projectP M p (i.castLE (by decide)) := by
    simp only [pencilForm, projectP, Model.project, map_sum, map_mul, map_X, map_intCast]
  rw [← map_pow,← (basisP hg).linearCombination_repr (classP M p (X j ^ 3))]
  apply Submodule.sum_mem
  intro v hv
  have hd : degree T v = 3 := degreeP hg hm.bounds
    (by simpa using (isHomogeneous_X (R := ZMod p) j).pow 3) (Finsupp.mem_support_iff.mp hv)
  have ht := (h.2.1 v.2.2).1
  unfold degree at hd
  apply Submodule.smul_of_tower_mem
  simp only [basisP_apply,standardP,standardPolyP,map_mul,map_pow,he]
  change (projectP M p 0 ^ v.1 * projectP M p 1 ^ v.2.1) * _ ∈ J
  apply Ideal.mul_mem_right
  by_cases hz : v.1 = 0
  · exact J.mul_mem_left _ (J.pow_mem_of_mem (Ideal.subset_span (by simp)) _ (by omega))
  exact J.mul_mem_right _ (J.pow_mem_of_mem (Ideal.subset_span (by simp)) _ (by omega))

/-- The pencil opens cover the punctured geometric full cone, over
any extension of the prime field. -/
lemma fullPencilCover (hm : M.Valid d a) {T : M.Table}
    {h : M.tables T (((d.size : ℝ)+2)^a)} [Fact p.Prime] (hg : Good h p)
    {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : Ideal (MvPolynomial M.Index K)) (hq : Q.IsPrime)
    (hQ : Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p) ≤ Q)
    (haway : ∃ j, X j ∉ Q) :
    M.project X 0 ∉ Q ∨ M.project X 1 ∉ Q := by
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  let φ := Ideal.Quotient.lift (idealP M p) ((Ideal.Quotient.mk Q).comp ι)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hQ (Ideal.mem_map_of_mem _ hx)))
  have hφ (j : M.Index) : φ (classP M p (X j)) = Ideal.Quotient.mk Q (X j) := by
    change Ideal.Quotient.mk Q (ι (X j)) = _
    rw [show ι (X j) = X j from map_X _ _]
  have he (i) : φ (projectP M p i) = Ideal.Quotient.mk Q (M.project X i) := by
    simp only [projectP,Model.project,map_sum,map_mul,map_intCast,hφ]
  by_contra! hh
  obtain ⟨j,hj⟩ := haway
  obtain ⟨x,y,e⟩ := Ideal.mem_span_pair.mp (pencilCubes hm hg j)
  apply hj
  apply hq.mem_of_pow_mem 3
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_pow,← hφ,← map_pow,← e,map_add,map_mul,map_mul,he,he,
    Ideal.Quotient.eq_zero_iff_mem.mpr hh.1,Ideal.Quotient.eq_zero_iff_mem.mpr hh.2]
  simp


/-- The corresponding cover on the projected cone after extension
of the prime field, by contraction to the original pencil test. -/
lemma projectedPencilCover [Fact p.Prime] (hr : Reduction M p)
    {K : Type} [Field K] [Algebra (ZMod p) K]
    (Q : Ideal (Ambient K)) (hq : Q.IsPrime) (hQ : ideal M K ≤ Q)
    (haway : ∃ i, X i ∉ Q) : X 0 ∉ Q ∨ X 1 ∉ Q := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have h : ideal M (ZMod p) ≤ Ideal.comap ι Q := by
    rw [← Ideal.map_le_iff_le_comap]
    simpa only [pow_one] using (fibreIdeal (k := ZMod p) (K := K) M 1).le.trans
      (by rw [pow_one]; exact hQ)
  have ha : ∃ i, X i ∉ Ideal.comap ι Q := by simpa [ι,Ideal.mem_comap] using haway
  simpa [ι,Ideal.mem_comap] using hr.pencil _ (hq.comap ι) h ha


section GeometricPencil

variable [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K]

/-- The ideal of the full cone after extending the prime field. -/
abbrev fibreConeIdeal (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] :=
  Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (idealP M p)

/-- The ring in which we compare the projected and full series. -/
abbrev fibreCone (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] := MvPolynomial M.Index K ⧸ fibreConeIdeal M p K

/-- Full homogeneous coordinates on the geometric fibre. -/
abbrev fibreClass (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] := Ideal.Quotient.mkₐ K (fibreConeIdeal M p K)

/-- The map from four forms into the full cone on the same fibre. -/
def fibreProjection (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] : Ambient K →ₐ[K] fibreCone M p K :=
  (fibreClass M p K).comp (aeval (M.project X))

/-- Use the same standard polynomials at all degrees and over all extensions. -/
def fibreStandard (T : M.Table) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] (v : M.StdIndex) : fibreCone M p K :=
  fibreClass M p K (MvPolynomial.map (algebraMap (ZMod p) K) (standardPolyP T p v))

variable {T : M.Table} {h : M.tables T (((d.size : ℝ)+2)^a)}

/-- §3.5, pp. 15–16. Project a finite relation along every linear functional
on the extension, so that the same coordinates vanish over the prime field. -/
lemma fibreIndependent (hg : Good h p) : LinearIndependent K (fibreStandard T p K) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  let f := ∑ j ∈ s, C (c j) * ι (standardPolyP T p j)
  have hf : fibreClass M p K f = 0 := by
    simpa only [f,ι,← smul_eq_C_mul,map_sum,map_smul,fibreStandard] using hc
  apply (Module.Free.chooseBasis (ZMod p) K).eval_injective
  rw [map_zero]
  apply LinearMap.ext
  intro L
  have he := (fibrePart_mem_iff (idealP M p) f).mp (Ideal.Quotient.eq_zero_iff_mem.mp hf) L
  have eq : fibrePart L f = ∑ j ∈ s, L (c j) • standardPolyP T p j := by
    unfold f
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hC : fibrePart L (C (c j) : MvPolynomial M.Index K) = C (L (c j)) := by
      ext e
      change L ((C (c j)).coeff e) = _
      simp only [coeff_C]
      split <;> simp
    unfold ι
    rw [mul_comm,fibrePart_mul,hC,mul_comm,smul_eq_C_mul]
  have hz : classP M p (fibrePart L f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  rw [eq,map_sum] at hz
  simp only [map_smul] at hz
  exact linearIndependent_iff'.mp (independentP hg) s (fun j => L (c j)) hz i hi

/-- Transport a prime-field expansion of each coefficient-one monomial.
This works degree by degree, including degree zero. -/
lemma fibreDegreeSpan (hm : M.Valid d a) (hg : Good h p) (m : ℕ) :
    (homogeneousSubmodule M.Index K m).map (fibreClass M p K).toLinearMap =
      Submodule.span K (fibreStandard T p K '' {v | degree T v = m}) := by
  classical
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  let U := Submodule.span K (fibreStandard T p K '' {v | degree T v = m})
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f,hf,rfl⟩
    change fibreClass M p K f ∈ U
    rw [f.as_sum,map_sum]
    apply Submodule.sum_mem
    intro e he
    let g := monomial e (1 : ZMod p)
    have hd : g.IsHomogeneous m := isWeightedHomogeneous_monomial 1 e 1
      ((mem_homogeneousSubmodule _ _).mp hf (mem_support_iff.mp he))
    let c := (basisP hg).repr (classP M p g)
    let q := ∑ j ∈ c.support, C (c j) * standardPolyP T p j
    have hq : g-q ∈ idealP M p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change classP M p _ = 0
      simp only [q,map_sub,map_sum,← smul_eq_C_mul,map_smul,sub_eq_zero]
      simpa only [Finsupp.linearCombination_apply,Finsupp.sum,basisP_apply,standardP] using
        ((basisP hg).linearCombination_repr (classP M p g)).symm
    have hz : fibreClass M p K (ι (g-q)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hq)
    rw [map_sub,map_sub,sub_eq_zero] at hz
    rw [show monomial e (f.coeff e) = f.coeff e • ι g by
      simp [ι,g,smul_monomial],map_smul,hz]
    apply U.smul_mem
    unfold ι q
    rw [map_sum,map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_mul,map_C,← smul_eq_C_mul,map_smul]
    exact U.smul_mem _ (Submodule.subset_span
      ⟨j,degreeP hg hm.bounds hd (Finsupp.mem_support_iff.mp hj),rfl⟩)
  rintro _ ⟨v,hv,rfl⟩
  change degree T v = m at hv
  subst m
  have hd : (standardPolyP T p v).IsHomogeneous (degree T v) := by
    intro e he
    exact standardHomogeneous h v (Finsupp.mem_support_iff.mp
      ((RedVec.eq (standardRed hg.1 v)).2 (Finsupp.mem_support_iff.mpr he)))
  exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hd.map (algebraMap (ZMod p) K)),rfl⟩

/-- Full basis with its prescribed representatives, over any field extension. -/
def geometricPencilBasis (hm : M.Valid d a) (hg : Good h p) :
    Module.Basis M.StdIndex K (fibreCone M p K) := by
  refine Module.Basis.mk (fibreIndependent K hg) ?_
  intro z _
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (fibreConeIdeal M p K) z
  rw [← sum_homogeneousComponent f,map_sum]
  apply Submodule.sum_mem
  intro m _
  apply Submodule.span_mono (Set.image_subset_range (fibreStandard T p K) {v | degree T v = m})
  rw [← fibreDegreeSpan K hm hg]
  exact ⟨_,homogeneousComponent_mem m f,rfl⟩

/-- Multiplication by any pencil monomial shifts both exponents. -/
lemma fibreShift (T : M.Table) (v : M.StdIndex) (b c : ℕ) :
    fibreProjection M p K (X 0 ^ b * X 1 ^ c) * fibreStandard T p K v =
      fibreStandard T p K (b+v.1,c+v.2.1,v.2.2) := by
  have he (i : Fin 2) :
      MvPolynomial.map (algebraMap (ZMod p) K)
        (MvPolynomial.map (Int.castRingHom (ZMod p)) (pencilForm M i)) =
          M.project X (i.castLE (by decide)) := by
    simp only [pencilForm,Model.project,map_sum,map_mul,map_X,map_intCast]
  simp only [fibreProjection,AlgHom.comp_apply,fibreStandard,standardPolyP,map_mul,
    map_pow,pow_add,he,aeval_X]
  rw [← mul_assoc,mul_mul_mul_comm]
  rfl

/-- The chosen basis evaluates to the same monomial times the reduced lift. -/
lemma geometricPencilBasis_apply (hm : M.Valid d a) (hg : Good h p) (v : M.StdIndex) :
    geometricPencilBasis K hm hg v = fibreStandard T p K v :=
  Module.Basis.mk_apply _ _ _

/-- The given inverse identities remain homogeneous identities in the full
geometric ring. One exponent works at every coordinate and for every variable. -/
lemma fibreInverse (hr : Reduction M p) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4, ∀ j : M.Index, ∃ f : Ambient K,
      f.IsHomogeneous (n+1) ∧ fibreProjection M p K f =
        fibreProjection M p K (X i) ^ n * fibreClass M p K (X j) := by
  let ι := MvPolynomial.map (σ := M.Index) (algebraMap (ZMod p) K)
  let τ := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  let ψ := Ideal.Quotient.lift (idealP M p) ((fibreClass M p K).toRingHom.comp ι)
    (fun _ hf => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hf))
  have hj (j : M.Index) : ψ (classP M p (X j)) = fibreClass M p K (X j) := by
    change fibreClass M p K (ι (X j)) = _
    rw [show ι (X j) = X j from map_X _ _]
  have hi (i) : ψ (projectP M p i) = fibreProjection M p K (X i) := by
    simp only [projectP,Model.project,fibreProjection,AlgHom.comp_apply,aeval_X,
      map_sum,map_mul,map_intCast,hj]
  have hf (f : Ambient (ZMod p)) :
      ψ (aeval (projectP M p) f) = fibreProjection M p K (τ f) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
      simp only [map_intCast]
    | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
    | mul_X f i hf => rw [map_mul,map_mul,map_mul,map_mul,hf,aeval_X,hi,map_X]
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  obtain ⟨m,f,hd,he⟩ := hr.inverse i j
  filter_upwards [eventually_ge_atTop m] with n hn
  refine ⟨X i^(n-m)*τ f,?_,?_⟩
  · simpa only [one_mul,add_assoc,← add_assoc,Nat.sub_add_cancel hn] using
      ((isHomogeneous_X K i).pow (n-m)).mul (hd.map (algebraMap (ZMod p) K))
  rw [map_mul,map_pow,← hf,he,map_mul,map_pow,hi,hj,← mul_assoc,← pow_add,Nat.sub_add_cancel hn]

/-- Scaling a homogeneous form in any algebra scales its value by the
power of the same degree. This also handles a vanishing chart coordinate. -/
lemma scaleHomogeneous {J R B : Type} [Fintype J] [CommRing R] [CommRing B] [Algebra R B]
    (x : J → B) (u : B) {f : MvPolynomial J R} {m : ℕ} (hf : f.IsHomogeneous m) :
    aeval (fun j => u*x j) f = u^m * aeval x f := by
  rw [f.as_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : ∑ j, e j = m := by
    simpa [Finsupp.weight_eq_sum] using hf (mem_support_iff.mp he)
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul,map_prod,map_pow,aeval_X,aeval_C,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,hd]
  ring

/-- §3.5, p. 15. Substitution into each degree-at-most-two table lift
clears both denominators by a common power, without cancellation in the cone. -/
lemma clearFibreTable (hr : Reduction M p) (hg : Good h p) :
    ∃ b : ℕ, ∀ i : Fin 4, ∀ l : Fin M.D, ∃ g : Ambient K,
      g.IsHomogeneous (b+T.degree l) ∧ fibreProjection M p K g =
        fibreProjection M p K (X i)^b * fibreStandard T p K (0,0,l) := by
  obtain ⟨n,hn⟩ := (fibreInverse K hr).exists
  refine ⟨n*2,fun i l => ?_⟩
  choose F hF he using hn i
  let f := MvPolynomial.map (algebraMap (ZMod p) K) (standardPolyP T p (0,0,l))
  have hd : f.IsHomogeneous (T.degree l) := by
    have hd' : (standardPolyP T p (0,0,l)).IsHomogeneous (degree T (0,0,l)) := by
      intro e h'
      exact standardHomogeneous h _ (Finsupp.mem_support_iff.mp
        ((RedVec.eq (standardRed hg.1 _)).2 (Finsupp.mem_support_iff.mpr h')))
    simpa only [degree,zero_add] using hd'.map (algebraMap (ZMod p) K)
  let φ := fibreProjection M p K
  have hu : φ.comp (aeval F) = aeval (fun j => φ (X i)^n * fibreClass M p K (X j)) := by
    ext j
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact he j
  have ht : n*T.degree l ≤ n*2 := Nat.mul_le_mul_left n (h.2.1 l).1
  refine ⟨X i^(n*2-n*T.degree l) * aeval F f,?_,?_⟩
  · simpa only [one_mul,add_mul,← add_assoc,Nat.sub_add_cancel ht] using
      ((isHomogeneous_X K i).pow (n*2-n*T.degree l)).mul (hd.aeval F hF)
  change φ _ = φ (X i) ^ (n*2) * fibreClass M p K f
  rw [map_mul,map_pow,← AlgHom.comp_apply,hu,scaleHomogeneous _ _ hd,← pow_mul,
    ← mul_assoc,← pow_add,Nat.sub_add_cancel ht]
  exact congrArg (_ * ·) (DFunLike.congr_fun (aeval_unique (fibreClass M p K)).symm f)

/-- §3.5–4, pp. 15–16. The projected series has exactly the same image
as the full series in large degrees. The threshold precedes the choice of N. -/
lemma projectedTail (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p) :
    ∀ᶠ m : ℕ in atTop,
      (homogeneousSubmodule (Fin 4) K m).map (fibreProjection M p K).toLinearMap =
        (homogeneousSubmodule M.Index K m).map (fibreClass M p K).toLinearMap := by
  obtain ⟨b,hb⟩ := clearFibreTable K hr hg
  filter_upwards [eventually_ge_atTop (b+b+2)] with m hm'
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    have hY (i : Fin 4) : (M.project (X : M.Index → MvPolynomial M.Index K) i).IsHomogeneous 1 := by
      apply IsHomogeneous.sum
      intro j _
      simpa using (isHomogeneous_C M.Index (M.proj i j : K)).mul (isHomogeneous_X _ j)
    have hd := ((mem_homogeneousSubmodule _ _).mp hf).aeval _ hY
    rw [one_mul] at hd
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hd,rfl⟩
  rw [fibreDegreeSpan K hm hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u,v,l⟩,hd,rfl⟩
  change u+v+T.degree l = m at hd
  have ht := (h.2.1 l).1
  have aux (i : Fin 4) (r s : ℕ) (he : X 0 ^ r * X 1 ^ s * X i ^ b =
      (X 0 ^ u * X 1 ^ v : Ambient K)) (hle : r+s+b = u+v) :
      ∃ g : Ambient K, g ∈ homogeneousSubmodule (Fin 4) K m ∧
        fibreProjection M p K g = fibreStandard T p K (u,v,l) := by
    obtain ⟨g,hg',eg⟩ := hb i l
    refine ⟨X 0^r * X 1^s * g,(mem_homogeneousSubmodule _ _).mpr ?_,?_⟩
    · simpa only [one_mul,← add_assoc,hle,hd] using
        (((isHomogeneous_X K (0 : Fin 4)).pow r).mul ((isHomogeneous_X K 1).pow s)).mul hg'
    rw [map_mul,eg,← mul_assoc,← map_pow,← map_mul,he,fibreShift]
    simp
  by_cases hu : b ≤ u
  · exact aux 0 (u-b) v (by rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hu]) (by omega)
  exact aux 1 u (v-b) (by rw [mul_assoc,← pow_add,Nat.sub_add_cancel (show b ≤ v by omega)]) (by omega)

/-- Hilbert polynomial of the projected image on the very same tail. -/
lemma projectedHilbert (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p) :
    ∀ᶠ m : ℕ in atTop,
      (Module.finrank K ((homogeneousSubmodule (Fin 4) K m).map
        (fibreProjection M p K).toLinearMap) : ℤ) = (M.D : ℤ)*m + 1 - M.g := by
  filter_upwards [projectedTail K hm hg hr,eventually_gt_atTop 0] with m he hm'
  rw [he,reducedHilbert hm h hg,ite_eq_right hm'.ne',Model.D]
  have hg' := hm.genus
  simp only [Nat.cast_mul,Nat.cast_sub (show 1 ≤ 6*m by omega),Nat.cast_sub (show 1 ≤ M.g by omega)]
  push_cast
  ring

end GeometricPencil

end HilbertComparison

section PencilOverlap

variable {K ι : Type} [Field K]

/-- Coefficients on the overlap of the two pencil opens, with
the first index the Laurent exponent in the first trivialization. -/
abbrev LaurentColumns (ι K : Type) [Field K] := (ℤ × ι) →₀ K

/-- On the overlap, the two polynomial lattices for the given shifts
have exponents ≥ 0 and ≤ t−degree respectively in each column. -/
def pencilLattices (T : M.Table) (K : Type) [Field K] (t : ℕ) :
    Submodule K (LaurentColumns (Fin M.D) K) :=
  Submodule.span K {x | ∃ (m : ℤ) (i : Fin M.D) (c : K), (0 ≤ m ∨ m ≤ (t : ℤ) - T.degree i) ∧
    x = Finsupp.single (m,i) c}

/-- For any positive twist the two polynomial lattices span all
Laurent columns, since the largest shift is two. -/
lemma pencilLattices_top {T : M.Table} {P : ℝ} (h : M.tables T P)
    (K : Type) [Field K] {t : ℕ} (ht : 1 ≤ t) : pencilLattices T K t = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | single a c =>
    obtain ⟨m,i⟩ := a
    have := (h.2.1 i).1
    exact Submodule.subset_span ⟨m,i,c,by omega,rfl⟩

/-- The only coefficients missing from the two lattices for t=0
are those of exponent −1 at shift two. -/
lemma pencilOverlapRank (hm : M.Valid d a) {T : M.Table}
    (h : M.tables T (((d.size : ℝ)+2)^a)) (K : Type) [Field K] :
    Module.finrank K (LaurentColumns (Fin M.D) K ⧸ pencilLattices T K 0) = M.g := by
  classical
  let I := {i // T.degree i = 2}
  let f : LaurentColumns (Fin M.D) K →ₗ[K] (I → K) :=
    LinearMap.pi fun i => Finsupp.lapply (-1,i.val)
  have hs : Function.Surjective f := by
    intro y
    refine ⟨∑ i : I, Finsupp.single (-1,i.val) (y i),?_⟩
    funext i
    change (∑ j : I, Finsupp.single (-1,j.val) (y j)) (-1,i.val) = _
    rw [Finsupp.finsetSum_apply,Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext (congrArg Prod.snd h.symm)))
    simp
  have he : pencilLattices T K 0 = LinearMap.ker f := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨m,i,c,hmi,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext j
      change Finsupp.single (m,i) c (-1,j.val) = 0
      apply Finsupp.single_eq_of_ne
      rintro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      have := j.property
      omega
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    rw [← Finsupp.sum_single x]
    apply Submodule.sum_mem
    rintro ⟨m,i⟩ hi
    apply Submodule.subset_span
    refine ⟨m,i,_,?_,rfl⟩
    have := (h.2.1 i).1
    by_contra! hn
    have hi' : T.degree i = 2 := by omega
    have hm' : m = -1 := by omega
    subst m
    exact Finsupp.mem_support_iff.mp hi (congrFun hz ⟨i,hi'⟩)
  rw [he,(LinearMap.quotKerEquivOfSurjective f hs).finrank_eq,Module.finrank_pi,
    Fintype.card_subtype]
  exact (tableMultiplicities hm h).2.2

/-- Pair by the coefficient of t⁻¹ in the product with a Laurent
row, the residue in the first parameter coordinate. -/
def overlapResidue (r : LaurentColumns ι K) : Module.Dual K (LaurentColumns ι K) :=
  Finsupp.lsum K fun i => LinearMap.toSpanSingleton K K (r (-i.1-1,i.2))

/-- On a basis column the residue reads the opposite exponent
shifted by the differential. -/
lemma overlapResidue_single (r : LaurentColumns ι K) (m : ℤ) (i : ι) (c : K) :
    overlapResidue r (Finsupp.single (m,i) c) = c * r (-m-1,i) := by
  rw [overlapResidue,Finsupp.lsum_single,LinearMap.toSpanSingleton_apply,smul_eq_mul]

/-- The Laurent part of two-chart duality. If the sum of the two
lattices contains both tails, every functional on the overlap
quotient has a unique Laurent row. This works in positive characteristic
and permits arbitrary transition matrices between the bases. -/
lemma overlapDuality [Fintype ι] (N : Submodule K (LaurentColumns ι K))
    (b : ℤ) (h : ∀ (m : ℤ) (i : ι), m ≤ b ∨ 0 ≤ m →
      Finsupp.single (m,i) (1 : K) ∈ N)
    (L : Module.Dual K (LaurentColumns ι K ⧸ N)) :
    ∃! r : LaurentColumns ι K, (∀ x ∈ N, overlapResidue r x = 0) ∧
      ∀ x, L (N.mkQ x) = overlapResidue r x := by
  classical
  let v := fun a : ℤ × ι => L (N.mkQ (Finsupp.single (-a.1-1,a.2) 1))
  let S := (Finset.Icc (0 : ℤ) (-b)) ×ˢ (Finset.univ : Finset ι)
  have hv (a : ℤ × ι) (ha : v a ≠ 0) : a ∈ S := by
    rw [Finset.mem_product,Finset.mem_Icc]
    refine ⟨?_,Finset.mem_univ _⟩
    by_contra hn
    apply ha
    have he := (Submodule.Quotient.mk_eq_zero N).mpr (h (-a.1-1) a.2 (by omega))
    simp only [v,Submodule.mkQ_apply,he,map_zero]
  let r := Finsupp.onFinset S v hv
  have he (x) : L (N.mkQ x) = overlapResidue r x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | single a c =>
      obtain ⟨m,i⟩ := a
      rw [overlapResidue_single]
      have hr : r (-m-1,i) = L (N.mkQ (Finsupp.single (m,i) 1)) := by
        change L (N.mkQ (Finsupp.single (-(-m-1)-1,i) 1)) = _
        rw [show -(-m-1)-1 = m by omega]
      rw [hr,show Finsupp.single (m,i) c = c • Finsupp.single (m,i) (1 : K) by
        simp [Finsupp.smul_single],map_smul,map_smul,smul_eq_mul]
  refine ⟨r,⟨fun x hx => ?_,he⟩,?_⟩
  · rw [← he,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]
  rintro s ⟨_,hs⟩
  ext ⟨m,i⟩
  have eq := hs (Finsupp.single (-m-1,i) 1)
  rw [he,overlapResidue_single,overlapResidue_single,show -(-m-1)-1 = m by omega,
    one_mul,one_mul] at eq
  exact eq.symm

/-- Annihilating the nonnegative polynomial columns is equivalent
to regularity of the differential row in the first coordinate. -/
lemma overlapRegular_iff (r : LaurentColumns ι K) :
    (∀ (m : ℤ) (i : ι), 0 ≤ m → overlapResidue r (Finsupp.single (m,i) 1) = 0) ↔
    ∀ (m : ℤ) (i : ι), m < 0 → r (m,i) = 0 := by
  simp only [overlapResidue_single,one_mul]
  constructor
  · intro h m i hm
    simpa only [show -(-m-1)-1 = m by omega] using h (-m-1) i (by omega)
  exact fun h m i hm => h _ _ (by omega)


/-- An annihilating row descends to the quotient and is recovered
by pullback along the quotient map. -/
lemma residueDescends_iff (N : Submodule K (LaurentColumns ι K))
    (r : LaurentColumns ι K) : (∀ x ∈ N, overlapResidue r x = 0) ↔
    ∃! L : Module.Dual K (LaurentColumns ι K ⧸ N), ∀ x, L (N.mkQ x) = overlapResidue r x := by
  constructor
  · intro h
    refine ⟨N.liftQ (overlapResidue r) (fun x hx => h x hx),fun _ => rfl,?_⟩
    intro L hL
    apply LinearMap.ext
    intro z
    obtain ⟨x,rfl⟩ := N.mkQ_surjective z
    exact hL x
  rintro ⟨L,hL,_⟩ x hx
  rw [← hL,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero N).mpr hx,map_zero]

/-- At positive hyperplane degree the rank and the degree (including
torsion) are determined by two consecutive large twists. -/
lemma quotientCoefficients (hm : M.Valid d a) (u : ℕ → ℕ)
    {r s : ℕ} {e f : ℤ}
    (h : ∀ᶠ t : ℕ in atTop, (u t : ℤ) = (r : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + e)
    (h' : ∀ᶠ t : ℕ in atTop, (u t : ℤ) = (s : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + f) :
    r = s ∧ e = f := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.and h')
  have he := (hn n le_rfl).1.symm.trans (hn n le_rfl).2
  have he' := (hn (n+1) (Nat.le_succ n)).1.symm.trans (hn (n+1) (Nat.le_succ n)).2
  push_cast at he'
  have hd : (M.D : ℤ) ≠ 0 := by
    have := hm.genus
    unfold Model.D
    omega
  have hrs : (r : ℤ) = s := by
    apply mul_right_cancel₀ hd
    linear_combination he' - he
  have hs : r = s := by exact_mod_cast hrs
  subst s
  exact ⟨rfl,add_left_cancel he⟩

/-- Compare the existential graded bound with testing every
rank-degree pair supplied by a quotient polynomial. Rank zero is
retained in the existence clause. -/
lemma gradedSlope_iff (hm : M.Valid d a) (p : ℕ) (K : Type) [Field K] :
    SlopeBound M p K ↔
    ∀ N : Submodule (Ambient K) (Vector5 K), QuotientKernel M p K N →
      (∃ r : ℕ, r ≤ 2 ∧ ∃ e : ℤ, ∀ᶠ t : ℕ in atTop,
        (quotientDimension M p K N t : ℤ) = (r : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + e) ∧
      ∀ r : ℕ, 0 < r → ∀ e : ℤ, (∀ᶠ t : ℕ in atTop,
        (quotientDimension M p K N t : ℤ) = (r : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + e) →
        (r : ℤ) * ((p : ℤ)-1) * ((M.g : ℤ)-1) ≤ e := by
  constructor
  · intro h N hN
    obtain ⟨r,hr,e,he,hle⟩ := h N hN
    refine ⟨⟨r,hr,e,he⟩,?_⟩
    intro s hs f hf
    obtain ⟨rfl,rfl⟩ := quotientCoefficients hm _ he hf
    exact hle hs
  intro h N hN
  obtain ⟨⟨r,hr,e,he⟩,hle⟩ := h N hN
  exact ⟨r,hr,e,he,fun hpos => hle r hpos e he⟩


section Adjunction

variable (A B V : Type) [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup V] [Module A V] [Module B V] [IsScalarTower A B V]

/-- B-linearity for the action on the polynomial dual by
precomposition with multiplication in B. -/
def balancedRows : Submodule A (V →ₗ[A] Module.Dual A B) where
  carrier := {f | ∀ b v c, f (b • v) c = f v (b*c)}
  zero_mem' := by intros b v c; rfl
  add_mem' := by
    intro f g hf hg b v c
    simp only [LinearMap.add_apply,hf b v c,hg b v c]
  smul_mem' := by
    intro a f hf b v c
    simp only [LinearMap.smul_apply,hf b v c]

/-- The affine adjunction for the pencil. Evaluation at one has
explicit inverse h ↦ (v ↦ (b ↦ h(bv))), including at ramified points. -/
def pencilAdjunction : balancedRows A B V ≃ₗ[A] Module.Dual A V where
  toFun f := (LinearMap.applyₗ (R := A) (M := B) (M₂ := A) 1).comp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun h := ⟨{
    toFun := fun v => {
      toFun := fun b => h (b • v)
      map_add' := fun b c => by rw [add_smul,map_add]
      map_smul' := fun a b => by simp only [smul_assoc,map_smul,RingHom.id_apply] }
    map_add' := fun v w => by ext b; simp [smul_add]
    map_smul' := fun a v => by ext b; simp [smul_comm b a] },
    fun b v c => by change h (c • b • v) = h ((b*c) • v); rw [← mul_smul,mul_comm]⟩
  left_inv f := by
    apply Subtype.ext
    ext v b
    change f.val (b • v) 1 = f.val v b
    rw [f.property b v 1,mul_one]
  right_inv h := by
    ext v
    change h ((1 : B) • v) = h v
    rw [one_smul]

end Adjunction

end PencilOverlap

section WeightedPieces

variable {K : Type} [Field K] {j t n : ℕ}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ordinary powers defining the layers are homogeneous. -/
lemma layerHomogeneous (M : Model) (K : Type) [Field K] (j : ℕ) :
    (ideal M K ^ j).IsHomogeneous (homogeneousSubmodule (Fin 4) K) := by
  induction j with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact fun _ _ _ => trivial
  | succ j ih =>
    rw [pow_succ]
    apply ih.mul
    apply Ideal.homogeneous_span
    rintro _ ⟨f,hf,rfl⟩
    obtain ⟨m,hm⟩ := hf.1
    exact ⟨m,(mem_homogeneousSubmodule _ _).mpr (hm.map _)⟩

/-- The five-slot projection uses a separate zero branch below weight p. -/
def weightPart (p t : ℕ) : Vector5 K →ₗ[K] Vector5 K where
  toFun x i := match i with
    | none => homogeneousComponent t (x none)
    | some i => if p ≤ t then homogeneousComponent (t-p) (x (some i)) else 0
  map_add' x y := by
    funext i
    cases i <;> by_cases h : p ≤ t <;> simp [h]
  map_smul' c x := by
    funext i
    cases i <;> by_cases h : p ≤ t <;> simp [h]

/-- Each projected coefficient vector has exactly the prescribed weight. -/
lemma weightPart_degree (p t : ℕ) (x : Vector5 K) : weight p K t (weightPart p t x) := by
  refine ⟨homogeneousComponent_isHomogeneous _ _,fun i => ?_⟩
  by_cases h : p ≤ t
  · exact Or.inr ⟨h,by simpa [weightPart,h] using
      homogeneousComponent_isHomogeneous (t-p) (x (some i))⟩
  exact Or.inl (by simp [weightPart,h])

/-- Orthogonality of the projections, including a homogeneous vector of
weight below p, whose four derivative entries must already vanish. -/
lemma weightPart_of_weight {x : Vector5 K} (hx : weight p K n x) (t : ℕ) :
    weightPart p t x = if t = n then x else 0 := by
  funext i
  cases i with
  | none =>
    simpa only [weightPart,LinearMap.coe_mk,AddHom.coe_mk,ite_apply,Pi.zero_apply] using
      (homogeneousComponent_of_mem (m := t) ((mem_homogeneousSubmodule _ _).mpr hx.1))
  | some i =>
    rcases hx.2 i with hi | ⟨hp,hi⟩
    · simp [weightPart,ite_apply,hi]
    by_cases h : p ≤ t
    · simp only [weightPart,LinearMap.coe_mk,AddHom.coe_mk,ite_apply,Pi.zero_apply,
        ite_eq_left h,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hi),
        show (t-p = n-p) = (t = n) from propext (by omega)]
    simp [weightPart,h,show t ≠ n by omega]

/-- Polynomial multipliers shift a homogeneous numerator by their degree. -/
lemma weight_smul_form {x : Vector5 K} {f : Ambient K}
    (hx : weight p K n x) (hf : f.IsHomogeneous t) : weight p K (t+n) (f • x) := by
  refine ⟨hf.mul hx.1,fun i => ?_⟩
  rcases hx.2 i with hi | ⟨hp,hi⟩
  · exact Or.inl (by simp [hi])
  refine Or.inr ⟨by omega,?_⟩
  rw [show t+n-p = t+(n-p) by omega]
  exact hf.mul hi

/-- Projecting a multiple of a homogeneous generator extracts exactly
the complementary component of the multiplier. -/
lemma weightPart_smul {x : Vector5 K} (hx : weight p K n x) (t : ℕ) (f : Ambient K) :
    weightPart p t (f • x) =
      if n ≤ t then homogeneousComponent (t-n) f • x else 0 := by
  rw [← sum_homogeneousComponent f,Finset.sum_smul,map_sum]
  by_cases h : n ≤ t
  · rw [ite_eq_left h,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [weightPart_of_weight (weight_smul_form hx (homogeneousComponent_isHomogeneous m f)),
      homogeneousComponent_of_mem (homogeneousComponent_mem m f)]
    split <;> split <;> first | rfl | exact (zero_smul _ _).symm | omega
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [weightPart_of_weight (weight_smul_form hx (homogeneousComponent_isHomogeneous m f)),
    ite_eq_right (by omega)]

/-- Projection leaves any submodule generated in homogeneous weights invariant. -/
lemma weightPart_mem_span {S : Set (Vector5 K)} (hs : ∀ x ∈ S, ∃ n, weight p K n x)
    {x} (hx : x ∈ Submodule.span (Ambient K) S) (t : ℕ) :
    weightPart p t x ∈ Submodule.span (Ambient K) S := by
  let U := Submodule.span (Ambient K) S
  suffices ∀ f : Ambient K, weightPart p t (f • x) ∈ U by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,hn⟩ := hs x hx
    intro f
    rw [weightPart_smul hn]
    split
    · exact U.smul_mem _ (Submodule.subset_span hx)
    exact U.zero_mem
  | zero => simp
  | add x y _ _ hx hy =>
    intro f
    rw [smul_add,map_add]
    exact U.add_mem (hx f) (hy f)
  | smul a x _ ih => intro f; rw [← mul_smul]; exact ih _

/-- Homogeneity in the frozen kernel definition implies componentwise membership. -/
lemma kernelPart {N : Submodule (Ambient K) (Vector5 K)} (hN : QuotientKernel M p K N)
    {x} (hx : x ∈ N) (t : ℕ) : weightPart p t x ∈ N := by
  rw [hN.2.2] at hx ⊢
  exact weightPart_mem_span (fun _ hy => hy.2) hx t

/-- Taking the radial coefficient commutes with taking weighted components. -/
lemma radialPart (p t : ℕ) (x : Vector5 K) :
    radial p K (weightPart p t x) = homogeneousComponent t (radial p K x) := by
  unfold radial
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := x (some i)
  change X i ^ p * (if p ≤ t then homogeneousComponent (t-p) f else 0) =
    homogeneousComponent t (X i ^ p * f)
  have hp : (X i ^ p : Ambient K).IsHomogeneous p := by simpa using (isHomogeneous_X K i).pow p
  rw [← sum_homogeneousComponent f,Finset.mul_sum,map_sum]
  by_cases h : p ≤ t
  · rw [ite_eq_left h,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem m f),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (hp.mul (homogeneousComponent_isHomogeneous m f)))]
    split <;> split <;> first | rfl | omega | exact mul_zero _
  rw [ite_eq_right h,mul_zero,map_sum]
  symm
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        (hp.mul (homogeneousComponent_isHomogeneous m f))),ite_eq_right (by omega)]

/-- The full radial preimage, before restricting the weight. -/
def radialModule (M : Model) (p : ℕ) (K : Type) [Field K] (j : ℕ) :
    Submodule (Ambient K) (Vector5 K) where
  carrier := radialKernel M p K j
  zero_mem' := by simp [radialKernel,radial]
  add_mem' := by
    intro x y hx hy
    change radial p K (x+y) ∈ ideal M K ^ j
    rw [show radial p K (x+y) = radial p K x + radial p K y by
      simp [radial,mul_add,Finset.sum_add_distrib]]
    exact Submodule.add_mem _ hx hy
  smul_mem' := by
    intro f x hx
    change radial p K (f • x) ∈ ideal M K ^ j
    rw [show radial p K (f • x) = f * radial p K x by
      simp only [radial,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _]
    exact Ideal.mul_mem_left _ _ hx

/-- Radial preimages are homogeneous on every ordinary layer. -/
lemma radialModule_part {x : Vector5 K} (hx : x ∈ radialModule M p K j) (t : ℕ) :
    weightPart p t x ∈ radialModule M p K j := by
  change radial p K (weightPart p t x) ∈ ideal M K ^ j
  rw [radialPart]
  exact homogeneousComponent_mem_of_mem (layerHomogeneous M K j) hx _

/-- Degree t vectors in a polynomial submodule. Fixed points of the
projection give the exact weight test even for nonhomogeneous submodules. -/
def weightSlice (p t : ℕ) (H : Submodule (Ambient K) (Vector5 K)) :
    Submodule K (Vector5 K) :=
  H.restrictScalars K ⊓ LinearMap.ker (weightPart p t - LinearMap.id)

/-- Both directions of the fixed-point description. -/
lemma mem_weightSlice (H : Submodule (Ambient K) (Vector5 K)) (x : Vector5 K) :
    x ∈ weightSlice p t H ↔ x ∈ H ∧ weight p K t x := by
  change (_ ∧ _ - x = (0 : Vector5 K)) ↔ _
  rw [sub_eq_zero]
  refine and_congr_right fun _ => ⟨fun he => ?_,fun hx => ?_⟩
  · rw [← he]; exact weightPart_degree _ _ _
  rw [weightPart_of_weight hx,ite_eq_left rfl]

/-- Homogeneous sums and differences stay in a fixed weight. -/
lemma weight_add_sub {v w : Vector5 K} (hv : weight p K n v) (hw : weight p K n w) :
    weight p K n (v+w) ∧ weight p K n (v-w) := by
  let U := weightSlice p n (⊤ : Submodule (Ambient K) (Vector5 K))
  have hv' : v ∈ U := (mem_weightSlice _ _).mpr ⟨trivial,hv⟩
  have hw' : w ∈ U := (mem_weightSlice _ _).mpr ⟨trivial,hw⟩
  exact ⟨((mem_weightSlice _ _).mp (U.add_mem hv' hw')).2,
    ((mem_weightSlice _ _).mp (U.sub_mem hv' hw')).2⟩

/-- Every source of the dimension test embeds into the product of five
finite monomial spaces. Below p the last four coordinates map to zero. -/
lemma weightSlice_finite (p t : ℕ) (H : Submodule (Ambient K) (Vector5 K)) :
    Module.Finite K (weightSlice p t H) := by
  let d : Option (Fin 4) → ℕ := fun i => if i = none then t else t-p
  let W (i) := homogeneousSubmodule (Fin 4) K (d i)
  have h (x : weightSlice p t H) (i) : x.val i ∈ W i := by
    have hx := ((mem_weightSlice H _).mp x.property).2
    cases i with
    | none => exact (mem_homogeneousSubmodule _ _).mpr hx.1
    | some i =>
      rcases hx.2 i with hi | ⟨_,hi⟩
      · rw [hi]; exact Submodule.zero_mem _
      exact (mem_homogeneousSubmodule _ _).mpr hi
  let : ∀ i, Module.Finite K (W i) := fun i => Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let F : weightSlice p t H →ₗ[K] ((i : Option (Fin 4)) → W i) :=
    { toFun := fun x i => ⟨_,h x i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective F (fun x y he => Subtype.ext
    (funext fun i => congrArg Subtype.val (congrFun he i)))

/-- The actual target of the frozen test as a subspace of the quotient. -/
def weightImage (M : Model) (p t : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :=
  Submodule.span K (N.mkQ '' {x | x ∈ radialKernel M p K 1 ∧ weight p K t x})

/-- The span is already the image of a linear map. -/
lemma weightImage_eq (M : Model) (p t : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :
    weightImage M p t N =
      (weightSlice p t (radialModule M p K 1)).map (N.mkQ.restrictScalars K) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,(mem_weightSlice _ _).mpr hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.subset_span ⟨x,(mem_weightSlice _ _).mp hx,rfl⟩

/-- The map is onto the displayed span, with no choice of representatives. -/
def weightRead (M : Model) (p t : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :
    weightSlice p t (radialModule M p K 1) →ₗ[K] weightImage M p t N :=
  ((N.mkQ.restrictScalars K).comp (weightSlice p t (radialModule M p K 1)).subtype).codRestrict _
    (fun x => Submodule.subset_span ⟨x.val,(mem_weightSlice _ _).mp x.property,rfl⟩)

/-- §4.2, pp. 17–18. The source modulo the weight-t part of N is
canonically isomorphic to the image in the frozen definition. -/
def weightedPiece (M : Model) (p t : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :
    let H := weightSlice p t (radialModule M p K 1)
    (H ⧸ (weightSlice p t N).comap H.subtype) ≃ₗ[K] weightImage M p t N := by
  intro H
  have he : (weightSlice p t N).comap H.subtype = (weightRead M p t N).ker := by
    ext x
    rw [Submodule.mem_comap,mem_weightSlice,LinearMap.mem_ker,Subtype.ext_iff]
    change (x.val ∈ N ∧ weight p K t x.val) ↔ N.mkQ x.val = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact and_iff_left ((mem_weightSlice _ _).mp x.property).2
  refine (Submodule.quotEquivOfEq _ _ he).trans
    (LinearMap.quotKerEquivOfSurjective _ ?_)
  rintro ⟨y,hy⟩
  rw [weightImage_eq] at hy
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨⟨x,hx⟩,Subtype.ext he⟩

/-- Adding back the degree-t kernel converts the dimension test into
the dimension of the radial preimage. -/
lemma weightDimension {N : Submodule (Ambient K) (Vector5 K)}
    (hN : QuotientKernel M p K N) (t : ℕ) :
    quotientDimension M p K N t + Module.finrank K (weightSlice p t N) =
      Module.finrank K (weightSlice p t (radialModule M p K 1)) := by
  let H := weightSlice p t (radialModule M p K 1)
  let : Module.Finite K H := weightSlice_finite ..
  have hle : weightSlice p t N ≤ H := by
    intro x hx
    obtain ⟨hn,hw⟩ := (mem_weightSlice _ _).mp hx
    exact (mem_weightSlice _ _).mpr ⟨hN.2.1 x hn,hw⟩
  let e : (weightSlice p t N).comap H.subtype ≃ₗ[K] weightSlice p t N :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,hle x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change Module.finrank K (weightImage M p t N) + _ = _
  rw [← (weightedPiece M p t N).finrank_eq,← e.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- A relation between homogeneous classes holds separately in every weight. -/
lemma weightImage_direct {N : Submodule (Ambient K) (Vector5 K)}
    (hN : QuotientKernel M p K N) (s : Finset ℕ) (y : ℕ → Vector5 K ⧸ N)
    (hy : ∀ t ∈ s, y t ∈ weightImage M p t N) (hz : ∑ t ∈ s, y t = 0) :
    ∀ t ∈ s, y t = 0 := by
  classical
  have h (t) : ∃ x : Vector5 K, weight p K t x ∧ (t ∈ s → N.mkQ x = y t) := by
    by_cases ht : t ∈ s
    · obtain ⟨x,hx,he⟩ := (weightImage_eq M p t N ▸ hy t ht :
        y t ∈ (weightSlice p t (radialModule M p K 1)).map (N.mkQ.restrictScalars K))
      exact ⟨x,((mem_weightSlice _ _).mp hx).2,fun _ => he⟩
    exact ⟨_,weightPart_degree p t (0 : Vector5 K),fun h => (ht h).elim⟩
  choose x hx he using h
  have hs : ∑ t ∈ s, x t ∈ N := by
    apply (Submodule.Quotient.mk_eq_zero N).mp
    change N.mkQ _ = 0
    rw [map_sum,Finset.sum_congr rfl he,hz]
  intro t ht
  rw [← he _ ht,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  have hp := kernelPart hN hs t
  simpa [weightPart_of_weight (hx _),ht] using hp

/-- Every vector is a finite sum of its weighted components. A single
cutoff suffices for all five slots. -/
lemma sum_weightPart (p : ℕ) (x : Vector5 K) :
    ∃ b : ℕ, ∑ t ∈ Finset.range b, weightPart p t x = x := by
  classical
  obtain ⟨b,hb⟩ := (eventually_all.mpr
    (fun i => eventually_gt_atTop (x i).totalDegree)).exists
  have he (i) (n : ℕ) (hn : b ≤ n) :
      ∑ t ∈ Finset.range n, homogeneousComponent t (x i) = x i := by
    have hi := hb i
    refine Eq.trans (Finset.sum_subset (Finset.range_mono (show (x i).totalDegree+1 ≤ n by omega))
      ?_).symm (sum_homogeneousComponent (x i))
    intro t _ ht
    exact homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at ht; omega)
  refine ⟨p+b,?_⟩
  funext i
  rw [Finset.sum_apply]
  cases i with
  | none => exact he _ _ (by omega)
  | some i =>
    rw [Finset.sum_range_add,Finset.sum_eq_zero (f := fun t => weightPart p t x (some i))
      (fun t ht => by simp [weightPart,not_le.mpr (Finset.mem_range.mp ht)]),zero_add]
    simpa [weightPart] using he (some i) b le_rfl

/-- Stability under all components is also sufficient for homogeneous generation. -/
lemma span_weight_iff (p : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :
    N = Submodule.span (Ambient K) {x | x ∈ N ∧ ∃ t, weight p K t x} ↔
      ∀ x ∈ N, ∀ t, weightPart p t x ∈ N := by
  constructor
  · intro h x hx t
    rw [h] at hx ⊢
    exact weightPart_mem_span (fun _ hy => hy.2) hx t
  intro h
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hx => hx.1)
  intro x hx
  obtain ⟨b,hb⟩ := sum_weightPart p x
  rw [← hb]
  exact Submodule.sum_mem _ fun t _ => Submodule.subset_span ⟨h x hx t,t,weightPart_degree ..⟩

/-- The homogeneous pieces exhaust the entire image of the radial module. -/
lemma weightImage_span (M : Model) (p : ℕ) (N : Submodule (Ambient K) (Vector5 K)) :
    (⨆ t, weightImage M p t N) =
      ((radialModule M p K 1).map N.mkQ).restrictScalars K := by
  refine le_antisymm (iSup_le fun t => Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx.1,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb⟩ := sum_weightPart p x
  rw [← hb,map_sum]
  exact Submodule.sum_mem _ fun t _ => (le_iSup (weightImage M p · N) t)
    (Submodule.subset_span ⟨_,⟨radialModule_part hx t,weightPart_degree ..⟩,rfl⟩)

/-- The whole quotient image is finite over the ambient polynomial ring.
Its action factors through the projected ring since I kills all five slots. -/
lemma weightImage_finite {N : Submodule (Ambient K) (Vector5 K)}
    (hN : QuotientKernel M p K N) :
    ((radialModule M p K 1).map N.mkQ).FG ∧
    ∀ f ∈ ideal M K, ∀ x : Vector5 K, f • x ∈ N := by
  refine ⟨IsNoetherian.noetherian _,fun f hf x => hN.1 (Submodule.subset_span (Or.inl ?_))⟩
  intro i
  rw [pow_one]
  exact Ideal.mul_mem_right _ _ hf

/-- §4, (4.1). Dividing the integral coefficients cannot introduce
monomials of other degrees. This keeps the carry in the same weight. -/
lemma homogeneousCarry {f : IntegralForm} (hf : f.IsHomogeneous n) (p : ℕ) :
    (carry p f).IsHomogeneous (p*n) := by
  have he : ((bind₁ fun i => X i ^ p) f - f ^ p).IsHomogeneous (p*n) := by
    rw [← aeval_eq_bind₁]
    exact (hf.aeval _ (fun i => by simpa using (isHomogeneous_X ℤ i).pow p)).sub
      (by simpa [mul_comm] using hf.pow p)
  unfold carry
  apply IsHomogeneous.sum
  intro e he'
  exact isWeightedHomogeneous_monomial 1 _ _ (he (mem_support_iff.mp he'))

/-- Both the carry and the gradient slots have weight pd, with zero
derivatives handled separately for degree zero. -/
lemma vectorWeight {f : IntegralForm} (hf : f.IsHomogeneous n) (p : ℕ) [Fact p.Prime]
    (K : Type) [Field K] : weight p K (p*n) (vector p K f) := by
  refine ⟨(homogeneousCarry hf p).map _,fun i => ?_⟩
  cases n with
  | zero =>
    have he := homogeneousComponent_of_mem (m := 0) ((mem_homogeneousSubmodule _ _).mpr hf)
    rw [homogeneousComponent_zero,ite_eq_left rfl] at he
    exact Or.inl (by rw [← he]; simp [vector,reduce,zero_pow (Fact.out : p.Prime).ne_zero])
  | succ n =>
    refine Or.inr ⟨by rw [Nat.mul_succ]; omega,?_⟩
    have hd : (pderiv i f).IsHomogeneous n := hf.pderiv
    simpa [vector,reduce,Nat.mul_succ,mul_comm] using ((hd.map (Int.castRingHom K)).pow p)

/-- §4, (4.1)–(4.3). The full relation module on each ordinary layer
is homogeneous and lies in the radial kernel, including its carry slot. -/
lemma weightedRelations [Fact p.Prime] [CharP K p] (M : Model) (hj : j ≤ p) :
    relations M p K j ≤ radialModule M p K j ∧
    ∀ x ∈ relations M p K j, ∀ t, weightPart p t x ∈ relations M p K j := by
  constructor
  · apply Submodule.span_le.mpr
    rintro x (hx | ⟨f,hf,rfl⟩)
    · exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx (some i))
    exact radialEquation hf hj
  intro x hx t
  suffices ∀ a : Ambient K, weightPart p t (a • x) ∈ relations M p K j by simpa using this 1
  unfold relations at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro a
    rcases hx with hx | ⟨f,hf,rfl⟩
    · apply Submodule.subset_span
      left
      intro i
      have h := Ideal.mul_mem_left _ a (hx i)
      cases i with
      | none => exact homogeneousComponent_mem_of_mem (layerHomogeneous M K j) h t
      | some i =>
        by_cases hp : p ≤ t
        · simpa only [weightPart,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hp,Pi.smul_apply,smul_eq_mul] using
            homogeneousComponent_mem_of_mem (layerHomogeneous M K j) h (t-p)
        simp [weightPart,hp]
    obtain ⟨m,hm⟩ := hf.1
    rw [weightPart_smul (vectorWeight hm p K)]
    split
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩))
    exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add,map_add]
    exact Submodule.add_mem _ (hx a) (hy a)
  | smul b x _ ih => intro a; rw [← mul_smul]; exact ih _


end WeightedPieces

section CyclicGrowth

open ConeBasis

variable {K : Type} [Field K] {n t : ℕ}

/-- Two linear tests on a finite space have the same rank if and only
if their kernels have the same dimension. Here the kernels coincide. -/
lemma equalTestRank {V A B : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : V →ₗ[K] A) (g : V →ₗ[K] B) (he : ∀ x, f x = 0 ↔ g x = 0) :
    Module.finrank K f.range = Module.finrank K g.range := by
  have hk : f.ker = g.ker := Submodule.ext he
  have h := f.finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans g.finrank_range_add_finrank_ker.symm)

/-- Rank additivity for a quotient followed by imposing the image of a
new family. Neither target is required to be finite dimensional. -/
lemma splitTestRank {V W A B : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : V →ₗ[K] A) (g : V →ₗ[K] B) (l : W →ₗ[K] A)
    (he : ∀ x, g x = 0 ↔ ∃ y, f x = l y) (hl : ∀ y, ∃ x, f x = l y) :
    Module.finrank K f.range = Module.finrank K g.range + Module.finrank K l.range := by
  have hk : f.ker ≤ g.ker := fun x hx => (he x).mpr ⟨0,hx.trans (map_zero l).symm⟩
  have hr : (f.domRestrict g.ker).range = l.range := by
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := (he x).mp x.property
      exact ⟨y,hy.symm⟩
    rintro ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := hl y
    exact ⟨⟨x,(he x).mpr ⟨y,hx⟩⟩,hx⟩
  have h := (f.domRestrict g.ker).finrank_range_add_finrank_ker
  rw [hr,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype,inf_eq_right.mpr hk] at h
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  omega

/-- The test on a cyclic graded module S/J in degree t. -/
def cyclicTest (J : Ideal (Ambient K)) (t : ℕ) :=
  (Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict (homogeneousSubmodule (Fin 4) K t)

/-- Hilbert function of a cyclic quotient. -/
def cyclicDim (J : Ideal (Ambient K)) (t : ℕ) := Module.finrank K (cyclicTest J t).range

/-- A cyclic test is just the ordinary ideal membership test. -/
lemma cyclicTest_zero (J : Ideal (Ambient K)) (x : homogeneousSubmodule (Fin 4) K t) :
    cyclicTest J t x = 0 ↔ x.val ∈ J := Ideal.Quotient.eq_zero_iff_mem

/-- The frozen projection kernel is the actual cyclic test kernel,
so the computed Hilbert polynomial applies to S/I. -/
lemma cyclicProjected [Fact p.Prime] [Algebra (ZMod p) K] (hm : M.Valid d a)
    {T : M.Table} {h : M.tables T (((d.size : ℝ)+2)^a)}
    (hg : Good h p) (hr : Reduction M p) :
    ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g := by
  filter_upwards [projectedHilbert K hm hg hr] with t ht
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K t) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  rw [← ht,← LinearMap.range_domRestrict]
  apply congrArg Nat.cast
  refine equalTestRank (cyclicTest (ideal M K) t) ((fibreProjection M p K).toLinearMap.domRestrict
    (homogeneousSubmodule (Fin 4) K t)) ?_
  intro x
  rw [cyclicTest_zero,geometricProjection hr]
  symm
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Homogeneity expressed by the concrete polynomial projections. -/
def closedParts (J : Ideal (Ambient K)) : Prop :=
  ∀ f ∈ J, ∀ t, homogeneousComponent t f ∈ J

/-- Extract the homogeneous multiplier against one form. -/
lemma part_mul_form {f : Ambient K} (hf : f.IsHomogeneous n) (a : Ambient K) (t : ℕ) :
    homogeneousComponent t (a*f) =
      if n ≤ t then homogeneousComponent (t-n) a * f else 0 := by
  rw [← sum_homogeneousComponent a,Finset.sum_mul,map_sum]
  by_cases h : n ≤ t
  · rw [ite_eq_left h,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        ((homogeneousComponent_isHomogeneous m a).mul hf)),
      homogeneousComponent_of_mem (homogeneousComponent_mem m a)]
    split <;> split <;> first | rfl | exact (zero_mul _).symm | omega
  rw [ite_eq_right h]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
    ((homogeneousComponent_isHomogeneous m a).mul hf)),ite_eq_right (by omega)]

/-- A homogeneous generator splits the cyclic Hilbert function into the
test after adjoining it and the shifted test for its annihilator. -/
lemma cyclicSplit {J : Ideal (Ambient K)} (hj : closedParts J) {f : Ambient K}
    (hf : f.IsHomogeneous n) (t : ℕ) :
    cyclicDim J (t+n) = cyclicDim (J ⊔ Ideal.span {f}) (t+n) + cyclicDim (J.colon {f}) t := by
  let U := homogeneousSubmodule (Fin 4) K (t+n)
  let V := homogeneousSubmodule (Fin 4) K t
  let : Module.Finite K U := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let L : V →ₗ[K] (Ambient K ⧸ J) :=
    { toFun := fun x => Ideal.Quotient.mk J (x.val*f)
      map_add' := fun x y => by simp [add_mul]
      map_smul' := fun c x => by
        change Ideal.Quotient.mkₐ K J ((c • x.val)*f) = c • Ideal.Quotient.mkₐ K J (x.val*f)
        rw [smul_mul_assoc,map_smul] }
  have hL : Module.finrank K L.range = cyclicDim (J.colon {f}) t := by
    refine equalTestRank L (cyclicTest (J.colon {f}) t) ?_
    intro x
    rw [cyclicTest_zero,Submodule.mem_colon_singleton]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hL]
  refine splitTestRank (cyclicTest J (t+n)) (cyclicTest (J ⊔ Ideal.span {f}) (t+n)) L ?_ ?_
  · intro x
    rw [cyclicTest_zero,Submodule.mem_sup]
    constructor
    · rintro ⟨a,ha,b,hb,he⟩
      obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hb
      have he' := congrArg (homogeneousComponent (t+n)) he
      rw [map_add,part_mul_form hf,ite_eq_left (by omega),Nat.add_sub_cancel,
        homogeneousComponent_of_mem x.property,ite_eq_left rfl] at he'
      refine ⟨⟨_,homogeneousComponent_mem t c⟩,Ideal.Quotient.eq.mpr ?_⟩
      change x.val - homogeneousComponent t c * f ∈ J
      rw [← he',add_sub_cancel_right]
      exact hj _ ha _
    rintro ⟨y,hy⟩
    have he : x.val - y.val*f ∈ J := Ideal.Quotient.eq.mp hy
    exact ⟨_,he,_,Ideal.mem_span_singleton'.mpr ⟨y.val,rfl⟩,sub_add_cancel ..⟩
  intro y
  exact ⟨⟨_,(mem_homogeneousSubmodule _ _).mpr
    (((mem_homogeneousSubmodule _ _).mp y.property).mul hf)⟩,rfl⟩

/-- Larger ideals yield smaller cyclic pieces. -/
lemma cyclicDim_anti {I J : Ideal (Ambient K)} (h : I ≤ J) (t : ℕ) :
    cyclicDim J t ≤ cyclicDim I t := by
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K t) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  have hk : (cyclicTest I t).ker ≤ (cyclicTest J t).ker := by
    intro x hx
    exact (cyclicTest_zero J x).mpr (h ((cyclicTest_zero I x).mp hx))
  have := Submodule.finrank_mono hk
  have := (cyclicTest I t).finrank_range_add_finrank_ker
  have := (cyclicTest J t).finrank_range_add_finrank_ker
  unfold cyclicDim
  omega

/-- The two ideals used in the multiplication sequence are homogeneous. -/
lemma closedParts_split {J : Ideal (Ambient K)} (hj : closedParts J)
    {f : Ambient K} (hf : f.IsHomogeneous n) :
    closedParts (J ⊔ Ideal.span {f}) ∧ closedParts (J.colon {f}) := by
  constructor
  · intro x hx t
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hb
    rw [map_add,part_mul_form hf]
    refine Submodule.mem_sup.mpr ⟨_,hj _ ha t,_,?_,rfl⟩
    split
    · exact Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩
    exact Submodule.zero_mem _
  intro x hx t
  rw [Submodule.mem_colon_singleton,smul_eq_mul] at hx ⊢
  have h := hj _ hx (t+n)
  rwa [part_mul_form hf,ite_eq_left (by omega),Nat.add_sub_cancel] at h

/-- A nonzero homogeneous annihilator over the projected domain bounds
the cyclic Hilbert function by the degree of its divisor. -/
lemma cyclicBound (M : Model) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {J : Ideal (Ambient K)} (hJ : closedParts J) (hlt : ideal M K < J) :
    ∃ b : ℕ, ∀ᶠ t : ℕ in atTop, cyclicDim J t ≤ b := by
  obtain ⟨f,hf,hf'⟩ := SetLike.exists_of_lt hlt
  obtain ⟨n,hn⟩ : ∃ n, homogeneousComponent n f ∉ ideal M K := by
    by_contra! h
    apply hf'
    rw [← sum_homogeneousComponent f]
    exact Ideal.sum_mem _ fun i _ => h i
  let g := homogeneousComponent n f
  have hc : (ideal M K).colon {g} = ideal M K := by
    ext x
    rw [Submodule.mem_colon_singleton,smul_eq_mul]
    exact ⟨fun hx => (hi.mem_or_mem hx).resolve_right hn,fun hx => Ideal.mul_mem_right _ _ hx⟩
  have hm : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  refine ⟨M.D*n,?_⟩
  filter_upwards [eventually_ge_atTop (b+n)] with t ht
  obtain ⟨s,rfl⟩ : ∃ s, t = s+n := ⟨t-n,by omega⟩
  have hd := cyclicSplit hm (homogeneousComponent_isHomogeneous n f) s
  rw [hc] at hd
  have hj : ideal M K ⊔ Ideal.span {g} ≤ J :=
    sup_le hlt.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hJ _ hf n)))
  have heq : (cyclicDim (ideal M K) (s+n) : ℤ) =
      (cyclicDim (ideal M K) s : ℤ) + (M.D : ℤ)*n := by
    rw [hb _ (by omega),hb _ (by omega),Nat.cast_add]
    ring
  have heq' : cyclicDim (ideal M K) (s+n) = cyclicDim (ideal M K) s + M.D*n := by
    exact_mod_cast heq
  exact (cyclicDim_anti hj _).trans (by unfold g; omega)

/-- A cyclic quotient supported at the vertex has no positive pieces
if all four generators already vanish. -/
lemma cyclicVertex {J : Ideal (Ambient K)} (hj : ∀ i, X i ∈ J) (t : ℕ) :
    cyclicDim J (t+1) = 0 := by
  have hz : cyclicTest J (t+1) = 0 := by
    ext x
    apply (cyclicTest_zero J x).mpr
    have hf := (mem_homogeneousSubmodule _ _).mp x.property
    have he : x.val ∈ J := by
      have aux (f : Ambient K) : f - C (f.coeff 0) ∈ J := by
        induction f using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg =>
          rw [show (f+g).coeff 0 = f.coeff 0 + g.coeff 0 from rfl,map_add,add_sub_add_comm]
          exact J.add_mem hf hg
        | mul_X f i _ =>
          rw [coeff_mul_X',ite_eq_right (by simp)]
          simpa using J.mul_mem_left f (hj i)
      simpa [hf.coeff_eq_zero (d := 0) (by simp)] using aux x.val
    exact he
  unfold cyclicDim
  rw [hz,LinearMap.range_zero]
  simp

/-- The torsion calculation of §4.2 in graded form. Split at a coordinate
zero divisor and induct on strictly larger ideals. If a coordinate acts
injectively, boundedness alone makes its dimension sequence stationary.
This computes the constant even when the module is supported at points. -/
lemma pencilTorsionTail (M : Model) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (J : Ideal (Ambient K)) (hj : closedParts J) (hlt : ideal M K < J) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, cyclicDim J t = c := by
  induction J using IsNoetherian.induction with
  | _ J ih =>
    by_cases hv : ∀ i, X i ∈ J
    · refine ⟨0,?_⟩
      filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨t,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
      exact cyclicVertex hv t
    push Not at hv
    obtain ⟨i,hi'⟩ := hv
    have hle : J ≤ J.colon {X i} := by
      intro x hx
      exact Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hx)
    have hstep := cyclicSplit hj (isHomogeneous_X K i)
    rcases hle.eq_or_lt with h | h
    · have hmono : Monotone (cyclicDim J) := by
        apply monotone_nat_of_le_succ
        intro t
        rw [hstep,← h]
        omega
      obtain ⟨b,hb⟩ := cyclicBound M hi he hj hlt
      have hbd : BddAbove (Set.range (cyclicDim J)) := by
        refine ⟨b,?_⟩
        rintro _ ⟨t,rfl⟩
        obtain ⟨u,hu,hu'⟩ := (hb.and (eventually_ge_atTop t)).exists
        exact (hmono hu').trans hu
      obtain ⟨t,ht⟩ := Nat.sSup_mem (Set.range_nonempty _) hbd
      refine ⟨cyclicDim J t,?_⟩
      filter_upwards [eventually_ge_atTop t] with u hu
      exact le_antisymm (ht.symm ▸ le_csSup hbd (Set.mem_range_self u)) (hmono hu)
    have h' : J < J ⊔ Ideal.span {X i} := lt_of_le_of_ne le_sup_left (fun heq =>
      hi' (heq.symm ▸ (show X i ∈ J ⊔ Ideal.span {X i} from
        (show Ideal.span {X i} ≤ J ⊔ Ideal.span {X i} from le_sup_right)
          (Ideal.subset_span (Set.mem_singleton _)))))
    obtain ⟨ha,hb⟩ := closedParts_split hj (isHomogeneous_X K i)
    obtain ⟨a,ha⟩ := ih _ h' ha (hlt.trans h')
    obtain ⟨b,hb⟩ := ih _ h hb (hlt.trans h)
    obtain ⟨s,hs⟩ := eventually_atTop.mp hb
    refine ⟨a+b,?_⟩
    filter_upwards [ha,eventually_ge_atTop (s+1)] with t ht ht'
    obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
    rw [hstep,ht,hs _ (by omega)]

end CyclicGrowth

section QuotientGrowth

open ConeBasis

variable {K : Type} [Field K] {N : Submodule (Ambient K) (Vector5 K)} {x : Vector5 K} {n : ℕ}

/-- A cyclic subquotient of the radial image has a homogeneous annihilator
and the same projected ideal acts trivially on it. -/
lemma quotientColon (hN : QuotientKernel M p K N) (hw : weight p K n x) :
    closedParts (N.colon {x}) ∧ ideal M K ≤ N.colon {x} := by
  refine ⟨?_,fun f hf => Submodule.mem_colon_singleton.mpr ((weightImage_finite hN).2 f hf x)⟩
  intro f hf t
  rw [Submodule.mem_colon_singleton] at hf ⊢
  have h := kernelPart hN hf (t+n)
  rwa [weightPart_smul hw,ite_eq_left (by omega),Nat.add_sub_cancel] at h

/-- Quotient by one more homogeneous radial class. -/
lemma quotientAdjoin (hN : QuotientKernel M p K N) (hx : x ∈ radialKernel M p K 1)
    (hw : weight p K n x) :
    QuotientKernel M p K (N ⊔ Submodule.span (Ambient K) {x}) := by
  refine ⟨hN.1.trans le_sup_left,?_,(span_weight_iff _ _).mpr ?_⟩
  · intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨f,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact (radialModule M p K 1).add_mem (hN.2.1 _ ha) ((radialModule M p K 1).smul_mem f hx)
  intro y hy t
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,kernelPart hN ha t,_,
    weightPart_mem_span (by rintro _ (rfl : _ = x); exact ⟨n,hw⟩) hb t,rfl⟩

/-- Adding a generator of weight n removes exactly the degree-t piece of
its cyclic module at weight t+n. The complementary component is necessary
because the expression in a submodule span may use arbitrary multipliers. -/
lemma quotientSplit (hN : QuotientKernel M p K N) (hx : x ∈ radialKernel M p K 1)
    (hw : weight p K n x) (t : ℕ) :
    quotientDimension M p K N (t+n) =
      quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {x}) (t+n) +
        cyclicDim (N.colon {x}) t := by
  let U := weightSlice p (t+n) (radialModule M p K 1)
  let V := homogeneousSubmodule (Fin 4) K t
  let : Module.Finite K U := weightSlice_finite ..
  let : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let L := (N.mkQ.restrictScalars K).comp (V.subtype.smulRight x)
  have hL : Module.finrank K L.range = cyclicDim (N.colon {x}) t := by
    refine equalTestRank L (cyclicTest (N.colon {x}) t) ?_
    intro y
    rw [cyclicTest_zero,Submodule.mem_colon_singleton]
    exact Submodule.Quotient.mk_eq_zero N
  let N' := N ⊔ Submodule.span (Ambient K) {x}
  change Module.finrank K (weightImage M p (t+n) N) =
    Module.finrank K (weightImage M p (t+n) N') + _
  rw [weightImage_eq,weightImage_eq,← LinearMap.range_domRestrict,
    ← LinearMap.range_domRestrict,← hL]
  refine splitTestRank ((N.mkQ.restrictScalars K).domRestrict U)
    ((N'.mkQ.restrictScalars K).domRestrict U) L ?_ ?_
  · intro y
    change N'.mkQ y.val = 0 ↔ ∃ z : V, N.mkQ y.val = N.mkQ (z.val • x)
    simp only [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,Submodule.Quotient.eq]
    constructor
    · intro hy
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hy
      obtain ⟨f,rfl⟩ := Submodule.mem_span_singleton.mp hb
      have he' := congrArg (weightPart p (t+n)) he
      rw [map_add,weightPart_smul hw,ite_eq_left (by omega),Nat.add_sub_cancel,
        weightPart_of_weight ((mem_weightSlice _ _).mp y.property).2,ite_eq_left rfl] at he'
      refine ⟨⟨_,homogeneousComponent_mem t f⟩,?_⟩
      change y.val - homogeneousComponent t f • x ∈ N
      rw [← he',add_sub_cancel_right]
      exact kernelPart hN ha _
    rintro ⟨z,hz⟩
    exact Submodule.mem_sup.mpr ⟨_,hz,_,Submodule.mem_span_singleton.mpr
      ⟨z.val,rfl⟩,sub_add_cancel ..⟩
  intro z
  exact ⟨⟨z.val • x,(mem_weightSlice _ _).mpr ⟨(radialModule M p K 1).smul_mem _ hx,
    weight_smul_form hw ((mem_homogeneousSubmodule _ _).mp z.property)⟩⟩,rfl⟩

/-- Generation at the projected generic point in at most two slots.
The coefficients and denominator belong to the original polynomial ring. -/
def genericGenerators (M : Model) (p : ℕ) (N : Submodule (Ambient K) (Vector5 K))
    (z : Fin 2 → Vector5 K) (s : Finset (Fin 2)) : Prop :=
  ∀ y ∈ radialKernel M p K 1, ∃ u ∉ ideal M K, ∃ a : Fin 2 → Ambient K,
    u • y - ∑ i ∈ s, a i • z i ∈ N

/-- §4.1, (4.3). At I itself, vanishing after localization is membership
in I. The Euler frame thus generates with just θ and the constant slot. -/
lemma bundleGenerators (hi : (ideal M K).IsPrime) (ha : ∃ i, X i ∉ ideal M K)
    (hb : Bundle M p K) (hN : QuotientKernel M p K N) :
    ∃ z, genericGenerators M p N z Finset.univ := by
  obtain ⟨f,hf,g,hg,_,_,_,θ,_,hθ⟩ := hb _ hi le_rfl ha
  refine ⟨![constantVector K,θ],?_⟩
  intro y hy
  obtain ⟨u,hu,a,b,c,he⟩ := hθ.2.1 y (memNear hi hy)
  let v := u • y - a • vector p K f - b • vector p K g - c • θ
  have hv : v - v none • constantVector K ∈ N := by
    apply hN.1
    apply Submodule.subset_span
    left
    intro i
    cases i with
    | none => simp [constantVector]
    | some i =>
      obtain ⟨r,hr,he'⟩ := he i
      rw [pow_one] at he' ⊢
      simpa [v,constantVector] using (hi.mem_or_mem he').resolve_left hr
  have hrel (f) (hf : f ∈ Equations M) : vector p K f ∈ N :=
    hN.1 (Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩))
  refine ⟨u,hu,![v none,c],?_⟩
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  convert N.add_mem (N.add_mem hv (N.smul_mem a (hrel f hf))) (N.smul_mem b (hrel g hg)) using 1
  unfold v
  abel

/-- A free cyclic class consumes one generic generator. Eliminate a
coefficient outside I, retaining the cleared denominator for each vector. -/
lemma removeGenerator (hi : (ideal M K).IsPrime) (hN : QuotientKernel M p K N)
    {z : Fin 2 → Vector5 K} {s : Finset (Fin 2)} (hs : genericGenerators M p N z s)
    (hx : x ∈ radialKernel M p K 1) (hc : N.colon {x} = ideal M K) :
    ∃ i ∈ s, genericGenerators M p (N ⊔ Submodule.span (Ambient K) {x}) z (s.erase i) := by
  obtain ⟨u,hu,a,ha⟩ := hs x hx
  obtain ⟨i,his,hi'⟩ : ∃ i ∈ s, a i ∉ ideal M K := by
    by_contra! h
    apply hu
    rw [← hc,Submodule.mem_colon_singleton]
    have hsum : ∑ i ∈ s, a i • z i ∈ N := Submodule.sum_mem _ fun i hi =>
      (weightImage_finite hN).2 (a i) (h i hi) (z i)
    simpa using N.add_mem ha hsum
  refine ⟨i,his,?_⟩
  intro y hy
  obtain ⟨v,hv,b,hb⟩ := hs y hy
  refine ⟨a i*v,hi.mul_notMem hi' hv,fun l => a i*b l-b i*a l,?_⟩
  refine Submodule.mem_sup.mpr ⟨_,N.sub_mem (N.smul_mem (a i) hb) (N.smul_mem (b i) ha),
    _,Submodule.mem_span_singleton.mpr ⟨b i*u,rfl⟩,?_⟩
  rw [Finset.sum_erase_eq_sub his]
  simp only [show a i * b i - b i * a i = 0 by ring,zero_smul,sub_zero,
    sub_smul,Finset.sum_sub_distrib,← mul_smul,Finset.smul_sum,smul_sub]
  abel

/-- Adjoining a genuinely new class strictly increases the kernel. -/
lemma adjoin_strict (hx : x ∉ N) : N < N ⊔ Submodule.span (Ambient K) {x} := by
  refine lt_of_le_of_ne le_sup_left fun he => hx ?_
  exact (show Submodule.span (Ambient K) {x} ≤ N from he.symm ▸ le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _))

/-- §4.2, pp. 17–18. Use a cyclic filtration in place of a simultaneous
generic frame. A free cyclic factor contributes one shifted copy of the
projected ring and costs one pivot. A torsion factor contributes its
eventual constant, even if no generic generator remains. -/
lemma quotientGrowth (M : Model) (p : ℕ) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (N : Submodule (Ambient K) (Vector5 K)) (hN : QuotientKernel M p K N)
    (z : Fin 2 → Vector5 K) (s : Finset (Fin 2)) (hs : genericGenerators M p N z s) :
    ∃ r : ℕ, r ≤ s.card ∧ ∃ e : ℤ,
      (∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
        (r : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e) ∧ (r = 0 → 0 ≤ e) := by
  induction N using IsNoetherian.induction generalizing s with
  | _ N ih =>
    by_cases hz : ∀ x ∈ radialKernel M p K 1, ∀ n, weight p K n x → x ∈ N
    · refine ⟨0,by omega,0,Eventually.of_forall fun t => ?_,by simp⟩
      have hbot : weightImage M p t N = ⊥ := by
        rw [weightImage,eq_bot_iff,Submodule.span_le]
        rintro _ ⟨x,⟨hx,hw⟩,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero N).mpr (hz x hx t hw)
      change (Module.finrank K (weightImage M p t N) : ℤ) = _
      rw [hbot]
      simp
    push Not at hz
    obtain ⟨x,hx,n,hw,hx'⟩ := hz
    let N' := N ⊔ Submodule.span (Ambient K) {x}
    have hlt : N < N' := adjoin_strict hx'
    have step := ih N' hlt (quotientAdjoin hN hx hw)
    obtain ⟨hc,hc'⟩ := quotientColon hN hw
    have eq (u) : (quotientDimension M p K N (u+n) : ℤ) =
        (quotientDimension M p K N' (u+n) : ℤ) + cyclicDim (N.colon {x}) u := by
      rw [quotientSplit hN hx hw,Nat.cast_add]
    rcases hc'.eq_or_lt with h | h
    · obtain ⟨i,his,hs'⟩ := removeGenerator hi hN hs hx h.symm
      obtain ⟨r,hr,e,he',_⟩ := step _ hs'
      have hcard := Finset.card_erase_lt_of_mem his
      refine ⟨r+1,by omega,e - (M.D : ℤ)*n,?_,by simp⟩
      obtain ⟨b,hb⟩ := eventually_atTop.mp he
      filter_upwards [he',eventually_ge_atTop (b+n)] with t ht ht'
      obtain ⟨u,rfl⟩ : ∃ u, t = u+n := ⟨t-n,by omega⟩
      rw [eq,ht,← h,hb _ (by omega)]
      push_cast
      ring
    have hs' : genericGenerators M p N' z s := by
      intro y hy
      obtain ⟨u,hu,b,hb⟩ := hs y hy
      exact ⟨u,hu,b,hlt.le hb⟩
    obtain ⟨r,hr,e,he',he₀⟩ := step _ hs'
    obtain ⟨c,hc⟩ := pencilTorsionTail M hi he _ hc h
    refine ⟨r,hr,e+c,?_,fun hr => add_nonneg (he₀ hr) (Int.natCast_nonneg _)⟩
    obtain ⟨b,hb⟩ := eventually_atTop.mp hc
    filter_upwards [he',eventually_ge_atTop (b+n)] with t ht ht'
    obtain ⟨u,rfl⟩ : ∃ u, t = u+n := ⟨t-n,by omega⟩
    rw [eq,ht,hb _ (by omega),add_assoc]

/-- The first pencil coordinate survives on the geometric cone. The shift
of a single basis vector already detects its nonvanishing. -/
lemma fibrePencil_nonzero [Fact p.Prime] [Algebra (ZMod p) K] (hm : M.Valid d a)
    {T : M.Table} {h : M.tables T (((d.size : ℝ)+2)^a)}
    (hg : Good h p) (hr : Reduction M p) : (X 0 : Ambient K) ∉ ideal M K := by
  intro hz
  rw [geometricProjection hr] at hz
  have he : fibreProjection M p K (X 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  let l : Fin M.D := ⟨0,by have := hm.genus; unfold Model.D; omega⟩
  have hs := fibreShift (p := p) K T (0,0,l) 1 0
  simp only [pow_one,pow_zero,mul_one,he,zero_mul] at hs
  rw [← geometricPencilBasis_apply K hm hg] at hs
  exact (geometricPencilBasis K hm hg).ne_zero _ hs.symm

/-- For the actual good fibre and every admissible N the frozen dimension
has the required polynomial with rank at most two. Only the twist threshold
is allowed to depend on N. No slope estimate is used. -/
lemma gradedQuotientPolynomial [Fact p.Prime] [Algebra (ZMod p) K] (hm : M.Valid d a)
    {T : M.Table} {h : M.tables T (((d.size : ℝ)+2)^a)}
    (hg : Good h p) (hr : Reduction M p) (hi : (ideal M K).IsPrime) (hb : Bundle M p K)
    (hN : QuotientKernel M p K N) :
    ∃ r : ℕ, r ≤ 2 ∧ ∃ e : ℤ,
      (∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
        (r : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e) ∧ (r = 0 → 0 ≤ e) := by
  obtain ⟨z,hz⟩ := bundleGenerators hi ⟨0,fibrePencil_nonzero hm hg hr⟩ hb hN
  simpa using quotientGrowth M p hi (cyclicProjected hm hg hr) N hN z _ hz

/-- Killing a homogeneous torsion class changes only the constant term.
The nonnegative correction is computed from the very same cyclic module. -/
lemma removeTorsionClass (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hN : QuotientKernel M p K N) (hx : x ∈ radialKernel M p K 1)
    (hw : weight p K n x) (ht : N.colon {x} ≠ ideal M K) :
    ∃ c : ℕ, ∀ᶠ t : ℕ in atTop, quotientDimension M p K N t =
      quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {x}) t + c := by
  obtain ⟨hj,hle⟩ := quotientColon hN hw
  obtain ⟨c,hc⟩ := pencilTorsionTail M hi he _ hj (lt_of_le_of_ne hle (Ne.symm ht))
  obtain ⟨b,hb⟩ := eventually_atTop.mp hc
  refine ⟨c,?_⟩
  filter_upwards [eventually_ge_atTop (b+n)] with t ht
  obtain ⟨s,rfl⟩ : ∃ s, t = s+n := ⟨t-n,by omega⟩
  rw [quotientSplit hN hx hw,hb _ (by omega)]

/-- A kernel with no nonzero homogeneous torsion classes. -/
def pureKernel (M : Model) (p : ℕ) (N : Submodule (Ambient K) (Vector5 K)) : Prop :=
  ∀ x ∈ radialKernel M p K 1, ∀ n, weight p K n x → x ∉ N → N.colon {x} = ideal M K

/-- Remove torsion before the geometric degree estimate. Noetherianity
terminates the enlargements and their constants add with positive sign. -/
lemma pureQuotient (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (N : Submodule (Ambient K) (Vector5 K)) (hN : QuotientKernel M p K N) :
    ∃ N' : Submodule (Ambient K) (Vector5 K), N ≤ N' ∧ QuotientKernel M p K N' ∧
      pureKernel M p N' ∧ ∃ c : ℕ, ∀ᶠ t : ℕ in atTop,
        quotientDimension M p K N t = quotientDimension M p K N' t + c := by
  induction N using IsNoetherian.induction with
  | _ N ih =>
    by_cases hp : pureKernel M p N
    · exact ⟨N,le_rfl,hN,hp,0,Eventually.of_forall fun _ => rfl⟩
    unfold pureKernel at hp
    push Not at hp
    obtain ⟨x,hx,n,hw,hx',ht⟩ := hp
    obtain ⟨c,hc⟩ := removeTorsionClass hi he hN hx hw ht
    obtain ⟨N',hle,hN',hp',b,hb⟩ := ih _ (adjoin_strict hx') (quotientAdjoin hN hx hw)
    refine ⟨N',le_sup_left.trans hle,hN',hp',b+c,?_⟩
    filter_upwards [hc,hb] with t ht ht'
    rw [ht,ht',add_assoc]

/-- In a pure quotient the surviving constant section injects a copy
of the entire projected ring with no shift. -/
lemma constantSplit (hN : QuotientKernel M p K N) (hp : pureKernel M p N)
    (hc : constantVector K ∉ N) (t : ℕ) :
    quotientDimension M p K N t =
      quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t +
        cyclicDim (ideal M K) t := by
  have hx : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hw : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  simpa only [add_zero,hp _ hx _ hw hc] using quotientSplit hN hx hw t

/-- At rank one with surviving constant, the quotient by that section
has eventual dimension e. This is the graded cokernel of the section
whose zero divisor occurs in (4.4). -/
lemma constantCokernel (hN : QuotientKernel M p K N) (hp : pureKernel M p N)
    (hc : constantVector K ∉ N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
      (1 : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e) :
    0 ≤ e ∧ ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e := by
  have h : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e := by
    filter_upwards [he,hq] with t ht ht'
    rw [constantSplit hN hp hc,Nat.cast_add,ht,one_mul] at ht'
    exact add_right_cancel (ht'.trans (add_comm ..))
  obtain ⟨t,ht⟩ := h.exists
  exact ⟨ht ▸ Int.natCast_nonneg _,h⟩

/-- At rank one each nonzero homogeneous class generates generically.
In particular the constant line, when it survives, trivializes the generic
quotient. This gives denominators for its normalized functional. -/
lemma lineDenominator (hN : QuotientKernel M p K N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) = e)
    (hx : x ∈ radialKernel M p K 1) (hw : weight p K n x) :
    ∃ u ∉ ideal M K, u • x ∈ N := by
  by_contra! h
  have hc : N.colon {x} = ideal M K :=
    le_antisymm (fun u hu => by
      by_contra hu'
      exact h u hu' (Submodule.mem_colon_singleton.mp hu)) (quotientColon hN hw).2
  obtain ⟨b,hb⟩ := eventually_atTop.mp hq
  obtain ⟨t,ht,ht'⟩ := (he.and (eventually_ge_atTop (b+M.g+e.toNat))).exists
  have hu := hb (t+n) (by omega)
  rw [quotientSplit hN hx hw,hc,Nat.cast_add,ht] at hu
  have hle : t ≤ M.D*t := Nat.le_mul_of_pos_left t hd
  have hle' : (t : ℤ) ≤ (M.D : ℤ)*t := by exact_mod_cast hle
  omega

/-- A cyclic module invisible on every coordinate open has zero Hilbert
function in large degrees. Split at a nilpotent variable until every variable
vanishes. This avoids choosing bounds for all monomials in a vertex power. -/
lemma cyclicVertexTail (J : Ideal (Ambient K)) (hj : closedParts J)
    (hv : ∀ i, X i ∈ J.radical) : ∀ᶠ t : ℕ in atTop, cyclicDim J t = 0 := by
  induction J using IsNoetherian.induction with
  | _ J ih =>
    by_cases h : ∀ i, X i ∈ J
    · filter_upwards [eventually_ge_atTop 1] with t ht
      obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
      exact cyclicVertex h u
    push Not at h
    obtain ⟨i,hi⟩ := h
    have h₁ : J < J ⊔ Ideal.span {X i} := by
      refine lt_of_le_of_ne le_sup_left fun he => hi ?_
      exact (show Ideal.span {X i} ≤ J from he.symm ▸ le_sup_right)
        (Ideal.subset_span (Set.mem_singleton _))
    have h₂ : J < J.colon {X i} := by
      refine lt_of_le_of_ne (fun x hx =>
        Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hx)) ?_
      intro he
      obtain ⟨n,hn⟩ := hv i
      have aux (m : ℕ) (hm : (X i)^m ∈ J) : (1 : Ambient K) ∈ J := by
        induction m with
        | zero => simpa using hm
        | succ m ih =>
          apply ih
          rw [he,Submodule.mem_colon_singleton,smul_eq_mul,← pow_succ]
          exact hm
      exact hi (by simpa using Ideal.mul_mem_left J (X i) (aux _ hn))
    obtain ⟨h₃,h₄⟩ := closedParts_split hj (isHomogeneous_X K i)
    have ha := ih _ h₁ h₃ (fun i => Ideal.radical_mono h₁.le (hv i))
    have hb := ih _ h₂ h₄ (fun i => Ideal.radical_mono h₂.le (hv i))
    obtain ⟨b,hb⟩ := eventually_atTop.mp hb
    filter_upwards [ha,eventually_ge_atTop (b+1)] with t ht ht'
    obtain ⟨u,rfl⟩ : ∃ u, t = u+1 := ⟨t-1,by omega⟩
    rw [cyclicSplit hj (isHomogeneous_X K i),ht,hb _ (by omega),zero_add]

/-- §4.2. Enlarging a homogeneous kernel without changing it on the
four charts leaves the dimension test unchanged in every large degree. -/
lemma vertexDimension {N' : Submodule (Ambient K) (Vector5 K)} (hN' : QuotientKernel M p K N')
    (N : Submodule (Ambient K) (Vector5 K)) (hN : QuotientKernel M p K N) (hle : N ≤ N')
    (hv : ∀ x ∈ N', ∀ i : Fin 4, ∃ b : ℕ, (X i ^ b : Ambient K) • x ∈ N) :
    ∀ᶠ t : ℕ in atTop, quotientDimension M p K N t = quotientDimension M p K N' t := by
  induction N using IsNoetherian.induction with
  | _ N ih =>
    by_cases h : ∀ x ∈ N', ∀ n, weight p K n x → x ∈ N
    · have he : N' ≤ N := by
        rw [hN'.2.2]
        apply Submodule.span_le.mpr
        rintro x ⟨hx,n,hw⟩
        exact h x hx n hw
      rw [le_antisymm hle he]
      exact Eventually.of_forall fun _ => rfl
    push Not at h
    obtain ⟨x,hx,n,hw,hx'⟩ := h
    have ht := cyclicVertexTail _ (quotientColon hN hw).1 (fun i => by
      obtain ⟨b,hb⟩ := hv x hx i
      exact ⟨b,Submodule.mem_colon_singleton.mpr hb⟩)
    have hxx := hN'.2.1 x hx
    have hp := ih _ (adjoin_strict hx') (quotientAdjoin hN hxx hw)
      (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
      (fun y hy i => by
        obtain ⟨b,hb⟩ := hv y hy i
        exact ⟨b,(adjoin_strict hx').le hb⟩)
    obtain ⟨b,hb⟩ := eventually_atTop.mp ht
    filter_upwards [hp,eventually_ge_atTop (b+n)] with t ht ht'
    obtain ⟨u,rfl⟩ : ∃ u, t = u+n := ⟨t-n,by omega⟩
    rw [quotientSplit hN hxx hw,hb _ (by omega),add_zero,ht]

/-- Actual equality of the large weighted subspaces for kernels with
equal chart restrictions, including torsion supported at the vertex. -/
lemma weightedSaturation {N' : Submodule (Ambient K) (Vector5 K)}
    (hN : QuotientKernel M p K N) (hN' : QuotientKernel M p K N') (hle : N ≤ N')
    (hv : ∀ x ∈ N', ∀ i : Fin 4, ∃ b : ℕ, (X i ^ b : Ambient K) • x ∈ N) :
    ∀ᶠ t : ℕ in atTop, weightSlice p t N = weightSlice p t N' := by
  filter_upwards [vertexDimension hN' N hN hle hv] with t ht
  let : Module.Finite K (weightSlice p t N') := weightSlice_finite ..
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    obtain ⟨hy,hw⟩ := (mem_weightSlice _ _).mp hy
    exact (mem_weightSlice _ _).mpr ⟨hle hy,hw⟩
  have h := weightDimension hN t
  rw [ht] at h
  exact Nat.add_left_cancel (h.trans (weightDimension hN' t).symm)


end QuotientGrowth

section PuncturedBundle

variable {K : Type} [Field K] {P : Ideal (Ambient K)} {f g : IntegralForm}
  {θ x : Vector5 K} {N : Submodule (Ambient K) (Vector5 K)}

/-- On the reduced curve every equation vector lies generically in the
span of the chosen two, including the constant coefficient of (4.1).
The same clearing assertion holds for all their polynomial combinations. -/
lemma conormalColumns (hi : (ideal M K).IsPrime) (hle : ideal M K ≤ P)
    (hp : 200 ≤ p) (hc : Conormal M p K P f g) (hx : x ∈ relations M p K 1) :
    ∃ u ∉ ideal M K, ∃ a b : Ambient K, ∀ i,
      u*x i - a*vector p K f i - b*vector p K g i ∈ ideal M K := by
  let I := ideal M K
  have h1 : 1 ∉ I := fun h => hi.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  unfold relations at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨h,hh,rfl⟩
    · exact ⟨1,h1,0,0,fun i => by simpa using hx i⟩
    obtain ⟨u,hu,a,b,he⟩ := hc.generate h hh
    refine ⟨u^p,fun h => hu (hle (hi.mem_of_pow_mem p h)),a^p,b^p,fun i => ?_⟩
    obtain ⟨s,hs,hs'⟩ := hc.pullback h hh u a b he i
    have hs'' := Ideal.pow_le_pow_right (show 1 ≤ p/200 by omega) hs'
    rw [pow_one] at hs''
    exact (hi.mem_or_mem hs'').resolve_left fun h => hs (hle h)
  | zero => exact ⟨1,h1,0,0,fun _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,a,b,he⟩ := hx
    obtain ⟨v,hv,c,d,he'⟩ := hy
    refine ⟨u*v,hi.mul_notMem hu hv,v*a+u*c,v*b+u*d,fun i => ?_⟩
    convert I.add_mem (I.mul_mem_left v (he i)) (I.mul_mem_left u (he' i)) using 1
    rw [Pi.add_apply]
    ring
  | smul r x _ hx =>
    obtain ⟨u,hu,a,b,he⟩ := hx
    refine ⟨u,hu,r*a,r*b,fun i => ?_⟩
    convert I.mul_mem_left r (he i) using 1
    rw [Pi.smul_apply,smul_eq_mul]
    ring

/-- Independence in (4.3), retaining the carry when testing the constant.
The frame at any prime over I remains independent at the generic point. -/
lemma bundleIndependent (hi : (ideal M K).IsPrime) (hp : P.IsPrime) (hle : ideal M K ≤ P)
    (hlarge : 200 ≤ p) (hc : Conormal M p K P f g) (hθ : eulerFrame M p K P f g 1 θ)
    (a b : Ambient K) (he : a • constantVector K + b • θ ∈ relations M p K 1) :
    a ∈ ideal M K ∧ b ∈ ideal M K := by
  let I := ideal M K
  obtain ⟨u,hu,c,d,he⟩ := conormalColumns hi hle hlarge hc he
  have h (i : Fin 4) :
      c*vector p K f (some i) + d*vector p K g (some i) + (-(u*b))*θ (some i) ∈ I := by
    convert I.neg_mem (he (some i)) using 1
    simp only [Pi.add_apply,Pi.smul_apply,constantVector,smul_eq_mul,mul_zero,zero_add]
    ring
  have hv {x} (hx : vanishes K P (I^1) x) : x ∈ I := by
    obtain ⟨s,hs,hs'⟩ := hx
    rw [pow_one] at hs'
    exact (hi.mem_or_mem hs').resolve_left (fun h => hs (hle h))
  obtain ⟨hc',hd',hb⟩ := hθ.2.2 c d (-(u*b)) (fun i => memNear hp (by rw [pow_one]; exact h i))
  have hub : u*b ∈ I := I.neg_mem_iff.mp (hv hb)
  refine ⟨(hi.mem_or_mem ?_).resolve_left hu,(hi.mem_or_mem hub).resolve_left hu⟩
  convert I.sub_mem (I.add_mem (I.add_mem (he none) (I.mul_mem_right (vector p K f none) (hv hc')))
    (I.mul_mem_right (vector p K g none) (hv hd'))) (I.mul_mem_right (θ none) hub) using 1
  simp only [Pi.add_apply,Pi.smul_apply,constantVector,smul_eq_mul,mul_one]
  ring

/-- The frame at P generates the radial module after inverting one
element outside P. Its constant coefficient is read after both carries. -/
lemma bundleExpansion (hi : (ideal M K).IsPrime) (hp : P.IsPrime) (hle : ideal M K ≤ P)
    (hf : f ∈ Equations M) (hg : g ∈ Equations M) (hθ : eulerFrame M p K P f g 1 θ)
    (hx : x ∈ radialKernel M p K 1) :
    ∃ u ∉ P, ∃ a b : Ambient K, u • x - (a • constantVector K + b • θ) ∈ relations M p K 1 := by
  obtain ⟨u,hu,c,d,b,he⟩ := hθ.2.1 x (memNear hp hx)
  let L := relations M p K 1
  let v := u • x - c • vector p K f - d • vector p K g - b • θ
  have hv : v - v none • constantVector K ∈ L := by
    apply Submodule.subset_span
    left
    intro i
    cases i with
    | none => simp [constantVector]
    | some i =>
      obtain ⟨r,hr,he'⟩ := he i
      rw [pow_one] at he' ⊢
      simpa [v,constantVector] using (hi.mem_or_mem he').resolve_left (fun h => hr (hle h))
  have hrel (f) (hf : f ∈ Equations M) : vector p K f ∈ L :=
    Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩)
  refine ⟨u,hu,v none,b,?_⟩
  convert L.add_mem (L.add_mem hv (L.smul_mem c (hrel f hf))) (L.smul_mem d (hrel g hg)) using 1
  unfold v
  abel

/-- The kernel presenting the Euler quotient in (4.3). -/
def eulerRelations (M : Model) (p : ℕ) (K : Type) [Field K] :=
  relations M p K 1 ⊔ Submodule.span (Ambient K) {constantVector K}

/-- On the punctured cone both E' and its quotient by the constant are
torsion free. A generic relation therefore vanishes on each chart. -/
lemma bundleTorsionFree (hi : (ideal M K).IsPrime) (hlarge : 200 ≤ p) (hb : Bundle M p K)
    (hN : QuotientKernel M p K N)
    (hkind : N = relations M p K 1 ∨ N = eulerRelations M p K)
    (hx : x ∈ radialKernel M p K 1) {r : Ambient K} (hr : r ∉ ideal M K)
    (hrx : r • x ∈ N) (i : Fin 4) : ∃ b : ℕ, (X i ^ b : Ambient K) • x ∈ N := by
  suffices X i ∈ (N.colon {x}).radical by
    obtain ⟨b,hb⟩ := this
    exact ⟨b,Submodule.mem_colon_singleton.mp hb⟩
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro Q hQ
  by_contra haway
  have hle : ideal M K ≤ Q := fun f hf => hQ.1
    (Submodule.mem_colon_singleton.mpr ((weightImage_finite hN).2 f hf x))
  obtain ⟨f,hf,g,hg,hc,_,_,θ,_,hθ⟩ := hb Q hQ.2 hle ⟨i,haway⟩
  obtain ⟨u,hu,a,b,he⟩ := bundleExpansion hi hQ.2 hle hf hg hθ hx
  apply hu
  apply hQ.1
  rw [Submodule.mem_colon_singleton]
  let L := relations M p K 1
  have ht : r • (a • constantVector K + b • θ) ∈ N := by
    have h := N.sub_mem (N.smul_mem u hrx) (N.smul_mem r (hN.1 he))
    rwa [smul_sub,smul_comm r u,sub_sub_cancel] at h
  rw [smul_add,← mul_smul,← mul_smul] at ht
  suffices a • constantVector K + b • θ ∈ N by simpa using N.add_mem (hN.1 he) this
  rcases hkind with h | h
  · rw [h] at ht
    obtain ⟨ha,hb⟩ := bundleIndependent hi hQ.2 hle hlarge hc hθ _ _ ht
    exact N.add_mem ((weightImage_finite hN).2 _ ((hi.mem_or_mem ha).resolve_left hr) _)
      ((weightImage_finite hN).2 _ ((hi.mem_or_mem hb).resolve_left hr) _)
  rw [h] at ht
  obtain ⟨y,hy,z,hz,heq⟩ := Submodule.mem_sup.mp ht
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hy' : (r*a-d) • constantVector K + (r*b) • θ ∈ L := by
    rw [sub_smul,sub_add_eq_add_sub,← heq,add_sub_cancel_right]
    exact hy
  have hb' := (bundleIndependent hi hQ.2 hle hlarge hc hθ _ _ hy').2
  refine N.add_mem ?_ ((weightImage_finite hN).2 _ ((hi.mem_or_mem hb').resolve_left hr) _)
  rw [h]
  exact Submodule.mem_sup.mpr ⟨0,L.zero_mem,_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,zero_add _⟩

/-- Generic independence of the constant slot, including after imposing
every integral equation. -/
lemma constantColon (hi : (ideal M K).IsPrime) (ha : ∃ i, X i ∉ ideal M K)
    (hlarge : 200 ≤ p) (hb : Bundle M p K) :
    (relations M p K 1).colon {constantVector K} = ideal M K := by
  obtain ⟨f,_,g,_,hc,_,_,θ,_,hθ⟩ := hb _ hi le_rfl ha
  ext r
  rw [Submodule.mem_colon_singleton]
  constructor
  · intro hr
    exact (bundleIndependent hi hi le_rfl hlarge hc hθ r 0 (by simpa using hr)).1
  intro hr
  apply Submodule.subset_span
  left
  intro i
  rw [pow_one]
  exact Ideal.mul_mem_right _ _ hr

/-- A quotient that already has the maximum rank allowed by a set of
generic generators adds only generically vanishing relations. -/
lemma sameRankGeneric (hm : M.Valid d a) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {L : Submodule (Ambient K) (Vector5 K)} (hL : QuotientKernel M p K L)
    (hN : QuotientKernel M p K N) (hle : L ≤ N)
    {z : Fin 2 → Vector5 K} {s : Finset (Fin 2)} (hs : genericGenerators M p L z s)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
      (s.card : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e)
    (hx : x ∈ N) : ∃ u ∉ ideal M K, u • x ∈ L := by
  by_contra! h
  have hc : L.colon {x} = ideal M K := by
    ext u
    rw [Submodule.mem_colon_singleton]
    exact ⟨fun hu => by_contra fun hu' => h u hu' hu,fun hu => (weightImage_finite hL).2 u hu x⟩
  obtain ⟨i,his,hs'⟩ := removeGenerator hi hL hs (hN.2.1 _ hx) hc
  have hg : genericGenerators M p N z (s.erase i) := by
    have hle' : L ⊔ Submodule.span (Ambient K) {x} ≤ N :=
      sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    intro y hy
    obtain ⟨u,hu,b,hb⟩ := hs' y hy
    exact ⟨u,hu,b,hle' hb⟩
  obtain ⟨r,hr,f,hf,_⟩ := quotientGrowth M p hi he N hN z _ hg
  have heq := (quotientCoefficients hm _ hq hf).1
  exact (Finset.card_erase_lt_of_mem his).not_ge (heq.symm ▸ hr)

/-- Same-rank quotients of the two locally free presentations agree with
them at every point and in every sufficiently large degree. -/
lemma sameRankTail (hm : M.Valid d a) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hlarge : 200 ≤ p) (hb : Bundle M p K)
    {L : Submodule (Ambient K) (Vector5 K)} (hL : QuotientKernel M p K L)
    (hkind : L = relations M p K 1 ∨ L = eulerRelations M p K)
    (hN : QuotientKernel M p K N) (hle : L ≤ N)
    {z : Fin 2 → Vector5 K} {s : Finset (Fin 2)} (hs : genericGenerators M p L z s)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
      (s.card : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e) :
    ∀ᶠ t : ℕ in atTop, quotientDimension M p K L t = quotientDimension M p K N t := by
  have hv (x) (hx : x ∈ N) (i : Fin 4) : ∃ b : ℕ, (X i ^ b : Ambient K) • x ∈ L := by
    obtain ⟨u,hu,he⟩ := sameRankGeneric hm hi he hL hN hle hs hq hx
    exact bundleTorsionFree hi hlarge hb hL hkind (hN.2.1 _ hx) hu he i
  filter_upwards [weightedSaturation hL hN hle hv] with t ht
  have h := weightDimension hL t
  rw [ht] at h
  exact Nat.add_right_cancel (h.trans (weightDimension hN t).symm)

/-- The first-layer presentation is itself an admissible kernel. -/
lemma relationsKernel [Fact p.Prime] [CharP K p] (M : Model) :
    QuotientKernel M p K (relations M p K 1) := by
  have h := weightedRelations (K := K) M (Fact.out : p.Prime).pos
  exact ⟨le_rfl,fun _ hx => h.1 hx,(span_weight_iff _ _).mpr h.2⟩

/-- §4.2, p. 17. Rank two and the rank-one branch killing the constant
both have the degree of the same Euler quotient. Subtract one copy of A
in rank two using the exact, unshifted constant section. -/
lemma eulerDegreeBranch [Fact p.Prime] [CharP K p] (hm : M.Valid d a)
    (hi : (ideal M K).IsPrime) (ha : ∃ i, X i ∉ ideal M K)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hlarge : 200 ≤ p) (hb : Bundle M p K) (hN : QuotientKernel M p K N)
    {r : ℕ} {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
      (r : ℤ) * ((M.D : ℤ)*t + 1 - M.g) + e)
    (hcase : r = 2 ∨ (r = 1 ∧ constantVector K ∈ N)) :
    ∀ᶠ t : ℕ in atTop, (quotientDimension M p K (eulerRelations M p K) t : ℤ) =
      (M.D : ℤ)*t + 1 - M.g + e := by
  have hL := relationsKernel (p := p) (K := K) M
  obtain ⟨z,hz⟩ := bundleGenerators hi ha hb hL
  have hc := constantColon hi ha hlarge hb
  have hx : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hw : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  rcases hcase with rfl | ⟨rfl,hc'⟩
  · have ht := sameRankTail hm hi he hlarge hb hL (Or.inl rfl) hN hN.1 hz
      (e := e) (by simpa using hq)
    filter_upwards [ht,hq,he] with t ht hq he
    have h := quotientSplit hL hx hw t
    rw [hc,add_zero,ht] at h
    rw [h,Nat.cast_add,he] at hq
    unfold eulerRelations
    push_cast at hq
    linarith
  obtain ⟨i,hi',hs⟩ := removeGenerator hi hL hz hx hc
  have hle : eulerRelations M p K ≤ N :=
    sup_le hN.1 ((Submodule.span_singleton_le_iff_mem _ _).mpr hc')
  have ht := sameRankTail hm hi he hlarge hb (quotientAdjoin hL hx hw) (Or.inr rfl) hN hle hs
    (e := e) (by simpa [Finset.card_erase_of_mem hi'] using hq)
  filter_upwards [ht,hq] with t ht hq
  unfold eulerRelations
  rw [ht,hq,Nat.cast_one,one_mul]

end PuncturedBundle

section NormalizeLine

variable {K : Type} [Field K] {N : Submodule (Ambient K) (Vector5 K)}

/-- The homogeneous vector for the i-th differential in the r-th chart.
Its weight is 2p before dividing by the r-th coordinate to power 2p. -/
def ratioVector (p : ℕ) (K : Type) [Field K] (r i : Fin 4) : Vector5 K :=
  Pi.single (some i) (X r^p) - Pi.single (some r) (X i^p)

/-- The ratio vector already lies in the radial kernel over the polynomial ring. -/
lemma ratioVector_spec (M : Model) (p : ℕ) (K : Type) [Field K] (r i : Fin 4) :
    ratioVector p K r i ∈ radialKernel M p K 1 ∧ weight p K (p+p) (ratioVector p K r i) := by
  have h (r i : Fin 4) : weight p K (p+p) (Pi.single (some i) (X r^p)) := by
    refine ⟨by simp [isHomogeneous_zero],fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      exact Or.inr ⟨by omega,by simpa using (isHomogeneous_X K r).pow p⟩
    exact Or.inl (by simp [hj])
  refine ⟨?_,(weight_add_sub (h r i) (h i r)).2⟩
  change radial p K (ratioVector p K r i) ∈ ideal M K ^ 1
  simp [radial,ratioVector,Pi.single_apply,mul_sub,Finset.sum_sub_distrib,
    mul_ite,mul_comm (X r^p)]

/-- Restore a radial vector from the four ratio vectors, the constant
vector and its radial coefficient. This identity precedes any quotient. -/
lemma ratioDecompose (p : ℕ) (r : Fin 4) (x : Vector5 K) :
    (X r^p : Ambient K) • x =
      (X r^p * x none) • constantVector K + ∑ i, x (some i) • ratioVector p K r i +
        Pi.single (some r) (radial p K x) := by
  funext i
  cases i with
  | none => simp [Finset.sum_apply,constantVector,ratioVector]
  | some j =>
    simp only [Pi.smul_apply,Pi.add_apply,constantVector,smul_eq_mul,mul_zero,zero_add,
      Finset.sum_apply,ratioVector,Pi.sub_apply,Pi.single_apply,Option.some.injEq,
      mul_sub,Finset.sum_sub_distrib,mul_ite]
    by_cases h : j = r
    · subst j
      simp [radial,mul_comm]
    simp [h,mul_comm]

/-- Denominators read from the cokernel can be taken homogeneous. Taking
the complementary component of the coefficient preserves the same equation. -/
lemma homogeneousDenominator (hN : QuotientKernel M p K N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    {x : Vector5 K} {n : ℕ} (hx : x ∈ radialKernel M p K 1) (hw : weight p K n x) :
    ∃ m : ℕ, ∃ u ∉ ideal M K, ∃ v : Ambient K, u.IsHomogeneous m ∧ v.IsHomogeneous (m+n) ∧
      u • x - v • constantVector K ∈ N := by
  have hc : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hd' : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  obtain ⟨u,hu,hux⟩ := lineDenominator (quotientAdjoin hN hc hd') he hd hq hx hw
  obtain ⟨m,hm⟩ : ∃ m, homogeneousComponent m u ∉ ideal M K := by
    by_contra! h
    apply hu
    rw [← sum_homogeneousComponent u]
    exact Ideal.sum_mem _ fun i _ => h i
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hux
  obtain ⟨v,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have ht : u • x - v • constantVector K ∈ N := by rw [← hab,add_sub_cancel_right]; exact ha
  have ht' := kernelPart hN ht (m+n)
  rw [map_sub,weightPart_smul hw,weightPart_smul hd',ite_eq_left (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel,Nat.sub_zero] at ht'
  exact ⟨m,_,hm,_,homogeneousComponent_isHomogeneous ..,homogeneousComponent_isHomogeneous ..,ht'⟩

/-- A common denominator for the four ratios, with the radial ambiguity
fixed by setting the r-th numerator to zero. -/
lemma ratioDenominators (hi : (ideal M K).IsPrime) (hN : QuotientKernel M p K N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    (r : Fin 4) :
    ∃ m : ℕ, ∃ u ∉ ideal M K, ∃ w : Fin 4 → Ambient K, u.IsHomogeneous m ∧ w r = 0 ∧
      ∀ i, (w i).IsHomogeneous (m+(p+p)) ∧
        u • ratioVector p K r i - w i • constantVector K ∈ N := by
  choose n f hf g hdeg hg heq using fun i => homogeneousDenominator hN he hd hq
    (ratioVector_spec M p K r i).1 (ratioVector_spec M p K r i).2
  have hprod (s : Finset (Fin 4)) : (∏ i ∈ s, f i).IsHomogeneous (∑ i ∈ s, n i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (isHomogeneous_one (Fin 4) K)
    | @insert i s h ih =>
      rw [Finset.prod_insert h,Finset.sum_insert h]
      exact (hdeg i).mul ih
  let u := ∏ i, f i
  have hu : u ∉ ideal M K := by
    intro h
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hf i hi
  refine ⟨_,u,hu,fun i => if i = r then 0 else (∏ j ∈ Finset.univ.erase i, f j)*g i,
    hprod Finset.univ,by simp,fun i => ?_⟩
  by_cases h : i = r
  · subst i
    simp [ratioVector,isHomogeneous_zero]
  simp only [ite_eq_right h]
  constructor
  · have h := (hprod (Finset.univ.erase i)).mul (hg i)
    rwa [← add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ i)] at h
  have h' := N.smul_mem (∏ j ∈ Finset.univ.erase i, f j) (heq i)
  rw [smul_sub,← mul_smul,← mul_smul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)] at h'
  exact h'

/-- After clearing the common denominator, evaluation on a radial vector
is ordinary evaluation on all five coefficients. -/
lemma ratioEvaluate (hN : QuotientKernel M p K N) (r : Fin 4)
    {u : Ambient K} {w : Fin 4 → Ambient K}
    (he : ∀ i, u • ratioVector p K r i - w i • constantVector K ∈ N)
    {x : Vector5 K} (hx : x ∈ radialKernel M p K 1) :
    (u*X r^p) • x - (u*X r^p*x none + ∑ i, x (some i)*w i) • constantVector K ∈ N := by
  have hrad : u • (Pi.single (some r) (radial p K x) : Vector5 K) ∈ N := by
    apply N.smul_mem
    apply hN.1
    apply Submodule.subset_span
    left
    intro i
    by_cases hi : i = some r
    · subst i
      rw [Pi.single_eq_same]
      exact hx
    simp [hi]
  have hsum : (∑ i, x (some i) • (u • ratioVector p K r i - w i • constantVector K)) ∈ N :=
    N.sum_mem fun i _ => N.smul_mem _ (he i)
  rw [mul_smul,ratioDecompose,smul_add,smul_add,add_smul,Finset.sum_smul,Finset.smul_sum]
  simp only [smul_sub,Finset.sum_sub_distrib,← mul_smul,mul_comm _ u] at hsum
  convert N.add_mem hsum hrad using 1
  simp only [← mul_smul,mul_assoc]
  abel

/-- §4.2, (4.4). On a nonempty chart at r, normalize the functional to be
one on the constant and zero on the r-th differential. For homogeneous
radial vectors its vanishing is equivalent to membership in the given
pure kernel. Both assertions refer to the same quotient. -/
lemma normalizedLine (hi : (ideal M K).IsPrime) (hN : QuotientKernel M p K N)
    (hp : pureKernel M p N) (hc : constantVector K ∉ N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    (r : Fin 4) (hr : X r ∉ ideal M K) :
    ∃ m : ℕ, ∃ u ∉ ideal M K, ∃ w : Fin 4 → Ambient K, u.IsHomogeneous m ∧ w r = 0 ∧
      (∀ i, (w i).IsHomogeneous (m+(p+p)) ∧
        u • ratioVector p K r i - w i • constantVector K ∈ N) ∧
      ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
        (x ∈ N ↔ u*X r^p*x none + ∑ i, x (some i)*w i ∈ ideal M K) := by
  obtain ⟨m,u,hu,w,hd',hr',hw⟩ := ratioDenominators hi hN he hd hq r
  refine ⟨m,u,hu,w,hd',hr',hw,fun x hx t ht => ?_⟩
  have h := ratioEvaluate hN r (fun i => (hw i).2) hx
  have hconst := hp (constantVector K) (by simp [radialKernel,radial,constantVector])
    0 ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩ hc
  constructor
  · intro hx'
    rw [← hconst,Submodule.mem_colon_singleton]
    have h' := N.sub_mem (N.smul_mem (u*X r^p) hx') h
    rw [sub_sub_cancel] at h'
    exact h'
  intro hj
  have hy := N.add_mem h ((weightImage_finite hN).2 _ hj (constantVector K))
  rw [sub_add_cancel] at hy
  by_contra hx'
  exact hi.mul_notMem hu (fun h => hr (hi.mem_of_pow_mem p h))
    ((hp x hx t ht hx') ▸ Submodule.mem_colon_singleton.mpr hy)

/-- In the homogeneous coordinates of a field-valued generic point the
derivative slots may be divided by the constant coefficient. -/
lemma lineEquation [Fact p.Prime] {F : Type} [Field F] [Algebra K F]
    (hN : QuotientKernel M p K N) {u : Ambient K} {w : Fin 4 → Ambient K}
    {r : Fin 4} (htest : ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
      (x ∈ N ↔ u*X r^p*x none + ∑ i, x (some i)*w i ∈ ideal M K))
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hu : u ∉ ideal M K) (hr : X r ∉ ideal M K) (f : IntegralForm) (hf : f ∈ Equations M) :
    SixStep.ev y f = 0 ∧
    SixStep.ev y (carry p f) +
      ∑ i, SixStep.ev y (pderiv i f)^p * (aeval y (w i)/(aeval y u * y r^p)) = 0 := by
  have ev (g : IntegralForm) : aeval y (reduce K g) = SixStep.ev y g := by
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
  refine ⟨by rw [← ev,hy]; exact Ideal.subset_span ⟨f,hf,rfl⟩,?_⟩
  have h : vector p K f ∈ N := hN.1 (Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩))
  obtain ⟨n,hn⟩ := hf.1
  have he := (hy _).mpr ((htest _ (hN.2.1 _ h) _ (vectorWeight hn p K)).mp h)
  simp only [map_add,map_sum,map_mul,map_pow,aeval_X,vector,ev] at he
  have hv : y r ≠ 0 := by simpa using mt (hy (X r)).mp hr
  have hne := mul_ne_zero (mt (hy u).mp hu) (pow_ne_zero p hv)
  apply mul_left_cancel₀ hne
  rw [mul_zero,mul_add,Finset.mul_sum]
  convert he using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_div_cancel₀ _ hne]

/-- Rescaling to the actual chart denominator commutes with (4.4).
Weights p·deg f and p·(deg f−1) give exactly the additional factor r⁻ᵖ. -/
lemma dehomogenizeLine [Fact p.Prime] {F : Type} [Field F] (y w : Fin 4 → F)
    (r : Fin 4) (f : IntegralForm) {n : ℕ} (hf : f.IsHomogeneous n)
    (h : SixStep.ev y f = 0 ∧
      SixStep.ev y (carry p f) + ∑ i, SixStep.ev y (pderiv i f)^p * w i = 0) :
    let z := fun i => y i / y r
    SixStep.ev z f = 0 ∧
      SixStep.ev z (carry p f) + ∑ i, SixStep.ev z (pderiv i f)^p * (w i / y r^p) = 0 := by
  intro z
  have hscale {g : IntegralForm} {t : ℕ} (hg : g.IsHomogeneous t) :
      SixStep.ev z g = (y r)⁻¹^t * SixStep.ev y g := by
    rw [show z = fun i => (y r)⁻¹*y i from funext fun i => div_eq_inv_mul ..]
    exact scaleHomogeneous y _ hg
  refine ⟨by rw [hscale hf,h.1,mul_zero],?_⟩
  rw [hscale (homogeneousCarry hf p)]
  have he := congrArg ((y r)⁻¹^(p*n) * ·) h.2
  rw [mul_add,Finset.mul_sum,mul_zero] at he
  refine Eq.trans ?_ he
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases n with
  | zero =>
    have he := homogeneousComponent_of_mem (m := 0) ((mem_homogeneousSubmodule _ _).mpr hf)
    rw [homogeneousComponent_zero,ite_eq_left rfl] at he
    rw [show pderiv i f = 0 by rw [← he,pderiv_C]]
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | succ n =>
    rw [hscale hf.pderiv,Nat.add_sub_cancel,mul_pow,← pow_mul,Nat.mul_succ,pow_add,
      mul_comm n p,div_eq_mul_inv,inv_pow]
    ring


variable {F : Type} [Field F] [Algebra K F] [Fact p.Prime] [CharP F p]

omit [CharP F p] in
/-- In characteristic p the p-th iterate is again a derivation. On
endomorphisms, taking a commutator is the difference of commuting left
and right multiplications. Apply the binomial theorem to that difference. -/
lemma iterateDerivation [CharP K p] (D : Derivation K F F) :
    ∃ T : Derivation K F F, ∀ x, T x = D^[p] x := by
  let A := Module.End K F
  let d : A := D.toLinearMap
  let l : Module.End K A := LinearMap.mulLeft K d
  let r : Module.End K A := LinearMap.mulRight K d
  let : CharP (Module.End K A) p := CharP.of_ringHom_of_ne_zero
    (algebraMap K _) p (Fact.out : p.Prime).ne_zero
  have hcomm : Commute l r := by
    apply LinearMap.ext
    intro f
    exact (mul_assoc d f d).symm
  have hl (n : ℕ) (f : A) : (l^n) f = d^n*f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ',mul_assoc]
      rfl
  have hr (n : ℕ) (f : A) : (r^n) f = f*d^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,pow_succ,← mul_assoc]
      rfl
  have had (n : ℕ) (x : F) :
      ((l-r)^n) (LinearMap.mulLeft K x) = LinearMap.mulLeft K (D^[n] x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,Function.iterate_succ_apply']
      apply LinearMap.ext
      intro y
      change D (D^[n] x*y) - D^[n] x*D y = D (D^[n] x)*y
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_sub_cancel_left,mul_comm]
  have hd (x y : F) : (d^p) (x*y) = x • (d^p) y + y • (d^p) x := by
    have h := had p x
    rw [sub_pow_char_of_commute (R := Module.End K A) (x := l) (y := r) p hcomm,LinearMap.sub_apply,hl,hr] at h
    have he := DFunLike.congr_fun h y
    change (d^p) (x*y) - x*(d^p) y = D^[p] x*y at he
    rw [smul_eq_mul,smul_eq_mul,← sub_eq_iff_eq_add',he,Module.End.pow_apply]
    exact mul_comm ..
  exact ⟨Derivation.mk' (d^p) hd,fun x => Module.End.pow_apply d p x⟩

include p in
/-- Extend a polynomial tangent derivation to a field of fractions.
Writing every denominator as a p-th power makes the rule independent
of the chosen fraction by a single cross multiplication. -/
lemma tangentFraction (φ : Ambient K →ₐ[K] F)
    (hs : ∀ z : F, ∃ a b : Ambient K, φ b ≠ 0 ∧ φ a = z * φ b)
    (D : Derivation K (Ambient K) (Ambient K)) (hd : ∀ a, φ a = 0 → φ (D a) = 0) :
    ∃ T : Derivation K F F, ∀ a, T (φ a) = φ (D a) := by
  have hs' (z : F) : ∃ a b : Ambient K, φ b ≠ 0 ∧ φ a = z * φ b ^ p := by
    obtain ⟨a,b,hb,he⟩ := hs z
    refine ⟨a*b^(p-1),b,hb,?_⟩
    rw [map_mul,map_pow,he,mul_assoc,← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  choose a b hb he using hs'
  let T := fun z => φ (D (a z)) / φ (b z)^p
  have hd' (x y : Ambient K) : φ (D (x*y^p)) = φ (D x)*φ y^p := by
    rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
      map_add,map_mul,map_mul,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul,
      mul_zero,zero_add,smul_eq_mul,map_mul,map_pow,mul_comm]
  have rule (z : F) (x y : Ambient K) (_hy : φ y ≠ 0) (hx : φ x = z * φ y^p) :
      T z * φ y^p = φ (D x) := by
    have h := hd (a z*y^p-x*b z^p) (by rw [map_sub,map_mul,map_mul,map_pow,map_pow,he,hx]; ring)
    rw [map_sub,map_sub,hd',hd',sub_eq_zero] at h
    unfold T
    rw [div_mul_eq_mul_div,h,mul_div_cancel_right₀ _ (pow_ne_zero _ (hb z))]
  have hφ (x) : T (φ x) = φ (D x) := by
    simpa using rule (φ x) x 1 (by simp) (by simp)
  have ha (x y : F) : T (x+y) = T x + T y := by
    have h := rule (x+y) (a x*b y^p + a y*b x^p) (b x*b y)
      (by rw [map_mul]; exact mul_ne_zero (hb x) (hb y)) (by
        rw [map_add,map_mul,map_mul,map_mul,map_pow,map_pow,mul_pow,he,he]; ring)
    rw [map_add,map_add,hd',hd',← rule x _ _ (hb x) (he x),← rule y _ _ (hb y) (he y)] at h
    apply mul_right_cancel₀ (pow_ne_zero p (mul_ne_zero (hb x) (hb y)))
    rw [← map_mul,h,map_mul,mul_pow]
    ring
  have hm (x y : F) : T (x*y) = x*T y + y*T x := by
    have h := rule (x*y) (a x*a y) (b x*b y)
      (by rw [map_mul]; exact mul_ne_zero (hb x) (hb y)) (by rw [map_mul,map_mul,mul_pow,he,he]; ring)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_mul,
      ← rule x _ _ (hb x) (he x),← rule y _ _ (hb y) (he y),he,he] at h
    apply mul_right_cancel₀ (pow_ne_zero p (mul_ne_zero (hb x) (hb y)))
    rw [h,mul_pow]
    ring
  let L : F →ₗ[K] F :=
    { toFun := T
      map_add' := ha
      map_smul' := by
        intro c x
        rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,hm,← φ.commutes,hφ,
          Derivation.map_algebraMap,map_zero,mul_zero,add_zero] }
  exact ⟨Derivation.mk' L hm,hφ⟩

omit [CharP F p] in
/-- The minor is still nonzero at the geometric generic point. Project
back along a linear retraction fixing the prime field. -/
lemma genericMinor [Algebra (ZMod p) K] (hm : M.Valid d a) (hr : Reduction M p) :
    reduce K M.minor ∉ ideal M K := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have hi : ι (reduce (ZMod p) M.minor) = reduce K M.minor := by
    simp only [ι,reduce,MvPolynomial.map_map,RingHom.ext_int _ (Int.castRingHom K)]
  have he : Ideal.map ι (ideal M (ZMod p)) = ideal M K := by
    simpa only [pow_one] using fibreIdeal (k := ZMod p) (K := K) M 1
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  have hf (f : Ambient (ZMod p)) : fibrePart L (ι f) = f := by
    ext e
    change L ((ι f).coeff e) = f.coeff e
    rw [show (ι f).coeff e = _ from coeff_map _ _ _]
    exact DFunLike.congr_fun hL _
  intro hx
  rw [← hi,← he] at hx
  have h := (fibrePart_mem_iff _ _).mp hx L
  rw [hf] at h
  exact (projectedGeneric hm hr).2 h

omit [CharP F p] in
/-- Differentiate in the second pencil coordinate, keeping the first
fixed. Cramer's rule uses precisely the two projected integral equations.
The generation clause of good reduction makes the derivation tangent
to the entire geometric ideal. -/
lemma pencilTangent [Algebra (ZMod p) K] (hm : M.Valid d a) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) :
    ∃ D : Derivation K (Ambient K) (Ambient K), D (X 0) = 0 ∧
      D (X 1) = reduce K M.minor ∧ ∀ x ∈ ideal M K, D x ∈ ideal M K := by
  let f := reduce K (M.eqn 0)
  let g := reduce K (M.eqn 1)
  let D : Derivation K (Ambient K) (Ambient K) :=
    (pderiv 2 f * pderiv 3 g - pderiv 3 f * pderiv 2 g) • pderiv 1 -
    (pderiv 1 f * pderiv 3 g - pderiv 3 f * pderiv 1 g) • pderiv 2 -
    (pderiv 2 f * pderiv 1 g - pderiv 1 f * pderiv 2 g) • pderiv 3
  have hdf : D f = 0 := by simp only [D,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]; ring
  have hdg : D g = 0 := by simp only [D,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]; ring
  refine ⟨D,?_,?_,?_⟩
  · simp [D,pderiv_X]
  · simp [D,pderiv_X,f,g,reduce,Model.minor,pderiv_map]
  let I := ideal M K
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  let Q := I.comap ι
  have hmap (h : IntegralForm) : ι (reduce (ZMod p) h) = reduce K h := by
    simp only [ι,reduce,MvPolynomial.map_map,RingHom.ext_int _ (Int.castRingHom K)]
  have hle : ideal M (ZMod p) ≤ Q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨h,hh,rfl⟩
    change ι _ ∈ I
    rw [hmap]
    exact Ideal.subset_span ⟨h,hh,rfl⟩
  have hm' : reduce (ZMod p) M.minor ∉ Q := by
    change ι _ ∉ I
    rw [hmap]
    exact genericMinor hm hr
  have hf : f ∈ I := Ideal.subset_span ⟨_,hr.equations 0,rfl⟩
  have hg : g ∈ I := Ideal.subset_span ⟨_,hr.equations 1,rfl⟩
  intro x hx
  unfold ideal at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,hh,rfl⟩ := hx
    obtain ⟨u,hu,he⟩ := hr.generate Q (hi.comap ι) hle hm' (reduce (ZMod p) h)
      (Ideal.subset_span ⟨h,hh,rfl⟩)
    have hs : Set.range (fun i => reduce (ZMod p) (M.eqn i)) =
        {reduce (ZMod p) (M.eqn 0),reduce (ZMod p) (M.eqn 1)} := by
      ext x
      simp [Fin.exists_fin_two,eq_comm]
    rw [hs,Ideal.mem_span_pair] at he
    obtain ⟨a,b,he⟩ := he
    have he' := congrArg ι he
    rw [map_add,map_mul,map_mul,map_mul,hmap,hmap,hmap] at he'
    change ι a*f+ι b*g = ι u*reduce K h at he'
    have ht := congrArg D he'
    simp only [map_add,Derivation.leibniz,hdf,hdg,smul_eq_mul,mul_zero,zero_add] at ht
    refine (hi.mem_or_mem (x := ι u) ?_).resolve_left hu
    have h₀ : reduce K h ∈ I := Ideal.subset_span ⟨_,hh,rfl⟩
    have h₁ := I.add_mem (I.mul_mem_right (D (ι a)) hf) (I.mul_mem_right (D (ι b)) hg)
    rw [ht] at h₁
    simpa using I.sub_mem h₁ (I.mul_mem_right (D (ι u)) h₀)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact I.add_mem hx hy
  | smul a x hx hd =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact I.add_mem (I.mul_mem_left a hd) (I.mul_mem_right _ hx)


omit [CharP F p] in
/-- The projected minor makes a derivation over both pencil variables
zero on the whole homogeneous fraction field. -/
lemma pencilRigid [Algebra (ZMod p) K] (hm : M.Valid d a) (hr : Reduction M p)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hs : ∀ z : F, ∃ a b : Ambient K, aeval y b ≠ 0 ∧ aeval y a = z * aeval y b)
    (T : Derivation K F F) (h₀ : T (y 0) = 0) (h₁ : T (y 1) = 0) (z : F) : T z = 0 := by
  have ev (g : IntegralForm) : aeval y (reduce K g) = SixStep.ev y g := by
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
  have hn : SixStep.ev y M.minor ≠ 0 := by
    rw [← ev]
    exact mt (hy _).mp (genericMinor hm hr)
  simp only [Model.minor,map_sub,map_mul] at hn
  have h (j : Fin 2) : SixStep.ev y (pderiv 2 (M.eqn j)) * T (y 2) +
      SixStep.ev y (pderiv 3 (M.eqn j)) * T (y 3) = 0 := by
    have e : SixStep.ev y (M.eqn j) = 0 := by
      rw [← ev,hy]
      exact Ideal.subset_span ⟨_,hr.equations j,rfl⟩
    simpa only [chartDerivative,Fin.sum_univ_four,h₀,h₁,mul_zero,zero_add,map_zero]
      using congrArg T e
  have h₂ : T (y 2) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination SixStep.ev y (pderiv 3 (M.eqn 1)) * h 0 -
      SixStep.ev y (pderiv 3 (M.eqn 0)) * h 1
  have h₃ : T (y 3) = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination SixStep.ev y (pderiv 2 (M.eqn 0)) * h 1 -
      SixStep.ev y (pderiv 2 (M.eqn 1)) * h 0
  have ht (i : Fin 4) : T (y i) = 0 := by fin_cases i <;> assumption
  have hp (f : Ambient K) : T (aeval y f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp [hf,hg]
    | mul_X f j hf => simp [Derivation.leibniz,hf,ht]
  obtain ⟨a,b,hb,he⟩ := hs z
  have hz := congrArg T he
  rw [hp,Derivation.leibniz,hp,smul_zero,zero_add,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left hb

/-- The normalized pencil parameter has a differentiation with zero
p-th iterate on every possible correction term in (4.4). -/
lemma pencilDerivation [Algebra (ZMod p) K] [CharP K p] (hm : M.Valid d a)
    (hr : Reduction M p) (hi : (ideal M K).IsPrime) (h₀ : X 0 ∉ ideal M K)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hs : ∀ z : F, ∃ a b : Ambient K, aeval y b ≠ 0 ∧ aeval y a = z * aeval y b) :
    ∃ D : Derivation K F F, D (y 1 / y 0) = 1 ∧ ∀ z, D^[p] z = 0 := by
  obtain ⟨L,hx,hy',ht⟩ := pencilTangent hm hr hi
  obtain ⟨T,hT⟩ := tangentFraction (p := p) (aeval y) hs L
    (fun a ha => (hy _).mpr (ht _ ((hy _).mp ha)))
  let c := aeval y (reduce K M.minor)
  have hc : c ≠ 0 := mt (hy _).mp (genericMinor hm hr)
  have hy₀ : y 0 ≠ 0 := by simpa using mt (hy (X 0)).mp h₀
  let D := (y 0 / c) • T
  have hD₀ : D (y 0) = 0 := by
    have h := hT (X 0)
    rw [hx,map_zero,aeval_X] at h
    simp [D,h]
  have hD₁ : D (y 1) = y 0 := by
    have h := hT (X 1)
    rw [hy',aeval_X] at h
    rw [show D (y 1) = y 0 / c * T (y 1) from rfl,h]
    exact div_mul_cancel₀ _ hc
  refine ⟨D,?_,fun z => ?_⟩
  · rw [Derivation.leibniz_div,hD₀,hD₁]
    simp only [smul_eq_mul]
    field_simp
    ring
  obtain ⟨U,hU⟩ := iterateDerivation (p := p) D
  rw [← hU]
  apply pencilRigid hm hr y hy hs U
  · rw [hU,show p = p-1+1 from (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm,
      Function.iterate_succ_apply,hD₀,Function.iterate_fixed (map_zero D)]
  · rw [hU,show p = p-2+1+1 by have := (Fact.out : p.Prime).two_le; omega,
      Function.iterate_succ_apply,hD₁,Function.iterate_succ_apply,hD₀,
      Function.iterate_fixed (map_zero D)]

/-- Generic coordinates with their full fraction presentation. This uses
the projected ideal, so a relation at these coordinates detects membership. -/
lemma genericCoordinates [CharP K p] (hi : (ideal M K).IsPrime) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : CharP L p) (y : Fin 4 → L),
      (∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K) ∧
      ∀ z : L, ∃ a b : Ambient K, aeval y b ≠ 0 ∧ aeval y a = z * aeval y b := by
  let I := ideal M K
  let A := Ambient K ⧸ I
  let L := FractionRing A
  let π := Ideal.Quotient.mkₐ K I
  let ρ := (IsScalarTower.toAlgHom K A L).comp π
  let y (j) := ρ (X j)
  have e : aeval (R := K) y = ρ := by ext j; rw [aeval_X]
  have hL : CharP L p :=
    CharP.of_ringHom_of_ne_zero (algebraMap K L) p (Fact.out : p.Prime).ne_zero
  refine ⟨L,inferInstance,inferInstance,hL,y,?_,?_⟩
  · intro f
    rw [e]
    change algebraMap A L (π f) = 0 ↔ _
    rw [← map_zero (algebraMap A L), (IsFractionRing.injective A L).eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  intro z
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective A z
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I b
  rw [e]
  have hn : ρ g ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors (algebraMap A L) (IsFractionRing.injective A L) hb
  exact ⟨f,g,hn,(div_eq_iff hn).mp hab⟩

/-- The correction for the actual quotient gives a nonzero differential
annihilating every Frobenius conormal relation on the first chart. The
same homogeneous numerator test identifies the kernel of the quotient. -/
lemma lineDifferential [Algebra (ZMod p) K] [CharP K p] (hm : M.Valid d a)
    (hr : Reduction M p) (hi : (ideal M K).IsPrime) (h₀ : X 0 ∉ ideal M K)
    (hN : QuotientKernel M p K N) (hp : pureKernel M p N) (hc : constantVector K ∉ N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hs : ∀ z : F, ∃ a b : Ambient K, aeval y b ≠ 0 ∧ aeval y a = z * aeval y b) :
    ∃ m : ℕ, ∃ u ∉ ideal M K, ∃ w : Fin 4 → Ambient K, ∃ D : Derivation K F F,
      u.IsHomogeneous m ∧ w 0 = 0 ∧
      (∀ i, (w i).IsHomogeneous (m+(p+p)) ∧
        u • ratioVector p K 0 i - w i • constantVector K ∈ N) ∧
      (∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
        (x ∈ N ↔ u*X 0^p*x none + ∑ i, x (some i)*w i ∈ ideal M K)) ∧
      let z := fun i => y i / y 0
      let v := fun i => aeval y (w i) / (aeval y u * y 0^p) / y 0^p
      let δ := fun i => z i^(p-1) * D (z i) + D (v i)
      D (z 1) = 1 ∧ δ 1 ≠ 0 ∧ ∀ f ∈ Equations M,
        SixStep.ev z f = 0 ∧
        SixStep.ev z (carry p f) + ∑ i, SixStep.ev z (pderiv i f)^p * v i = 0 ∧
        ∑ i, SixStep.ev z (pderiv i f)^p * δ i = 0 := by
  have hd : 0 < M.D := by have := hm.genus; unfold Model.D; omega
  obtain ⟨m,u,hu,w,hm',hw,hw',ht⟩ := normalizedLine hi hN hp hc he hd hq 0 h₀
  obtain ⟨D,hD,hit⟩ := pencilDerivation hm hr hi h₀ y hy hs
  refine ⟨m,u,hu,w,D,hm',hw,hw',ht,hD,slopeNonzero D _ _ hD (hit _),?_⟩
  intro f hf
  obtain ⟨n,hn⟩ := hf.1
  obtain ⟨hf',hv⟩ := dehomogenizeLine (p := p) y _ 0 f hn
    (lineEquation hN ht y hy hu h₀ f hf)
  exact ⟨hf',hv,slopeRelation D _ _ f hf' hv⟩

omit [CharP F p] [Fact p.Prime] in
/-- The two normalizations of the same quotient agree by the Witt
transition rule. Evaluate the second ratio relation with the first test. -/
lemma lineTransition (hN : QuotientKernel M p K N) {u b : Ambient K}
    {w v : Fin 4 → Ambient K} {r s : Fin 4} {n : ℕ}
    (ht : ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
      (x ∈ N ↔ u*X r^p*x none + ∑ i, x (some i)*w i ∈ ideal M K))
    (hb : b.IsHomogeneous n) (hv : ∀ i, (v i).IsHomogeneous (n+(p+p)) ∧
      b • ratioVector p K s i - v i • constantVector K ∈ N)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hu : u ∉ ideal M K) (hb' : b ∉ ideal M K) (hr : y r ≠ 0) (hs : y s ≠ 0) (i : Fin 4) :
    let W := fun j => aeval y (w j) / (aeval y u * y r^p) / y r^p
    aeval y (v i) / (aeval y b * y s^p) / y s^p =
      W i / (y s / y r)^p - (y i / y r)^p * W s / ((y s / y r)^p)^2 := by
  have hc : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  have h₁ := weight_smul_form (ratioVector_spec M p K s i).2 hb
  have h₂ := weight_smul_form hc (hv i).1
  rw [Nat.add_zero] at h₂
  have h := (hy _).mpr ((ht _ (hN.2.1 _ (hv i).2) _ (weight_add_sub h₁ h₂).2).mp (hv i).2)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,constantVector,ratioVector,
    Pi.single_apply,Option.some.injEq,reduceCtorEq,ite_false,sub_zero,mul_zero,
    zero_sub,mul_one,mul_sub,sub_mul,mul_ite,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_add,map_mul,map_neg,map_sub,map_pow,
    aeval_X] at h
  have hu' := mt (hy _).mp hu
  have hb'' := mt (hy _).mp hb'
  dsimp only
  rw [div_pow,div_pow]
  field_simp
  linear_combination -h

/-- On overlaps the differential obtained from the actual quotient has
the transition of the pulled-back cotangent line. -/
lemma lineDifferentialTransition (hN : QuotientKernel M p K N) {u b : Ambient K}
    {w v : Fin 4 → Ambient K} {r s : Fin 4} {n : ℕ}
    (ht : ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
      (x ∈ N ↔ u*X r^p*x none + ∑ i, x (some i)*w i ∈ ideal M K))
    (hb : b.IsHomogeneous n) (hv : ∀ i, (v i).IsHomogeneous (n+(p+p)) ∧
      b • ratioVector p K s i - v i • constantVector K ∈ N)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hu : u ∉ ideal M K) (hb' : b ∉ ideal M K) (hr : y r ≠ 0) (hs : y s ≠ 0)
    (D : Derivation K F F) (i : Fin 4) :
    let δ := fun (a : Ambient K) (c : Fin 4 → Ambient K) (j l : Fin 4) =>
      (y l/y j)^(p-1) * D (y l/y j) + D (aeval y (c l) / (aeval y a * y j^p) / y j^p)
    δ b v s i = δ u w r i / (y s/y r)^p - (y i/y r)^p * δ u w r s / ((y s/y r)^p)^2 := by
  dsimp only
  rw [lineTransition hN ht hb hv y hy hu hb' hr hs,
    show y i / y s = (y i / y r) / (y s / y r) by field_simp]
  exact slopeTransition D _ _ _ _ (div_ne_zero hs hr)

omit [CharP F p] [Fact p.Prime] in
/-- Pole estimate in the fraction field, without completion. A local
generator for the tangent line can be any regular multiple of D. If
the constant section has order m, the correction costs at most m+1
for positive m, and costs nothing for m zero. -/
lemma linePole (D : Derivation K F F) (R : Subalgebra K F) {a t z w : F}
    (hD : ∀ x ∈ R, a * D x ∈ R) (ht : t ∈ R)
    (hz : z ∈ R) (m : ℕ) (hw : t^m * w ∈ R) :
    t^(m + if m = 0 then 0 else 1) * (a * (z^(p-1) * D z + D w)) ∈ R := by
  have h : a * (z^(p-1) * D z) ∈ R := by
    rw [mul_left_comm]
    exact R.mul_mem (R.pow_mem hz _) (hD _ hz)
  rw [mul_add,mul_add]
  refine R.add_mem (R.mul_mem (R.pow_mem ht _) h) ?_
  cases m with
  | zero => simpa using hD w (by simpa using hw)
  | succ m =>
    have he := hD _ hw
    rw [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,smul_eq_mul,
      Nat.add_sub_cancel] at he
    have h' := R.sub_mem (R.mul_mem ht he)
      (R.mul_mem (R.natCast_mem (m+1)) (R.mul_mem hw (hD _ ht)))
    simp only [Nat.succ_ne_zero,ite_false]
    convert h' using 1
    ring

end NormalizeLine

section LocalOrders

variable {K : Type} [Field K] {I : Ideal (Ambient K)} {z : Fin 4 → K}

/-- A projective uniformizer in homogeneous coordinates. Divisibility
is tested by clearing factors that are nonzero at the given point. -/
def lineParameter (I : Ideal (Ambient K)) (z : Fin 4 → K) (u : Ambient K) : Prop :=
  u.IsHomogeneous 1 ∧ u ∉ I ∧ eval z u = 0 ∧
    ∀ (n : ℕ) (f : Ambient K), f.IsHomogeneous n → eval z f = 0 →
      ∃ a : Ambient K, eval z a ≠ 0 ∧ ∃ b : Ambient K, a*f-b*u ∈ I

/-- The exact first difference of a polynomial and its restriction
to the radial line. The coefficients at z are its ordinary gradient. -/
lemma lineExpansion (z : Fin 4 → K) (r : Fin 4) (hr : z r ≠ 0) (f : Ambient K) :
    let y := fun i => C (z i / z r) * X r
    ∃ a : Fin 4 → Ambient K, f - aeval y f = ∑ i, a i * (X i - y i) ∧
      ∀ i, eval z (a i) = eval z (pderiv i f) := by
  intro y
  have he (i) : eval z (y i) = z i := by simp [y,div_mul_cancel₀ _ hr]
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp,by simp⟩
  | add f g hf hg =>
    obtain ⟨a,ha,ea⟩ := hf
    obtain ⟨b,hb,eb⟩ := hg
    refine ⟨a+b,?_,by intro i; simp [ea,eb]⟩
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,← ha,← hb]
    abel
  | mul_X f j hf =>
    obtain ⟨a,ha,ea⟩ := hf
    refine ⟨fun i => f * (if i = j then 1 else 0) + a i * y j,?_,?_⟩
    · rw [map_mul,aeval_X]
      simp only [add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,mul_one,mul_zero,
        zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_right_comm _ (y j),
        ← Finset.sum_mul,← ha]
      ring
    intro i
    rw [map_add,map_mul,map_mul,he,ea,pderiv_mul,map_add,map_mul,map_mul,
      pderiv_X,Pi.single_apply,eval_X]
    by_cases hij : i = j <;> simp [hij,Ne.symm,mul_comm,add_comm]

/-- Vanishing of a homogeneous polynomial at z implies vanishing on
the radial line. This works over the prime field as well. -/
lemma radialLine_zero {r : Fin 4} {n : ℕ} {f : Ambient K} (hf : f.IsHomogeneous n)
    (he : eval z f = 0) :
    aeval (fun i => C (z i / z r) * X r) f = (0 : Ambient K) := by
  let s := C (z r)⁻¹ * (X r : Ambient K)
  have h : (fun i => C (z i / z r) * X r) = fun i => s * (C (z i) : Ambient K) := by
    funext i
    rw [div_eq_mul_inv,map_mul]
    unfold s
    ring
  rw [h,scaleHomogeneous _ _ hf,show aeval (fun i => (C (z i) : Ambient K)) f =
    C (eval z f) from by
      rw [aeval_eq_eval₂Hom]
      exact (eval₂_comp (C : K →+* Ambient K) z f).symm,he,map_zero,mul_zero]

/-- Local division by the remaining linear coordinate in a Jacobian chart.
The two pivot equations and the expanded test form a three-row system. -/
lemma divideAtPoint (hle : I ≤ RingHom.ker (eval z))
    {F G : Ambient K} (hf : F ∈ I) (hg : G ∈ I) {d e : ℕ}
    (df : F.IsHomogeneous d) (dg : G.IsHomogeneous e)
    {i j r m : Fin 4} (hr : z r ≠ 0) (hij : i ≠ j) (hri : r ≠ i) (hrj : r ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (hmr : m ≠ r)
    (hall : ({i,j,r,m} : Finset (Fin 4)) = Finset.univ)
    (hd : eval z (pderiv i F * pderiv j G - pderiv j F * pderiv i G) ≠ 0)
    {n : ℕ} {f : Ambient K} (hw : f.IsHomogeneous n) (he : eval z f = 0) :
    ∃ a : Ambient K, eval z a ≠ 0 ∧ ∃ b : Ambient K,
      a*f - b*(X m - C (z m / z r) * X r) ∈ I := by
  let y (l) := C (z l / z r) * (X r : Ambient K)
  let u (l) := X l - y l
  have hy : u r = 0 := by simp [u,y,div_self hr]
  have decomp {v : Ambient K} {w : ℕ} (hv : v.IsHomogeneous w) (hz : eval z v = 0) :
      ∃ a : Fin 4 → Ambient K, v = a i*u i + a j*u j + a m*u m ∧
        ∀ l, eval z (a l) = eval z (pderiv l v) := by
    obtain ⟨a,ha,ea⟩ := lineExpansion z r hr v
    rw [radialLine_zero hv hz,sub_zero] at ha
    refine ⟨a,ha.trans ?_,ea⟩
    change ∑ l, a l*u l = _
    rw [← hall]
    simp [Finset.sum_insert,hij,hri.symm,hrj.symm,hmi.symm,hmj.symm,hmr.symm,hy,add_assoc]
  obtain ⟨a,ha,ea⟩ := decomp df (hle hf)
  obtain ⟨b,hb,eb⟩ := decomp dg (hle hg)
  obtain ⟨c,hc,_⟩ := decomp hw he
  let Δ := a i*b j-a j*b i
  let A := c i*b j-c j*b i
  let B := a i*c j-a j*c i
  refine ⟨Δ,by simpa [Δ,ea,eb] using hd,Δ*c m-A*a m-B*b m,?_⟩
  change Δ*f - _ * u m ∈ I
  convert I.add_mem (I.mul_mem_left A hf) (I.mul_mem_left B hg) using 1
  rw [ha,hb,hc]
  unfold Δ A B
  ring


/-- Each geometric point off the vertex has a linear local parameter.
The pencil derivation excludes collapse of the cone to the radial line. -/
lemma geometricParameter [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hm : M.Valid d a) (hr : Reduction M p) (hi : (ideal M K).IsPrime)
    (h₀ : X 0 ∉ ideal M K) (hle : ideal M K ≤ RingHom.ker (eval z))
    (away : ∃ i, z i ≠ 0) :
    ∃ u, lineParameter (ideal M K) z u := by
  let P := RingHom.ker (eval z)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let φ := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have hφ (f : IntegralForm) : φ (reduce (ZMod p) f) = reduce K f := by
    rw [reduce,reduce,show φ = MvPolynomial.map _ from rfl,MvPolynomial.map_map,
      RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have ht : ideal M (ZMod p) ≤ P.comap φ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨f,hf,rfl⟩
    change φ (reduce (ZMod p) f) ∈ P
    rw [hφ]
    exact hle (Ideal.subset_span ⟨_,hf,rfl⟩)
  obtain ⟨l,hl⟩ := away
  have hl' : X l ∉ P := by simpa [P] using hl
  obtain ⟨f,hf,g,hg,i,j,hd⟩ := hr.jacobian _ (Ideal.comap_isPrime φ P) ht
    ⟨l,fun h => hl' (by simpa [φ] using (show φ (X l) ∈ P from h))⟩
  let F := reduce K f
  let G := reduce K g
  have d' : pderiv i F * pderiv j G - pderiv j F * pderiv i G ∉ P := by
    have hd' : reduce K (pderiv i f * pderiv j g - pderiv j f * pderiv i g) ∉ P := by
      rwa [← hφ]
    simpa only [F,G,reduce,map_sub,map_mul,pderiv_map] using hd'
  have hij : i ≠ j := by rintro rfl; simp at d'
  obtain ⟨n,hn⟩ := hf.1
  obtain ⟨m,hm'⟩ := hg.1
  have df : F.IsHomogeneous n := hn.map _
  have dg : G.IsHomogeneous m := hm'.map _
  have hF : F ∈ ideal M K := Ideal.subset_span ⟨_,hf,rfl⟩
  have hG : G ∈ ideal M K := Ideal.subset_span ⟨_,hg,rfl⟩
  let V (a : Ambient K) : Vector5 K := fun s => s.elim 0 (fun i => pderiv i a)
  have hv {a : Ambient K} {n} (ha : a.IsHomogeneous n) (ha' : a ∈ ideal M K) :
      radial 1 K (V a) ∈ P := by
    simp only [radial,V,Option.elim_some,pow_one,ha.sum_X_mul_pderiv,nsmul_eq_mul]
    exact P.mul_mem_left _ (hle ha')
  obtain ⟨r,hri,hrj,hr'⟩ := radialPivot hP ⟨l,hl'⟩ 1 (V F) (V G)
    (hv df hF) (hv dg hG) (i := i) (j := j) d'
  have hrz : z r ≠ 0 := by simpa [P] using hr'
  obtain ⟨k,hki,hkj,hkr,hall⟩ := fourthIndex hij hri hrj
  let u (s) := X s - C (z s / z r) * X r
  have du (s) : (u s).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _)
  have eu (s) : eval z (u s) = 0 := by simp [u,div_mul_cancel₀ _ hrz]
  have hdiv := fun {n} {a : Ambient K} (ha : a.IsHomogeneous n) (he : eval z a = 0) =>
    divideAtPoint hle hF hG df dg hrz hij hri hrj hki hkj hkr hall d' ha he
  refine ⟨u k,du _,?_,eu _,fun n a ha he => hdiv ha he⟩
  intro hk
  have hu (s) : u s ∈ ideal M K := by
    obtain ⟨a,ha,b,hb⟩ := hdiv (du s) (eu s)
    have h : a * u s ∈ ideal M K := by
      simpa [u] using (ideal M K).add_mem hb ((ideal M K).mul_mem_left b hk)
    exact (hi.mem_or_mem h).resolve_left (fun h => ha (hle h))
  obtain ⟨L,hL,hA,hpL,y,hy,hs⟩ := genericCoordinates (p := p) hi
  obtain ⟨D,hD,_⟩ := pencilDerivation hm hr hi h₀ y hy hs
  have h (s) : y s = algebraMap K L (z s / z r) * y r := by
    simpa [u,sub_eq_zero] using (hy _).mpr (hu s)
  have hy₀ : y 0 ≠ 0 := by simpa using mt (hy (X 0)).mp h₀
  have hy' : z 0 ≠ 0 := by
    intro h'
    exact hy₀ (by simpa [h'] using h 0)
  have he : y 1 / y 0 = algebraMap K L (z 1 / z 0) := by
    rw [div_eq_iff hy₀,h 1,h 0,← mul_assoc,← map_mul,div_mul_div_cancel₀ hy']
  rw [he,D.map_algebraMap] at hD
  exact zero_ne_one hD


/-- A local principal ideal written in the homogeneous coordinate ring. -/
def principalAt (I : Ideal (Ambient K)) (z : Fin 4 → K) (f : Ambient K) :
    Ideal (Ambient K) :=
  near (show (RingHom.ker (eval z)).IsPrime from RingHom.ker_isPrime _)
    (I ⊔ Ideal.span {f})

/-- Test membership by clearing one local denominator. -/
lemma principalAt_iff {f g : Ambient K} :
    g ∈ principalAt I z f ↔ ∃ a : Ambient K, eval z a ≠ 0 ∧
      ∃ b : Ambient K, a*g-b*f ∈ I := by
  constructor
  · rintro ⟨a,ha,hg⟩
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp hg
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨a,ha,b,by rwa [← e,add_sub_cancel_right]⟩
  rintro ⟨a,ha,b,hb⟩
  exact ⟨a,ha,Submodule.mem_sup.mpr ⟨_,hb,_,Ideal.mem_span_singleton'.mpr
    ⟨b,rfl⟩,sub_add_cancel ..⟩⟩

/-- Local divisibility composes after multiplying denominators. -/
lemma principalAt_le {f g : Ambient K} :
    principalAt I z g ≤ principalAt I z f ↔ g ∈ principalAt I z f := by
  constructor
  · exact fun h => h (memNear _ (show g ∈ I ⊔ Ideal.span {g} from
      (show Ideal.span {g} ≤ I ⊔ Ideal.span {g} from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton _))))
  intro h x hx
  obtain ⟨a,ha,b,hb⟩ := principalAt_iff.mp h
  obtain ⟨c,hc,d,hd⟩ := principalAt_iff.mp hx
  refine principalAt_iff.mpr ⟨a*c,by rw [map_mul]; exact mul_ne_zero ha hc,d*b,?_⟩
  convert I.add_mem (I.mul_mem_left a hd) (I.mul_mem_left d hb) using 1
  ring

/-- Local division of a nonzero homogeneous element decreases the order.
Taking a homogeneous part preserves the denominator at the point. -/
lemma principalAt_step (hi : I.IsPrime) (hc : closedParts I)
    (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {n : ℕ} {f : Ambient K} (hf : f.IsHomogeneous n) (hf' : f ∉ I)
    (he : eval z f = 0) :
    ∃ m : ℕ, ∃ g ∉ I, g.IsHomogeneous m ∧ principalAt I z f < principalAt I z g ∧
      ∃ a : Ambient K, eval z a ≠ 0 ∧ a*f - g*u ∈ I := by
  obtain ⟨a,ha,b,hb⟩ := hu.2.2.2 n f hf he
  obtain ⟨k,hk⟩ : ∃ k, eval z (homogeneousComponent k a) ≠ 0 := by
    by_contra! h
    apply ha
    rw [← sum_homogeneousComponent a,map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  let s := homogeneousComponent k a
  let g := homogeneousComponent (k+n-1) b
  have hs : s ∉ I := fun h => hk (hz h)
  have ht := hc _ hb (k+n)
  rw [map_sub,part_mul_form hf,part_mul_form hu.1,ite_eq_left (by omega),
    Nat.add_sub_cancel] at ht
  by_cases hkn : 1 ≤ k+n
  · rw [ite_eq_left hkn] at ht
    change s*f-g*u ∈ I at ht
    have hg : g ∉ I := by
      intro h
      apply hi.mul_notMem hs hf'
      simpa using I.add_mem ht (I.mul_mem_right u h)
    refine ⟨_,g,hg,homogeneousComponent_isHomogeneous ..,?_,s,hk,ht⟩
    refine lt_of_le_not_ge (principalAt_le.mpr (principalAt_iff.mpr
      ⟨s,hk,u,by rwa [mul_comm u]⟩)) ?_
    intro h
    obtain ⟨c,hc',d,hd⟩ := principalAt_iff.mp (principalAt_le.mp h)
    have H : (c*s-u*d)*f ∈ I := by
      convert I.add_mem (I.mul_mem_left c ht) (I.mul_mem_left u hd) using 1
      ring
    have H' : eval z (c*s-u*d) = 0 := hz ((hi.mem_or_mem H).resolve_right hf')
    rw [map_sub,map_mul,map_mul,hu.2.2.1,zero_mul,sub_zero] at H'
    exact mul_ne_zero hc' hk H'
  rw [ite_eq_right hkn,sub_zero] at ht
  exact False.elim (hi.mul_notMem hs hf' ht)

/-- Order m means equality with a unit times the m-th power of the
chosen parameter in the local ring of the cone. -/
def hasLocalOrder (I : Ideal (Ambient K)) (z : Fin 4 → K) (u f : Ambient K) (m : ℕ) : Prop :=
  ∃ a b : Ambient K, eval z a ≠ 0 ∧ eval z b ≠ 0 ∧ a*f - b*u^m ∈ I

/-- Existence of the order by Noetherian induction on local principal ideals. -/
lemma localOrderExists (hi : I.IsPrime) (hc : closedParts I)
    (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {n : ℕ} {f : Ambient K} (hf : f.IsHomogeneous n) (hf' : f ∉ I) :
    ∃ m, hasLocalOrder I z u f m := by
  suffices aux : ∀ J : Ideal (Ambient K), ∀ (n : ℕ) (f : Ambient K),
      f.IsHomogeneous n → f ∉ I → principalAt I z f = J →
        ∃ m, hasLocalOrder I z u f m from aux _ n f hf hf' rfl
  intro J
  induction J using IsNoetherian.induction with
  | _ J ih =>
    rintro n f hf hf' rfl
    by_cases he : eval z f = 0
    · obtain ⟨w,g,hg,dg,hle,s,hs,h⟩ := principalAt_step hi hc hz hu hf hf' he
      obtain ⟨m,a,b,ha,hb,heq⟩ := ih _ hle w g dg hg rfl
      refine ⟨m+1,a*s,b,by rw [map_mul]; exact mul_ne_zero ha hs,hb,?_⟩
      rw [pow_succ]
      convert I.add_mem (I.mul_mem_left a h) (I.mul_mem_left u heq) using 1
      ring
    exact ⟨0,1,f,by simp,he,by simp⟩


/-- Membership in the principal ideal of a parameter power detects the
order by cancellation in the projected domain. -/
lemma localOrder_le {u f : Ambient K} {n m : ℕ} (hi : I.IsPrime)
    (hz : I ≤ RingHom.ker (eval z)) (hu : lineParameter I z u)
    (hf : hasLocalOrder I z u f n) :
    f ∈ principalAt I z (u^m) ↔ m ≤ n := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  constructor
  · intro h'
    obtain ⟨c,hc,d,hd⟩ := principalAt_iff.mp h'
    by_contra! hlt
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1+n := ⟨m-n-1,by omega⟩
    have h₁ : (c*b-a*d*u^(k+1))*u^n ∈ I := by
      rw [pow_add] at hd
      convert I.sub_mem (I.mul_mem_left a hd) (I.mul_mem_left c h) using 1
      ring
    have h₂ := (hi.mem_or_mem h₁).resolve_right (fun e => hu.2.1 (hi.mem_of_pow_mem n e))
    have h₃ : eval z (c*b-a*d*u^(k+1)) = 0 := hz h₂
    simp [hu.2.2.1,hc,hb] at h₃
  intro h'
  refine principalAt_iff.mpr ⟨a,ha,b*u^(n-m),?_⟩
  rwa [mul_assoc b,← pow_add,Nat.sub_add_cancel h']

/-- The local order is unique, even if the clearing units differ. -/
lemma localOrder_unique {u f : Ambient K} {n m : ℕ} (hi : I.IsPrime)
    (hz : I ≤ RingHom.ker (eval z)) (hu : lineParameter I z u)
    (hf : hasLocalOrder I z u f n) (hg : hasLocalOrder I z u f m) : n = m :=
  le_antisymm ((localOrder_le hi hz hu hg).mp ((localOrder_le hi hz hu hf).mpr le_rfl))
    ((localOrder_le hi hz hu hf).mp ((localOrder_le hi hz hu hg).mpr le_rfl))

/-- Orders add under multiplication, with explicit clearing units. -/
lemma localOrder_mul {u f g : Ambient K} {n m : ℕ}
    (hf : hasLocalOrder I z u f n) (hg : hasLocalOrder I z u g m) :
    hasLocalOrder I z u (f*g) (n+m) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,h'⟩ := hg
  refine ⟨a*c,b*d,by rw [map_mul]; exact mul_ne_zero ha hc,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
  rw [pow_add]
  convert I.add_mem (I.mul_mem_left (c*g) h) (I.mul_mem_left (b*u^n) h') using 1
  ring

/-- The local ideal of J at the indicated geometric point. -/
def idealAt (z : Fin 4 → K) (J : Ideal (Ambient K)) : Ideal (Ambient K) :=
  near (show (RingHom.ker (eval z)).IsPrime from RingHom.ker_isPrime _) J

/-- Inclusion at a point can be tested before localizing the source. -/
lemma idealAt_le {J L : Ideal (Ambient K)} :
    idealAt z J ≤ idealAt z L ↔ J ≤ idealAt z L := by
  constructor
  · exact fun h _ hx => h (memNear _ hx)
  rintro h x ⟨s,hs,hx⟩
  obtain ⟨t,ht,hy⟩ := h hx
  exact ⟨t*s,by
    change eval z (t*s) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ht hs,by rwa [mul_assoc]⟩

/-- Span by one new element after passage to the local ideal. -/
lemma principalAt_le_idealAt {J : Ideal (Ambient K)} (hIJ : I ≤ J) {f : Ambient K} :
    principalAt I z f ≤ idealAt z J ↔ f ∈ idealAt z J := by
  change idealAt z (I ⊔ Ideal.span {f}) ≤ _ ↔ _
  rw [idealAt_le,sup_le_iff,Ideal.span_le,Set.singleton_subset_iff]
  exact and_iff_right (fun _ hx => memNear _ (hIJ hx))

/-- An element of order n generates the power of order n locally. -/
lemma localOrder_principal {u f : Ambient K} {n : ℕ}
    (hf : hasLocalOrder I z u f n) :
    principalAt I z f = principalAt I z (u^n) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine le_antisymm (principalAt_le.mpr (principalAt_iff.mpr ⟨a,ha,b,h⟩))
    (principalAt_le.mpr (principalAt_iff.mpr ⟨b,hb,a,?_⟩))
  simpa using I.neg_mem h

/-- At a smooth point the principal ideal of a nonzero form is comparable
with the localization of any homogeneous ideal containing I. -/
lemma pointComparable (hi : I.IsPrime) (hc : closedParts I)
    (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {J : Ideal (Ambient K)} (hj : closedParts J) (hle : I ≤ J)
    {n : ℕ} {f : Ambient K} (hf : f.IsHomogeneous n) (hf' : f ∉ idealAt z J) :
    idealAt z J ≤ principalAt I z f := by
  obtain ⟨m,hm⟩ := localOrderExists hi hc hz hu hf (fun h => hf' (memNear _ (hle h)))
  rw [localOrder_principal hm]
  apply idealAt_le.mpr
  intro g hg
  rw [← sum_homogeneousComponent g]
  apply Ideal.sum_mem
  intro k _
  by_cases hk : homogeneousComponent k g ∈ I
  · exact memNear _ (le_sup_left (a := I) (b := Ideal.span {u^m}) hk)
  obtain ⟨w,hw⟩ := localOrderExists hi hc hz hu (homogeneousComponent_isHomogeneous k g) hk
  apply (localOrder_le hi hz hu hw).mpr
  by_contra! hlt
  have H := (principalAt_le_idealAt (z := z) hle).mpr
    (memNear _ (hj _ hg k) : homogeneousComponent k g ∈ idealAt z J)
  rw [localOrder_principal hw] at H
  exact hf' (H ((localOrder_le hi hz hu hm).mpr hlt.le))


/-- Local products can be formed using separate denominators
when the product of the original ideals is contained in J. -/
lemma idealAt_mul {A B J : Ideal (Ambient K)}
    (h : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ J) {x y : Ambient K}
    (hx : x ∈ idealAt z A) (hy : y ∈ idealAt z B) : x*y ∈ idealAt z J := by
  obtain ⟨s,hs,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  exact ⟨s*t,by
    change eval z (s*t) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hs ht,by rw [mul_mul_mul_comm]; exact h _ hx _ hy⟩

/-- Products of powers use the sum of the two local exponents. -/
lemma principalAt_mul {x y f g : Ambient K}
    (hx : x ∈ principalAt I z f) (hy : y ∈ principalAt I z g) :
    x*y ∈ principalAt I z (f*g) := by
  obtain ⟨a,ha,b,hb⟩ := principalAt_iff.mp hx
  obtain ⟨c,hc,d,hd⟩ := principalAt_iff.mp hy
  refine principalAt_iff.mpr ⟨a*c,by rw [map_mul]; exact mul_ne_zero ha hc,b*d,?_⟩
  convert I.add_mem (I.mul_mem_left (c*y) hb) (I.mul_mem_left (b*f) hd) using 1
  ring

/-- Local lengths split exactly like the cyclic Hilbert function under
adjoining a homogeneous equation and taking its ideal quotient. -/
lemma idealAt_split (hi : I.IsPrime) (hc : closedParts I)
    (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {J : Ideal (Ambient K)} (hj : closedParts J) (hle : I ≤ J)
    {t m n : ℕ} {f : Ambient K} (hf : f.IsHomogeneous t)
    (ha : idealAt z (J ⊔ Ideal.span {f}) = principalAt I z (u^m))
    (hb : idealAt z (J.colon {f}) = principalAt I z (u^n)) :
    idealAt z J = principalAt I z (u^(m+n)) := by
  by_cases h : f ∈ idealAt z J
  · have h' : (1 : Ambient K) ∈ idealAt z (J.colon {f}) := by
      obtain ⟨s,hs,hs'⟩ := h
      exact ⟨s,hs,Submodule.mem_colon_singleton.mpr (by rwa [mul_one,smul_eq_mul])⟩
    rw [hb] at h'
    have hn := (localOrder_le hi hz hu (show hasLocalOrder I z u 1 0 from
      ⟨1,1,by simp,by simp,by simp⟩)).mp h'
    rw [Nat.eq_zero_of_le_zero hn,add_zero,← ha]
    exact le_antisymm (idealAt_le.mpr (fun x hx => memNear _ ((show J ≤ J ⊔ Ideal.span {f} from le_sup_left) hx)))
      (idealAt_le.mpr (sup_le (fun _ hx => memNear _ hx)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))))
  have h' := pointComparable hi hc hz hu hj hle hf h
  have hf₁ : f ∈ principalAt I z (u^m) := by
    rw [← ha]
    exact memNear _ ((show Ideal.span {f} ≤ J ⊔ Ideal.span {f} from le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _)))
  have hf₂ : u^m ∈ principalAt I z f := by
    have he : idealAt z (J ⊔ Ideal.span {f}) ≤ principalAt I z f := by
      apply idealAt_le.mpr
      refine sup_le ((idealAt_le.mp h').trans le_rfl) ?_
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (principalAt_le.mp le_rfl))
    rw [ha] at he
    exact principalAt_le.mp he
  rw [pow_add]
  apply le_antisymm
  · apply idealAt_le.mpr
    intro x hx
    obtain ⟨s,hs,b,hb'⟩ := principalAt_iff.mp (h' (memNear _ hx))
    have hbf : b ∈ J.colon {f} := by
      rw [Submodule.mem_colon_singleton,smul_eq_mul]
      simpa using J.sub_mem (J.mul_mem_left s hx) (hle hb')
    have h₁ : b ∈ principalAt I z (u^n) := hb ▸ (memNear _ hbf : b ∈ idealAt z (J.colon {f}))
    have h₂ := principalAt_mul hf₁ h₁
    rw [mul_comm f] at h₂
    have h₃ : s*x-b*f ∈ principalAt I z (u^m*u^n) :=
      memNear _ (le_sup_left (a := I) (b := Ideal.span _) hb')
    have h₄ := (principalAt I z (u^m*u^n)).add_mem h₃ h₂
    rw [sub_add_cancel] at h₄
    exact cancelNear _ (u := s) hs h₄
  rw [principalAt_le_idealAt hle]
  have hn : u^n ∈ idealAt z (J.colon {f}) := by rw [hb]; exact principalAt_le.mp le_rfl
  refine idealAt_mul (A := I ⊔ Ideal.span {f}) (B := J.colon {f}) ?_ hf₂ hn
  intro a ha b hb
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  rw [add_mul,mul_assoc,mul_comm f]
  exact J.add_mem (J.mul_mem_right b (hle hv))
    (J.mul_mem_left c (Submodule.mem_colon_singleton.mp hb))


/-- A nonzero point of the cone with all the specified equations. -/
def onCone (I : Ideal (Ambient K)) (z : Fin 4 → K) : Prop :=
  I ≤ RingHom.ker (eval z) ∧ ∃ i, z i ≠ 0

/-- Linear equations identify the projective point irrespective of
the choice of homogeneous representative. -/
def pointLine (z : Fin 4 → K) : Set (Ambient K) :=
  {f | f.IsHomogeneous 1 ∧ eval z f = 0}

/-- If the linear equations of one representative vanish on another
then they represent the same point, with identical vanishing of forms. -/
lemma pointLine_eq {w : Fin 4 → K} (hz : ∃ i, z i ≠ 0) (hw : ∃ i, w i ≠ 0)
    (h : ∀ f ∈ pointLine z, eval w f = 0) :
    pointLine z = pointLine w ∧ ∀ (n : ℕ) (f : Ambient K), f.IsHomogeneous n →
      (eval z f = 0 ↔ eval w f = 0) := by
  obtain ⟨r,hr⟩ := hz
  let c := (z r)⁻¹ * w r
  have he : w = fun i => c * z i := by
    funext i
    have h' := h (X i - C (z i / z r) * X r)
      ⟨(isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _),
        by simp [div_mul_cancel₀ _ hr]⟩
    simp only [map_sub,eval_X,map_mul,eval_C,sub_eq_zero] at h'
    rw [h',div_eq_mul_inv]
    unfold c
    ring
  have hc : c ≠ 0 := by
    obtain ⟨i,hi⟩ := hw
    intro h'
    exact hi (by rw [he]; simp [h'])
  have hg (n : ℕ) (f : Ambient K) (hf : f.IsHomogeneous n) :
      eval z f = 0 ↔ eval w f = 0 := by
    rw [he,← aeval_eq_eval,← aeval_eq_eval,scaleHomogeneous _ _ hf]
    simp [hc]
  exact ⟨Set.ext fun f => and_congr_right fun hf => hg _ f hf,hg⟩

/-- A point in the support keeps the cyclic component nonzero in every twist. -/
lemma cyclicDim_pos {J : Ideal (Ambient K)} (h : onCone J z) (t : ℕ) :
    0 < cyclicDim J t := by
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K t) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  obtain ⟨r,hr⟩ := h.2
  let x : homogeneousSubmodule (Fin 4) K t :=
    ⟨X r^t,(mem_homogeneousSubmodule _ _).mpr (by simpa using (isHomogeneous_X K r).pow t)⟩
  have hx : cyclicTest J t x ≠ 0 := by
    intro hx
    have he : eval z (X r^t) = 0 := h.1 ((cyclicTest_zero J x).mp hx)
    simp [hr] at he
  refine Module.finrank_pos_iff.mpr ⟨⟨⟨_,LinearMap.mem_range_self _ x⟩,0,?_⟩⟩
  exact fun he => hx (congrArg Subtype.val he)

/-- The cyclic quotient of a single reduced projective point has
one-dimensional components, by evaluation along the radial line. -/
lemma cyclicDim_point {J : Ideal (Ambient K)} (h : onCone J z)
    (hl : pointLine z ⊆ J) (t : ℕ) : cyclicDim J t = 1 := by
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K t) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  obtain ⟨r,hr⟩ := h.2
  let L := (aeval (R := K) z).toLinearMap.domRestrict (homogeneousSubmodule (Fin 4) K t)
  have ht : L.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro a
    refine ⟨⟨C (a / z r^t) * X r^t,(mem_homogeneousSubmodule _ _).mpr ?_⟩,?_⟩
    · apply IsHomogeneous.C_mul
      simpa using (isHomogeneous_X K r).pow t
    change aeval z (C (a / z r^t) * X r^t) = a
    simp [div_mul_cancel₀ _ (pow_ne_zero t hr)]
  have he : cyclicDim J t = Module.finrank K L.range := by
    apply equalTestRank
    intro x
    rw [cyclicTest_zero]
    change x.val ∈ J ↔ aeval z x.val = 0
    rw [aeval_eq_eval]
    refine ⟨fun hx => h.1 hx,fun hx => ?_⟩
    obtain ⟨a,ha,_⟩ := lineExpansion z r hr x.val
    rw [radialLine_zero ((mem_homogeneousSubmodule _ _).mp x.property) hx,sub_zero] at ha
    rw [ha]
    exact Ideal.sum_mem _ fun i _ => J.mul_mem_left _ (hl
      ⟨(isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).C_mul _),
        by simp [div_mul_cancel₀ _ hr]⟩)
  rw [he,ht,finrank_top,Module.finrank_self]


open Classical in
/-- Count entries on a projective line, independently of their scalings. -/
def lineCount (L : List (Fin 4 → K)) (z : Fin 4 → K) : ℕ :=
  (L.map pointLine).count (pointLine z)

/-- Away from its support the localized ideal is the unit ideal. -/
lemma idealAt_unit {J : Ideal (Ambient K)} (h : ¬ J ≤ RingHom.ker (eval z))
    (I : Ideal (Ambient K)) (u : Ambient K) :
    idealAt z J = principalAt I z (u^0) := by
  obtain ⟨s,hs,hs'⟩ := SetLike.not_le_iff_exists.mp h
  ext f
  exact iff_of_true ⟨s,hs',J.mul_mem_right f hs⟩
    (principalAt_iff.mpr ⟨1,by simp,f,by simp⟩)

/-- The local exponent of a reduced projective point equals its count. -/
lemma idealAt_point {J : Ideal (Ambient K)} (hj : closedParts J) (hle : I ≤ J)
    (h : onCone J z) (hl : pointLine z ⊆ J) {w : Fin 4 → K}
    (hw : onCone I w) {u} (hu : lineParameter I w u) :
    idealAt w J = principalAt I w (u^lineCount [z] w) := by
  classical
  by_cases he : pointLine z = pointLine w
  · have h' := (pointLine_eq h.2 hw.2 (fun f hf => (show f ∈ pointLine w from he ▸ hf).2)).2
    simp only [lineCount,List.map_cons,List.map_nil,List.count_singleton,beq_iff_eq,he,
      ite_true,pow_one]
    apply le_antisymm
    · apply idealAt_le.mpr
      intro f hf
      rw [← sum_homogeneousComponent f]
      apply Ideal.sum_mem
      intro k _
      have hk := homogeneousComponent_isHomogeneous k f
      exact principalAt_iff.mpr (hu.2.2.2 k _ hk ((h' _ _ hk).mp (h.1 (hj _ hf k))))
    rw [principalAt_le_idealAt hle]
    apply memNear
    exact hl (by rw [he]; exact ⟨hu.1,hu.2.2.1⟩)
  have h' : ¬ J ≤ RingHom.ker (eval w) :=
    fun e => he (pointLine_eq h.2 hw.2 fun _ hf => e (hl hf)).1
  simpa [lineCount,he] using idealAt_unit h' I u

/-- A point in the support forces every linear equation through it
to be a zero divisor whenever the Hilbert function is eventually constant. -/
lemma pointColon {J : Ideal (Ambient K)} (hj : closedParts J)
    {c : ℕ} (hc : ∀ᶠ t : ℕ in atTop, cyclicDim J t = c)
    (hz : onCone J z) {f : Ambient K} (hf : f ∈ pointLine z) :
    J < J.colon {f} := by
  refine lt_of_le_of_ne (fun x hx =>
    Submodule.mem_colon_singleton.mpr (J.mul_mem_right f hx)) ?_
  intro he
  have h' : onCone (J ⊔ Ideal.span {f}) z :=
    ⟨sup_le hz.1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf.2)),hz.2⟩
  obtain ⟨b,hb⟩ := eventually_atTop.mp hc
  have h := cyclicSplit hj hf.1 b
  rw [← he,hb b le_rfl,hb _ (by omega)] at h
  have := cyclicDim_pos h' (b+1)
  omega

/-- Cyclic projective length formula over the algebraic closure.
The same finite list computes both the large-twist dimension and
all local exponents, with repetitions for multiple points. -/
lemma cyclicLocalLength [IsAlgClosed K] (M : Model) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (J : Ideal (Ambient K)) (hj : closedParts J) (hlt : ideal M K < J) :
    ∃ L : List (Fin 4 → K), (∀ z ∈ L, onCone (ideal M K) z) ∧
      (∀ᶠ t : ℕ in atTop, cyclicDim J t = L.length) ∧
      ∀ z, onCone (ideal M K) z → ∀ u, lineParameter (ideal M K) z u →
        idealAt z J = principalAt (ideal M K) z (u^lineCount L z) := by
  classical
  have hc : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  induction J using IsNoetherian.induction with
  | _ J ih =>
    by_cases hpoint : ∃ z, onCone J z
    · obtain ⟨z,hz⟩ := hpoint
      have hz' : onCone (ideal M K) z := ⟨hlt.le.trans hz.1,hz.2⟩
      by_cases hline : pointLine z ⊆ J
      · exact ⟨[z],by simpa using hz',Eventually.of_forall (cyclicDim_point hz hline),
          fun _ hw _ hu => idealAt_point hj hlt.le hz hline hw hu⟩
      obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp hline
      obtain ⟨c,hc'⟩ := pencilTorsionTail M hi he J hj hlt
      have h₁ : J < J ⊔ Ideal.span {f} := by
        refine lt_of_le_of_ne le_sup_left fun e => hf' ?_
        exact (show Ideal.span {f} ≤ J from e.symm ▸ le_sup_right)
          (Ideal.subset_span (Set.mem_singleton _))
      have h₂ := pointColon hj hc' hz hf
      obtain ⟨ha,hb⟩ := closedParts_split hj hf.1
      obtain ⟨A,hA,da,ea⟩ := ih _ h₁ ha (hlt.trans h₁)
      obtain ⟨B,hB,db,eb⟩ := ih _ h₂ hb (hlt.trans h₂)
      refine ⟨A ++ B,fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w),?_,?_⟩
      · obtain ⟨b,hb⟩ := eventually_atTop.mp db
        filter_upwards [da,eventually_ge_atTop (b+1)] with t ht ht'
        obtain ⟨s,rfl⟩ : ∃ s, t = s+1 := ⟨t-1,by omega⟩
        rw [cyclicSplit hj hf.1,ht,hb _ (by omega),List.length_append]
      intro w hw u hu
      simp only [lineCount,List.map_append,List.count_append]
      exact idealAt_split hi hc hw.1 hu hj hlt.le hf.1 (ea _ hw _ hu) (eb _ hw _ hu)
    refine ⟨[],by simp,cyclicVertexTail _ hj ?_,fun w hw u _ => ?_⟩
    · intro i
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      apply mem_vanishingIdeal_iff.mpr
      intro w hw
      rw [aeval_X]
      exact by_contra fun h => hpoint ⟨w,fun f hf => by
        change eval w f = 0
        rw [← aeval_eq_eval]
        exact mem_zeroLocus_iff.mp hw f hf, i,h⟩
    exact idealAt_unit (fun h => hpoint ⟨w,h,hw.2⟩) _ u


/-- Projective length bounds the local exponent needed to kill every
homogeneous section of a rank-zero quotient. The list is common to all
sections and the exponents at repeated points add along the filtration. -/
lemma quotientLocalLength [IsAlgClosed K] (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D)
    (N : Submodule (Ambient K) (Vector5 K)) (hN : QuotientKernel M p K N)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) = e) :
    ∃ L : List (Fin 4 → K), (∀ z ∈ L, onCone (ideal M K) z) ∧ (L.length : ℤ) = e ∧
      ∀ z, onCone (ideal M K) z → ∀ u, lineParameter (ideal M K) z u →
        ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
          u^lineCount L z ∈ idealAt z (N.colon {x}) := by
  classical
  induction N using IsNoetherian.induction generalizing e with
  | _ N ih =>
    by_cases h : ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x → x ∈ N
    · obtain ⟨t,ht⟩ := hq.exists
      have hzero : Submodule.span K
          (N.mkQ '' {x | x ∈ radialKernel M p K 1 ∧ weight p K t x}) = ⊥ := by
        rw [eq_bot_iff,Submodule.span_le]
        rintro _ ⟨x,⟨hx,hw⟩,rfl⟩
        exact (Submodule.Quotient.mk_eq_zero N).mpr (h x hx t hw)
      refine ⟨[],by simp,by unfold quotientDimension at ht; rw [hzero] at ht; simpa using ht,?_⟩
      intro z hz u hu x hx t hw
      exact memNear _ (Submodule.mem_colon_singleton.mpr (N.smul_mem _ (h x hx t hw)))
    push Not at h
    obtain ⟨x,hx,n,hw,hx'⟩ := h
    obtain ⟨a,ha,ha'⟩ := lineDenominator hN he hd hq hx hw
    obtain ⟨hj,hle⟩ := quotientColon hN hw
    have hlt : ideal M K < N.colon {x} :=
      lt_of_le_not_ge hle fun h => ha (h (Submodule.mem_colon_singleton.mpr ha'))
    obtain ⟨A,hA,da,ea⟩ := cyclicLocalLength M hi he _ hj hlt
    have hq' : ∀ᶠ t : ℕ in atTop,
        (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {x}) t : ℤ) = e-A.length := by
      obtain ⟨b,hb⟩ := eventually_atTop.mp da
      filter_upwards [hq,eventually_ge_atTop (b+n)] with t ht ht'
      obtain ⟨s,rfl⟩ : ∃ s, t = s+n := ⟨t-n,by omega⟩
      rw [quotientSplit hN hx hw,hb _ (by omega),Nat.cast_add] at ht
      exact eq_sub_of_add_eq ht
    obtain ⟨B,hB,db,eb⟩ := ih _ (adjoin_strict hx') (quotientAdjoin hN hx hw) hq'
    refine ⟨A ++ B,fun w hw => (List.mem_append.mp hw).elim (hA w) (hB w),
      by rw [List.length_append]; omega,?_⟩
    intro z hz u hu y hy t ht
    have h₁ : u^lineCount A z ∈ idealAt z (N.colon {x}) := by
      rw [ea _ hz _ hu]
      exact principalAt_le.mp le_rfl
    have h₂ := eb _ hz _ hu y hy t ht
    rw [show lineCount (A ++ B) z = lineCount A z + lineCount B z from by
      simp [lineCount],pow_add]
    refine idealAt_mul ?_ h₁ h₂
    intro a ha b hb
    rw [Submodule.mem_colon_singleton,mul_smul]
    obtain ⟨v,hv,w,hw,rfl'⟩ := Submodule.mem_sup.mp (Submodule.mem_colon_singleton.mp hb)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [← rfl',smul_add,smul_comm a c]
    exact N.add_mem (N.smul_mem _ hv) (N.smul_mem _ (Submodule.mem_colon_singleton.mp ha))

/-- A local multiplicity bound for the constant section gives an actual
regular numerator for every normalized correction in (4.4). -/
lemma correctionNumerator {N : Submodule (Ambient K) (Vector5 K)}
    (hp : pureKernel M p N) (hc : constantVector K ∉ N) {u b w : Ambient K} {n} {x : Vector5 K}
    (hw : b • x - w • constantVector K ∈ N)
    (hm : u^n ∈ idealAt z ((N ⊔ Submodule.span (Ambient K) {constantVector K}).colon {x})) :
    u^n*w ∈ principalAt (ideal M K) z b := by
  obtain ⟨s,hs,hsm⟩ := hm
  obtain ⟨v,hv,y,hy,he⟩ := Submodule.mem_sup.mp (Submodule.mem_colon_singleton.mp hsm)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have he' : (s*u^n) • x - c • constantVector K ∈ N := by rwa [← he,add_sub_cancel_right]
  have hc' : (s*(u^n*w)-c*b) • constantVector K ∈ N := by
    convert N.sub_mem (N.smul_mem b he') (N.smul_mem (s*u^n) hw) using 1
    rw [smul_sub,smul_sub,smul_comm b (s*u^n),sub_sub_sub_cancel_left,
      sub_smul,← mul_smul,← mul_smul,mul_assoc s,mul_comm b]
  have h₁ : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have h₂ : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  refine principalAt_iff.mpr ⟨s,hs,c,?_⟩
  rw [← hp _ h₁ _ h₂ hc]
  exact Submodule.mem_colon_singleton.mpr hc'


variable {F : Type} [Field F] [Algebra K F]

/-- Regular functions on a chart at a point z, represented inside the
generic field using the chart coordinates v. -/
def chartRegular (v : Fin 4 → F) (z : Fin 4 → K) : Subalgebra K F where
  carrier := {x | ∃ a b : Ambient K, eval z b ≠ 0 ∧ aeval v b ≠ 0 ∧ aeval v a = x * aeval v b}
  zero_mem' := ⟨0,1,by simp,by simp,by simp⟩
  one_mem' := ⟨1,1,by simp,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,hb',ha⟩ ⟨c,d,hd,hd',hc⟩
    refine ⟨a*d+c*b,b*d,by simpa using mul_ne_zero hb hd,by simpa using mul_ne_zero hb' hd',?_⟩
    rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring
  mul_mem' := by
    rintro x y ⟨a,b,hb,hb',ha⟩ ⟨c,d,hd,hd',hc⟩
    refine ⟨a*c,b*d,by simpa using mul_ne_zero hb hd,by simpa using mul_ne_zero hb' hd',?_⟩
    rw [map_mul,map_mul,ha,hc]
    ring
  algebraMap_mem' := fun x => ⟨C x,1,by simp,by simp,by simp⟩

/-- Every polynomial in the chart coordinates is regular. -/
lemma chartRegular_poly (v : Fin 4 → F) (z : Fin 4 → K) (f : Ambient K) :
    aeval v f ∈ chartRegular v z := ⟨f,1,by simp,by simp,by simp⟩

/-- A regular tangent on the coordinate functions differentiates the
entire local ring into itself, including all unit denominators. -/
lemma chartRegular_deriv {v : Fin 4 → F} (D : Derivation K F F) {a : F}
    (h : ∀ i, a * D (v i) ∈ chartRegular v z) :
    ∀ x ∈ chartRegular v z, a * D x ∈ chartRegular v z := by
  let R := chartRegular v z
  have hf (f : Ambient K) : a * D (aeval v f) ∈ R := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [Derivation.map_algebraMap]
    | add f g hf hg => rw [map_add,map_add,mul_add]; exact R.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,
        mul_left_comm a _ (D _),mul_left_comm a _ (D _)]
      exact R.add_mem (R.mul_mem (chartRegular_poly _ _ _) (h i))
        (R.mul_mem (by simpa using chartRegular_poly v z (X i)) hf)
  rintro x ⟨f,g,hg,hg',he⟩
  have hinv : (aeval v g)⁻¹ ∈ R := ⟨1,g,hg,hg',by simp [hg']⟩
  have H := R.mul_mem (R.sub_mem (hf f)
    (R.mul_mem (show x ∈ R from ⟨f,g,hg,hg',he⟩) (hf g))) hinv
  rw [he,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at H
  convert H using 1
  field_simp
  ring

/-- A local divisibility certificate shows regularity of the associated
fraction in every chart satisfying the equations. -/
lemma chartRegular_div {v : Fin 4 → F} (hv : ∀ x ∈ I, aeval v x = 0)
    (hv' : ∀ s : Ambient K, aeval v s = 0 → eval z s = 0)
    {f b : Ambient K} (hb : aeval v b ≠ 0) (hf : f ∈ principalAt I z b) :
    aeval v f / aeval v b ∈ chartRegular v z := by
  obtain ⟨s,hs,c,hc⟩ := principalAt_iff.mp hf
  have h : aeval v s ≠ 0 := mt (hv' _) hs
  have ht := hv _ hc
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at ht
  refine ⟨c,s,hs,h,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hb,← ht,mul_comm]


/-- Clearing a chart polynomial at a point normalized by z r = 1
preserves its value at that point. -/
lemma clearChartEval {r : Fin 4} (hr : z r = 1) {y : Fin 4 → F}
    (hr' : y r ≠ 0) (f : Ambient K) :
    ∃ (n : ℕ) (g : Ambient K), aeval y g = y r^n * aeval (fun i => y i / y r) f ∧
      eval z g = eval z f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp,rfl⟩
  | add f g hf hg =>
    obtain ⟨n,a,ha,ea⟩ := hf
    obtain ⟨m,b,hb,eb⟩ := hg
    refine ⟨n+m,a*X r^m+b*X r^n,?_,by simp [hr,ea,eb]⟩
    simp only [map_add,map_mul,map_pow,aeval_X,ha,hb,pow_add]
    ring
  | mul_X f i hf =>
    obtain ⟨n,a,ha,ea⟩ := hf
    refine ⟨n+1,a*X i,?_,by simp [ea]⟩
    rw [map_mul,map_mul,ha,aeval_X,aeval_X,pow_succ]
    field_simp

/-- Dehomogenizing generic coordinates at r preserves the equations.
Every relation there specializes to any point normalized by z r = 1. -/
lemma chartSpecialization {y : Fin 4 → F} (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z)) {r : Fin 4}
    (hr : z r = 1) (hr' : y r ≠ 0) :
    let v := fun i => y i / y r
    (∀ x ∈ I, aeval v x = 0) ∧ ∀ x : Ambient K, aeval v x = 0 → eval z x = 0 := by
  intro v
  constructor
  · intro x hx
    rw [← sum_homogeneousComponent x,map_sum]
    apply Finset.sum_eq_zero
    intro n _
    rw [show v = fun i => (y r)⁻¹ * y i from funext fun i => div_eq_inv_mul ..,
      scaleHomogeneous _ _ (homogeneousComponent_isHomogeneous ..),
      (hy _).mpr (hc _ hx n),mul_zero]
  intro x hx
  obtain ⟨n,g,hg,eg⟩ := clearChartEval hr hr' x
  rw [← eg]
  exact hz ((hy _).mp (by rw [hg,hx,mul_zero]))

/-- The constant section controls poles in every normalized chart.
The common list has length exactly the graded cokernel dimension.
Each positive multiplicity incurs at most one additional pole. -/
lemma constantPoles [IsAlgClosed K] {N : Submodule (Ambient K) (Vector5 K)}
    (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) (hN : QuotientKernel M p K N) (hp : pureKernel M p N)
    (hc : constantVector K ∉ N) {e : ℤ}
    (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K) :
    ∃ L : List (Fin 4 → K), (∀ z ∈ L, onCone (ideal M K) z) ∧ (L.length : ℤ) = e ∧
      ∀ z, onCone (ideal M K) z → ∀ r, z r = 1 →
        ∀ u, lineParameter (ideal M K) z u → ∀ (m : ℕ) (b w : Ambient K) (i : Fin 4),
          b.IsHomogeneous m → b ∉ ideal M K → w.IsHomogeneous (m+(p+p)) →
          b • ratioVector p K r i - w • constantVector K ∈ N →
          let v := fun j => y j / y r
          let W := aeval y w / (aeval y b * y r^p) / y r^p
          let n := lineCount L z
          (aeval v u)^n * W ∈ chartRegular v z ∧
          ∀ (D : Derivation K F F) (a : F), (∀ j, a * D (v j) ∈ chartRegular v z) →
            (aeval v u)^(n + if n = 0 then 0 else 1) *
              (a * (v i^(p-1) * D (v i) + D W)) ∈ chartRegular v z := by
  have hx : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hw : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  obtain ⟨L,hl,dl,el⟩ := quotientLocalLength hi he hd _ (quotientAdjoin hN hx hw) hq
  refine ⟨L,hl,dl,?_⟩
  intro z hz r hr u hu m b w i db hb dw h v W n
  have hr' : y r ≠ 0 := by
    intro h'
    have e : eval z (X r) = 0 := hz.1 ((hy _).mp (by simpa using h'))
    simp [hr] at e
  have hi' : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  obtain ⟨hv,hv'⟩ := chartSpecialization hy hi' hz.1 hr hr'
  have hs {f : Ambient K} {t} (hf : f.IsHomogeneous t) :
      aeval v f = (y r)⁻¹^t * aeval y f := by
    rw [show v = fun i => (y r)⁻¹ * y i from funext fun i => div_eq_inv_mul ..]
    exact scaleHomogeneous _ _ hf
  have hb' : aeval v b ≠ 0 := by
    rw [hs db]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr')) (mt (hy _).mp hb)
  have hwr : (aeval v u)^n * W ∈ chartRegular v z := by
    have hm := el z hz u hu _ (ratioVector_spec M p K r i).1 _ (ratioVector_spec M p K r i).2
    have h' := chartRegular_div hv hv' hb' (correctionNumerator hp hc h hm)
    rw [map_mul,map_pow,hs dw,hs db] at h'
    convert h' using 1
    unfold W n v
    rw [pow_add,pow_add,inv_pow,inv_pow]
    field_simp
  refine ⟨hwr,fun D a ha => ?_⟩
  exact linePole (p := p) D _ (chartRegular_deriv D ha) (chartRegular_poly _ _ u)
    (by simpa using chartRegular_poly v z (X i)) n hwr


/-- A regular chart fraction defines a regular fraction on the cone. -/
lemma chartRegular_cone {r : Fin 4} (hr : z r = 1) {y : Fin 4 → F}
    (hr' : y r ≠ 0) :
    chartRegular (fun i => y i / y r) z ≤ chartRegular y z := by
  rintro x ⟨a,b,hb,hb',ha⟩
  obtain ⟨n,c,hc,_⟩ := clearChartEval hr hr' a
  obtain ⟨m,d,hd,ed⟩ := clearChartEval hr hr' b
  refine ⟨c * X r^m,d * X r^n,by simp [hr,ed,hb],by simp [hd,hb',hr'],?_⟩
  rw [map_mul,map_mul,map_pow,map_pow,aeval_X,hc,hd,ha]
  ring

/-- The cone fraction test is equivalent to local divisibility for
arbitrary polynomial numerators and nonzero denominators. -/
lemma regular_iff_principal {y : Fin 4 → F} (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hz : I ≤ RingHom.ker (eval z)) {f g : Ambient K} (hg : g ∉ I) :
    aeval y f / aeval y g ∈ chartRegular y z ↔ f ∈ principalAt I z g := by
  refine ⟨?_,chartRegular_div (fun _ h => (hy _).mpr h)
    (fun _ h => hz ((hy _).mp h)) (mt (hy _).mp hg)⟩
  rintro ⟨a,b,hb,_,ha⟩
  rw [div_mul_eq_mul_div,eq_div_iff (mt (hy _).mp hg)] at ha
  refine principalAt_iff.mpr ⟨b,hb,a,(hy _).mp ?_⟩
  rw [map_sub,map_mul,map_mul,ha,mul_comm,sub_self]

/-- The divisor of a nonzero homogeneous form has total multiplicity
D times the degree. This applies to every projective representative. -/
lemma formDivisor [IsAlgClosed K] (M : Model) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {f : Ambient K} {n : ℕ} (hf : f.IsHomogeneous n) (hf' : f ∉ ideal M K) :
    ∃ L : List (Fin 4 → K), (∀ z ∈ L, onCone (ideal M K) z) ∧ L.length = M.D*n ∧
      ∀ z, onCone (ideal M K) z → ∀ u, lineParameter (ideal M K) z u →
        hasLocalOrder (ideal M K) z u f (lineCount L z) := by
  have hc : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  have hlt : ideal M K < ideal M K ⊔ Ideal.span {f} := by
    refine lt_of_le_of_ne le_sup_left fun e => hf' ?_
    exact (show Ideal.span {f} ≤ ideal M K from e.symm ▸ le_sup_right)
      (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨L,hL,dl,el⟩ := cyclicLocalLength M hi he _ (closedParts_split hc hf).1 hlt
  refine ⟨L,hL,?_,?_⟩
  · have heq : (ideal M K).colon {f} = ideal M K := by
      ext x
      rw [Submodule.mem_colon_singleton,smul_eq_mul]
      exact ⟨fun h => (hi.mem_or_mem h).resolve_right hf',fun h => Ideal.mul_mem_right _ _ h⟩
    obtain ⟨t,h₁,h₂,h₃⟩ := (he.and ((tendsto_add_atTop_nat n).eventually (he.and dl))).exists
    rw [cyclicSplit hc hf,heq,h₃,Nat.cast_add,h₁,Nat.cast_add] at h₂
    have : (L.length : ℤ) = (M.D : ℤ)*n := by linarith
    exact_mod_cast this
  intro z hz u hu
  obtain ⟨m,hm⟩ := localOrderExists hi hc hz.1 hu hf hf'
  have e : principalAt (ideal M K) z f = principalAt (ideal M K) z (u^lineCount L z) :=
    el _ hz _ hu
  have hle : lineCount L z ≤ m :=
    (localOrder_le hi hz.1 hu hm).mp (principalAt_le.mp e.le)
  have hw : hasLocalOrder (ideal M K) z u (u^lineCount L z) (lineCount L z) :=
    ⟨1,1,by simp,by simp,by simp⟩
  rw [localOrder_principal hm] at e
  have hge := (localOrder_le hi hz.1 hu hw).mp (principalAt_le.mp e.ge)
  rwa [le_antisymm hle hge]


/-- Sum local inequalities by counting projective lines with repetition.
For a positive pole order the reduced support contributes one copy. -/
lemma sumLineCounts {R E A B : List (Fin 4 → K)} {k : ℕ}
    (hR : ∀ z ∈ R, onCone I z) (hB : ∀ z ∈ B, onCone I z)
    (h : ∀ z, onCone I z →
      k * lineCount R z + lineCount B z ≤ lineCount A z + lineCount E z +
        (if lineCount E z = 0 then 0 else 1)) :
    ∃ b : ℕ, b ≤ E.length ∧ k*R.length + B.length ≤ A.length + E.length + b := by
  classical
  let T := E.map pointLine
  refine ⟨T.dedup.length,by simpa [T] using T.dedup_sublist.length_le,?_⟩
  let W := R.map pointLine
  have he : ((List.replicate k W).flatten ++ B.map pointLine).Subperm
      (A.map pointLine ++ T ++ T.dedup) := by
    rw [List.subperm_iff_count]
    intro l
    rw [List.count_append,List.count_append,List.count_append,List.count_flatten,
      List.map_replicate,List.sum_replicate,smul_eq_mul,List.count_dedup]
    by_cases hw : l ∈ W ∨ l ∈ B.map pointLine
    · obtain ⟨z,hz,rfl⟩ : ∃ z, onCone I z ∧ pointLine z = l := by
        rcases hw with hw | hw
        · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
          exact ⟨z,hR z hz,rfl⟩
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
        exact ⟨z,hB z hz,rfl⟩
      have hi : (if pointLine z ∈ T then 1 else 0) =
          (if lineCount E z = 0 then 0 else 1 : ℕ) := by
        split
        · next h => exact (ite_eq_right (ne_of_gt (List.count_pos_iff.mpr h))).symm
        · next h => exact (ite_eq_left (List.count_eq_zero_of_not_mem h)).symm
      rw [hi]
      exact h z hz
    push Not at hw
    rw [List.count_eq_zero_of_not_mem hw.1,List.count_eq_zero_of_not_mem hw.2,mul_zero,
      add_zero]
    exact Nat.zero_le _
  simpa only [List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate,
    smul_eq_mul,W,T,List.length_map] using he.length_le

/-- A regular ratio of two nonzero forms has nonnegative order.
Both orders are measured with respect to the same parameter. -/
lemma regularOrder {y : Fin 4 → F} (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {f g : Ambient K} {m n : ℕ} (hf : hasLocalOrder I z u f m) (hg : hasLocalOrder I z u g n)
    (hg' : g ∉ I) (h : aeval y f / aeval y g ∈ chartRegular y z) : n ≤ m := by
  have ht := (regular_iff_principal hy hz hg').mp h
  rw [localOrder_principal hg] at ht
  exact (localOrder_le hi hz hu hf).mp ht

/-- The divisor comparison in the degree test for the normalized
differential. The numerator degree exceeds the denominator by d. -/
lemma poleDegree [IsAlgClosed K] (M : Model) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {y : Fin 4 → F} (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    {f g : Ambient K} {m d k : ℕ} (df : f.IsHomogeneous (m+d)) (dg : g.IsHomogeneous m)
    (hf : f ∉ ideal M K) (hg : g ∉ ideal M K)
    {R E : List (Fin 4 → K)} (hR : ∀ z ∈ R, onCone (ideal M K) z)
    (h : ∀ z, onCone (ideal M K) z →
      ∃ w, onCone (ideal M K) w ∧ pointLine z = pointLine w ∧
      ∃ u, lineParameter (ideal M K) w u ∧
        let n := lineCount E w
        ((aeval y u)^(n + if n = 0 then 0 else 1) * aeval y f) /
          ((aeval y u)^(k * lineCount R w) * aeval y g) ∈ chartRegular y w) :
    ∃ b : ℕ, b ≤ E.length ∧ k * R.length ≤ M.D * d + E.length + b := by
  obtain ⟨A,_,da,ea⟩ := formDivisor M hi he df hf
  obtain ⟨B,hB,db,eb⟩ := formDivisor M hi he dg hg
  suffices hh : ∀ z, onCone (ideal M K) z →
      k * lineCount R z + lineCount B z ≤ lineCount A z + lineCount E z +
        (if lineCount E z = 0 then 0 else 1) by
    obtain ⟨b,hb,hle⟩ := sumLineCounts hR hB hh
    rw [da,db,Nat.mul_add] at hle
    exact ⟨b,hb,by omega⟩
  intro z hz
  obtain ⟨w,hw,hw',u,hu,H⟩ := h z hz
  have hu' (n) : hasLocalOrder (ideal M K) w u (u^n) n :=
    ⟨1,1,by simp,by simp,by simp⟩
  let n := lineCount E w
  let i := n + if n = 0 then 0 else 1
  let j := k * lineCount R w
  have h' := regularOrder hy hi hw.1 hu (localOrder_mul (hu' i) (ea _ hw _ hu))
    (localOrder_mul (hu' j) (eb _ hw _ hu))
    (hi.mul_notMem (fun e => hu.2.1 (hi.mem_of_pow_mem _ e)) hg)
    (by rw [map_mul,map_mul,map_pow,map_pow]; exact H)
  have eql (C : List (Fin 4 → K)) : lineCount C z = lineCount C w := by
    unfold lineCount
    rw [hw']
  rw [eql,eql,eql,eql]
  unfold i j n at h'
  omega


/-- The p-th power of the tangent pairs with the pulled-back
differential slots in homogeneous coordinates. -/
def tangentValue (p : ℕ) (y : Fin 4 → F) (D : Derivation K F F) (x : Vector5 K) : F :=
  ∑ i, aeval y (x (some i)) * (D (y i))^p

/-- Polynomial linearity of the generic tangent test. -/
lemma tangentValue_smul (p : ℕ) (y : Fin 4 → F) (D : Derivation K F F)
    (x : Vector5 K) (b : Ambient K) :
    tangentValue p y D (b • x) = aeval y b * tangentValue p y D x := by
  simp [tangentValue,Finset.mul_sum,mul_assoc]

/-- The Euler quotient pairs with the tangent. Conormal vectors vanish
by differentiating their equations before taking p-th powers. -/
lemma tangentValue_zero [Fact p.Prime] [CharP F p] {y : Fin 4 → F}
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K) (D : Derivation K F F)
    {x : Vector5 K} (hx : x ∈ eulerRelations M p K) : tangentValue p y D x = 0 := by
  have ev (g : IntegralForm) : aeval y (reduce K g) = SixStep.ev y g := by
    rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
  have hadd (x w : Vector5 K) :
      tangentValue p y D (x+w) = tangentValue p y D x + tangentValue p y D w := by
    simp [tangentValue,add_mul,Finset.sum_add_distrib]
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [hadd,tangentValue_smul,show tangentValue p y D (constantVector K) = 0 by
    simp [tangentValue,constantVector],mul_zero,add_zero]
  clear hx
  unfold relations at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f,hf,rfl⟩
    · apply Finset.sum_eq_zero
      intro i _
      rw [(hy _).mpr (by simpa using hx (some i)),zero_mul]
    have h : SixStep.ev y f = 0 := by
      rw [← ev,hy]
      exact Ideal.subset_span ⟨_,hf,rfl⟩
    have h' := congrArg D h
    rw [chartDerivative,map_zero] at h'
    simp only [tangentValue,vector,map_pow,ev,← mul_pow,← sum_pow_char,h']
    exact zero_pow (Fact.out : p.Prime).ne_zero
  | zero => simp [tangentValue]
  | add a b _ _ ha hb => rw [hadd,ha,hb,add_zero]
  | smul a b _ hb => rw [tangentValue_smul,hb,mul_zero]

/-- The tangent test of a ratio vector is the p-th power of its
ordinary derivative with both homogeneous denominators restored. -/
lemma tangentValue_ratio [Fact p.Prime] [CharP F p] {y : Fin 4 → F}
    (D : Derivation K F F) {r : Fin 4} (hr : y r ≠ 0) (i : Fin 4) :
    tangentValue p y D (ratioVector p K r i) = (y r ^ 2 * D (y i / y r))^p := by
  simp only [tangentValue,ratioVector,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
  simp only [Pi.single_apply,Option.some.injEq,apply_ite,map_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_pow,aeval_X]
  rw [← mul_pow,← mul_pow,← sub_pow_char_of_commute p (Commute.all _ _),
    Derivation.leibniz_div,smul_eq_mul,smul_eq_mul]
  congr 1
  field_simp
  rfl

/-- Degree test for the pencil differential. Its divisor is measured by
the zeros of the local derivative of the pencil, including the infinity
chart. All tangent ratios must be regular in the selected local frame. -/
def pencilOrders (I : Ideal (Ambient K)) (y : Fin 4 → F) (D : Derivation K F F)
    (R : List (Fin 4 → K)) : Prop :=
  (∀ z ∈ R, onCone I z) ∧ ∀ z, onCone I z →
    ∃ w, onCone I w ∧ pointLine z = pointLine w ∧ ∃ r, w r = 1 ∧
      ∃ u, lineParameter I w u ∧ ∃ i,
        let v := fun j => y j / y r
        D (v i) ≠ 0 ∧
        (∀ j, (D (v i))⁻¹ * D (v j) ∈ chartRegular v w) ∧
        (v 0)^2 / (D (v i) * (aeval y u)^(lineCount R w)) ∈ chartRegular y w


/-- The pencil ratio generates the generic Euler quotient. -/
lemma pencilRatioColon [Fact p.Prime] [CharP K p] [CharP F p] {y : Fin 4 → F}
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1 / y 0) = 1) :
    (eulerRelations M p K).colon {ratioVector p K 0 1} = ideal M K := by
  have hc : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hw : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  refine le_antisymm ?_
    (quotientColon (quotientAdjoin (relationsKernel M) hc hw) (ratioVector_spec M p K 0 1).2).2
  intro f hf
  have h := tangentValue_zero hy D (Submodule.mem_colon_singleton.mp hf)
  rw [tangentValue_smul,tangentValue_ratio D h₀,hD] at h
  exact (hy _).mp ((mul_eq_zero.mp h).resolve_right (by simp [h₀]))

/-- The Euler cokernel at the pencil ratio has multiplicity at least p
times the multiplicity of the ordinary pencil differential at every point. -/
lemma eulerMultiplicity [Fact p.Prime] [CharP F p] {y : Fin 4 → F}
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hi : (ideal M K).IsPrime) (h₀ : y 0 ≠ 0) (D : Derivation K F F)
    (hD : D (y 1 / y 0) = 1) {R E : List (Fin 4 → K)}
    (hR : pencilOrders (ideal M K) y D R)
    (hE : ∀ z, onCone (ideal M K) z → ∀ u, lineParameter (ideal M K) z u →
        ∀ x ∈ radialKernel M p K 1, ∀ t, weight p K t x →
          u^lineCount E z ∈ idealAt z ((eulerRelations M p K ⊔
            Submodule.span (Ambient K) {ratioVector p K 0 1}).colon {x}))
    (z : Fin 4 → K) (hz : onCone (ideal M K) z) :
    p * lineCount R z ≤ lineCount E z := by
  obtain ⟨w,hw,hw',r,hr,u,hu,i,hv,_,hreg⟩ := hR.2 _ hz
  have hr' : y r ≠ 0 := by
    intro h'
    have e : eval w (X r) = 0 := hw.1 ((hy _).mp (by simpa using h'))
    simp [hr] at e
  obtain ⟨s,hs,hsm⟩ := hE w hw u hu _ (ratioVector_spec M p K r i).1 _ (ratioVector_spec M p K r i).2
  obtain ⟨v,he,b,hb,e⟩ := Submodule.mem_sup.mp (Submodule.mem_colon_singleton.mp hsm)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  have ha : (s*u^lineCount E w) • ratioVector p K r i - c • ratioVector p K 0 1 ∈
      eulerRelations M p K := by rwa [← e,add_sub_cancel_right]
  have ht := tangentValue_zero hy D ha
  rw [show ∀ x b, tangentValue p y D (x-b) =
      tangentValue p y D x - tangentValue p y D b from by
        intro x y; simp [tangentValue,sub_mul,Finset.sum_sub_distrib],
    tangentValue_smul,tangentValue_smul,tangentValue_ratio D hr',tangentValue_ratio D h₀,
    hD,mul_one,sub_eq_zero,map_mul,map_pow] at ht
  have hs' : aeval y s ≠ 0 := fun h => hs (hw.1 ((hy _).mp h))
  have hn : aeval y u ≠ 0 := mt (hy _).mp hu.2.1
  have hv' : D (y i / y r) ≠ 0 := hv
  have H : aeval y (u^lineCount E w) / aeval y (u^(p*lineCount R w)) ∈ chartRegular y w := by
    have H' : aeval y c / aeval y s ∈ chartRegular y w :=
      ⟨c,s,hs,hs',(div_mul_cancel₀ _ hs').symm⟩
    convert (chartRegular y w).mul_mem H' ((chartRegular y w).pow_mem hreg p) using 1
    change _ = _ * ((y 0 / y r)^2 / (D (y i / y r) * (aeval y u)^lineCount R w))^p
    rw [map_pow,map_pow,Nat.mul_comm p, pow_mul,div_pow,mul_pow,div_pow]
    rw [show aeval y c = _ from (eq_div_iff (pow_ne_zero p (pow_ne_zero 2 h₀))).mpr ht.symm]
    rw [mul_pow,div_pow]
    field_simp
  have ho (n) : hasLocalOrder (ideal M K) w u (u^n) n :=
    ⟨1,1,by simp,by simp,by simp⟩
  have h := regularOrder hy hi hw.1 hu (ho _) (ho _)
    (fun h => hu.2.1 (hi.mem_of_pow_mem _ h)) H
  simpa only [lineCount,hw'] using h


/-- The rank-two and Euler-line estimates follow from the ordinary
pencil ramification count by the graded cokernel formula. -/
lemma eulerFromOrders [Fact p.Prime] [CharP K p] [CharP F p] [IsAlgClosed K]
    (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) {y : Fin 4 → F} (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1 / y 0) = 1)
    {R : List (Fin 4 → K)} (hR : pencilOrders (ideal M K) y D R)
    (hr : 2*(M.D : ℤ) + (2*M.g-2 : ℤ) ≤ R.length)
    (e : ℤ) (hq : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K (eulerRelations M p K) t : ℤ) =
        (M.D : ℤ)*t + 1 - M.g + e) :
    (p : ℤ)*(2*M.g-2 : ℤ) ≤ e := by
  have hc : constantVector K ∈ radialKernel M p K 1 := by simp [radialKernel,radial,constantVector]
  have hw : weight p K 0 (constantVector K) := ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
  have hL : QuotientKernel M p K (eulerRelations M p K) :=
    quotientAdjoin (relationsKernel M) hc hw
  obtain ⟨hx,hw'⟩ := ratioVector_spec M p K 0 1
  have hq' : ∀ᶠ t : ℕ in atTop, (quotientDimension M p K (eulerRelations M p K ⊔
      Submodule.span (Ambient K) {ratioVector p K 0 1}) t : ℤ) = e + 2*p*M.D := by
    obtain ⟨b,hb⟩ := eventually_atTop.mp he
    filter_upwards [hq,eventually_ge_atTop (b+(p+p))] with t ht ht'
    obtain ⟨s,rfl⟩ : ∃ s, t = s+(p+p) := ⟨t-(p+p),by omega⟩
    rw [quotientSplit hL hx hw',pencilRatioColon hy h₀ D hD,Nat.cast_add,hb _ (by omega)] at ht
    push_cast at ht
    linarith
  obtain ⟨E,_,de,ee⟩ := quotientLocalLength hi he hd _ (quotientAdjoin hL hx hw') hq'
  have hle : p * R.length ≤ E.length := by
    have ht := sumLineCounts (k := p) (E := []) (A := E) (B := []) hR.1 (by simp)
      (by simpa [lineCount] using eulerMultiplicity hy hi h₀ D hD hR ee)
    obtain ⟨b,hb,hb'⟩ := ht
    simp at hb
    simpa [hb] using hb'
  have ht : (p : ℤ) * R.length ≤ E.length := by exact_mod_cast hle
  nlinarith [mul_le_mul_of_nonneg_left hr (Int.natCast_nonneg p)]


/-- Rational functions of homogeneous degree zero in the generic field. -/
def degreeZero (K : Type) [Field K] [Algebra K F] (y : Fin 4 → F) : Subfield F where
  carrier := {x | ∃ (n : ℕ) (f g : Ambient K), f.IsHomogeneous n ∧ g.IsHomogeneous n ∧
    aeval y g ≠ 0 ∧ aeval y f = x * aeval y g}
  zero_mem' := ⟨0,0,1,isHomogeneous_zero ..,isHomogeneous_one ..,by simp,by simp⟩
  one_mem' := ⟨0,1,1,isHomogeneous_one ..,isHomogeneous_one ..,by simp,by simp⟩
  add_mem' := by
    rintro x w ⟨n,a,b,da,db,hb,ha⟩ ⟨m,c,d,dc,dd,hd,hc⟩
    refine ⟨n+m,a*d+b*c,b*d,(da.mul dd).add (db.mul dc),db.mul dd,
      by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,ha,hc]
    ring
  mul_mem' := by
    rintro x w ⟨n,a,b,da,db,hb,ha⟩ ⟨m,c,d,dc,dd,hd,hc⟩
    refine ⟨n+m,a*c,b*d,da.mul dc,db.mul dd,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
    rw [map_mul,map_mul,ha,hc]
    ring
  neg_mem' := by
    rintro x ⟨n,a,b,da,db,hb,ha⟩
    exact ⟨n,-a,b,da.neg,db,hb,by rw [map_neg,ha,neg_mul]⟩
  inv_mem' := by
    rintro x ⟨n,a,b,da,db,hb,ha⟩
    by_cases h : x = 0
    · exact ⟨0,0,1,isHomogeneous_zero ..,isHomogeneous_one ..,by simp,by simp [h]⟩
    exact ⟨n,b,a,db,da,by rw [ha]; exact mul_ne_zero h hb,by rw [ha,inv_mul_cancel_left₀ h]⟩

/-- Every polynomial on the normalized chart has degree zero. -/
lemma degreeZero_chart {y : Fin 4 → F} (h₀ : y 0 ≠ 0) (f : Ambient K) :
    aeval (fun i => y i/y 0) f ∈ degreeZero K y := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,C c,1,isHomogeneous_C ..,isHomogeneous_one ..,by simp,by simp⟩
  | add f g hf hg => rw [map_add]; exact (degreeZero K y).add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,aeval_X]
    exact (degreeZero K y).mul_mem hf
      ⟨1,X i,X 0,isHomogeneous_X ..,isHomogeneous_X ..,by simpa using h₀,
        by simp [div_mul_cancel₀ _ h₀]⟩

/-- The two constant-rank chart equations detect every tangent row
vanishing at the first two indices. -/
lemma pencilRows [Fact p.Prime] [CharP F p] {v : Fin 4 → F}
    (hd : SixStep.ev v M.minor ≠ 0) {x : Fin 4 → F}
    (h₀ : x 0 = 0) (h₁ : x 1 = 0)
    (h : ∀ j, ∑ i, SixStep.ev v (pderiv i (M.eqn j))^p * x i = 0) :
    ∀ i, x i = 0 := by
  have hd' := pow_ne_zero p hd
  simp only [Model.minor,map_sub,map_mul,sub_pow_char,mul_pow] at hd'
  simp only [Fin.sum_univ_four,h₀,h₁,mul_zero,zero_add] at h
  have h₂ : x 2 = 0 := by
    apply mul_left_cancel₀ hd'
    linear_combination SixStep.ev v (pderiv 3 (M.eqn 1))^p * h 0 -
      SixStep.ev v (pderiv 3 (M.eqn 0))^p * h 1
  have h₃ : x 3 = 0 := by
    apply mul_left_cancel₀ hd'
    linear_combination SixStep.ev v (pderiv 2 (M.eqn 0))^p * h 1 -
      SixStep.ev v (pderiv 2 (M.eqn 1))^p * h 0
  intro i
  fin_cases i <;> assumption

/-- The nonzero pencil minor stays nonzero after dehomogenization. -/
lemma chartMinor [Fact p.Prime] [Algebra (ZMod p) K] (hm : M.Valid d a)
    (hr : Reduction M p) {y : Fin 4 → F}
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (h₀ : y 0 ≠ 0) : SixStep.ev (fun i => y i/y 0) M.minor ≠ 0 := by
  have hd : SixStep.ev y M.minor ≠ 0 := by
    have h : aeval y (reduce K M.minor) = SixStep.ev y M.minor := by
      rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
      exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
    rw [← h]
    exact mt (hy _).mp (genericMinor hm hr)
  obtain ⟨n,hn⟩ := (hr.equations 0).1
  obtain ⟨m,hm'⟩ := (hr.equations 1).1
  have hf : M.minor.IsHomogeneous (n-1+(m-1)) :=
    (hn.pderiv.mul hm'.pderiv).sub (hn.pderiv.mul hm'.pderiv)
  rw [show (fun i => y i / y 0) = fun i => (y 0)⁻¹ * y i from funext fun i => div_eq_inv_mul ..]
  change aeval _ M.minor ≠ 0
  rw [scaleHomogeneous _ _ hf]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h₀)) hd


/-- On the first chart D preserves the degree-zero field on polynomial
expressions. Cramer's rule solves for both non-pencil derivatives. -/
lemma degreeZero_deriv {y : Fin 4 → F} (h₀ : y 0 ≠ 0)
    (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hd : SixStep.ev (fun i => y i/y 0) M.minor ≠ 0)
    (h : ∀ j, SixStep.ev (fun i => y i/y 0) (M.eqn j) = 0) (f : Ambient K) :
    D (aeval (fun i => y i/y 0) f) ∈ degreeZero K y := by
  let v := fun i => y i / y 0
  let L := degreeZero K y
  have ev (g : IntegralForm) : SixStep.ev v g ∈ L := by
    have e : aeval v (reduce K g) = SixStep.ev v g := by
      rw [reduce,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
      exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
    rw [← e]
    exact degreeZero_chart h₀ _
  have hv₀ : D (v 0) = 0 := by simp [v,div_self h₀]
  have hv₁ : D (v 1) = 1 := hD
  have he (j) : SixStep.ev v (pderiv 1 (M.eqn j)) + SixStep.ev v (pderiv 2 (M.eqn j)) * D (v 2) +
      SixStep.ev v (pderiv 3 (M.eqn j)) * D (v 3) = 0 := by
    have h' : SixStep.ev v (M.eqn j) = 0 := h j
    simpa only [chartDerivative,Fin.sum_univ_four,hv₀,hv₁,map_zero,mul_zero,mul_one,zero_add]
      using congrArg D h'
  let A (i : Fin 4) (j) := SixStep.ev v (pderiv i (M.eqn j))
  have hc (x : F) (hx : SixStep.ev v M.minor * x ∈ L) : x ∈ L := by
    simpa only [inv_mul_cancel_left₀ (show SixStep.ev v M.minor ≠ 0 from hd)] using
      L.mul_mem (L.inv_mem (ev M.minor)) hx
  have h₂ : D (v 2) ∈ L := by
    apply hc
    have e : SixStep.ev v M.minor * D (v 2) = A 3 0 * A 1 1 - A 3 1 * A 1 0 := by
      simp only [Model.minor,map_sub,map_mul,A]
      linear_combination SixStep.ev v (pderiv 3 (M.eqn 1)) * he 0 -
        SixStep.ev v (pderiv 3 (M.eqn 0)) * he 1
    rw [e]
    exact L.sub_mem (L.mul_mem (ev _) (ev _)) (L.mul_mem (ev _) (ev _))
  have h₃ : D (v 3) ∈ L := by
    apply hc
    have e : SixStep.ev v M.minor * D (v 3) = A 2 1 * A 1 0 - A 2 0 * A 1 1 := by
      simp only [Model.minor,map_sub,map_mul,A]
      linear_combination SixStep.ev v (pderiv 2 (M.eqn 0)) * he 1 -
        SixStep.ev v (pderiv 2 (M.eqn 1)) * he 0
    rw [e]
    exact L.sub_mem (L.mul_mem (ev _) (ev _)) (L.mul_mem (ev _) (ev _))
  have hv (i) : D (v i) ∈ L := by
    fin_cases i
    · exact hv₀.symm ▸ L.zero_mem
    · exact hv₁.symm ▸ L.one_mem
    · exact h₂
    · exact h₃
  change D (aeval v f) ∈ L
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add]; exact L.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact L.add_mem (L.mul_mem (degreeZero_chart h₀ _) (by rw [aeval_X]; exact hv i))
      (L.mul_mem (degreeZero_chart h₀ _) hf)

/-- The nonzero coefficient of the normalized differential is a
rational function on the projective curve. -/
lemma degreeZero_delta {y : Fin 4 → F} (h₀ : y 0 ≠ 0)
    (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hd : SixStep.ev (fun i => y i/y 0) M.minor ≠ 0)
    (h : ∀ j, SixStep.ev (fun i => y i/y 0) (M.eqn j) = 0)
    {m : ℕ} {b w : Ambient K} (db : b.IsHomogeneous m) (dw : w.IsHomogeneous (m+(p+p))) :
    (y 1/y 0)^(p-1) * D (y 1/y 0) +
      D (aeval y w / (aeval y b * y 0^p) / y 0^p) ∈ degreeZero K y := by
  let v := fun i => y i / y 0
  let L := degreeZero K y
  have h' := degreeZero_deriv h₀ D hD hd h
  have hs {f : Ambient K} {n : ℕ} (hf : f.IsHomogeneous n) :
      aeval v f = (y 0)⁻¹^n * aeval y f := by
    rw [show v = fun i => (y 0)⁻¹ * y i from funext fun i => div_eq_inv_mul ..]
    exact scaleHomogeneous _ _ hf
  have e : aeval y w / (aeval y b * y 0^p) / y 0^p = aeval v w / aeval v b := by
    rw [hs dw,hs db,pow_add,pow_add,inv_pow,inv_pow]
    field_simp
  rw [e,hD,mul_one,Derivation.leibniz_div,smul_eq_mul,smul_eq_mul]
  have h₁ : y 1/y 0 ∈ L := by simpa using degreeZero_chart h₀ (X 1 : Ambient K)
  exact L.add_mem (L.pow_mem h₁ _) (L.mul_mem (L.pow_mem (L.inv_mem (degreeZero_chart h₀ b)) 2)
    (L.sub_mem (L.mul_mem (degreeZero_chart h₀ b) (h' w))
      (L.mul_mem (degreeZero_chart h₀ w) (h' b))))


/-- The normalized differential is proportional to the p-th power
of the tangent row. The minor leaves only one free coefficient. -/
lemma deltaProportional [Fact p.Prime] [CharP F p] {v δ : Fin 4 → F}
    (D : Derivation K F F) (hv : v 0 = 1) (hD : D (v 1) = 1)
    (hd : SixStep.ev v M.minor ≠ 0) (h : ∀ j, SixStep.ev v (M.eqn j) = 0)
    (h₀ : δ 0 = 0)
    (he : ∀ j, ∑ i, SixStep.ev v (pderiv i (M.eqn j))^p * δ i = 0) :
    ∀ i, δ i = δ 1 * (D (v i))^p := by
  let x := fun i => δ i - δ 1 * (D (v i))^p
  have h' (j) : ∑ i, SixStep.ev v (pderiv i (M.eqn j))^p * x i = 0 := by
    have h₁ := congrArg D (h j)
    rw [chartDerivative,map_zero] at h₁
    simp only [x,mul_sub,Finset.sum_sub_distrib,he,mul_left_comm _ (δ 1),
      ← Finset.mul_sum,← mul_pow,← sum_pow_char,h₁,zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero,sub_zero]
  have h₂ := pencilRows (p := p) hd (x := x)
    (by simp [x,h₀,hv,zero_pow (Fact.out : p.Prime).ne_zero]) (by simp [x,hD]) h'
  exact fun i => sub_eq_zero.mp (h₂ i)

/-- Proportionality survives a change of denominator, including the
second term from differentiating the ratio. -/
lemma deltaRatio [Fact p.Prime] [CharP F p] (D : Derivation K F F) {x v H : F}
    (hv : v ≠ 0) :
    H * (D x)^p / v^p - x^p * (H * (D v)^p) / (v^p)^2 = H * (D (x/v))^p := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul,mul_pow,sub_pow_char,inv_pow,← pow_mul, Nat.mul_comm 2 p]
  rw [pow_mul]
  field_simp

/-- Multiply the pole estimate by the local pencil coefficient to the
power p−1. The tangent derivative cancels and the two polynomial
representatives have degree difference 2(p−1). -/
lemma transferPole {y : Fin 4 → F} (h₀ : y 0 ≠ 0) {r : Fin 4} (hr : z r = 1)
    (hr' : y r ≠ 0) {u f g : Ambient K} (hu : aeval y u ≠ 0)
    (du : u.IsHomogeneous 1) {H b : F} (hb : b ≠ 0) (hg : aeval y g ≠ 0)
    (hf : aeval y f = H * aeval y g)
    {m n : ℕ} (h : (aeval (fun j => y j/y r) u)^m * (b⁻¹ * (H * b^p)) ∈
      chartRegular (fun j => y j/y r) z)
    (hd : (y 0/y r)^2 / (b * (aeval y u)^n) ∈ chartRegular y z)
    (hp : 0 < p) :
    ((aeval y u)^m * aeval y (f * X 0^(2*(p-1)))) /
      ((aeval y u)^((p-1)*n) * aeval y g) ∈ chartRegular y z := by
  let L := chartRegular y z
  have hy : y r ∈ L := by simpa using chartRegular_poly y z (X r)
  have h₁ := chartRegular_cone hr hr' h
  have h₂ := L.mul_mem (L.mul_mem h₁ (L.pow_mem hd (p-1))) (L.pow_mem hy (m+2*(p-1)))
  rw [show (fun j => y j / y r) = fun j => (y r)⁻¹ * y j from funext fun j => div_eq_inv_mul ..,
    scaleHomogeneous _ _ du,pow_one] at h₂
  convert h₂ using 1
  rw [map_mul,map_pow,aeval_X,hf,Nat.mul_comm (p-1) n,pow_mul _ n,pow_add,div_pow,
    div_pow,div_pow,mul_pow,mul_pow,inv_pow,← pow_mul,← pow_mul,← pow_mul]
  rw [show b^p = b^(p-1)*b by rw [← pow_succ,Nat.sub_add_cancel hp]]
  field_simp


/-- §4.2, pp. 17–18. For a pure line quotient with nonzero constant,
combine (4.4), its nonvanishing derivative, the transition calculation
and the actual local poles. The reduced divisor is counted separately. -/
lemma lineFromOrders [Fact p.Prime] [CharP K p] [CharP F p]
    [IsAlgClosed K] [Algebra (ZMod p) K] {N : Submodule (Ambient K) (Vector5 K)}
    (hm : M.Valid d a) (hr : Reduction M p) (hi : (ideal M K).IsPrime)
    (h₀ : X 0 ∉ ideal M K) (hN : QuotientKernel M p K N) (hp : pureKernel M p N)
    (hc : constantVector K ∉ N)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    {e : ℤ} (hq : ∀ᶠ t : ℕ in atTop,
      (quotientDimension M p K (N ⊔ Submodule.span (Ambient K) {constantVector K}) t : ℤ) = e)
    (y : Fin 4 → F) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hs : ∀ z : F, ∃ a b : Ambient K, aeval y b ≠ 0 ∧ aeval y a = z * aeval y b)
    (ho : ∀ D : Derivation K F F, D (y 1/y 0) = 1 →
      ∃ R, pencilOrders (ideal M K) y D R ∧ 2*(M.D : ℤ) + (2*M.g-2 : ℤ) ≤ R.length) :
    ∃ Ered : ℤ, Ered ≤ e ∧ (p : ℤ)*(2*M.g-2 : ℤ) ≤ (2*M.g-2 : ℤ) + e + Ered := by
  have hd : 0 < M.D := by have := hm.genus; unfold Model.D; omega
  have hy₀ : y 0 ≠ 0 := by simpa using mt (hy (X 0)).mp h₀
  obtain ⟨m,b,hb,w,D,db,w₀,hw,hk,hd₁,hδ,heq⟩ :=
    lineDifferential hm hr hi h₀ hN hp hc he hq y hy hs
  obtain ⟨R,hR,dR⟩ := ho D hd₁
  obtain ⟨E,_,dE,ep⟩ := constantPoles hi he hd hN hp hc hq y hy
  let v := fun i => y i / y 0
  let δ := fun i => (v i)^(p-1) * D (v i) + D (aeval y (w i) / (aeval y b * y 0^p) / y 0^p)
  have hd' := chartMinor hm hr hy hy₀
  have eq (j) : SixStep.ev v (M.eqn j) = 0 := (heq _ (hr.equations j)).1
  have hprop : ∀ i, δ i = δ 1 * D (v i)^p := by
    apply deltaProportional D (div_self hy₀) hd₁ hd' eq
    · simp [δ,v,w₀,div_self hy₀]
    exact fun j => (heq _ (hr.equations j)).2.2
  have hdeg : δ 1 ∈ degreeZero K y := degreeZero_delta hy₀ D hd₁ hd' eq db (hw 1).1
  obtain ⟨l,f,g,df,dg,hg,hf⟩ := hdeg
  have hF : f * X 0^(2*(p-1)) ∉ ideal M K := by
    rw [← hy,map_mul,map_pow,aeval_X,hf]
    exact mul_ne_zero (mul_ne_zero hδ hg) (pow_ne_zero _ hy₀)
  have df' : (f * X 0^(2*(p-1))).IsHomogeneous (l+2*(p-1)) :=
    df.mul (by simpa using (isHomogeneous_X K (0 : Fin 4)).pow (2*(p-1)))
  have hcount := poleDegree M hi he hy df' dg hF (mt (hy _).mpr hg) (E := E) (k := p-1) hR.1
  suffices count : ∃ t : ℕ, t ≤ E.length ∧
      (p-1)*R.length ≤ M.D*(2*(p-1)) + E.length + t by
    obtain ⟨t,ht,h⟩ := count
    refine ⟨t,by omega,?_⟩
    have hp' := (Fact.out : p.Prime).pos
    have h' : ((p : ℤ)-1)*R.length ≤ M.D*(2*((p : ℤ)-1)) + E.length + t := by
      rw [show (p : ℤ)-1 = ((p-1 : ℕ) : ℤ) by omega]
      exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left dR (show (0 : ℤ) ≤ p-1 by omega)]
  apply hcount
  intro z hz
  obtain ⟨s,hs',hsz,r,hrr,u,hu,i,hv,hvt,hreg⟩ := hR.2 z hz
  refine ⟨s,hs',hsz,u,hu,?_⟩
  have hr' : X r ∉ ideal M K := by
    intro h'
    have h : eval s (X r) = 0 := hs'.1 h'
    simp [hrr] at h
  have hyr : y r ≠ 0 := by simpa using mt (hy (X r)).mp hr'
  obtain ⟨l',b',hb',w',db',_,hw',_⟩ := normalizedLine hi hN hp hc he hd hq r hr'
  have h := (ep s hs' r hrr u hu l' b' (w' i) i db' hb' (hw' i).1 (hw' i).2).2 D _ hvt
  have ht := lineDifferentialTransition hN hk db' hw' y hy hb hb' hy₀ hyr D i
  have hvr : v r ≠ 0 := div_ne_zero hyr hy₀
  change _ = δ i / (v r)^p - (v i)^p * δ r / ((v r)^p)^2 at ht
  rw [hprop i,hprop r,deltaRatio D hvr,
    show v i / v r = y i / y r by unfold v; field_simp] at ht
  dsimp only at ht h
  rw [ht] at h
  exact transferPole hy₀ hrr hyr (mt (hy _).mp hu.2.1) hu.1 hv hg hf h hreg
    (Fact.out : p.Prime).pos

end LocalOrders

section PencilOrders

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {I : Ideal (Ambient K)} {y : Fin 4 → F} {z : Fin 4 → K}

/-- Normalize an off-vertex point and keep every homogeneous relation. -/
lemma normalizePoint (hc : closedParts I) (hz : onCone I z) :
    ∃ w, onCone I w ∧ pointLine z = pointLine w ∧ ∃ r, w r = 1 := by
  obtain ⟨r,hr⟩ := hz.2
  let w := fun i => (z r)⁻¹ * z i
  have hw : w r = 1 := inv_mul_cancel₀ hr
  have h₁ : ∃ i, w i ≠ 0 := ⟨r,hw.symm ▸ one_ne_zero⟩
  have aux {f : Ambient K} {n} (hf : f.IsHomogeneous n) (he : eval z f = 0) : eval w f = 0 := by
    unfold w
    rw [← aeval_eq_eval,scaleHomogeneous _ _ hf,aeval_eq_eval,he,mul_zero]
  refine ⟨w,⟨?_,h₁⟩,(pointLine_eq hz.2 h₁ fun _ h => aux h.1 h.2).1,r,hw⟩
  intro x hx
  change eval w x = 0
  rw [← sum_homogeneousComponent x,map_sum]
  exact Finset.sum_eq_zero fun n _ => aux (homogeneousComponent_isHomogeneous ..) (hz.1 (hc _ hx n))

/-- Local divisibility of equal-degree homogeneous forms gives regularity
of their ratio in the actual chart field. -/
lemma regularRatio (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z)) {r : Fin 4}
    (hr' : y r ≠ 0) {f g : Ambient K} {n : ℕ}
    (df : f.IsHomogeneous n) (dg : g.IsHomogeneous n) (hg : g ∉ I)
    (hf : f ∈ principalAt I z g) :
    aeval y f / aeval y g ∈ chartRegular (fun i => y i/y r) z := by
  obtain ⟨a,ha,b,hb⟩ := principalAt_iff.mp hf
  obtain ⟨m,hm⟩ : ∃ m, eval z (homogeneousComponent m a) ≠ 0 := by
    by_contra! h
    apply ha
    rw [← sum_homogeneousComponent a,map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  have he := hc _ hb (m+n)
  rw [map_sub,part_mul_form df,part_mul_form dg,ite_eq_left (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel] at he
  have he' := (hy _).mpr he
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at he'
  let v := fun i => y i / y r
  have hs (c : Ambient K) : aeval v (homogeneousComponent m c) =
      (y r)⁻¹^m * aeval y (homogeneousComponent m c) := by
    rw [show v = fun i => (y r)⁻¹ * y i from funext fun i => div_eq_inv_mul ..]
    exact scaleHomogeneous _ _ (homogeneousComponent_isHomogeneous ..)
  refine ⟨homogeneousComponent m b,homogeneousComponent m a,hm,?_,?_⟩
  · rw [hs]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hr')) (fun h => hm (hz ((hy _).mp h)))
  rw [hs,hs,div_mul_eq_mul_div,eq_div_iff (mt (hy _).mp hg),mul_assoc,← he']
  ring


/-- For a degree-zero fraction regularity on the cone already implies
regularity in the chart. This uses equal homogeneous degrees. -/
lemma regularRestriction (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {r : Fin 4} (hr' : y r ≠ 0) {x : F}
    (hx : x ∈ degreeZero K y) (h : x ∈ chartRegular y z) :
    x ∈ chartRegular (fun i => y i/y r) z := by
  obtain ⟨_,f,g,df,dg,hg,hf⟩ := hx
  have h' := (div_eq_iff hg).mpr hf
  rw [← h'] at h ⊢
  exact regularRatio hy hc hz hr' df dg (mt (hy _).mpr hg)
    ((regular_iff_principal hy hz (mt (hy _).mpr hg)).mp h)

/-- Regularity compares a rational function and its inverse at a smooth
point. Only homogeneous local divisibility is needed. -/
lemma degreeZero_compare (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {x : F} (hx : x ∈ degreeZero K y) :
    x ∈ chartRegular y z ∨ x⁻¹ ∈ chartRegular y z := by
  by_cases h : x = 0
  · exact Or.inl (h.symm ▸ (chartRegular y z).zero_mem)
  obtain ⟨_,f,g,df,dg,hg,hf⟩ := hx
  have hf' : f ∉ I := mt (hy _).mpr (hf.symm ▸ mul_ne_zero h hg)
  have hg' : g ∉ I := mt (hy _).mpr hg
  obtain ⟨m,hm⟩ := localOrderExists hi hc hz hu df hf'
  obtain ⟨n,hn⟩ := localOrderExists hi hc hz hu dg hg'
  rw [← (div_eq_iff hg).mpr hf,inv_div,regular_iff_principal hy hz hg',
    regular_iff_principal hy hz hf',localOrder_principal hn,localOrder_principal hm,
    localOrder_le hi hz hu hm,localOrder_le hi hz hu hn]
  exact le_total _ _

/-- Among finitely many nonzero differentials, one is a local frame
for their span. Its derivative divides each of the others. -/
lemma localDerivativeFrame (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {r : Fin 4} (hr' : y r ≠ 0)
    (x : Fin 4 → F) (hx : ∀ i, x i ∈ degreeZero K y) (hn : ∃ i, x i ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, (x i)⁻¹ * x j ∈ chartRegular (fun k => y k/y r) z := by
  classical
  obtain ⟨l,hl⟩ := hn
  let L := degreeZero K y
  let R := chartRegular y z
  have aux (s : Finset (Fin 4)) : ∃ i, x i ≠ 0 ∧ ∀ j ∈ s, x j / x i ∈ R := by
    induction s using Finset.induction_on with
    | empty => exact ⟨l,hl,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨i,hi',he⟩ := ih
      rcases degreeZero_compare hy hi hc hz hu (L.div_mem (hx j) (hx i)) with h | h
      · exact ⟨i,hi',fun k hk => (Finset.mem_insert.mp hk).elim (fun e => e.symm ▸ h) (he k)⟩
      rw [inv_div] at h
      by_cases hj : x j = 0
      · exact ⟨i,hi',fun k hk => (Finset.mem_insert.mp hk).elim
          (fun e => by rw [e,hj,zero_div]; exact R.zero_mem) (he k)⟩
      refine ⟨j,hj,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [div_self hj]; exact R.one_mem
      rw [← div_mul_div_cancel₀ hi']
      exact R.mul_mem (he _ hk) h
  obtain ⟨i,hi',he⟩ := aux Finset.univ
  refine ⟨i,hi',fun j => ?_⟩
  rw [← div_eq_inv_mul]
  exact regularRestriction hy hc hz hr' (L.div_mem (hx j) (hx i)) (he j (Finset.mem_univ _))

/-- Derivatives of coordinate ratios, in any chart, have degree zero. -/
lemma ratioDegreeZero {D : Derivation K F F} (h₀ : y 0 ≠ 0)
    (hD : ∀ i, D (y i/y 0) ∈ degreeZero K y) {r : Fin 4} (hr : y r ≠ 0) (j : Fin 4) :
    D (y j/y r) ∈ degreeZero K y := by
  let L := degreeZero K y
  have h (i) : y i/y 0 ∈ L := by simpa using degreeZero_chart h₀ (X i : Ambient K)
  rw [show y j/y r = (y j/y 0)/(y r/y 0) by field_simp,Derivation.leibniz_div]
  exact L.mul_mem (L.pow_mem (L.inv_mem (h r)) 2)
    (L.sub_mem (L.mul_mem (h r) (hD j)) (L.mul_mem (h j) (hD r)))


/-- Remove the local order of a regular rational function, leaving a unit.
A positive order forces its chosen numerator to vanish at the point. -/
lemma removeLocalOrder (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {x : F} (hx : x ∈ chartRegular y z) (hx' : x ≠ 0)
    {m} {f g : Ambient K} (df : f.IsHomogeneous m) (dg : g.IsHomogeneous m)
    (hg : aeval y g ≠ 0) (hf : aeval y f = x * aeval y g) :
    ∃ n : ℕ, x / (aeval y u)^n ∈ chartRegular y z ∧
      (aeval y u)^n / x ∈ chartRegular y z ∧ (0 < n → eval z f = 0) := by
  have hf' : f ∉ I := mt (hy _).mpr (hf.symm ▸ mul_ne_zero hx' hg)
  have hg' : g ∉ I := mt (hy _).mpr hg
  obtain ⟨l,hl⟩ := localOrderExists hi hc hz hu df hf'
  obtain ⟨k,hk⟩ := localOrderExists hi hc hz hu dg hg'
  rw [← (div_eq_iff hg).mpr hf] at hx ⊢
  have hle := regularOrder hy hi hz hu hl hk hg' hx
  have hw : hasLocalOrder I z u (g*u^(l-k)) l := by
    have h := localOrder_mul hk (show hasLocalOrder I z u (u^(l-k)) (l-k) from
      ⟨1,1,by simp,by simp,by simp⟩)
    rwa [Nat.add_sub_of_le hle] at h
  have hg'' : g*u^(l-k) ∉ I := hi.mul_notMem hg' fun h => hu.2.1 (hi.mem_of_pow_mem _ h)
  refine ⟨l-k,?_,?_,?_⟩
  · rw [div_div,← map_pow,← map_mul]
    exact (regular_iff_principal hy hz hg'').mpr (by
      rw [localOrder_principal hw,localOrder_le hi hz hu hl])
  · rw [div_div_eq_mul_div,mul_comm,← map_pow,← map_mul,regular_iff_principal hy hz hf',
      localOrder_principal hl,localOrder_le hi hz hu hw]
  intro hn
  obtain ⟨a,b,ha,_,he⟩ := hl
  have h : eval z (a*f-b*u^l) = 0 := hz he
  rw [map_sub,map_mul,map_mul,map_pow,hu.2.2.1,zero_pow (by omega : l ≠ 0),
    mul_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left ha

/-- The derivative of the pencil in a local frame is regular even
at infinity. Its numerator is the alternating product of the two
pencil coordinates and their derivatives. -/
lemma localPencilDerivative (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {r : Fin 4} (hr : z r = 1) (hr' : y r ≠ 0)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hdeg : ∀ i, D (y i/y 0) ∈ degreeZero K y) :
    ∃ i, let v := fun j => y j/y r
         D (v i) ≠ 0 ∧ (∀ j, (D (v i))⁻¹ * D (v j) ∈ chartRegular v z) ∧
         (v 0)^2 / D (v i) ∈ chartRegular y z := by
  let v := fun j => y j/y r
  have hv₀ : v 0 ≠ 0 := div_ne_zero h₀ hr'
  have he : v 0 * D (v 1) - v 1 * D (v 0) = (v 0)^2 := by
    rw [show y 1 / y 0 = v 1 / v 0 by unfold v; field_simp,Derivation.leibniz_div] at hD
    simp only [smul_eq_mul,inv_pow,← div_eq_inv_mul,div_eq_iff (pow_ne_zero 2 hv₀),one_mul] at hD
    exact hD
  have hn : ∃ i, D (v i) ≠ 0 := by
    by_contra! h
    rw [h,h,mul_zero,mul_zero,sub_zero] at he
    exact pow_ne_zero 2 hv₀ he.symm
  obtain ⟨i,hi',ht⟩ := localDerivativeFrame hy hi hc hz hu hr' (fun i => D (v i))
    (ratioDegreeZero h₀ hdeg hr') hn
  refine ⟨i,hi',ht,chartRegular_cone hr hr' ?_⟩
  change (v 0)^2 / D (v i) ∈ chartRegular v z
  have hv (j) : v j ∈ chartRegular v z := by simpa using chartRegular_poly v z (X j)
  rw [← he,div_eq_inv_mul,mul_sub,mul_left_comm _ (v 0),mul_left_comm _ (v 1)]
  exact (chartRegular v z).sub_mem ((chartRegular v z).mul_mem (hv 0) (ht 1))
    ((chartRegular v z).mul_mem (hv 1) (ht 0))


/-- Record finite local exponents once per projective point, using
any representative of that point. -/
lemma collectPointOrders (P : Set (Ambient K) → ℕ → Prop)
    (s : Finset (Set (Ambient K)))
    (h : ∀ z, onCone I z → ∃ n, P (pointLine z) n ∧ (0 < n → pointLine z ∈ s)) :
    ∃ R : List (Fin 4 → K), (∀ z ∈ R, onCone I z) ∧
      ∀ z, onCone I z → P (pointLine z) (lineCount R z) := by
  classical
  have aux (t : Finset (Set (Ambient K))) :
      ∃ R : List (Fin 4 → K), (∀ z ∈ R, onCone I z) ∧
      ∀ z, onCone I z → (pointLine z ∈ t → P (pointLine z) (lineCount R z)) ∧
        (pointLine z ∉ t → lineCount R z = 0) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [lineCount]⟩
    | @insert l t hl ih =>
      obtain ⟨A,hA,a⟩ := ih
      by_cases he : ∃ w, onCone I w ∧ pointLine w = l
      · obtain ⟨w,hw,rfl⟩ := he
        obtain ⟨n,hn,_⟩ := h w hw
        refine ⟨List.replicate n w ++ A,?_,?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact (List.mem_replicate.mp hz).2.symm ▸ hw
          exact hA z hz
        intro z hz
        have e : lineCount (List.replicate n w ++ A) z =
            (if pointLine w = pointLine z then n else 0) + lineCount A z := by
          simp [lineCount,List.count_replicate]
        rw [e]
        by_cases h' : pointLine z = pointLine w
        · have h₀ := (a z hz).2 (by rwa [h'])
          simp [h',h₀,hn]
        simpa [h',Ne.symm h'] using a z hz
      refine ⟨A,hA,fun z hz => ?_⟩
      have h' : pointLine z ≠ l := fun e => he ⟨z,hz,e⟩
      simpa [h'] using a z hz
  obtain ⟨R,hR,hr⟩ := aux s
  refine ⟨R,hR,fun z hz => ?_⟩
  by_cases h' : pointLine z ∈ s
  · exact (hr z hz).1 h'
  obtain ⟨n,hn,hn'⟩ := h z hz
  have : n = 0 := Nat.eq_zero_of_not_pos (mt hn' h')
  rwa [(hr z hz).2 h',← this]

/-- A nonzero degree-zero function has only finitely many zeros on
the projective curve, counted using a homogeneous numerator. -/
lemma rationalOrders [IsAlgClosed K] (M : Model)
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (x : F) :
    ∃ s : Finset (Set (Ambient K)), x ∈ degreeZero K y → x ≠ 0 →
      ∀ z, onCone (ideal M K) z → x ∈ chartRegular y z → ∀ u, lineParameter (ideal M K) z u →
        ∃ n : ℕ, x / (aeval y u)^n ∈ chartRegular y z ∧
          (aeval y u)^n / x ∈ chartRegular y z ∧ (0 < n → pointLine z ∈ s) := by
  classical
  by_cases hx : x ∈ degreeZero K y ∧ x ≠ 0
  · obtain ⟨⟨m,f,g,df,dg,hg,hf⟩,hx'⟩ := hx
    have hf' : f ∉ ideal M K := mt (hy _).mpr (hf.symm ▸ mul_ne_zero hx' hg)
    obtain ⟨L,_,_,el⟩ := formDivisor M hi he df hf'
    have hc : closedParts (ideal M K) := by
      have h := layerHomogeneous M K 1
      rw [pow_one] at h
      exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
    refine ⟨(L.map pointLine).toFinset,fun _ _ z hz hh u hu => ?_⟩
    obtain ⟨n,hn,hn',ht⟩ := removeLocalOrder hy hi hc hz.1 hu hh hx' df dg hg hf
    refine ⟨n,hn,hn',fun h => List.mem_toFinset.mpr (List.count_pos_iff.mp ?_)⟩
    change 0 < lineCount L z
    apply Nat.pos_of_ne_zero
    intro hzero
    obtain ⟨a,b,_,hb,e⟩ := el z hz u hu
    have h' : eval z (a*f-b*u^lineCount L z) = 0 := hz.1 e
    simp [ht h,hzero,hb] at h'
  exact ⟨∅,fun h h' => False.elim (hx ⟨h,h'⟩)⟩

/-- The ordinary pencil orders, including the inverse unit condition
needed when estimating repeatedly differentiated functions. -/
def exactPencilOrders (I : Ideal (Ambient K)) (y : Fin 4 → F) (D : Derivation K F F)
    (R : List (Fin 4 → K)) : Prop :=
  (∀ z ∈ R, onCone I z) ∧ ∀ z, onCone I z →
    ∃ w, onCone I w ∧ pointLine z = pointLine w ∧ ∃ r, w r = 1 ∧
      ∃ u, lineParameter I w u ∧ ∃ i,
        let v := fun j => y j / y r
        D (v i) ≠ 0 ∧
        (∀ j, (D (v i))⁻¹ * D (v j) ∈ chartRegular v w) ∧
        (v 0)^2 / (D (v i) * (aeval y u)^(lineCount R w)) ∈ chartRegular y w ∧
        (D (v i) * (aeval y u)^(lineCount R w)) / (v 0)^2 ∈ chartRegular y w

/-- Forget the inverse-unit test for the two slope estimates. -/
lemma ordersOfExact {D : Derivation K F F} {R : List (Fin 4 → K)}
    (h : exactPencilOrders I y D R) : pencilOrders I y D R := by
  refine ⟨h.1,fun z hz => ?_⟩
  obtain ⟨w,hw,hw',r,hr,u,hu,i,hv,hv',h₁,_⟩ := h.2 z hz
  exact ⟨w,hw,hw',r,hr,u,hu,i,hv,hv',h₁⟩


/-- Construct the actual finite ordinary ramification divisor from the
local parameters and derivatives, before comparing its degree with g. -/
lemma ordinaryRamification [IsAlgClosed K] (M : Model)
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hp : ∀ z, onCone (ideal M K) z → ∃ u, lineParameter (ideal M K) z u)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hdeg : ∀ i, D (y i/y 0) ∈ degreeZero K y) :
    ∃ R, exactPencilOrders (ideal M K) y D R := by
  classical
  have hc : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  let X' (r i : Fin 4) := (y 0/y r)^2 / D (y i/y r)
  choose s hs using fun r i => rationalOrders M hy hi he (X' r i)
  let S := Finset.univ.biUnion fun r => Finset.univ.biUnion fun i => s r i
  let P (l : Set (Ambient K)) (n : ℕ) :=
    ∃ w, onCone (ideal M K) w ∧ l = pointLine w ∧ ∃ r, w r = 1 ∧
      ∃ u, lineParameter (ideal M K) w u ∧ ∃ i,
        let v := fun j => y j / y r
        D (v i) ≠ 0 ∧
        (∀ j, (D (v i))⁻¹ * D (v j) ∈ chartRegular v w) ∧
        (v 0)^2 / (D (v i) * (aeval y u)^n) ∈ chartRegular y w ∧
        (D (v i) * (aeval y u)^n) / (v 0)^2 ∈ chartRegular y w
  have aux (z) (hz : onCone (ideal M K) z) :
      ∃ n, P (pointLine z) n ∧ (0 < n → pointLine z ∈ S) := by
    obtain ⟨w,hw,hw',r,hr⟩ := normalizePoint hc hz
    obtain ⟨u,hu⟩ := hp w hw
    have hr' : y r ≠ 0 := by
      intro h'
      have e : eval w (X r) = 0 := hw.1 ((hy _).mp (by simpa using h'))
      simp [hr] at e
    obtain ⟨i,hi',hv,hreg⟩ := localPencilDerivative hy hi hc hw.1 hu hr hr' h₀ D hD hdeg
    have hne : X' r i ≠ 0 := div_ne_zero (pow_ne_zero _ (div_ne_zero h₀ hr')) hi'
    have hzr : y 0/y r ∈ degreeZero K y :=
      ⟨1,X 0,X r,isHomogeneous_X ..,isHomogeneous_X ..,by simpa using hr',
        by simp [div_mul_cancel₀ _ hr']⟩
    have hX : X' r i ∈ degreeZero K y :=
      (degreeZero K y).div_mem ((degreeZero K y).pow_mem hzr _) (ratioDegreeZero h₀ hdeg hr' _)
    obtain ⟨n,hn,hn',ht⟩ := hs r i hX hne w hw hreg u hu
    refine ⟨n,⟨w,hw,hw',r,hr,u,hu,i,hi',hv,?_,?_⟩,fun h => ?_⟩
    · rwa [← div_div]
    · unfold X' at hn'
      rw [div_div_eq_mul_div,mul_comm] at hn'
      exact hn'
    rw [hw']
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,ht h⟩⟩
  obtain ⟨R,hR,hR'⟩ := collectPointOrders P S aux
  refine ⟨R,hR,fun z hz => ?_⟩
  obtain ⟨w,hw,hw',r,hr,u,hu,i,hv,hv',h₁,h₂⟩ := hR' z hz
  have h : lineCount R z = lineCount R w := by unfold lineCount; rw [hw']
  rw [h] at h₁ h₂
  exact ⟨w,hw,hw',r,hr,u,hu,i,hv,hv',h₁,h₂⟩

/-- The normalized pencil derivative acts on all four chart coordinates
by rational functions of degree zero. -/
lemma derivativeRatios [Fact p.Prime] [Algebra (ZMod p) K] (hm : M.Valid d a)
    (hr : Reduction M p) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1) (i : Fin 4) :
    D (y i/y 0) ∈ degreeZero K y := by
  have h (j) : SixStep.ev (fun i => y i/y 0) (M.eqn j) = 0 := by
    obtain ⟨n,hn⟩ := (hr.equations j).1
    have he : aeval y (M.eqn j) = 0 := by
      have h : aeval y (reduce K (M.eqn j)) = aeval y (M.eqn j) := by
        rw [reduce,aeval_eq_eval₂Hom,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
        exact eval₂Hom_congr (Subsingleton.elim ..) rfl rfl
      rw [← h,hy]
      exact Ideal.subset_span ⟨_,hr.equations j,rfl⟩
    rw [show (fun i => y i/y 0) = fun i => (y 0)⁻¹*y i from funext fun _ => div_eq_inv_mul ..]
    change aeval _ (M.eqn j) = 0
    rw [scaleHomogeneous _ _ hn,he,mul_zero]
  simpa using degreeZero_deriv h₀ D hD (chartMinor hm hr hy h₀) h (X i)

end PencilOrders

section FrobeniusCount

variable {K F : Type} [Field K] [Field F] [Algebra K F] {I : Ideal (Ambient K)}
    {y : Fin 4 → F} {z : Fin 4 → K}

/-- The actual homogeneous piece in the generic field. -/
def coneSlice (K : Type) [Field K] [Algebra K F] (y : Fin 4 → F) (n : ℕ) : Submodule K F :=
  ((aeval (R := K) y).toLinearMap.domRestrict (homogeneousSubmodule (Fin 4) K n)).range

/-- Elements of this piece are precisely values of homogeneous forms. -/
lemma coneSlice_mem {n} {x : F} :
    x ∈ coneSlice K y n ↔ ∃ f : Ambient K, f.IsHomogeneous n ∧ aeval y f = x := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f,(mem_homogeneousSubmodule _ _).mp f.property,rfl⟩
  rintro ⟨f,hf,rfl⟩
  exact ⟨⟨f,(mem_homogeneousSubmodule _ _).mpr hf⟩,rfl⟩

/-- Finiteness of a homogeneous image. -/
lemma coneSlice_finite (K : Type) [Field K] [Algebra K F] (y : Fin 4 → F) (n : ℕ) :
    Module.Finite K (coneSlice K y n) := by
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  exact Module.Finite.range _

/-- Dimension of a graded piece from the generic kernel. -/
lemma coneSlice_dim (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I) (n : ℕ) :
    Module.finrank K (coneSlice K y n) = cyclicDim I n := by
  let : Module.Finite K (homogeneousSubmodule (Fin 4) K n) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  apply equalTestRank
  intro x
  rw [cyclicTest_zero]
  exact hy _

/-- Multiplication adds weights in the generic image. -/
lemma coneSlice_mul {m n : ℕ} {a b : F}
    (ha : a ∈ coneSlice K y m) (hb : b ∈ coneSlice K y n) :
    a*b ∈ coneSlice K y (m+n) := by
  obtain ⟨f,hf,rfl⟩ := coneSlice_mem.mp ha
  obtain ⟨g,hg,rfl⟩ := coneSlice_mem.mp hb
  exact coneSlice_mem.mpr ⟨_,hf.mul hg,map_mul ..⟩

/-- Powers multiply the weight. -/
lemma coneSlice_pow {m : ℕ} {a : F} (ha : a ∈ coneSlice K y m) (n : ℕ) :
    a^n ∈ coneSlice K y (m*n) := by
  obtain ⟨f,hf,rfl⟩ := coneSlice_mem.mp ha
  exact coneSlice_mem.mpr ⟨_,hf.pow n,map_pow ..⟩

variable [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing K p]

/-- Taking p-th powers along a basis, with coefficients untwisted,
identifies a space linearly with its space of p-th powers. -/
lemma linearPowers (V : Submodule K F) [Module.Finite K V] :
    ∃ L : V →ₗ[K] F, Function.Injective L ∧
      ∀ x, x ∈ L.range ↔ ∃ b ∈ V, b^p = x := by
  let B := Module.finBasis K V
  let L := B.constr K fun i => (B i : F)^p
  let ρ := (frobeniusEquiv K p).symm
  have he (v : V) :
      L v = ((∑ i, ρ (B.repr v i) • B i : V) : F)^p := by
    rw [show L v = ∑ i, B.repr v i • (B i : F)^p by
      conv_lhs => rw [← B.sum_repr v,map_sum]
      simp [L]]
    rw [Submodule.coe_sum,sum_pow_char]
    apply Finset.sum_congr rfl
    intro i _
    have hr (a : K) : (ρ a)^p = a := (frobeniusEquiv K p).apply_symm_apply a
    rw [Submodule.coe_smul_of_tower,Algebra.smul_def,Algebra.smul_def,mul_pow,← map_pow,hr]
  refine ⟨L,?_,fun x => ?_⟩
  · apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    rw [he] at hv
    have hz : ∑ i, ρ (B.repr v i) • B i = 0 := Subtype.ext (eq_zero_of_pow_eq_zero hv)
    apply B.repr.injective
    ext i
    have h := congrArg (fun w => B.repr w i) hz
    simpa [Finsupp.single_apply] using h
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,Submodule.coe_mem _,(he v).symm⟩
  rintro ⟨b,hb,rfl⟩
  let w : V := ⟨b,hb⟩
  let v := ∑ i, (B.repr w i)^p • B i
  refine ⟨v,?_⟩
  rw [he]
  have hc : ∑ i, ρ (B.repr v i) • B i = w := by
    conv_rhs => rw [← B.sum_repr w]
    apply Finset.sum_congr rfl
    intro i _
    have hm : B.repr v i = (B.repr w i)^p := by simp [v,Finsupp.single_apply]
    rw [hm,show ρ ((B.repr w i)^p) = B.repr w i from (frobeniusEquiv K p).symm_apply_apply _]
  rw [hc]


omit [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing K p] in
/-- Leibniz for iterated derivatives with an invariant factor. -/
lemma iter_invariant (D : Derivation K F F) {b : F} (hb : D b = 0) (x : F) (k : ℕ) :
    D^[k] (b*x) = b * D^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,Derivation.leibniz,hb,smul_zero,
      add_zero,smul_eq_mul,Function.iterate_succ_apply']

omit [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing K p] in
/-- Diagonal term of the triangular pencil differentiation matrix. -/
lemma iter_diag (D : Derivation K F F) {x : F} (hx : D x = 1) (k : ℕ) :
    D^[k] (x^k) = (k.factorial : F) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz_pow,hx,smul_eq_mul,mul_one,
      nsmul_eq_mul,Nat.add_sub_cancel,iter_invariant D (D.map_natCast _),ih,
      Nat.factorial_succ,Nat.cast_mul]

omit [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing K p] in
/-- Higher derivatives of a lower pencil power vanish. -/
lemma iter_above (D : Derivation K F F) {x : F} (hx : D x = 1) {i k : ℕ} (h : i < k) :
    D^[k] (x^i) = 0 := by
  obtain ⟨s,rfl⟩ : ∃ s, k = s+1+i := ⟨k-i-1,by omega⟩
  rw [Function.iterate_add_apply,iter_diag D hx,Function.iterate_succ_apply,
    Derivation.map_natCast,Function.iterate_fixed (map_zero D)]

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] in
/-- Frobenius coefficients are constants for any tangent derivation. -/
lemma power_invariant (D : Derivation K F F) (x : F) : D (x^p) = 0 := by
  rw [Derivation.leibniz_pow,nsmul_eq_mul,CharP.cast_eq_zero F p,zero_mul]

omit [Fact p.Prime] [CharP F p] [CharP K p] [PerfectRing K p] in
/-- Differentiation commutes with sums of pencil monomials. -/
lemma iter_sum (D : Derivation K F F) {ι : Type} (s : Finset ι) (x : ι → F) (k : ℕ) :
    D^[k] (∑ i ∈ s, x i) = ∑ i ∈ s, D^[k] (x i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply',ih,map_sum]

omit [CharP K p] [PerfectRing K p] in
/-- For an expansion with invariant coefficients the top derivative reads
a single coefficient, even if the displayed expansion has trailing zeros. -/
lemma differentialCoefficient (D : Derivation K F F) {x : F} (hx : D x = 1)
    (v : Fin p → F) (hv : ∀ i, D (v i) = 0) (k : Fin p)
    (ht : D^[k.val+1] (∑ i, v i * x^i.val) = 0) :
    D^[k.val] (∑ i, v i * x^i.val) = v k * k.val.factorial := by
  let b := ∑ i, v i * x^i.val
  have hzero (i : ℕ) (hi : k.val < i) : D^[i] b = 0 := by
    obtain ⟨s,rfl⟩ : ∃ s, i = s+(k.val+1) := ⟨i-(k.val+1),by omega⟩
    rw [Function.iterate_add_apply,show D^[k.val+1] b = 0 from ht,
      Function.iterate_fixed (map_zero D)]
  have hd (i : Fin p) (h : ∀ j : Fin p, i.val < j.val → v j = 0) :
      D^[i.val] b = v i * i.val.factorial := by
    unfold b
    rw [iter_sum,Finset.sum_eq_single i,iter_invariant D (hv i),iter_diag D hx]
    · intro j _ hne
      rw [iter_invariant D (hv j)]
      rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hne (Fin.ext e)) with hj | hj
      · rw [iter_above D hx hj,mul_zero]
      rw [h j hj,zero_mul]
    simp
  have step (n : ℕ) : ∀ j : Fin p, k.val < j.val → p ≤ j.val+n → v j = 0 := by
    induction n with
    | zero => intro j hj h; omega
    | succ n ih =>
      intro j hj h
      have he := hd j (fun l hl => ih l (by omega) (by omega))
      rw [hzero _ hj,eq_comm] at he
      exact (mul_eq_zero.mp he).resolve_right (by
        intro hh
        rw [CharP.cast_eq_zero_iff F p,(Fact.out : p.Prime).dvd_factorial] at hh
        exact Nat.not_le.mpr j.isLt hh)
  exact hd k (fun j hj => step p j hj (by omega))


/-- Homogeneous powers expansion in the normalized pencil parameter. -/
def pencilExpansion (p : ℕ) (K : Type) [Field K] [Algebra K F]
    (y : Fin 4 → F) (n : ℕ) (x : F) : Prop :=
  ∃ v : Fin p → F, (∀ i, v i ∈ coneSlice K y n) ∧
    x = ∑ i, (v i)^p * (y 1/y 0)^i.val

/-- A single form admits a pencil expansion after one homogeneous
denominator. Comparing the p+1 source dimensions with the target
gives dependence, and differentiation rules out a relation involving
only the p pencil columns. -/
lemma singleExpansion (M : Model) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    {t : ℕ} {x : F} (hx : x ∈ coneSlice K y (t*p)) :
    ∃ b : ℕ, ∃ u ∈ coneSlice K y b, u ≠ 0 ∧ pencilExpansion p K y (b+t) (u^p*x) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨c,hc⟩ := eventually_atTop.mp he
  let n := c + M.g + p*M.D + p*M.g + 1
  let U := coneSlice K y n
  let V := coneSlice K y (n+t)
  let W := coneSlice K y ((n+t+1)*p)
  let : Module.Finite K U := coneSlice_finite ..
  let : Module.Finite K V := coneSlice_finite ..
  let : Module.Finite K W := coneSlice_finite ..
  obtain ⟨A,hA,eA⟩ := linearPowers (p := p) U
  obtain ⟨B,hB,eB⟩ := linearPowers (p := p) V
  let r := y 1/y 0
  let L : (U × (Fin p → V)) →ₗ[K] F :=
    { toFun := fun w => y 0^p * (A w.1 * x - ∑ i, B (w.2 i) * r^i.val)
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro a b
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_mul_assoc,
          ← Finset.smul_sum,← smul_sub,RingHom.id_apply,mul_smul_comm] }
  have hcoord (i) : y i ∈ coneSlice K y 1 :=
    coneSlice_mem.mpr ⟨X i,isHomogeneous_X ..,aeval_X ..⟩
  have hL (w) : L w ∈ W := by
    obtain ⟨u,hu,eu⟩ := (eA _).mp (LinearMap.mem_range_self A w.1)
    change y 0^p * (A w.1 * x - ∑ i, B (w.2 i) * r^i.val) ∈ W
    rw [← eu,mul_sub,Finset.mul_sum]
    apply W.sub_mem
    · have h := coneSlice_mul (coneSlice_pow (hcoord 0) p) (coneSlice_mul (coneSlice_pow hu p) hx)
      simpa [W,Nat.add_mul,add_assoc,add_comm,add_left_comm] using h
    apply W.sum_mem
    intro i _
    obtain ⟨v,hv,ev⟩ := (eB _).mp (LinearMap.mem_range_self B (w.2 i))
    have h := coneSlice_mul (coneSlice_pow hv p)
      (coneSlice_mul (coneSlice_pow (hcoord 0) (p-i.val)) (coneSlice_pow (hcoord 1) i.val))
    have h' : y 0^p * (B (w.2 i) * r^i.val) = v^p * (y 0^(p-i.val) * y 1^i.val) := by
      rw [← ev]
      unfold r
      rw [div_pow,show y 0^p = y 0^(p-i.val)*y 0^i.val by rw [← pow_add,Nat.sub_add_cancel i.isLt.le]]
      field_simp
    rw [h']
    simpa [W,Nat.add_mul,Nat.sub_add_cancel i.isLt.le] using h
  have hdim : Module.finrank K W < Module.finrank K (U × (Fin p → V)) := by
    rw [Module.finrank_prod,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul]
    have hs : c ≤ (n+t+1)*p := le_trans (by unfold n; omega)
      (Nat.le_mul_of_pos_right (n+t+1) hp)
    have hb : (M.D : ℤ)*n ≥ n := by exact_mod_cast Nat.le_mul_of_pos_left n hd
    have hh : (n : ℤ) = c + (M.g : ℤ) + p*M.D + p*M.g + 1 := by unfold n; push_cast; ring
    have ht : (Module.finrank K W : ℤ) < (Module.finrank K U : ℤ) + p * Module.finrank K V := by
      unfold W U V
      rw [coneSlice_dim hy,coneSlice_dim hy,coneSlice_dim hy,hc _ hs,hc n (by unfold n; omega),
        hc (n+t) (by unfold n; omega)]
      push_cast
      nlinarith
    exact_mod_cast ht
  obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L.codRestrict W hL) hdim)
  have hz : L w = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hw)
  change y 0^p * (A w.1 * x - ∑ i, B (w.2 i) * r^i.val) = 0 at hz
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero p h₀))
  obtain ⟨u,hu,eu⟩ := (eA _).mp (LinearMap.mem_range_self A w.1)
  choose v hv ev using fun i => (eB _).mp (LinearMap.mem_range_self B (w.2 i))
  refine ⟨n,u,hu,?_,v,hv,by simpa only [ev,eu] using eq⟩
  intro h
  rw [← eu,h,zero_pow hp.ne',zero_mul] at eq
  have hzero (k : ℕ) : D^[k] (∑ i, B (w.2 i) * r^i.val) = 0 := by
    rw [← eq,Function.iterate_fixed (map_zero D)]
  apply hw'
  apply Prod.ext
  · apply hA
    rw [← eu,h,zero_pow hp.ne',Prod.fst_zero,map_zero]
  funext i
  have hi := differentialCoefficient D hD (fun j => B (w.2 j))
    (fun j => by rw [← ev]; exact power_invariant ..) i (hzero _)
  rw [show D^[i.val] (∑ j, B (w.2 j) * (y 1/y 0)^j.val) = 0 from hzero _,eq_comm] at hi
  apply hB
  rw [Prod.snd_zero,Pi.zero_apply,map_zero]
  exact (mul_eq_zero.mp hi).resolve_right (by
    intro hh
    rw [CharP.cast_eq_zero_iff F p,(Fact.out : p.Prime).dvd_factorial] at hh
    exact Nat.not_le.mpr i.isLt hh)


omit [CharP K p] [PerfectRing K p] in
/-- Expansion coefficients of a sum have the same degree. -/
lemma expansion_add {m} {x v : F} (hx : pencilExpansion p K y m x)
    (hv : pencilExpansion p K y m v) : pencilExpansion p K y m (x+v) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨fun i => a i+b i,fun i => (coneSlice K y m).add_mem (ha i) (hb i),
    by simp only [add_pow_char,add_mul,Finset.sum_add_distrib]⟩

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Multiplication by a p-th power shifts the coefficient degree. -/
lemma expansion_mul {m n} {x v : F} (hx : pencilExpansion p K y m x)
    (hv : v ∈ coneSlice K y n) : pencilExpansion p K y (n+m) (v^p*x) := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨fun i => v*a i,fun i => coneSlice_mul hv (ha i),
    by simp only [mul_pow,Finset.mul_sum,mul_assoc]⟩

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- The value of a monomial has the weight given by its exponents. -/
lemma coneSlice_monomial (K : Type) [Field K] [Algebra K F] (y : Fin 4 → F) (a : Fin 4 → ℕ) :
    (∏ i, y i ^ a i) ∈ coneSlice K y (∑ i, a i) := by
  have aux (s : Finset (Fin 4)) : (∏ i ∈ s, y i ^ a i) ∈ coneSlice K y (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.sum_empty]
      exact coneSlice_mem.mpr ⟨1,isHomogeneous_one ..,map_one _⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact coneSlice_mul (coneSlice_mem.mpr ⟨X i ^ a i,
        by simpa using (isHomogeneous_X K i).pow (a i),by simp⟩) ih
  exact aux _

/-- One homogeneous denominator for all degrees. Split each monomial
into a p-th power and one of the finitely many possible remainders. -/
lemma uniformExpansion (M : Model) (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1) :
    ∃ b : ℕ, ∃ u ∈ coneSlice K y b, u ≠ 0 ∧
      ∀ (t : ℕ) (x : F), x ∈ coneSlice K y (t*p) → pencilExpansion p K y (b+t) (u^p*x) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  let w (r : Fin 4 → Fin p) := ∑ i, (r i).val
  let X' (r : Fin 4 → Fin p) := ∏ i, y i^(r i).val
  have aux (s : Finset (Fin 4 → Fin p)) : ∃ b : ℕ, ∃ u ∈ coneSlice K y b, u ≠ 0 ∧
      ∀ r ∈ s, ∀ n, w r = n*p → pencilExpansion p K y (b+n) (u^p*X' r) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0,1,coneSlice_mem.mpr ⟨1,isHomogeneous_one ..,map_one _⟩,one_ne_zero,by simp⟩
    | @insert r s _ ih =>
      obtain ⟨b,u,hu,hu',hv⟩ := ih
      by_cases hn : ∃ n, w r = n*p
      · obtain ⟨n,hn⟩ := hn
        have hx : X' r ∈ coneSlice K y (n*p) := by
          rw [← hn]; exact coneSlice_monomial ..
        obtain ⟨c,v,hc,hc',hw⟩ := singleExpansion M hy he hd h₀ D hD hx
        refine ⟨c+b,v*u,coneSlice_mul hc hu,mul_ne_zero hc' hu',?_⟩
        intro a ha k hk
        rcases Finset.mem_insert.mp ha with rfl | ha
        · have e := Nat.eq_of_mul_eq_mul_right hp (hk.symm.trans hn)
          subst k
          rw [mul_comm v,mul_pow,mul_assoc,show c+b+n=b+(c+n) by omega]
          exact expansion_mul hw hu
        rw [mul_pow,mul_assoc,Nat.add_assoc]
        exact expansion_mul (hv _ ha k hk) hc
      refine ⟨b,u,hu,hu',fun a ha k hk => hv _ ?_ _ hk⟩
      exact (Finset.mem_insert.mp ha).resolve_left (fun e => hn ⟨k,e ▸ hk⟩)
  obtain ⟨b,u,hu,hu',hv⟩ := aux Finset.univ
  refine ⟨b,u,hu,hu',?_⟩
  intro t x hx
  obtain ⟨f,hf,rfl⟩ := coneSlice_mem.mp hx
  rw [f.as_sum,map_sum,Finset.mul_sum]
  have hterm (e) (he : e ∈ f.support) :
      pencilExpansion p K y (b+t) (u^p * aeval y (monomial e (f.coeff e))) := by
    let a := fun i => e i / p
    let r := fun i => (⟨e i % p,Nat.mod_lt _ hp⟩ : Fin p)
    let m := ∑ i, a i
    have eq (i) : e i = a i*p+(r i).val := (Nat.div_add_mod' (e i) p).symm
    have hd' : m*p + w r = t*p := by
      unfold m w
      rw [Finset.sum_mul,← Finset.sum_add_distrib]
      simp_rw [← eq]
      simpa [Finsupp.weight_eq_sum] using hf (mem_support_iff.mp he)
    have hle : m ≤ t := Nat.le_of_mul_le_mul_right (by omega : m*p ≤ t*p) hp
    have hw : w r = (t-m)*p := by rw [Nat.sub_mul]; omega
    let c := (frobeniusEquiv K p).symm (f.coeff e)
    have hcp : c^p = f.coeff e := (frobeniusEquiv K p).apply_symm_apply _
    have hc : algebraMap K F c ∈ coneSlice K y 0 := coneSlice_mem.mpr
      ⟨C c,isHomogeneous_C ..,by simp⟩
    have hm := coneSlice_mul hc (coneSlice_monomial K y a)
    rw [Nat.zero_add] at hm
    have h := expansion_mul (hv r (Finset.mem_univ _) _ hw) hm
    change pencilExpansion _ _ _ (m+(b+(t-m))) _ at h
    rw [show m+(b+(t-m)) = b+t by omega] at h
    convert h using 1
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,aeval_C,map_prod]
    simp_rw [map_pow,aeval_X,eq,pow_add,pow_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_pow,mul_pow,← map_pow,hcp]
    unfold X'
    ring
  suffices aux' : ∀ s ⊆ f.support, pencilExpansion p K y (b+t)
      (∑ e ∈ s, u^p * aeval y (monomial e (f.coeff e))) from aux' _ le_rfl
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,fun _ => Submodule.zero_mem _,by simp [hp.ne']⟩
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi]
    exact expansion_add (hterm i (h (Finset.mem_insert_self ..)))
      (ih (Finset.Subset.trans (Finset.subset_insert ..) h))


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Differentiate a quotient of powers of a local parameter and multiply
by the parameter. This formula includes negative differences of exponents. -/
lemma parameterDerivative (D : Derivation K F F) {t : F} (ht : t ≠ 0) (m n : ℕ) :
    t * D (t^m / t^n) = ((m : F)-n) * (t^m / t^n) * D t := by
  have h (k : ℕ) : t * D (t^k) = k * t^k * D t := by
    cases k with
    | zero => simp
    | succ k =>
      rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel,pow_succ]
      ring
  have e := congrArg D (div_mul_cancel₀ (t^m) (pow_ne_zero n ht))
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at e
  have e' := congrArg (t * ·) e
  rw [mul_add,mul_left_comm t _ (D _),mul_left_comm t (t^n),h,h] at e'
  apply mul_left_cancel₀ (pow_ne_zero n ht)
  linear_combination (norm := (field_simp; ring)) e'

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Iterated differentiation costs at most one extra pole per step
after the first. Multiplication by t is retained in the conclusion. -/
lemma iterParameter (D : Derivation K F F) (R : Subalgebra K F)
    {t x : F} (ht : t ≠ 0) (ht' : t ∈ R) (hx : x ∈ R) (m n : ℕ)
    (hd : ∀ f ∈ R, t^m / t^n * D f ∈ R) {k : ℕ} (hk : 0 < k) :
    ∃ g ∈ R, (t^m / t^n * t)^k * D^[k] x = t * g := by
  let b := t^m / t^n
  let c := b*t
  have hdc : D c ∈ R := by
    change D (t^m / t^n * t) ∈ R
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,parameterDerivative D ht, mul_assoc]
    exact R.add_mem (hd t ht') (R.mul_mem (R.sub_mem (R.natCast_mem _) (R.natCast_mem _)) (hd t ht'))
  induction k, hk using Nat.le_induction with
  | base => exact ⟨_,hd x hx,by simp [mul_assoc,mul_left_comm]⟩
  | succ k hk ih =>
    obtain ⟨g,hg,h⟩ := ih
    change c^k * D^[k] x = t*g at h
    refine ⟨_,R.sub_mem (hd _ (R.mul_mem ht' hg))
      (R.mul_mem (R.mul_mem (R.natCast_mem k) hdc) hg),?_⟩
    have e := congrArg D h
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow,
      nsmul_eq_mul,smul_eq_mul] at e
    rw [Function.iterate_succ_apply',pow_succ]
    change c^k*c*D (D^[k] x) = t * (b * D (t*g) - _)
    have he : c * c^(k-1) = c^k := by rw [← pow_succ',Nat.sub_add_cancel hk]
    rw [mul_sub,← mul_assoc t b,mul_comm t b,show b*t = c from rfl,← e]
    linear_combination - (k:F) * D c * h - (k:F) * D c * D^[k] x * he


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Regular units associated to the order of a form. -/
lemma orderUnits (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hz : I ≤ RingHom.ker (eval z)) {u} (hu : lineParameter I z u)
    {f : Ambient K} (hf : f ∉ I) {e : ℕ} (he : hasLocalOrder I z u f e) :
    aeval y f / (aeval y u)^e ∈ chartRegular y z ∧
      (aeval y u)^e / aeval y f ∈ chartRegular y z := by
  have h : u^e ∉ I := fun h => hu.2.1 (hi.mem_of_pow_mem _ h)
  rw [← map_pow,regular_iff_principal hy hz h,regular_iff_principal hy hz hf,
    localOrder_principal he,localOrder_le hi hz hu he]
  exact ⟨le_rfl,principalAt_le.mp le_rfl⟩

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Apply the iterated estimate on a normalized chart, then restore
the weight on the cone. The argument works at infinity as well. -/
lemma iterPencilLocal (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {r : Fin 4} (hr : z r = 1) (hr' : y r ≠ 0)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F)
    (hd : ∀ i, D (y i/y 0) ∈ degreeZero K y) {i : Fin 4} {m : ℕ}
    (hv : D (y i/y r) ≠ 0)
    (ht : ∀ j, (D (y i/y r))⁻¹ * D (y j/y r) ∈ chartRegular (fun j => y j/y r) z)
    (hreg : (D (y i/y r) * (aeval y u)^m) / (y 0/y r)^2 ∈ chartRegular y z)
    {k : ℕ} (hk : 0 < k) {s : ℕ} (hs : D ((y r)^s) = 0)
    {x : F} (hx : x ∈ coneSlice K y s) :
    ∃ g ∈ chartRegular y z,
      ((aeval y u)^m / (y 0)^2 * aeval y u)^k * D^[k] x = aeval y u * g := by
  let v := fun j => y j/y r
  let T := aeval v u
  let t := aeval y u
  let L := chartRegular y z
  let B := chartRegular v z
  let U := degreeZero K y
  have ht' : t ≠ 0 := mt (hy _).mp hu.2.1
  have eT : T = t / y r := by
    unfold T v t
    rw [show (fun j => y j/y r) = fun j => (y r)⁻¹*y j from funext fun _ => div_eq_inv_mul ..,
      scaleHomogeneous _ _ hu.1,pow_one,div_eq_inv_mul]
  have hT : T ≠ 0 := eT.symm ▸ div_ne_zero ht' hr'
  have hrL : y r ∈ L := by simpa using chartRegular_poly y z (X r)
  have hrI : (y r)⁻¹ ∈ L := ⟨1,X r,by simp [hr],by simp [hr'],by simp [hr']⟩
  have hT' : T ∈ U := ⟨1,u,X r,hu.1,isHomogeneous_X ..,by simpa using hr',
    by rw [aeval_X,eT,div_mul_cancel₀ _ hr']⟩
  have hX : X 0 ∉ I := mt (hy _).mpr (by simpa using h₀)
  obtain ⟨e,he⟩ := localOrderExists hi hc hz hu (isHomogeneous_X K 0) hX
  obtain ⟨hs₁,hs₂⟩ := orderUnits hy hi hz hu hX he
  rw [aeval_X] at hs₁ hs₂
  have hu₁ : y 0 / T^e ∈ L := by
    convert L.mul_mem hs₁ (L.pow_mem hrL e) using 1
    rw [eT,div_pow,div_div_eq_mul_div,div_mul_eq_mul_div]
  have hu₂ : T^e / y 0 ∈ L := by
    convert L.mul_mem hs₂ (L.pow_mem hrI e) using 1
    rw [eT,div_pow,inv_pow]
    unfold t
    field_simp
  have hd' : T^m / T^(e*2) * D (v i) ∈ B := by
    apply regularRestriction hy hc hz hr'
      (U.mul_mem (U.div_mem (U.pow_mem hT' m) (U.pow_mem hT' _)) (ratioDegreeZero h₀ hd hr' i))
    convert L.mul_mem (L.mul_mem hreg (L.pow_mem (L.mul_mem hu₁ hrI) 2))
      (L.pow_mem hrI m) using 1
    rw [pow_mul,eT,div_pow,div_pow]
    have : aeval y u ≠ 0 := ht'
    unfold t
    field_simp
    rw [one_div,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hr')]
  have hd'' (j) : T^m / T^(e*2) * D (v j) ∈ B := by
    convert B.mul_mem hd' (ht j) using 1
    rw [mul_assoc,← mul_assoc (D (v i)),mul_inv_cancel₀ hv,one_mul]
  obtain ⟨f,hf,rfl⟩ := coneSlice_mem.mp hx
  obtain ⟨g,hg,eg⟩ := iterParameter D B hT (chartRegular_poly _ _ u)
    (chartRegular_poly _ _ f) m (e*2) (chartRegular_deriv D hd'') hk
  let a := t^m / (y 0)^2 * t
  let b := T^m / T^(e*2) * T
  have hab : a / b ∈ L := by
    convert L.mul_mem (L.pow_mem hrL (m+1)) (L.pow_mem hu₂ 2) using 1
    unfold a b
    rw [pow_mul,eT,pow_succ,div_pow,div_pow]
    field_simp
    rw [pow_succ]
  have hc' : b ≠ 0 := mul_ne_zero (div_ne_zero (pow_ne_zero _ hT) (pow_ne_zero _ hT)) hT
  have ex : aeval y f = y r^s * aeval v f := by
    unfold v
    rw [show (fun j => y j/y r) = fun j => (y r)⁻¹*y j from funext fun _ => div_eq_inv_mul ..,
      scaleHomogeneous _ _ hf,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr'),one_mul]
  refine ⟨_,L.mul_mem (L.mul_mem (L.pow_mem hab k) (L.pow_mem hrL s))
    (L.mul_mem hrI (chartRegular_cone hr hr' hg)),?_⟩
  change a^k * D^[k] (aeval y f) = t * _
  change b^k * D^[k] (aeval v f) = T*g at eg
  rw [ex,iter_invariant D hs,div_pow,show (y r)⁻¹ * g = (T*g)/t by rw [eT]; field_simp,
    ← eg]
  field_simp


/-- Homogeneous denominators of the k-th derivative image. The equality
uses a factorial so the top coefficient of a pencil expansion has exactly
the prescribed homogeneous degree. -/
def derivativeIdeal (p : ℕ) (y : Fin 4 → F) (D : Derivation K F F)
    (U : F) (k : ℕ) : Ideal (Ambient K) :=
  Ideal.span {g | (∃ n, IsHomogeneous g n) ∧ ∃ (t : ℕ) (x : F),
    x ∈ coneSlice K y (t*p) ∧ aeval y g ^ p * k.factorial = U^p * D^[k] x}

attribute [local instance] MvPolynomial.gradedAlgebra

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- The gradient image ideal is homogeneous by construction. -/
lemma derivativeIdeal_closed (D : Derivation K F F) (p k : ℕ) (U : F) :
    closedParts (derivativeIdeal p y D U k) := by
  have hc : (derivativeIdeal p y D U k).IsHomogeneous (homogeneousSubmodule (Fin 4) K) := by
    apply Ideal.homogeneous_span
    rintro g ⟨⟨n,hn⟩,_⟩
    exact ⟨n,(mem_homogeneousSubmodule _ _).mpr hn⟩
  exact fun _ h _ => homogeneousComponent_mem_of_mem hc h _

omit [CharP K p] [PerfectRing K p] [CharP F p] in
/-- The derivative image ideal contains I strictly. The top derivative
of the homogeneous pencil monomial gives the witness U times X₀. -/
lemma derivativeIdeal_strict (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hc : closedParts I) (h₀ : y 0 ≠ 0)
    (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    {U : F} {b} (hu : U ∈ coneSlice K y b) (hu' : U ≠ 0) (k : Fin p)
    (hp : D (y 0^p) = 0) : I < derivativeIdeal p y D U k := by
  have hp' := (Fact.out : p.Prime).pos
  apply lt_of_le_not_ge
  · intro f hf
    rw [← sum_homogeneousComponent f]
    apply Ideal.sum_mem
    intro n _
    exact Ideal.subset_span ⟨⟨n,homogeneousComponent_isHomogeneous ..⟩,0,0,
      Submodule.zero_mem _,by rw [(hy _).mpr (hc _ hf n),zero_pow hp'.ne',zero_mul,
        Function.iterate_fixed (map_zero D),mul_zero]⟩
  obtain ⟨g,dg,rfl⟩ := coneSlice_mem.mp hu
  intro h
  have hx : y 0^p * (y 1/y 0)^k.val ∈ coneSlice K y (1*p) := by
    refine coneSlice_mem.mpr ⟨X 0^(p-k.val) * X 1^k.val,?_,?_⟩
    · simpa [Nat.sub_add_cancel k.isLt.le] using
        ((isHomogeneous_X K (0 : Fin 4)).pow (p-k.val)).mul ((isHomogeneous_X K (1 : Fin 4)).pow k.val)
    rw [map_mul,map_pow,map_pow,aeval_X,aeval_X,div_pow,
      show y 0^p = y 0^(p-k.val)*y 0^k.val by rw [← pow_add,Nat.sub_add_cancel k.isLt.le]]
    field_simp
  have h' : g*X 0 ∈ derivativeIdeal p y D (aeval y g) k :=
    Ideal.subset_span ⟨⟨_,dg.mul (isHomogeneous_X ..)⟩,1,_,hx,by
      rw [map_mul,aeval_X,mul_pow,iter_invariant D hp,iter_diag D hD,mul_assoc]⟩
  exact mul_ne_zero hu' h₀ (by simpa only [map_mul,aeval_X] using (hy _).mpr (h h'))

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Powers scale local orders. -/
lemma localOrder_pow {u f : Ambient K} {n : ℕ} (hf : hasLocalOrder I z u f n) (m : ℕ) :
    hasLocalOrder I z u (f^m) (n*m) := by
  induction m with
  | zero => rw [pow_zero,mul_zero]; exact ⟨1,1,by simp,by simp,by simp⟩
  | succ m ih => rw [pow_succ,Nat.mul_succ]; exact localOrder_mul ih hf

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- An integral local order cannot lose a fraction of a pole. A p-th
power with at most p−1 poles therefore has a regular p-th root. -/
lemma regularRoot (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {f g : Ambient K} {m n : ℕ}
    (df : f.IsHomogeneous m) (dg : g.IsHomogeneous n) (hg : g ∉ I)
    {q : ℕ} (hq : q < p)
    (h : (aeval y u)^q * (aeval y f / aeval y g)^p ∈ chartRegular y z) :
    f ∈ principalAt I z g := by
  by_cases hf : f ∈ I
  · exact memNear _ ((show I ≤ I ⊔ Ideal.span {g} from le_sup_left) hf)
  obtain ⟨l,hl⟩ := localOrderExists hi hc hz hu df hf
  obtain ⟨r,hr⟩ := localOrderExists hi hc hz hu dg hg
  rw [localOrder_principal hr,localOrder_le hi hz hu hl]
  have h' := regularOrder hy hi hz hu
    (localOrder_mul (show hasLocalOrder I z u (u^q) q from ⟨1,1,by simp,by simp,by simp⟩)
      (localOrder_pow hl p)) (localOrder_pow hr p) (fun e => hg (hi.mem_of_pow_mem _ e))
    (by rw [map_mul,map_pow,map_pow,map_pow,mul_div_assoc,← div_pow]; exact h)
  by_contra! he
  nlinarith [Nat.mul_le_mul_right p he]


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Transport containment for products of generators to a containment
of products of localized ideals. -/
lemma localProductSpan {A B : Set (Ambient K)} {J : Ideal (Ambient K)}
    (h : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ J) {x y : Ambient K}
    (hx : x ∈ idealAt z (Ideal.span A)) (hy : y ∈ idealAt z (Ideal.span B)) :
    x*y ∈ idealAt z J := by
  refine idealAt_mul ?_ hx hy
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb => exact h _ ha _ hb
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact J.add_mem hb hc
    | smul b c _ hc => rw [smul_eq_mul,mul_left_comm]; exact J.mul_mem_left _ hc
  | zero => simp
  | add a b _ _ ha hb => intro c hc; rw [add_mul]; exact J.add_mem (ha c hc) (hb c hc)
  | smul a b _ hb => intro c hc; rw [smul_eq_mul,mul_assoc]; exact J.mul_mem_left _ (hb c hc)

omit [CharP K p] [PerfectRing K p] [CharP F p] in
/-- The zeroth derivative image is locally divisible by the denominator. -/
lemma derivativeZero_le (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {f : Ambient K} {m : ℕ} (df : f.IsHomogeneous m)
    (hf : f ∉ I) (D : Derivation K F F) :
    idealAt z (derivativeIdeal p y D (aeval y f) 0) ≤ principalAt I z f := by
  apply idealAt_le.mpr
  apply Ideal.span_le.mpr
  rintro g ⟨⟨l,dg⟩,t,x,hx,he⟩
  apply regularRoot hy hi hc hz hu dg df hf (Fact.out : p.Prime).pos
  have hn := mt (hy _).mp hf
  simp only [Nat.factorial_zero,Nat.cast_one,mul_one,Function.iterate_zero_apply] at he
  rw [pow_zero,one_mul,div_pow,he,mul_div_cancel_left₀ _ (pow_ne_zero p hn)]
  obtain ⟨a,_,rfl⟩ := coneSlice_mem.mp hx
  exact chartRegular_poly ..

omit [CharP K p] [PerfectRing K p] in
/-- Pair complementary derivative orders. Each saves a parameter, so
the remaining pole loss p−2 vanishes on passage to p-th roots. -/
lemma derivativePair_le (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (hi : I.IsPrime) (hc : closedParts I) (hz : I ≤ RingHom.ker (eval z))
    {u} (hu : lineParameter I z u) {f : Ambient K} {b : ℕ} (df : f.IsHomogeneous b)
    (hf : f ∉ I) (h₀ : y 0 ≠ 0) (D : Derivation K F F) {m : ℕ}
    (hit : ∀ k : ℕ, 0 < k → ∀ s : ℕ, ∀ x ∈ coneSlice K y (s*p),
      ∃ g ∈ chartRegular y z,
        ((aeval y u)^m / y 0^2 * aeval y u)^k * D^[k] x = aeval y u * g)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k+l = p)
    {a c : Ambient K} (ha : a ∈ idealAt z (derivativeIdeal p y D (aeval y f) k))
    (hb : c ∈ idealAt z (derivativeIdeal p y D (aeval y f) l)) :
    a*c*u^m ∈ principalAt I z (f^2 * X 0^2) := by
  let J := I ⊔ Ideal.span {f^2 * X 0^2}
  suffices h : a*c ∈ idealAt z ((idealAt z J).colon {u^m}) by
    obtain ⟨s,hs,he⟩ := h
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_assoc] at he
    exact cancelNear _ hs he
  refine localProductSpan ?_ ha hb
  rintro x ⟨⟨d,dx⟩,s,X',hX,ex⟩ y' ⟨⟨e,dy⟩,t,Y,hY,ey⟩
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  have hn : f^2 * X 0^2 ∉ I := mt (hy _).mpr (by
    rw [map_mul,map_pow,map_pow,aeval_X]
    exact mul_ne_zero (pow_ne_zero 2 (mt (hy _).mp hf)) (pow_ne_zero 2 h₀))
  have hreg : x*y'*u^m ∈ principalAt I z (f^2 * X 0^2) := by
    have hp := (Fact.out : p.Prime).two_le
    apply regularRoot hy hi hc hz hu ((dx.mul dy).mul (hu.1.pow m))
      ((df.pow 2).mul ((isHomogeneous_X ..).pow 2)) hn (by omega : p-2 < p)
    obtain ⟨g,hg,eg⟩ := hit k hk s _ hX
    obtain ⟨h,hh,eh⟩ := hit l hl t _ hY
    let L := chartRegular y z
    have inv (j : ℕ) (hj : j < p) : (j.factorial : F)⁻¹ ∈ L := by
      simpa using L.algebraMap_mem ((j.factorial : K)⁻¹)
    have hn' (j : ℕ) (hj : j < p) : (j.factorial : F) ≠ 0 := by
      intro he
      rw [CharP.cast_eq_zero_iff F p,(Fact.out : p.Prime).dvd_factorial] at he
      omega
    have hx := hn' k (by omega)
    have hy' := hn' l (by omega)
    have ht : aeval y u ≠ 0 := mt (hy _).mp hu.2.1
    have hf' := mt (hy _).mp hf
    convert L.mul_mem (L.mul_mem hg hh) (L.mul_mem (inv k (by omega)) (inv l (by omega))) using 1
    have H := congrArg₂ (· * ·) eg eh
    rw [mul_mul_mul_comm,← pow_add,hkl,mul_mul_mul_comm (aeval y u),← sq] at H
    rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,aeval_X,div_pow,
      mul_pow,mul_pow,(eq_div_iff hx).mpr ex,(eq_div_iff hy').mpr ey]
    rw [mul_pow,div_pow,show (aeval y u)^p = (aeval y u)^(p-2)*(aeval y u)^2 by
      rw [← pow_add,Nat.sub_add_cancel hp]] at H
    have H' := (mul_left_cancel₀ (pow_ne_zero 2 ht)) (show
        (aeval y u)^2 * (((aeval y u)^m)^p / (y 0^2)^p * (aeval y u)^(p-2) *
          (D^[k] X' * D^[l] Y)) = (aeval y u)^2 * (g*h) by rw [← H]; ring)
    rw [← H']
    field_simp
    rw [mul_pow _ _ p]
    ring
  exact hreg


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- A pointwise multiplicity inequality gives a total length inequality. -/
lemma lineCount_le_length {A B : List (Fin 4 → K)} (hB : ∀ z ∈ B, onCone I z)
    (h : ∀ z, onCone I z → lineCount B z ≤ lineCount A z) :
    B.length ≤ A.length := by
  classical
  suffices hs : (B.map pointLine).Subperm (A.map pointLine) by simpa using hs.length_le
  rw [List.subperm_iff_count]
  intro l
  by_cases hl : l ∈ B.map pointLine
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
    exact h _ (hB z hz)
  rw [List.count_eq_zero_of_not_mem hl]
  exact Nat.zero_le _

omit [CharP K p] [PerfectRing K p] in
/-- The collected derivative ideals have the required local degree
bounds. Pairing k with p−k removes the rounding of pole orders. -/
lemma derivativeLengths [IsAlgClosed K] (M : Model)
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K) (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hd : ∀ i, D (y i/y 0) ∈ degreeZero K y) {R} (hR : exactPencilOrders (ideal M K) y D R)
    {U : F} {b} (hu : U ∈ coneSlice K y b) (hu' : U ≠ 0) :
    ∃ d : Fin p → ℕ,
      (∀ k : Fin p, ∀ᶠ t : ℕ in atTop, cyclicDim (derivativeIdeal p y D U k.val) t = d k) ∧
      (∀ k : Fin p, k.val = 0 → M.D*b ≤ d k) ∧
      ∀ k l : Fin p, k.val + l.val = p → M.D*(b*2+2) ≤ d k + d l + R.length := by
  have hc : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  choose A hA da ea using fun k : Fin p => cyclicLocalLength M hi he _
    (derivativeIdeal_closed D p k.val U)
    (derivativeIdeal_strict hy hc h₀ D hD hu hu' k (power_invariant ..))
  obtain ⟨f,df,rfl⟩ := coneSlice_mem.mp hu
  have hf : f ∉ ideal M K := mt (hy _).mpr hu'
  refine ⟨fun i => (A i).length,da,?_,?_⟩
  · intro k hk
    obtain ⟨B,hB,db,eb⟩ := formDivisor M hi he df hf
    rw [← db]
    apply lineCount_le_length hB
    intro z hz
    obtain ⟨w,hw,hw',r,hr,u,hu,_,_⟩ := hR.2 z hz
    have h := derivativeZero_le (p := p) hy hi hc hw.1 hu df hf D
    have e := ea k w hw u hu
    rw [hk] at e
    rw [e,localOrder_principal (eb _ hw _ hu)] at h
    have ho : hasLocalOrder (ideal M K) w u (u^lineCount (A k) w) (lineCount (A k) w) :=
      ⟨1,1,by simp,by simp,by simp⟩
    have h' := (localOrder_le hi hw.1 hu ho).mp (principalAt_le.mp h)
    simpa only [lineCount,hw'] using h'
  intro k l hkl
  have dg : (f^2 * X 0^2).IsHomogeneous (b*2+2) :=
    (df.pow 2).mul (by simpa using (isHomogeneous_X K (0 : Fin 4)).pow 2)
  have hg : f^2 * X 0^2 ∉ ideal M K := mt (hy _).mpr (by
    simp only [map_mul,map_pow,aeval_X]
    exact mul_ne_zero (pow_ne_zero 2 hu') (pow_ne_zero 2 h₀))
  obtain ⟨B,hB,db,eb⟩ := formDivisor M hi he dg hg
  rw [← db,← List.length_append,← List.length_append]
  apply lineCount_le_length hB
  intro z hz
  obtain ⟨w,hw,hw',r,hr,u,hu,i,hv,ht,_,hreg⟩ := hR.2 z hz
  have hr' : y r ≠ 0 := by
    intro h'
    have h : eval w (X r) = 0 := hw.1 ((hy _).mp (by simpa using h'))
    simp [hr] at h
  have hit (j : ℕ) (hj : 0 < j) (s : ℕ) (x : F) (hx : x ∈ coneSlice K y (s*p)) :=
    iterPencilLocal hy hi hc hw.1 hu hr hr' h₀ D hd hv ht hreg hj
      (show D (y r^(s*p)) = 0 by rw [pow_mul,power_invariant]) hx
  have hA' (j : Fin p) :
      u^lineCount (A j) w ∈ idealAt w (derivativeIdeal p y D (aeval y f) j.val) := by
    rw [ea _ w hw u hu]
    exact principalAt_le.mp le_rfl
  have H := derivativePair_le hy hi hc hw.1 hu df hf h₀ D hit (k := k.val) (l := l.val)
    (by omega) (by omega) hkl (hA' k) (hA' l)
  rw [← pow_add,← pow_add,localOrder_principal (eb w hw u hu)] at H
  have ho (n) : hasLocalOrder (ideal M K) w u (u^n) n :=
    ⟨1,1,by simp,by simp,by simp⟩
  have h' := (localOrder_le hi hw.1 hu (ho _)).mp H
  simpa only [lineCount,hw',List.map_append,List.count_append] using h'


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Dimension of the forms in J read on the cone is the difference of
the two cyclic dimensions. -/
lemma sliceInIdeal (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    {J : Ideal (Ambient K)} (hle : I ≤ J) (n : ℕ) :
    ∃ W : Submodule K F, Module.Finite K W ∧
      cyclicDim I n = cyclicDim J n + Module.finrank K W ∧
      ∀ f : Ambient K, f.IsHomogeneous n → f ∈ J → aeval y f ∈ W := by
  let V := homogeneousSubmodule (Fin 4) K n
  let : Module.Finite K V := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
  let f : V →ₗ[K] F := (aeval (R := K) y).toLinearMap.domRestrict V
  let g : V →ₗ[K] (Ambient K ⧸ J) := cyclicTest J n
  let l := f.domRestrict g.ker
  refine ⟨l.range,Module.Finite.range _,?_,?_⟩
  · rw [← coneSlice_dim hy]
    have hker : f.ker ≤ g.ker := fun x hx => (cyclicTest_zero J x).mpr (hle ((hy _).mp hx))
    have h := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥g.ker) (V₂ := F) l
    unfold l at h
    rw [LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype,inf_eq_right.mpr hker] at h
    change Module.finrank K f.range = Module.finrank K g.range + Module.finrank K l.range
    have hf := f.finrank_range_add_finrank_ker
    have hg := g.finrank_range_add_finrank_ker
    unfold l
    omega
  intro a ha ha'
  let x : V := ⟨a,(mem_homogeneousSubmodule _ _).mpr ha⟩
  exact ⟨⟨x,(cyclicTest_zero J x).mpr ha'⟩,rfl⟩

omit [CharP K p] [PerfectRing K p] in
/-- The pencil expansion supplies an actual homogeneous representative
for each top derivative with the same common denominator. -/
lemma derivativeImage (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    {U : F} {b t} {x : F} (hx : x ∈ coneSlice K y (t*p))
    (he : pencilExpansion p K y (b+t) (U^p*x)) (k : Fin p) (hk : D^[k.val+1] x = 0) :
    ∃ f : Ambient K, f.IsHomogeneous (b+t) ∧ f ∈ derivativeIdeal p y D U k.val ∧
      U^p * D^[k.val] x / k.val.factorial = (aeval y f)^p := by
  obtain ⟨v,hv,ev⟩ := he
  have e (n) : D^[n] (∑ i, (v i)^p * (y 1/y 0)^i.val) = U^p * D^[n] x := by
    rw [← ev,iter_invariant D (power_invariant (p := p) ..)]
  have h := differentialCoefficient D hD (fun i => (v i)^p) (fun _ => power_invariant ..) k
    (by rw [e,hk,mul_zero])
  rw [e] at h
  obtain ⟨f,hf,ef⟩ := coneSlice_mem.mp (hv k)
  rw [← ef] at h
  refine ⟨f,hf,Ideal.subset_span ⟨⟨_,hf⟩,t,x,hx,h.symm⟩,(div_eq_iff ?_).mpr h⟩
  intro hh
  rw [CharP.cast_eq_zero_iff F p,(Fact.out : p.Prime).dvd_factorial] at hh
  exact Nat.not_le.mpr k.isLt hh

/-- The loss of dimension from D^k to D^(k+1) is bounded by
the degree-(b+t) slice of the k-th derivative ideal. -/
lemma derivativeDrop (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    {U : F} (hu : U ≠ 0) {b t : ℕ}
    (he : ∀ x ∈ coneSlice K y (t*p), pencilExpansion p K y (b+t) (U^p*x))
    (k : Fin p) (hle : I ≤ derivativeIdeal p y D U k.val) :
    let T := fun i : ℕ => (D.toLinearMap ^ i).domRestrict (coneSlice K y (t*p))
    Module.finrank K (T k.val).range + cyclicDim (derivativeIdeal p y D U k.val) (b+t) ≤
      Module.finrank K (T (k.val+1)).range + cyclicDim I (b+t) := by
  intro T
  let V := (T k.val).range
  let : Module.Finite K (coneSlice K y (t*p)) := coneSlice_finite ..
  let : Module.Finite K V := Module.Finite.range _
  let L := D.toLinearMap.domRestrict V
  have hT (i) (x : coneSlice K y (t*p)) : T i x = D^[i] x.val := by
    exact Module.End.pow_apply D.toLinearMap i x.val
  have hL : L.range = (T (k.val+1)).range := by
    ext a
    constructor
    · rintro ⟨⟨_,x,hx⟩,rfl⟩
      refine ⟨x,?_⟩
      rw [hT,Function.iterate_succ_apply',← hT,hx]
      rfl
    rintro ⟨x,rfl⟩
    exact ⟨⟨_,LinearMap.mem_range_self (T k.val) x⟩,by
      change D (T k.val x) = _
      rw [hT,hT,Function.iterate_succ_apply']⟩
  obtain ⟨W,hW,hw,hw'⟩ := sliceInIdeal hy hle (b+t)
  obtain ⟨A,_,hA⟩ := linearPowers (p := p) W
  let c := U^p / (k.val.factorial : F)
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hu) (by
    intro h
    rw [CharP.cast_eq_zero_iff F p,(Fact.out : p.Prime).dvd_factorial] at h
    exact Nat.not_le.mpr k.isLt h)
  let B := c • (V.subtype.comp L.ker.subtype)
  have hb : B.range ≤ A.range := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨x,hx⟩ := a.val.property
    have hk : D^[k.val+1] x.val = 0 := by
      rw [Function.iterate_succ_apply',← hT,hx]
      exact a.property
    obtain ⟨f,hf,hf',ef⟩ := derivativeImage D hD x.property (he _ x.property) k hk
    apply (hA _).mpr
    refine ⟨_,hw' _ hf hf',?_⟩
    change (aeval y f)^p = U^p / k.val.factorial * a.val.val
    rw [← ef,← hx,hT,div_mul_eq_mul_div]
  have hi : Function.Injective B := by
    intro a b e
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hc e))
  have h₁ := LinearMap.finrank_le_finrank_of_injective (f := B.rangeRestrict)
    (fun _ _ h => hi (congrArg Subtype.val h))
  have h₂ := Submodule.finrank_mono hb
  have h₃ := LinearMap.finrank_range_le A
  have h₄ := L.finrank_range_add_finrank_ker
  rw [hL] at h₄
  change Module.finrank K V + _ ≤ _
  omega


omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Telescope the losses along a finite descending chain of images. -/
lemma sumDerivativeDrops {n : ℕ} (h : ℕ → ℕ) (d : Fin n → ℕ) (m : ℕ)
    (hd : ∀ i : Fin n, h i.val + d i ≤ h (i.val+1) + m) :
    h 0 + ∑ i, d i ≤ h n + n*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' := ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    have hl := hd (Fin.last n)
    rw [Fin.val_last] at hl
    rw [Fin.sum_univ_castSucc,Nat.succ_mul]
    omega

omit [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] in
/-- Reverse the nonconstant pencil columns to pair complementary orders. -/
lemma sumDerivativePairs {n : ℕ} (d : Fin n → ℕ) {b D R : ℕ} (hn : 2 ≤ n)
    (h₀ : ∀ k : Fin n, k.val = 0 → D*b ≤ d k)
    (h : ∀ k l : Fin n, k.val + l.val = n → D*(b*2+2) ≤ d k + d l + R) :
    2*(D*b) + (n-1)*(D*(b*2+2)) ≤ 2*(∑ i, d i) + (n-1)*R := by
  cases n with
  | zero => omega
  | succ n =>
    have he (i : Fin n) : D*(b*2+2) ≤ d i.succ + d (Fin.revPerm i).succ + R := by
      apply h
      change i.val + 1 + (i.rev.val + 1) = n+1
      rw [Fin.val_rev]
      omega
    have h' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,
      Equiv.sum_comp Fin.revPerm (fun i => d i.succ)] at h'
    rw [Fin.sum_univ_succ,Nat.add_sub_cancel]
    have := h₀ 0 rfl
    omega

/-- The whole derivative filtration has length p. Each of its p
successive symbols lies in the same weight b+t, in its own image ideal. -/
lemma totalDerivativeDrop (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ I)
    (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    {U : F} (hu : U ≠ 0) {b t : ℕ}
    (he : ∀ x ∈ coneSlice K y (t*p), pencilExpansion p K y (b+t) (U^p*x))
    (hle : ∀ k : Fin p, I ≤ derivativeIdeal p y D U k.val) :
    cyclicDim I (t*p) + (∑ k : Fin p, cyclicDim (derivativeIdeal p y D U k.val) (b+t)) ≤
      p * cyclicDim I (b+t) := by
  let V := coneSlice K y (t*p)
  let T := fun i : ℕ => (D.toLinearMap ^ i).domRestrict V
  have h₀ : (T 0).range = V := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact v.property
    exact fun h => ⟨⟨_,h⟩,rfl⟩
  have hp : T p = 0 := by
    apply LinearMap.ext
    intro x
    change (D.toLinearMap^p) x.val = 0
    rw [Module.End.pow_apply]
    change D^[p] x.val = 0
    obtain ⟨v,_,e⟩ := he _ x.property
    apply mul_left_cancel₀ (pow_ne_zero p hu)
    rw [mul_zero,← iter_invariant D (power_invariant (p := p) ..),e,iter_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [iter_invariant D (power_invariant (p := p) ..),iter_above D hD i.isLt,mul_zero]
  have h := sumDerivativeDrops (fun i => Module.finrank K (T i).range)
    (fun k : Fin p => cyclicDim (derivativeIdeal p y D U k.val) (b+t)) (cyclicDim I (b+t))
    (fun k => derivativeDrop hy D hD hu he k (hle k))
  rw [h₀,hp,LinearMap.range_zero,finrank_bot,zero_add,coneSlice_dim hy] at h
  exact h

include p in
/-- Lower bound for the ordinary ramification degree by Frobenius and
the graded Hilbert polynomial. The common denominator contributes D b
to each of the p columns, and cancels from the comparison. -/
lemma ramificationDegree [IsAlgClosed K] (M : Model)
    (hy : ∀ f : Ambient K, aeval y f = 0 ↔ f ∈ ideal M K)
    (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ t : ℕ in atTop, (cyclicDim (ideal M K) t : ℤ) = (M.D : ℤ)*t + 1 - M.g)
    (hd : 0 < M.D) (h₀ : y 0 ≠ 0) (D : Derivation K F F) (hD : D (y 1/y 0) = 1)
    (hdeg : ∀ i, D (y i/y 0) ∈ degreeZero K y)
    {R} (hr : exactPencilOrders (ideal M K) y D R) :
    2*(M.D : ℤ) + (2*M.g-2 : ℤ) ≤ R.length := by
  have hp := (Fact.out : p.Prime).two_le
  have hc : closedParts (ideal M K) := by
    have h := layerHomogeneous M K 1
    rw [pow_one] at h
    exact fun _ hx t => homogeneousComponent_mem_of_mem h hx t
  obtain ⟨b,U,hU,hU',hu⟩ := uniformExpansion M hy he hd h₀ D hD
  obtain ⟨d,ht,hz,hl⟩ := derivativeLengths M hy hi he h₀ D hD hdeg hr hU hU'
  have hpair := sumDerivativePairs d hp hz hl
  obtain ⟨s,hs⟩ := eventually_atTop.mp he
  have ht' : ∀ᶠ t : ℕ in atTop, ∀ k : Fin p,
      cyclicDim (derivativeIdeal p y D U k.val) t = d k := eventually_all.mpr ht
  obtain ⟨c,hc'⟩ := eventually_atTop.mp ht'
  let t := s+c
  have hh := totalDerivativeDrop hy D hD hU' (hu t)
    (fun k => (derivativeIdeal_strict hy hc h₀ D hD hU hU' k (power_invariant ..)).le)
  simp only [hc' (b+t) (by unfold t; omega)] at hh
  have hs' : s ≤ t*p := le_trans (by unfold t; omega : s ≤ t) (Nat.le_mul_of_pos_right _ (by omega))
  have H : (cyclicDim (ideal M K) (t*p) : ℤ) + ((∑ i, d i : ℕ) : ℤ) ≤
      (p : ℤ) * cyclicDim (ideal M K) (b+t) := by exact_mod_cast hh
  rw [hs _ hs',hs (b+t) (by unfold t; omega)] at H
  have H' : 2*((M.D : ℤ)*b) + ((p : ℤ)-1)*(M.D*(b*2+2 : ℤ)) ≤
      2*((∑ i, d i : ℕ) : ℤ) + ((p : ℤ)-1)*R.length := by
    rw [show (p : ℤ)-1 = ((p-1 : ℕ) : ℤ) by omega]
    exact_mod_cast hpair
  push_cast at H H'
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < p-1 by omega)
  linarith

end FrobeniusCount

/-- Lemma 4.2, pp. 17–18. Use (4.3), then (4.4) on the four charts.
The quotient and the Hilbert polynomial are taken over the algebraic closure. -/
theorem lemma42 (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      Reduction M p → Bundle M p (AlgebraicClosure (ZMod p)) → SlopeBound M p (AlgebraicClosure (ZMod p)) := by
  obtain ⟨T,hT⟩ := hm.freeBasis
  filter_upwards [eventually_gt_atTop M.D, ConeBasis.eventuallyGood hT,
    fullPrimeEventually hm hT, geometricProjectedPrime hm] with p hD hg hf hi
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  intro hr hb N hN
  let K := AlgebraicClosure (ZMod p)
  have hfull := (hf hg).2
  have hprime : (ideal M K).IsPrime := hi hr
  have hcharts := @reducedRatioAlgebras M p _ hr
  have hHilbert := reducedHilbert hm hT hg K
  have hshifts := tableMultiplicities hm hT
  have hoverlap := pencilOverlapRank hm hT K
  have htwists (t : ℕ) (ht : 1 ≤ t) := pencilLattices_top hT K ht
  have hcover := fullPencilCover hm hg (K := K)
  have hprojected := projectedPencilCover hr (K := K)
  by_cases hz : ∀ᶠ t : ℕ in atTop, ∀ x ∈ radialKernel M p K 1, weight p K t x → x ∈ N
  · refine ⟨0,by decide,0,?_,by simp⟩
    filter_upwards [hz] with t ht
    have he : Submodule.span K
        (N.mkQ '' {x | x ∈ radialKernel M p K 1 ∧ weight p K t x}) = ⊥ := by
      rw [eq_bot_iff,Submodule.span_le]
      rintro _ ⟨x,⟨hx,hw⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero N).mpr (ht x hx hw)
    change (quotientDimension M p K N t : ℤ) = _
    unfold quotientDimension
    rw [he]
    simp
  -- The Hilbert comparison must include torsion even in rank zero.
  -- For a line quotient the alternatives are the tangent line and
  -- the zero divisor of the projection in the dual of (4.3).
  suffices comparison : ∃ r : ℕ, r ≤ 2 ∧ ∃ e : ℤ,
      (∀ᶠ t : ℕ in atTop, (quotientDimension M p K N t : ℤ) =
        (r : ℤ) * ((M.D : ℤ) * t + 1 - M.g) + e) ∧
      (r = 2 → (p : ℤ) * (2*M.g-2 : ℤ) ≤ e) ∧
      (r = 1 → (p : ℤ) * (2*M.g-2 : ℤ) ≤ e ∨
        ∃ E Ered : ℤ, E ≤ e ∧ Ered ≤ E ∧
          (p : ℤ)*(2*M.g-2 : ℤ) ≤ (2*M.g-2 : ℤ) + E + Ered) by
    obtain ⟨r,hr,e,he,h₂,h₁⟩ := comparison
    refine ⟨r,hr,e,he,?_⟩
    intro hpos
    have hg := hm.genus
    have hp' := hp.pos
    interval_cases r
    · rcases h₁ rfl with ht | ⟨E,Ered,hE,hle,hd⟩
      · push_cast
        nlinarith
      · push_cast
        nlinarith
    · have ht := h₂ rfl
      push_cast
      nlinarith
  have hcyc := cyclicProjected (K := K) hm hg hr
  obtain ⟨N',hle,hN',hpure,c,hc⟩ := pureQuotient hprime hcyc N hN
  obtain ⟨r,hrank,e,hpoly,he₀⟩ := gradedQuotientPolynomial hm hg hr hprime hb hN'
  refine ⟨r,hrank,e+c,?_,?_⟩
  · filter_upwards [hc,hpoly] with t ht ht'
    rw [ht,Nat.cast_add,ht',add_assoc]
  by_cases hr₀ : r = 0
  · subst r
    simp
  have ha : ∃ i, X i ∉ ideal M K := ⟨0,fibrePencil_nonzero hm hg hr⟩
  have heuler := eulerDegreeBranch hm hprime ha hcyc hr.pLarge hb hN' hpoly
  suffices bounds :
      (∀ e' : ℤ, (∀ᶠ t : ℕ in atTop,
        (quotientDimension M p K (eulerRelations M p K) t : ℤ) =
          (M.D : ℤ)*t + 1 - M.g + e') → (p : ℤ)*(2*M.g-2 : ℤ) ≤ e') ∧
      (r = 1 → constantVector K ∉ N' → ∃ Ered : ℤ, Ered ≤ e ∧
        (p : ℤ)*(2*M.g-2 : ℤ) ≤ (2*M.g-2 : ℤ) + e + Ered) by
    have hc' : (0 : ℤ) ≤ c := by omega
    constructor
    · intro hr₂
      exact (bounds.1 e (heuler (.inl hr₂))).trans (by omega)
    intro hr₁
    by_cases hz' : constantVector K ∈ N'
    · exact Or.inl ((bounds.1 e (heuler (.inr ⟨hr₁,hz'⟩))).trans (by omega))
    obtain ⟨Ered,hred,hd⟩ := bounds.2 hr₁ hz'
    exact Or.inr ⟨e,Ered,by omega,hred,hd⟩
  have hline (hr₁ : r = 1) (hc' : constantVector K ∉ N') :=
    constantCokernel hN' hpure hc' hcyc (e := e) (by simpa only [hr₁,Nat.cast_one] using hpoly)
  obtain ⟨F,hF,hA,hpF,y,hy,hs⟩ := genericCoordinates (p := p) hprime
  have h₀ : X 0 ∉ ideal M K := fibrePencil_nonzero hm hg hr
  have hd : 0 < M.D := by have := hm.genus; unfold Model.D; omega
  -- It remains to count the ordinary pencil ramification. Both degree
  -- comparisons use the same homogeneous coordinates and local parameters.
  suffices orders : ∀ D : Derivation K F F, D (y 1/y 0) = 1 →
      ∃ R, pencilOrders (ideal M K) y D R ∧ 2*(M.D : ℤ) + (2*M.g-2 : ℤ) ≤ R.length by
    constructor
    · obtain ⟨D,hD,_⟩ := pencilDerivation hm hr hprime h₀ y hy hs
      obtain ⟨R,hR,dR⟩ := orders D hD
      exact eulerFromOrders hprime hcyc hd hy (by simpa using mt (hy (X 0)).mp h₀) D hD hR dR
    intro hr₁ hc'
    exact lineFromOrders hm hr hprime h₀ hN' hpure hc' hcyc (hline hr₁ hc').2 y hy hs orders
  intro D hD₁
  have hparams (z) (hz : onCone (ideal M K) z) :=
    geometricParameter hm hr hprime h₀ hz.1 hz.2
  have hy₀ : y 0 ≠ 0 := by simpa using mt (hy (X 0)).mp h₀
  obtain ⟨R,hR⟩ := ordinaryRamification M hy hprime hcyc hparams hy₀ D hD₁
    (derivativeRatios hm hr hy hy₀ D hD₁)
  refine ⟨R,ordersOfExact hR,?_⟩
  exact ramificationDegree (p := p) M hy hprime hcyc hd hy₀ D hD₁
    (derivativeRatios hm hr hy hy₀ D hD₁) hR

/-- A representative of a global section of E'(−q) on the j-th layer.
On D₊(U_r) its value is xᵣ/Uᵣ^nᵣ. Agreement of two such fractions
is equality modulo the bundle relations after localization. -/
structure Section (M : Model) (p j : ℕ) where
  n : Fin 4 → ℕ
  x : Fin 4 → Vector5 (ZMod p)
  degree : ∀ r, p / 20 ≤ n r ∧ weight p (ZMod p) (n r - p / 20) (x r)
  kernel : ∀ r, ∃ e : ℕ, X r ^ e * radial p (ZMod p) (x r) ∈ ideal M (ZMod p) ^ j
  agreement : ∀ r s, ∃ e : ℕ, ((X r * X s) ^ e : Ambient (ZMod p)) •
    ((X s ^ n s : Ambient (ZMod p)) • x r - (X r ^ n r : Ambient (ZMod p)) • x s)
      ∈ relations M p (ZMod p) j

/-- The specified Witt lift in the chart U₀ ≠ 0. Multiplication by
the chart denominator does not affect nonvanishing. -/
def Section.nonzero {j : ℕ} (σ : Section M p j) : Prop :=
  let u : Fin 4 → ZMod p := fun i => point M p (.inl (i, 0))
  eval u (σ.x 0 none) +
    ∑ i, eval u (σ.x 0 (some i)) * point M p (.inl (i, 1)) ≠ 0

/-- Restricting a section one step down the thickening. -/
def Section.lifts {j : ℕ} (τ : Section M p (j+1)) (σ : Section M p j) : Prop :=
  ∀ r, ∃ e : ℕ, (X r ^ e : Ambient (ZMod p)) •
    ((X r ^ σ.n r : Ambient (ZMod p)) • τ.x r -
     (X r ^ τ.n r : Ambient (ZMod p)) • σ.x r) ∈ relations M p (ZMod p) j

/-- The strict numerical margin (4.6), including the loss at P. -/
def Margin (M : Model) (p : ℕ) : Prop :=
  ∀ j < p / 200, 2 * (M.g - 1) + 1 + (6 * (p / 20) + 26 * j) * (M.g - 1)
    < (p - 1) * (M.g - 1)

/-- (4.1), p. 16. Evaluate the integral ghost identity on constant polynomials
so that cancellation of p precedes reduction of the second coordinate. -/
lemma secondAtLift [Fact p.Prime] {f : IntegralForm} (hf : eval M.X f = 0) :
    eval (point M p) (second M p f) = 0 := by
  let x : Fin 4 → SixStep.Integral := fun i => C (M.X i)
  let v : Fin 4 → SixStep.Integral := fun i => C ((M.X i - M.X i ^ p) / (p : ℤ))
  have hp := (Fact.out : p.Prime).pos
  have hx : (fun i => x i ^ p + p * v i) = x := by
    funext i
    have hdiv := Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self
      (Fact.out : p.Prime) (M.X i))
    dsimp [x, v]
    rw [← map_natCast (C : ℤ →+* SixStep.Integral), ← map_mul,
      Int.mul_ediv_cancel' hdiv, map_sub, map_pow, add_sub_cancel]
  have hzero : SixStep.ev x f = 0 := by
    change eval₂ C (C ∘ M.X) f = 0
    rw [← eval₂_comp, hf, map_zero]
  obtain ⟨s, hs, hred⟩ := SixStep.liftSecond (p := p) x v f
  rw [hx, hzero, zero_pow hp.ne', zero_add] at hs
  have hs0 := (mul_eq_zero.mp hs.symm).resolve_left (Nat.cast_ne_zero.mpr hp.ne')
  rw [hs0, map_zero] at hred
  have he := congrArg (eval (fun _ => (0 : ZMod p))) hred.symm
  simp only [map_add, map_sum, map_mul, map_pow, SixStep.evMap, x, v, SixStep.red,
    map_C, eval_C, map_zero] at he
  change eval (point M p) (SixStep.ev (U M p) (carry p f) +
    ∑ i, SixStep.ev (U M p) (pderiv i f) ^ p * V M p i) = 0
  simp only [map_add, map_sum, map_mul, map_pow, SixStep.evMap, U, V, eval_X]
  exact he

/-- The pairing at the specified Witt lift on local numerators. -/
def liftPair (M : Model) (p : ℕ) (x : Vector5 (ZMod p)) : ZMod p :=
  let u : Fin 4 → ZMod p := fun i => M.X i
  eval u (x none) + ∑ i, eval u (x (some i)) * point M p (.inl (i,1))

/-- A multiplier acts on the pairing by its value at X. -/
lemma liftPairSmul (x : Vector5 (ZMod p)) (f : Ambient (ZMod p)) :
    liftPair M p (f • x) = eval (fun i => (M.X i : ZMod p)) f * liftPair M p x := by
  simp only [liftPair,Pi.smul_apply,smul_eq_mul,map_mul,mul_add,Finset.mul_sum,mul_assoc]

/-- The pairing kills all relations on every positive ordinary layer. -/
lemma liftPairZero [Fact p.Prime] (hm : M.Valid d a) {j : ℕ} (hj : 1 ≤ j)
    {x : Vector5 (ZMod p)} (hx : x ∈ relations M p (ZMod p) j) : liftPair M p x = 0 := by
  let u := fun i => (M.X i : ZMod p)
  have hI : ideal M (ZMod p) ^ j ≤ RingHom.ker (eval u) := by
    refine le_trans (Ideal.pow_le_self (by omega)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨f,hf,rfl⟩
    change eval u (reduce (ZMod p) f) = 0
    rw [reduce,← eval₂_eq_eval_map]
    exact (eval₂_comp (Int.castRingHom (ZMod p)) M.X f).symm.trans
      (by rw [equationAtLift hm hf,map_zero])
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f,hf,rfl⟩
    · have he (i) : eval u (x i) = 0 := hI (hx i)
      change eval u (x none) + ∑ i, eval u (x (some i)) * point M p (.inl (i,1)) = _
      simp [he]
    · have he := secondAtLift (p := p) (equationAtLift hm hf)
      change eval (point M p) (SixStep.ev (U M p) (carry p f) +
        ∑ i, SixStep.ev (U M p) (pderiv i f) ^ p * V M p i) = 0 at he
      simp only [map_add,map_sum,map_mul,map_pow,SixStep.evMap,U,V,eval_X] at he
      simp only [liftPair,vector,reduce,map_pow,← eval₂_eq_eval_map]
      exact he
  | zero => simp [liftPair]
  | add x y _ _ hx hy =>
    have he : liftPair M p (x+y) = liftPair M p x + liftPair M p y := by
      simp only [liftPair,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      abel
    rw [he,hx,hy,add_zero]
  | smul r x _ hx => rw [liftPairSmul,hx,mul_zero]

/-- Proposition 4.3, pp. 18–19. Restriction preserves and reflects
nonvanishing, since the zeroth denominator is a unit at P. -/
lemma nonzeroLift (hm : M.Valid d a) (hr : Reduction M p) {j : ℕ} (hj : 1 ≤ j)
    {σ : Section M p j} {τ : Section M p (j+1)} (ht : τ.lifts σ) :
    τ.nonzero ↔ σ.nonzero := by
  let : Fact p.Prime := ⟨hr.prime⟩
  have hu : (M.X 0 : ZMod p) ≠ 0 := by
    have h := hr.target
    rw [lambda,map_mul] at h
    simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
  obtain ⟨e,he⟩ := ht 0
  have hs (x y : Vector5 (ZMod p)) :
      liftPair M p (x-y) = liftPair M p x - liftPair M p y := by
    simp only [liftPair,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
    abel
  have hh := liftPairZero hm hj he
  simp only [liftPairSmul,hs,map_pow,eval_X] at hh
  have h := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hu))
  change liftPair M p (τ.x 0) ≠ 0 ↔ liftPair M p (σ.x 0) ≠ 0
  apply not_congr
  constructor
  · intro ht
    rw [ht,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hu)
  · intro hs
    rw [hs,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hu)

section Charts
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- A local class in the actual localization of the module of representatives. -/
def chartFraction (N : Submodule R V) (u : R) (n : ℕ) (x : V) :
    LocalizedModule (Submonoid.powers u) (V ⧸ N) :=
  LocalizedModule.mk (N.mkQ x) ⟨u^n,n,rfl⟩

/-- Equality of fractions on one principal open, allowing u-torsion. -/
lemma sameChart (N : Submodule R V) (u : R) (n m : ℕ) (x y : V) :
    chartFraction N u n x = chartFraction N u m y ↔
      ∃ e : ℕ, u^e • (u^m • x - u^n • y) ∈ N := by
  rw [chartFraction,chartFraction,LocalizedModule.mk_eq]
  have he (e : ℕ) : u^e • (u^m • N.mkQ x) = u^e • (u^n • N.mkQ y) ↔
      u^e • (u^m • x - u^n • y) ∈ N := by
    rw [← map_smul,← map_smul,← map_smul,← map_smul,Submodule.mkQ_apply,
      Submodule.mkQ_apply,Submodule.Quotient.eq,smul_sub]
  constructor
  · rintro ⟨⟨_,e,rfl⟩,h⟩
    exact ⟨e,(he e).mp h⟩
  · rintro ⟨e,h⟩
    exact ⟨⟨_,e,rfl⟩,(he e).mpr h⟩

/-- Restriction from D(u) to D(uv) replaces x/uⁿ by vⁿx/(uv)ⁿ.
This operation is independent of the chosen representative. -/
lemma fractionRestriction (N : Submodule R V) (u v : R) {n m : ℕ} {x y : V}
    (h : chartFraction N u n x = chartFraction N u m y) :
    chartFraction N (u*v) n (v^n • x) = chartFraction N (u*v) m (v^m • y) := by
  obtain ⟨e,he⟩ := (sameChart ..).mp h
  apply (sameChart ..).mpr
  refine ⟨e,?_⟩
  convert N.smul_mem (v^e*v^m*v^n) he using 1
  simp only [smul_sub,← mul_smul,mul_pow]
  congr 2 <;> ring

/-- On an intersection, equality in the localized quotient is exactly
the cross-multiplied agreement used to define a section in §4. -/
lemma overlapFraction (N : Submodule R V) (u v : R) (n m : ℕ) (x y : V) :
    chartFraction N (u*v) n (v^n • x) = chartFraction N (u*v) m (u^m • y) ↔
      ∃ e : ℕ, (u*v)^e • (v^m • x - u^n • y) ∈ N := by
  rw [sameChart]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e+n+m,?_⟩
    convert N.smul_mem (u^n*v^m) he using 1
    simp only [smul_sub,← mul_smul,mul_pow,pow_add]
    congr 2 <;> ring
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    convert N.smul_mem (u^m*v^n) he using 1
    simp only [smul_sub,← mul_smul,mul_pow]
    congr 2 <;> ring

/-- Compatible local classes with a prescribed local condition on
homogeneous representatives. Agreement is imposed on the classes,
so any choices of numerators and denominators give the same test. -/
def compatibleClasses (N : Submodule R V) (u : Fin 4 → R) (P : Fin 4 → ℕ → V → Prop) : Prop :=
  ∃ z : ∀ r, LocalizedModule (Submonoid.powers (u r)) (V ⧸ N),
    (∀ r, ∃ n x, P r n x ∧ chartFraction N (u r) n x = z r) ∧
    ∀ r s n m x y, chartFraction N (u r) n x = z r →
      chartFraction N (u s) m y = z s →
      chartFraction N (u r*u s) n ((u s)^n • x) = chartFraction N (u r*u s) m ((u r)^m • y)

/-- Read or choose representatives of a compatible family. This is a
comparison of existence, without any uniqueness claim for tuples. -/
lemma compatibleIff (N : Submodule R V) (u : Fin 4 → R) (P : Fin 4 → ℕ → V → Prop) :
    compatibleClasses N u P ↔ ∃ (n : Fin 4 → ℕ) (x : Fin 4 → V),
      (∀ r, P r (n r) (x r)) ∧ ∀ r s, ∃ e : ℕ,
        (u r*u s)^e • ((u s)^(n s) • x r - (u r)^(n r) • x s) ∈ N := by
  constructor
  · rintro ⟨z,hz,hg⟩
    choose n x hP hx using hz
    exact ⟨n,x,hP,fun r s => (overlapFraction ..).mp (hg r s _ _ _ _ (hx r) (hx s))⟩
  · rintro ⟨n,x,hP,hg⟩
    refine ⟨fun r => chartFraction N (u r) (n r) (x r),fun r => ⟨_,_,hP r,rfl⟩,?_⟩
    intro r s i j a b ha hb
    have he := fractionRestriction N (u s) (u r) hb
    rw [mul_comm (u s)] at he
    exact (fractionRestriction N (u r) (u s) ha).trans
      (((overlapFraction ..).mpr (hg r s)).trans he.symm)

/-- Vanishing of a radial value after localization. -/
lemma fractionZero (N : Submodule R V) (u : R) (n : ℕ) (x : V) :
    chartFraction N u n x = chartFraction N u 0 0 ↔ ∃ e : ℕ, u^e • x ∈ N := by
  rw [sameChart]
  simp

section PencilLifting

variable {K : Type} [Field K] {j n q d₀ : ℕ} {L N H : Submodule (Ambient K) (Vector5 K)}

/-- A homogeneous partition on D(Uᵣ) by powers of the two pencil
coordinates. It works on every ordinary layer, including nilpotents. -/
lemma pencilPartition [Fact p.Prime] [Algebra (ZMod p) K] (hr : Reduction M p)
    (j n : ℕ) (r : Fin 4) :
    ∃ b : ℕ, ∃ a c : Ambient K, a.IsHomogeneous b ∧ c.IsHomogeneous b ∧
      X r^(b+n) - (a*X 0^n + c*X 1^n) ∈ ideal M K ^ j := by
  let I := ideal M K ^ j
  let J := I ⊔ Ideal.span ({X 0^n,X 1^n} : Set (Ambient K))
  have hx : X r ∈ J.radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro Q hQ
    have hI : I ≤ Q := le_sup_left.trans hQ.1
    have hP : Ideal.span ({X 0^n,X 1^n} : Set (Ambient K)) ≤ Q := le_sup_right.trans hQ.1
    have hi : ideal M K ≤ Q := fun _ h => hQ.2.mem_of_pow_mem j (hI (Ideal.pow_mem_pow h j))
    by_contra ha
    rcases projectedPencilCover hr _ hQ.2 hi ⟨r,ha⟩ with h | h
    · exact h (hQ.2.mem_of_pow_mem n (hP (Ideal.subset_span (by simp))))
    exact h (hQ.2.mem_of_pow_mem n (hP (Ideal.subset_span (by simp))))
  obtain ⟨b,hb⟩ := hx
  have he : X r^(b+n) ∈ J := by rw [pow_add]; exact Ideal.mul_mem_right _ _ hb
  obtain ⟨f,hf,g,hg,hfg⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,c,rfl⟩ := Ideal.mem_span_pair.mp hg
  have hdeg (s : Fin 4) (m) : (X s^m : Ambient K).IsHomogeneous m := by
    simpa using (isHomogeneous_X K s).pow m
  have hc := congrArg (homogeneousComponent (b+n)) hfg
  rw [map_add,map_add,part_mul_form (hdeg 0 n),part_mul_form (hdeg 1 n),
    ite_eq_left (by omega),ite_eq_left (by omega),Nat.add_sub_cancel,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hdeg r (b+n))),
    ite_eq_left rfl] at hc
  refine ⟨b,_,_,homogeneousComponent_isHomogeneous b a,homogeneousComponent_isHomogeneous b c,?_⟩
  rw [← hc,add_sub_cancel_right]
  exact homogeneousComponent_mem_of_mem (layerHomogeneous M K j) hf _

/-- If the two pencil powers kill a class, a coordinate power kills it
as well. This is the injectivity test used for all remaining overlaps. -/
lemma pencilDetect [Fact p.Prime] [Algebra (ZMod p) K] (hr : Reduction M p)
    (hL : ∀ f ∈ ideal M K ^ j, ∀ v : Vector5 K, f • v ∈ L)
    {v : Vector5 K} (h₀ : (X 0 ^ n : Ambient K) • v ∈ L)
    (h₁ : (X 1 ^ n : Ambient K) • v ∈ L) (r : Fin 4) :
    ∃ b : ℕ, (X r ^ b : Ambient K) • v ∈ L := by
  obtain ⟨b,a,c,_,_,he⟩ := pencilPartition (K := K) hr j n r
  refine ⟨b+n,?_⟩
  convert L.add_mem (hL _ he v) (L.add_mem (L.smul_mem a h₀) (L.smul_mem c h₁)) using 1
  module

/-- Padding both the exponent and the numerator preserves the twist. -/
lemma weight_pad {v : Vector5 K} (hv : weight p K (d₀+n-q) v) (hn : q ≤ n)
    (r : Fin 4) (b : ℕ) :
    weight p K (d₀+(b+n)-q) ((X r^b : Ambient K) • v) := by
  rw [show d₀+(b+n)-q = b+(d₀+n-q) by omega]
  exact weight_smul_form hv (by simpa using (isHomogeneous_X K r).pow b)

/-- §4.3, p. 19. On a thickened fibre, extend two compatible pencil
fractions to the four charts, preserving the source submodule H. This
works for the negative twist (d₀ = 0) and positive twists (q = 0). -/
lemma gluePencil [Fact p.Prime] [Algebra (ZMod p) K] (hr : Reduction M p)
    (hL : ∀ f ∈ ideal M K ^ j, ∀ v : Vector5 K, f • v ∈ L)
    (hn : q ≤ n) {v w : Vector5 K} (hv : v ∈ H) (hw : w ∈ H)
    (hdv : weight p K (d₀+n-q) v) (hdw : weight p K (d₀+n-q) w)
    (he : (X 1^n : Ambient K) • v - (X 0^n : Ambient K) • w ∈ L) :
    ∃ (m : Fin 4 → ℕ) (y : Fin 4 → Vector5 K),
      (∀ r, q ≤ m r ∧ y r ∈ H ∧ weight p K (d₀+m r-q) (y r) ∧
        (X 0^n : Ambient K) • y r - (X r^m r : Ambient K) • v ∈ L ∧
        (X 1^n : Ambient K) • y r - (X r^m r : Ambient K) • w ∈ L) ∧
      ∀ r s, ∃ e : ℕ, ((X r*X s)^e : Ambient K) •
        ((X s^m s : Ambient K) • y r - (X r^m r : Ambient K) • y s) ∈ L := by
  choose b a c ha hc hp using pencilPartition (K := K) hr j n
  let m := fun r => b r+n
  let y := fun r => a r • v + c r • w
  have h₀ (r) : (X 0^n : Ambient K) • y r - (X r^m r : Ambient K) • v ∈ L := by
    convert L.neg_mem (L.add_mem (hL _ (hp r) v) (L.smul_mem (c r) he)) using 1
    unfold y m
    module
  have h₁ (r) : (X 1^n : Ambient K) • y r - (X r^m r : Ambient K) • w ∈ L := by
    convert L.sub_mem (L.smul_mem (a r) he) (hL _ (hp r) w) using 1
    unfold y m
    module
  refine ⟨m,y,fun r => ⟨hn.trans (Nat.le_add_left ..),
    H.add_mem (H.smul_mem _ hv) (H.smul_mem _ hw),?_,h₀ r,h₁ r⟩,?_⟩
  · rw [show d₀+m r-q = b r+(d₀+n-q) by unfold m; omega]
    exact (weight_add_sub (weight_smul_form hdv (ha r)) (weight_smul_form hdw (hc r))).1
  intro r s
  have aux (z : Vector5 K) (i : Fin 4)
      (h : ∀ l, (X i^n : Ambient K) • y l - (X l^m l : Ambient K) • z ∈ L) :
      (X i^n : Ambient K) • ((X s^m s : Ambient K) • y r - (X r^m r : Ambient K) • y s) ∈ L := by
    convert L.sub_mem (L.smul_mem (X s^m s) (h r)) (L.smul_mem (X r^m r) (h s)) using 1
    module
  obtain ⟨e,he⟩ := pencilDetect hr hL (aux _ _ h₀) (aux _ _ h₁) r
  exact ⟨e,by rw [mul_pow,mul_comm, mul_smul]; exact L.smul_mem _ he⟩

/-- Compare a patched representative with the given class on its
intersection with one pencil open. The extra power allows torsion. -/
lemma pencilCompare {R W : Type} [CommRing R] [AddCommGroup W] [Module R W]
    (N : Submodule R W) (u v : R) {n m l k : ℕ} {x y a b : W}
    (hn : u^n • y - v^m • x ∈ N)
    (hx : chartFraction N u n x = chartFraction N u k a)
    (ha : ∃ e : ℕ, (u*v)^e • (v^l • a - u^k • b) ∈ N) :
    ∃ e : ℕ, (u*v)^e • (v^l • y - v^m • b) ∈ N := by
  obtain ⟨c,hc⟩ := (sameChart ..).mp hx
  obtain ⟨d,hd⟩ := ha
  refine ⟨c+d+n+k,?_⟩
  convert N.add_mem (N.add_mem (N.smul_mem (u^k*v^l*(u*v)^(c+d)*v^(n+k)) hn)
    (N.smul_mem (v^m*v^l*v^c*(u*v)^d*v^(n+k)) hc))
    (N.smul_mem (v^m*u^n*(u*v)^c*v^(n+k)) hd) using 1
  simp only [mul_pow,pow_add]
  module

/-- Vanishing on both pencil intersections detects equality on a chart,
with independent powers allowed in the two overlap tests. -/
lemma pencilSame [Fact p.Prime] [Algebra (ZMod p) K] (hr : Reduction M p)
    (hN : ∀ f ∈ ideal M K ^ j, ∀ v : Vector5 K, f • v ∈ N)
    {r : Fin 4} {m l : ℕ} {y b : Vector5 K}
    (h₀ : ∃ e : ℕ, ((X 0*X r)^e : Ambient K) •
      ((X r^l : Ambient K) • y - (X r^m : Ambient K) • b) ∈ N)
    (h₁ : ∃ e : ℕ, ((X 1*X r)^e : Ambient K) •
      ((X r^l : Ambient K) • y - (X r^m : Ambient K) • b) ∈ N) :
    chartFraction N (X r) m y = chartFraction N (X r) l b := by
  obtain ⟨c,hc⟩ := h₀
  obtain ⟨d,hd⟩ := h₁
  let v := (X r^l : Ambient K) • y - (X r^m : Ambient K) • b
  have aux (i : Fin 4) (a n : ℕ) (ha : a ≤ n) (h : ((X i*X r)^a : Ambient K) • v ∈ N) :
      (X i^n : Ambient K) • (X r^n : Ambient K) • v ∈ N := by
    rw [← mul_smul,← mul_pow,← Nat.sub_add_cancel ha,pow_add,mul_smul]
    exact N.smul_mem _ h
  obtain ⟨s,hs⟩ := pencilDetect hr hN (aux 0 c (c+d) (by omega) hc) (aux 1 d (c+d) (by omega) hd) r
  exact (sameChart ..).mpr ⟨s+(c+d),by rw [pow_add,mul_smul]; exact hs⟩

/-- The two-chart difference problem for the kernel of a restriction.
The numerator has weight d₀+2n−q in denominator (xy)ⁿ. A correction
can increase both denominators before splitting the difference. -/
def pencilDifference (p d₀ q : ℕ) (L : Submodule (Ambient K) (Vector5 K))
    (S : Set (Vector5 K)) : Prop :=
  ∀ n : ℕ, q ≤ n → ∀ x ∈ S, weight p K (d₀+(n+n)-q) x →
    ∃ b : ℕ, ∃ a ∈ S, ∃ c ∈ S, weight p K (d₀+(b+n)-q) a ∧
      weight p K (d₀+(b+n)-q) c ∧
      ((X 0*X 1)^b : Ambient K) • x -
        ((X 1^(b+n) : Ambient K) • a - (X 0^(b+n) : Ambient K) • c) ∈ L

/-- Padding a local representative preserves its localized quotient class. -/
lemma padChart (N : Submodule (Ambient K) (Vector5 K)) (r : Fin 4) (n b : ℕ) (x : Vector5 K) :
    chartFraction N (X r) (b+n) ((X r^b : Ambient K) • x) = chartFraction N (X r) n x := by
  apply (sameChart ..).mpr
  refine ⟨0,?_⟩
  rw [pow_add,mul_comm (X r^b),mul_smul,sub_self,smul_zero]
  exact N.zero_mem

/-- Lifting two given representatives and splitting the overlap error
suffices for lifting a compatible family on the four charts. -/
lemma pencilLift [Fact p.Prime] [Algebra (ZMod p) K] (hr : Reduction M p)
    (hL : ∀ f ∈ ideal M K ^ j, ∀ v : Vector5 K, f • v ∈ L)
    (hle : L ≤ N)
    (hd : pencilDifference p d₀ q L (↑(H ⊓ N) : Set (Vector5 K)))
    (n : Fin 4 → ℕ) (x : Fin 4 → Vector5 K)
    (ha : ∀ r s, ∃ e : ℕ, ((X r*X s)^e : Ambient K) •
      ((X s^n s : Ambient K) • x r - (X r^n r : Ambient K) • x s) ∈ N)
    (hlocal : ∀ r, ∃ m : ℕ, ∃ y ∈ H, q ≤ m ∧ weight p K (d₀+m-q) y ∧
      chartFraction N (X r) m y = chartFraction N (X r) (n r) (x r)) :
    compatibleClasses L X (fun r m y => (q ≤ m ∧ y ∈ H ∧ weight p K (d₀+m-q) y) ∧
      chartFraction N (X r) m y = chartFraction N (X r) (n r) (x r)) := by
  obtain ⟨i,v,hv,hi,hv',ev⟩ := hlocal 0
  obtain ⟨k,w,hw,hk,hw',ew⟩ := hlocal 1
  have he := fractionRestriction N (X 1) (X 0) ew
  rw [mul_comm (X 1)] at he
  have h := (fractionRestriction N (X 0) (X 1) ev).trans
    (((overlapFraction ..).mpr (ha 0 1)).trans he.symm)
  obtain ⟨s,hs⟩ := (overlapFraction ..).mp h
  let l := s+k+i
  let V := (X 0^(s+k) : Ambient K) • v
  let W := (X 1^(s+i) : Ambient K) • w
  have hV : V ∈ H := H.smul_mem _ hv
  have hW : W ∈ H := H.smul_mem _ hw
  have dV : weight p K (d₀+l-q) V := weight_pad hv' hi _ _
  have dW : weight p K (d₀+l-q) W := by
    rw [show l = s+i+k by unfold l; omega]
    exact weight_pad hw' hk _ _
  have hl : q ≤ l := by unfold l; omega
  let z := (X 1^l : Ambient K) • V - (X 0^l : Ambient K) • W
  have hz : z ∈ N := by
    convert N.smul_mem (X 0^k * X 1^i) hs using 1
    unfold z V W l
    simp only [mul_pow,pow_add]
    module
  have hz' : z ∈ H := H.sub_mem (H.smul_mem _ hV) (H.smul_mem _ hW)
  have dz : weight p K (d₀+(l+l)-q) z :=
    (weight_add_sub (weight_pad dV hl 1 l) (weight_pad dW hl 0 l)).2
  obtain ⟨b,a,⟨haH,haN⟩,c,⟨hcH,hcN⟩,da,dc,he⟩ := hd l hl z ⟨hz',hz⟩ dz
  let V' := (X 0^b : Ambient K) • V - a
  let W' := (X 1^b : Ambient K) • W - c
  have he' : (X 1^(b+l) : Ambient K) • V' - (X 0^(b+l) : Ambient K) • W' ∈ L := by
    convert he using 1
    unfold V' W' z
    simp only [pow_add,mul_pow]
    module
  have aux (r : Fin 4) (u f : Vector5 K) (hf : f ∈ N) :
      chartFraction N (X r) (b+l) ((X r^b : Ambient K) • u - f) = chartFraction N (X r) l u := by
    refine Eq.trans ?_ (padChart N r l b u)
    apply (sameChart ..).mpr
    refine ⟨0,?_⟩
    rw [pow_zero,one_smul,smul_sub,sub_right_comm,sub_self,zero_sub]
    exact N.neg_mem (N.smul_mem _ hf)
  have ev' : chartFraction N (X 0) (b+l) V' = chartFraction N (X 0) (n 0) (x 0) :=
    (aux 0 V a haN).trans ((padChart N 0 i (s+k) v).trans ev)
  have ew' : chartFraction N (X 1) (b+l) W' = chartFraction N (X 1) (n 1) (x 1) := by
    refine (aux 1 W c hcN).trans ?_
    rw [show l = s+i+k by unfold l; omega]
    exact (padChart N 1 k (s+i) w).trans ew
  obtain ⟨m,y,hy,hey⟩ := gluePencil hr hL (show q ≤ b+l by omega)
    (H.sub_mem (H.smul_mem _ hV) haH) (H.sub_mem (H.smul_mem _ hW) hcH)
    (weight_add_sub (weight_pad dV hl 0 b) da).2 (weight_add_sub (weight_pad dW hl 1 b) dc).2 he'
  apply (compatibleIff ..).mpr
  refine ⟨m,y,fun r => ⟨⟨(hy r).1,(hy r).2.1,(hy r).2.2.1⟩,?_⟩,hey⟩
  exact pencilSame hr (fun f hf v => hle (hL f hf v))
    (pencilCompare N _ _ (hle (hy r).2.2.2.1) ev' (ha 0 r))
    (pencilCompare N _ _ (hle (hy r).2.2.2.2) ew' (ha 1 r))


end PencilLifting

end Charts

/-- The local classes for E′(−q) lie in the kernel of the localized
radial map. Extra chart conditions can prescribe or restrict a value. -/
def sectionClasses (M : Model) (p j : ℕ)
    (P : Fin 4 → ℕ → Vector5 (ZMod p) → Prop) : Prop :=
  compatibleClasses (relations M p (ZMod p) j) X fun r n x =>
    (p/20 ≤ n ∧ weight p (ZMod p) (n-p/20) x) ∧
    chartFraction (ideal M (ZMod p)^j) (X r) n (radial p (ZMod p) x) =
      chartFraction (ideal M (ZMod p)^j) (X r) 0 0 ∧ P r n x

/-- Both directions preserve any specified condition on the chosen lifts. -/
lemma sectionClassesIff (M : Model) (p j : ℕ)
    (P : Fin 4 → ℕ → Vector5 (ZMod p) → Prop) :
    sectionClasses M p j P ↔ ∃ σ : Section M p j, ∀ r, P r (σ.n r) (σ.x r) := by
  rw [sectionClasses,compatibleIff]
  constructor
  · rintro ⟨n,x,h,ha⟩
    exact ⟨⟨n,x,fun r => (h r).1,fun r => (fractionZero ..).mp (h r).2.1,ha⟩,
      fun r => (h r).2.2⟩
  · rintro ⟨σ,h⟩
    exact ⟨σ.n,σ.x,fun r =>
      ⟨σ.degree r,(fractionZero ..).mpr (σ.kernel r),h r⟩,σ.agreement⟩

/-- Restriction from the next layer is equality in the localized
quotient on each chart, with the original denominators. -/
lemma liftingClassesIff {j : ℕ} (σ : Section M p j) :
    sectionClasses M p (j+1) (fun r n x =>
      chartFraction (relations M p (ZMod p) j) (X r) n x =
      chartFraction (relations M p (ZMod p) j) (X r) (σ.n r) (σ.x r)) ↔
      ∃ τ : Section M p (j+1), τ.lifts σ := by
  rw [sectionClassesIff]
  simp only [Section.lifts,sameChart]

section SectionDescent

variable {k K : Type} [Field k] [Field K]

/-- The coefficient operations used on homogeneous fractions. We only
need linearity with respect to the chart variables, since a coefficient
projection need not be multiplicative. -/
structure Transfers (M : Model) (p : ℕ) (τ : Ambient k →+ Ambient K) : Prop where
  homogeneous : ∀ {f : Ambient k} {n}, f.IsHomogeneous n → (τ f).IsHomogeneous n
  mulX : ∀ (r : Fin 4) (n : ℕ) (f : Ambient k), τ (X r ^ n * f) = X r ^ n * τ f
  layer : ∀ {j f}, f ∈ ideal M k ^ j → τ f ∈ ideal M K ^ j
  rel : ∀ {j x}, x ∈ relations M p k j → τ ∘ x ∈ relations M p K j

/-- Each coefficient operation preserves the weights of the five slots. -/
lemma Transfers.weight {τ : Ambient k →+ Ambient K} (h : Transfers M p τ) {n : ℕ}
    {x : Vector5 k} (hx : weight p k n x) : weight p K n (τ ∘ x) := by
  refine ⟨h.homogeneous hx.1,fun i => ?_⟩
  rcases hx.2 i with he | ⟨hn,hd⟩
  · exact Or.inl (by simp [he])
  exact Or.inr ⟨hn,h.homogeneous hd⟩

/-- Both extension and coefficient projection preserve equalities of
localized classes, with the same exponent killing the difference. -/
lemma Transfers.same {τ : Ambient k →+ Ambient K} (h : Transfers M p τ)
    {j n m : ℕ} {r : Fin 4} {x y : Vector5 k}
    (he : chartFraction (relations M p k j) (X r) n x =
      chartFraction (relations M p k j) (X r) m y) :
    chartFraction (relations M p K j) (X r) n (τ ∘ x) =
      chartFraction (relations M p K j) (X r) m (τ ∘ y) := by
  obtain ⟨e,he⟩ := (sameChart ..).mp he
  apply (sameChart ..).mpr
  refine ⟨e,?_⟩
  convert h.rel he using 1
  ext i : 1
  simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h.mulX,map_sub]

/-- Transfer a glued family of local classes while retaining any
compatible prescription and the original numerator degrees. -/
lemma Transfers.classes {τ : Ambient k →+ Ambient K} (h : Transfers M p τ)
    {N : Submodule (Ambient k) (Vector5 k)} {N' : Submodule (Ambient K) (Vector5 K)}
    {P : Fin 4 → ℕ → Vector5 k → Prop} {Q : Fin 4 → ℕ → Vector5 K → Prop}
    (hN : ∀ x ∈ N, τ ∘ x ∈ N') (hP : ∀ r n x, P r n x → Q r n (τ ∘ x))
    (hc : compatibleClasses N X P) : compatibleClasses N' X Q := by
  obtain ⟨n,x,hx,he⟩ := (compatibleIff ..).mp hc
  apply (compatibleIff ..).mpr
  refine ⟨n,fun r => τ ∘ x r,fun r => hP r _ _ (hx r),fun r s => ?_⟩
  obtain ⟨e,he⟩ := he r s
  refine ⟨e,?_⟩
  convert hN _ he using 1
  ext i : 1
  simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_pow,
    mul_assoc,h.mulX,map_sub]

variable [Algebra k K]

/-- Coefficient extension sends the entire Witt vector to the same
vector in the extended ring, including its carry. -/
lemma mapWittVector (p : ℕ) (f : IntegralForm) (i) :
    MvPolynomial.map (algebraMap k K) (vector p k f i) = vector p K f i := by
  cases i <;> simp only [vector,reduce,map_pow,MvPolynomial.map_map,
    Subsingleton.elim ((algebraMap k K).comp (Int.castRingHom k)) (Int.castRingHom K)]

/-- Extension of coefficients acts on all ordinary layers and their
conormal quotients. -/
lemma extensionTransfers (M : Model) (p : ℕ) :
    Transfers M p (MvPolynomial.map (σ := Fin 4) (algebraMap k K)).toAddMonoidHom := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap k K)
  have layer {j f} (hf : f ∈ ideal M k ^ j) : ι f ∈ ideal M K ^ j := by
    rw [← fibreIdeal (k := k)]
    exact Ideal.mem_map_of_mem _ hf
  refine ⟨fun hf => hf.map _,by intros; simp,fun hf => layer hf,?_⟩
  intro j x hx
  change ι ∘ x ∈ relations M p K j
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with hx | ⟨f,hf,rfl⟩
    · exact Or.inl fun i => layer (hx i)
    · exact Or.inr ⟨f,hf,funext fun i => (mapWittVector p f i).symm⟩
  | zero =>
    rw [show ι ∘ (0 : Vector5 k) = 0 by funext i; exact map_zero _]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show ι ∘ (x+y) = ι ∘ x + ι ∘ y by funext i; exact map_add _ _ _]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [show ι ∘ (a • x) = ι a • (ι ∘ x) by funext i; exact map_mul _ _ _]
    exact Submodule.smul_mem _ _ hx

/-- Projection along any linear functional descends conormal
expressions. In the span induction the multiplier is projected only
after collecting the entire coefficient of each integral vector. -/
lemma projectionTransfers (M : Model) (p : ℕ) (L : K →ₗ[k] k) :
    Transfers M p (fibrePart L) := by
  have layer {j f} (hf : f ∈ ideal M K ^ j) : fibrePart L f ∈ ideal M k ^ j := by
    rw [← fibreIdeal (k := k),fibrePart_mem_iff] at hf
    exact hf L
  refine ⟨fun hf => fibrePart_degree _ hf,?_,fun hf => layer hf,?_⟩
  · intro r n f
    rw [← map_X (algebraMap k K) r,← map_pow,fibrePart_mul]
  intro j x hx
  suffices ∀ a : Ambient K, fibrePart L ∘ (a • x) ∈ relations M p k j by
    simpa only [one_smul] using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro a
    rcases hx with hx | ⟨f,hf,rfl⟩
    · exact Submodule.subset_span (Or.inl fun i => layer (Ideal.mul_mem_left _ a (hx i)))
    have he : fibrePart L ∘ (a • vector p K f) = fibrePart L a • vector p k f := by
      funext i
      change fibrePart L (a * vector p K f i) = fibrePart L a * vector p k f i
      rw [← mapWittVector (k := k),mul_comm,fibrePart_mul,mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f,hf,rfl⟩))
  | zero =>
    intro a
    rw [smul_zero,show fibrePart L ∘ (0 : Vector5 K) = 0 by funext i; exact map_zero _]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro a
    rw [smul_add,show fibrePart L ∘ (a • x + a • y) =
      fibrePart L ∘ (a • x) + fibrePart L ∘ (a • y) by funext i; exact map_add _ _ _]
    exact Submodule.add_mem _ (hx _) (hy _)
  | smul a x _ hx =>
    intro b
    rw [← mul_smul]
    exact hx _

/-- Compatible homogeneous fractions for the same radial and
conormal presentation over any field. -/
def sectionsOver (M : Model) (p j : ℕ) (k : Type) [Field k]
    (P : Fin 4 → ℕ → Vector5 k → Prop) : Prop :=
  compatibleClasses (relations M p k j) X fun r n x =>
    (p/20 ≤ n ∧ weight p k (n-p/20) x) ∧
    chartFraction (ideal M k^j) (X r) n (radial p k x) =
      chartFraction (ideal M k^j) (X r) 0 0 ∧ P r n x

omit [Algebra k K] in
/-- Transfer the radial constraint together with agreement on overlaps. -/
lemma Transfers.sections {τ : Ambient k →+ Ambient K} (h : Transfers M p τ)
    {j : ℕ} {P : Fin 4 → ℕ → Vector5 k → Prop} {Q : Fin 4 → ℕ → Vector5 K → Prop}
    (hP : ∀ r n x, P r n x → Q r n (τ ∘ x)) (hc : sectionsOver M p j k P) :
    sectionsOver M p j K Q := by
  refine h.classes (fun _ hx => h.rel hx) ?_ hc
  rintro r n x ⟨⟨hn,hw⟩,hx,hx'⟩
  refine ⟨⟨hn,h.weight hw⟩,?_,hP r n x hx'⟩
  obtain ⟨e,he⟩ := (fractionZero ..).mp hx
  apply (fractionZero ..).mpr
  refine ⟨e,?_⟩
  have hm := h.layer he
  simpa only [radial,smul_eq_mul,h.mulX,map_sum,Function.comp_apply] using hm

/-- The specified first and second coordinates, with coefficients
extended to the geometric fibre. -/
def pairOver (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K]
    (x : Vector5 K) : K :=
  let u := fun i => (M.X i : K)
  eval u (x none) + ∑ i, eval u (x (some i)) * algebraMap (ZMod p) K (point M p (.inl (i,1)))

/-- A retraction of the coefficient extension fixes every original
polynomial, including the numerators of a prescribed section. -/
lemma fibrePart_left {J : Type} (L : K →ₗ[k] k) (hL : L.comp (Algebra.linearMap k K) = LinearMap.id)
    (f : MvPolynomial J k) :
    fibrePart L (MvPolynomial.map (algebraMap k K) f) = f := by
  ext i
  change L ((MvPolynomial.map _ f).coeff i) = _
  rw [coeff_map]
  exact DFunLike.congr_fun hL _

/-- Coefficient projection commutes with evaluation at a base-field
point. -/
lemma fibrePart_eval (L : K →ₗ[k] k) (u : Fin 4 → k) (f : Ambient K) :
    eval u (fibrePart L f) = L (eval (fun i => algebraMap k K (u i)) f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hc : fibrePart L (C c : Ambient K) = C (L c) := by
      ext m
      change L ((C c).coeff m) = _
      simp only [coeff_C]
      split <;> simp
    rw [hc,eval_C,eval_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [mul_comm,← map_X (algebraMap k K) i,fibrePart_mul,map_mul,eval_X,hf,
      map_X,map_mul,eval_X,← Algebra.smul_def,map_smul,smul_eq_mul]

variable [Fact p.Prime] [Algebra (ZMod p) K]

/-- The pairing on the prescribed lift commutes with both directions
of scalar change. -/
lemma pairOver_transfer (L : K →ₗ[ZMod p] ZMod p) :
    (∀ x : Vector5 (ZMod p), pairOver M p K (MvPolynomial.map (algebraMap (ZMod p) K) ∘ x) =
      algebraMap (ZMod p) K (liftPair M p x)) ∧
    (∀ x : Vector5 K, liftPair M p (fibrePart L ∘ x) = L (pairOver M p K x)) := by
  let u := fun i => (M.X i : ZMod p)
  let ι := algebraMap (ZMod p) K
  have e : (fun i => ι (u i)) = fun i => (M.X i : K) := funext fun i => map_intCast _ _
  constructor
  · intro x
    have he (f : Ambient (ZMod p)) :
        eval (fun i => (M.X i : K)) (MvPolynomial.map ι f) = ι (eval u f) := by
      rw [← e,eval_map,eval₂_comp]
      rfl
    simp only [pairOver,liftPair,Function.comp_apply,map_add,map_sum,map_mul]
    rw [he]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [he]
  intro x
  have he (f : Ambient K) : eval u (fibrePart L f) = L (eval (fun i => (M.X i : K)) f) := by
    rw [fibrePart_eval,← e]
  change eval u (fibrePart L (x none)) + ∑ i, eval u (fibrePart L (x (some i))) *
    point M p (.inl (i,1)) = _
  rw [he,pairOver,map_add,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [he,mul_comm,mul_comm _ (algebraMap (ZMod p) K _),← Algebra.smul_def,map_smul,smul_eq_mul]

/-- §4, p. 18. Existence with pairing one descends from the
geometric fibre. The chart-zero numerator has its denominator factor. -/
lemma prescribeOver_iff (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] :
    sectionClasses M p 1 (fun r n x => r = 0 → liftPair M p x =
        (M.X 0 : ZMod p)^n * liftPair M p (constantVector (ZMod p))) ↔
      sectionsOver M p 1 K (fun r n x => r = 0 → pairOver M p K x = (M.X 0 : K)^n) := by
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  have hc : liftPair M p (constantVector (ZMod p)) = 1 := by simp [liftPair,constantVector]
  rw [hc]
  constructor
  · apply (extensionTransfers (k := ZMod p) (K := K) M p).sections
    intro r n x hx h
    change pairOver M p K (MvPolynomial.map (algebraMap (ZMod p) K) ∘ x) = _
    rw [(pairOver_transfer (M := M) L).1 x,hx h,mul_one,map_pow,map_intCast]
  apply (projectionTransfers M p L).sections
  intro r n x hx h
  rw [(pairOver_transfer (M := M) L).2 x,hx h,mul_one]
  simpa only [LinearMap.comp_apply,Algebra.linearMap_apply,map_pow,map_intCast,LinearMap.id_apply]
    using DFunLike.congr_fun hL ((M.X 0 : ZMod p)^n)

/-- §4, p. 18. Solvability of the restriction problem for each
given section is invariant under field extension. -/
lemma liftOver_iff {j : ℕ} (σ : Section M p j) (K : Type) [Field K] [Algebra (ZMod p) K] :
    sectionClasses M p (j+1) (fun r n x =>
        chartFraction (relations M p (ZMod p) j) (X r) n x =
        chartFraction (relations M p (ZMod p) j) (X r) (σ.n r) (σ.x r)) ↔
      sectionsOver M p (j+1) K (fun r n x =>
        chartFraction (relations M p K j) (X r) n x =
        chartFraction (relations M p K j) (X r) (σ.n r)
          (MvPolynomial.map (algebraMap (ZMod p) K) ∘ σ.x r)) := by
  constructor
  · exact (extensionTransfers (k := ZMod p) (K := K) M p).sections
      fun _ _ _ he => (extensionTransfers (k := ZMod p) (K := K) M p).same he
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  apply (projectionTransfers M p L).sections
  intro r n x he
  have ht := (projectionTransfers M p L).same he
  have e : fibrePart L ∘ (MvPolynomial.map (algebraMap (ZMod p) K) ∘ σ.x r) = σ.x r :=
    funext fun i => fibrePart_left L hL _
  rwa [e] at ht

section Gluing

variable {F : Type} [Field F] {j l : ℕ}

/-- Equalizer on the four principal opens of the weighted radial
presentation. Each component is a class in a localized quotient. -/
def Glued (M : Model) (p j : ℕ) (F : Type) [Field F] :=
  {z : ∀ r : Fin 4, LocalizedModule (Submonoid.powers (X r : Ambient F))
      (Vector5 F ⧸ relations M p F j) //
    (∀ r, ∃ n x, (p/20 ≤ n ∧ weight p F (n-p/20) x) ∧
      chartFraction (ideal M F^j) (X r) n (radial p F x) =
        chartFraction (ideal M F^j) (X r) 0 0 ∧
      chartFraction (relations M p F j) (X r) n x = z r) ∧
    ∀ r s n m x y, chartFraction (relations M p F j) (X r) n x = z r →
      chartFraction (relations M p F j) (X s) m y = z s →
      chartFraction (relations M p F j) (X r * X s) n ((X s : Ambient F)^n • x) =
        chartFraction (relations M p F j) (X r * X s) m ((X r : Ambient F)^m • y)}

/-- Assemble the compatible fractions into an element of the equalizer. -/
def glueFractions (n : Fin 4 → ℕ) (x : Fin 4 → Vector5 F)
    (hd : ∀ r, p/20 ≤ n r ∧ weight p F (n r-p/20) (x r))
    (hk : ∀ r, ∃ e : ℕ, X r ^ e * radial p F (x r) ∈ ideal M F ^ j)
    (ha : ∀ r s, ∃ e : ℕ, ((X r * X s)^e : Ambient F) •
      ((X s ^ n s : Ambient F) • x r - (X r ^ n r : Ambient F) • x s) ∈ relations M p F j) :
    Glued M p j F := by
  refine ⟨fun r => chartFraction _ (X r) (n r) (x r),
    fun r => ⟨_,_,hd r,(fractionZero ..).mpr (hk r),rfl⟩,?_⟩
  intro r s i l a b h₁ h₂
  have he := fractionRestriction _ (X s) (X r) h₂
  rw [mul_comm (X s)] at he
  exact (fractionRestriction _ (X r) (X s) h₁).trans
    (((overlapFraction ..).mpr (ha r s)).trans he.symm)

/-- The map from tuples records the four localized classes. -/
def Section.family (σ : Section M p j) : Glued M p j (ZMod p) :=
  glueFractions σ.n σ.x σ.degree σ.kernel σ.agreement

/-- §4, pp. 18–19. Quotienting tuples by equality on all charts
identifies them bijectively with the equalizer of localized classes. -/
def sectionFamilyEquiv (M : Model) (p j : ℕ) [Fact p.Prime] :
    Quotient (Setoid.ker (Section.family (M := M) (p := p) (j := j))) ≃
      Glued M p j (ZMod p) := by
  refine Equiv.ofBijective (Quotient.lift Section.family fun _ _ h => h) ⟨?_,?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact fun h => Quotient.sound h
  intro z
  choose n x hd hk he using z.property.1
  let σ : Section M p j := ⟨n,x,hd,fun r => (fractionZero ..).mp (hk r),
    fun r s => (overlapFraction ..).mp (z.property.2 r s _ _ _ _ (he r) (he s))⟩
  exact ⟨⟦σ⟧,Subtype.ext (funext he)⟩

/-- Restriction is induced by the identity on coefficients. -/
lemma relations_antitone (M : Model) (p : ℕ) (F : Type) [Field F] (h : j ≤ l) :
    relations M p F l ≤ relations M p F j := by
  apply Submodule.span_mono
  rintro x (hx | hx)
  · exact Or.inl fun i => Ideal.pow_le_pow_right h (hx i)
  exact Or.inr hx

/-- The quotient map on principal localizations sends each compatible
family to its restriction, with unchanged denominators and numerators. -/
def Glued.restrict (z : Glued M p l F) (h : j ≤ l) : Glued M p j F := by
  let q := (relations M p F l).mapQ (relations M p F j) LinearMap.id
    (fun _ hx => relations_antitone M p F h hx)
  let f (r : Fin 4) := LocalizedModule.map (Submonoid.powers (X r : Ambient F)) q
  have he (r n x) : f r (chartFraction (relations M p F l) (X r) n x) =
      chartFraction (relations M p F j) (X r) n x := by
    simp only [f,chartFraction,LocalizedModule.map_mk,q,Submodule.mkQ_apply,
      Submodule.mapQ_apply,LinearMap.id_apply]
  choose n x hd hk hx using z.property.1
  have hk' (r) : ∃ e : ℕ, X r^e * radial p F (x r) ∈ ideal M F ^ j := by
    obtain ⟨e,he⟩ := (fractionZero ..).mp (hk r)
    exact ⟨e,Ideal.pow_le_pow_right h he⟩
  have ha (r s) : ∃ e : ℕ, ((X r * X s)^e : Ambient F) •
      ((X s ^ n s : Ambient F) • x r - (X r ^ n r : Ambient F) • x s) ∈ relations M p F j := by
    obtain ⟨e,he⟩ := (overlapFraction ..).mp (z.property.2 r s _ _ _ _ (hx r) (hx s))
    exact ⟨e,relations_antitone M p F h he⟩
  refine ⟨fun r => f r (z.val r),?_⟩
  have eq : (fun r => f r (z.val r)) = (glueFractions n x hd hk' ha).val := by
    funext r
    rw [← hx r,he]
    rfl
  rw [eq]
  exact (glueFractions n x hd hk' ha).property

omit [Fact p.Prime] in
/-- On each homogeneous fraction restriction just changes the
submodule in the quotient. -/
lemma Glued.restrict_apply (z : Glued M p l F) (h : j ≤ l) (r n x)
    (he : chartFraction (relations M p F l) (X r) n x = z.val r) :
    chartFraction (relations M p F j) (X r) n x = (z.restrict h).val r := by
  simp only [Glued.restrict,← he,chartFraction,LocalizedModule.map_mk,
    Submodule.mkQ_apply,Submodule.mapQ_apply,LinearMap.id_apply]

/-- The given lift test is exactly equality under restriction. -/
lemma restrictFamily_iff (τ : Section M p (j+1)) (σ : Section M p j) :
    τ.family.restrict (Nat.le_succ j) = σ.family ↔ τ.lifts σ := by
  have he (r) := τ.family.restrict_apply (Nat.le_succ j) r (τ.n r) (τ.x r) rfl
  constructor
  · intro h r
    exact (sameChart ..).mp ((he r).trans (congrArg (fun z => z.val r) h))
  intro h
  exact Subtype.ext (funext fun r => (he r).symm.trans ((sameChart ..).mpr (h r)))

omit [Fact p.Prime] in
/-- A geometric family on the preceding layer lifts precisely when
its representative equations are solvable on the next layer. -/
lemma gluedLift_iff (z : Glued M p j F) :
    (∃ w : Glued M p (j+1) F, w.restrict (Nat.le_succ j) = z) ↔
      sectionsOver M p (j+1) F (fun r n x =>
        chartFraction (relations M p F j) (X r) n x = z.val r) := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨w.val,?_,w.property.2⟩
    intro r
    obtain ⟨n,x,hd,hk,he⟩ := w.property.1 r
    exact ⟨n,x,⟨hd,hk,w.restrict_apply _ r n x he⟩,he⟩
  rintro ⟨w,hw,ha⟩
  choose n x h he using hw
  let y : Glued M p (j+1) F :=
    ⟨w,fun r => ⟨_,_,(h r).1,(h r).2.1,he r⟩,ha⟩
  exact ⟨y,Subtype.ext (funext fun r =>
    (y.restrict_apply _ r _ _ (he r)).symm.trans (h r).2.2)⟩

/-- The pairing kills the geometric relations because it does so
after every coefficient projection. -/
lemma pairOver_zero (hm : M.Valid d a) (hj : 1 ≤ j)
    {x : Vector5 K} (hx : x ∈ relations M p K j) : pairOver M p K x = 0 := by
  apply (Module.Free.chooseBasis (ZMod p) K).eval_injective
  rw [map_zero]
  apply LinearMap.ext
  intro L
  change L (pairOver M p K x) = 0
  rw [← (pairOver_transfer L).2]
  exact liftPairZero hm hj ((projectionTransfers M p L).rel hx)

/-- Evaluation of the normalized chart-zero fraction is independent
of the choice of numerator and denominator. -/
lemma normalizedPair (hm : M.Valid d a) (hr : Reduction M p) (hj : 1 ≤ j)
    {n m : ℕ} {x y : Vector5 K}
    (he : chartFraction (relations M p K j) (X 0) n x =
      chartFraction (relations M p K j) (X 0) m y) :
    pairOver M p K x / (M.X 0 : K)^n = pairOver M p K y / (M.X 0 : K)^m := by
  have hu : (M.X 0 : ZMod p) ≠ 0 := by
    have h := hr.target
    rw [lambda,map_mul] at h
    simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
  have hu' : (M.X 0 : K) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap (ZMod p) K)).mpr hu
  have hsm (f : Ambient K) (x : Vector5 K) :
      pairOver M p K (f • x) = eval (fun i => (M.X i : K)) f * pairOver M p K x := by
    simp only [pairOver,Pi.smul_apply,smul_eq_mul,map_mul,mul_add,Finset.mul_sum,mul_assoc]
  have hs (x y : Vector5 K) :
      pairOver M p K (x-y) = pairOver M p K x - pairOver M p K y := by
    simp only [pairOver,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]
    abel
  obtain ⟨e,he⟩ := (sameChart ..).mp he
  have hz := pairOver_zero hm hj he
  simp only [hsm,hs,map_pow,eval_X] at hz
  rw [div_eq_div_iff (pow_ne_zero _ hu') (pow_ne_zero _ hu'),mul_comm,mul_comm (pairOver M p K y)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hu'))


/-- The evaluation condition is on the class itself, with value one
after division by the chart denominator. -/
lemma gluedPrescription_iff (hm : M.Valid d a) (hr : Reduction M p) (K : Type)
    [Field K] [Algebra (ZMod p) K] :
    sectionsOver M p 1 K (fun r n x => r = 0 → pairOver M p K x = (M.X 0 : K)^n) ↔
      ∃ z : Glued M p 1 K, ∀ n x,
        chartFraction (relations M p K 1) (X 0) n x = z.val 0 →
        pairOver M p K x / (M.X 0 : K)^n = 1 := by
  have hu : (M.X 0 : ZMod p) ≠ 0 := by
    have h := hr.target
    rw [lambda,map_mul] at h
    simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
  have hu' : (M.X 0 : K) ≠ 0 := by
    simpa using (map_ne_zero (algebraMap (ZMod p) K)).mpr hu
  constructor
  · rintro ⟨w,hw,ha⟩
    choose n x h he using hw
    refine ⟨⟨w,fun r => ⟨_,_,(h r).1,(h r).2.1,he r⟩,ha⟩,?_⟩
    intro m y hy
    rw [normalizedPair hm hr le_rfl (hy.trans (he 0).symm),(h 0).2.2 rfl,
      div_self (pow_ne_zero _ hu')]
  rintro ⟨z,hz⟩
  refine ⟨z.val,?_,z.property.2⟩
  intro r
  obtain ⟨n,x,hd,hk,he⟩ := z.property.1 r
  refine ⟨n,x,⟨hd,hk,?_⟩,he⟩
  rintro rfl
  exact (div_eq_one_iff_eq (pow_ne_zero _ hu')).mp (hz n x he)

/-- Surjectivity for the geometric equalizer suffices for lifting
every original section. Keep its given denominators in the comparison. -/
lemma liftFromGlued (σ : Section M p j)
    (h : Function.Surjective (fun w : Glued M p (j+1) K => w.restrict (Nat.le_succ j))) :
    sectionsOver M p (j+1) K (fun r n x =>
        chartFraction (relations M p K j) (X r) n x =
        chartFraction (relations M p K j) (X r) (σ.n r)
          (MvPolynomial.map (algebraMap (ZMod p) K) ∘ σ.x r)) := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have hs : sectionsOver M p j K (fun r n x =>
      chartFraction (relations M p K j) (X r) n x =
      chartFraction (relations M p K j) (X r) (σ.n r) (ι ∘ σ.x r)) := by
    let P := fun r n x => chartFraction (relations M p (ZMod p) j) (X r) n x =
      chartFraction (relations M p (ZMod p) j) (X r) (σ.n r) (σ.x r)
    have ht := extensionTransfers (k := ZMod p) (K := K) M p
    exact ht.sections (P := P) (fun _ _ _ he => ht.same he)
      ((sectionClassesIff M p j P).mpr ⟨σ,fun _ => rfl⟩)
  obtain ⟨w,hw,ha⟩ := hs
  choose n x hc he using hw
  let z : Glued M p j K := ⟨w,fun r => ⟨_,_,(hc r).1,(hc r).2.1,he r⟩,ha⟩
  have eq : z.val = fun r =>
      chartFraction (relations M p K j) (X r) (σ.n r) (ι ∘ σ.x r) :=
    funext fun r => (he r).symm.trans (hc r).2.2
  have hg := (gluedLift_iff z).mp (h z)
  rw [eq] at hg
  exact hg


omit [Fact p.Prime] in
/-- §4, (4.6). A graded quotient with the polynomial of a line
cannot have degree as small as that of a canonical image after
undoing the point, twist and conormal losses. -/
lemma canonicalImageExcluded (hm : M.Valid d a) (hs : SlopeBound M p F)
    (hmarg : Margin M p) (hj : j < p/200)
    (N : Submodule (Ambient F) (Vector5 F)) (hN : QuotientKernel M p F N)
    (e : ℤ) (he : ∀ᶠ t : ℕ in atTop, (quotientDimension M p F N t : ℤ) =
      (M.D : ℤ) * t + 1 - M.g + e) :
    (2 : ℤ) * (M.g-1 : ℤ) + 1 + (6*(↑(p/20) : ℤ) + 26*j) * (M.g-1 : ℤ) < e := by
  have h := ((gradedSlope_iff hm p F).mp hs N hN).2 1 (by decide) e
    (by simpa only [Nat.cast_one,one_mul] using he)
  have h' : ((2 * (M.g-1) + 1 + (6*(p/20)+26*j)*(M.g-1) : ℕ) : ℤ) <
      (((p-1)*(M.g-1) : ℕ) : ℤ) := by exact_mod_cast hmarg j hj
  have hg : 1 ≤ M.g := le_trans (by decide) hm.genus
  have hp : 1 ≤ p := by omega
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hg,Nat.cast_sub hp,Nat.cast_ofNat,
    Nat.cast_one,one_mul] at h' h
  exact h'.trans_le h


end Gluing

end SectionDescent

section SectionObstructions

variable {K : Type} [Field K] [Fact p.Prime] [Algebra (ZMod p) K] {j : ℕ}

/-- Evaluation of coefficient vectors is semilinear for evaluation
of the multiplier at the fixed integral representative. -/
lemma pairOver_smul (M : Model) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (f : Ambient K) (x : Vector5 K) :
    pairOver M p K (f • x) = eval (fun i => (M.X i : K)) f * pairOver M p K x := by
  simp only [pairOver,Pi.smul_apply,smul_eq_mul,map_mul,mul_add,Finset.mul_sum,mul_assoc]

/-- Evaluation preserves addition, before any localization. -/
lemma pairOver_add (M : Model) (x y : Vector5 K) :
    pairOver M p K (x+y) = pairOver M p K x + pairOver M p K y := by
  simp only [pairOver,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  abel

/-- The point kernel for prescribing the value of the pairing. -/
def pointKernel (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :
    Submodule (Ambient K) (Vector5 K) where
  carrier := {x | pairOver M p K x = 0}
  zero_mem' := by simp [pairOver]
  add_mem' := by
    intro x y hx hy
    change pairOver M p K x = 0 at hx
    change pairOver M p K y = 0 at hy
    exact (pairOver_add M x y).trans (by rw [hx,hy,zero_add])
  smul_mem' := by
    intro a x hx
    change pairOver M p K x = 0 at hx
    exact (pairOver_smul M p a x).trans (by rw [hx,mul_zero])

/-- Cross multiplication in the point quotient is exactly a scalar
equality. This remains true on charts missing the prescribed point. -/
lemma pointCross (M : Model) (f g : Ambient K) (x y : Vector5 K) :
    f • x - g • y ∈ pointKernel M p K ↔
      eval (fun i => (M.X i : K)) f * pairOver M p K x =
        eval (fun i => (M.X i : K)) g * pairOver M p K y := by
  change pairOver M p K (f • x - g • y) = 0 ↔ _
  rw [sub_eq_add_neg,← neg_smul,pairOver_add,pairOver_smul,pairOver_smul,
    map_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero]

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- All multiples by the ordinary layer ideal already vanish in the
relation quotient. -/
lemma layerKills (M : Model) (p j : ℕ) (f : Ambient K) (hf : f ∈ ideal M K ^ j)
    (x : Vector5 K) : f • x ∈ relations M p K j :=
  Submodule.subset_span (Or.inl fun _ => Ideal.mul_mem_right _ _ hf)

/-- §4.3, pp. 18–19. The constant vector gives the prescribed local
value in each trivialization. Correct the overlap inside the kernel of
the point pairing and recover the normalized value for all representatives. -/
lemma prescribeFromDifference (hm : M.Valid d a) (hr : Reduction M p)
    (hd : pencilDifference p 0 (p/20) (relations M p K 1)
      (↑(radialModule M p K 1 ⊓ pointKernel M p K) : Set (Vector5 K))) :
    ∃ z : Glued M p 1 K, ∀ n x, chartFraction (relations M p K 1) (X 0) n x = z.val 0 →
        pairOver M p K x / (M.X 0 : K)^n = 1 := by
  let q := p/20
  let v (r : Fin 4) : Vector5 K := (C ((M.X r : K)^q) : Ambient K) • constantVector K
  have hv (r) : v r ∈ radialModule M p K 1 :=
    (radialModule M p K 1).smul_mem _ (by
      change radial p K (constantVector K) ∈ ideal M K ^ 1
      simp [radial,constantVector])
  have hw (r) : weight p K (0+q-q) (v r) := by
    simp only [zero_add,Nat.sub_self]
    exact weight_smul_form (n := 0) (t := 0) ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
      (isHomogeneous_C ..)
  have he (r) : pairOver M p K (v r) = (M.X r : K)^q := by
    unfold v
    rw [pairOver_smul]
    simp [pairOver,constantVector]
  have ha (r s : Fin 4) : ∃ e : ℕ, ((X r*X s)^e : Ambient K) •
      ((X s^q : Ambient K) • v r - (X r^q : Ambient K) • v s) ∈ pointKernel M p K := by
    refine ⟨0,?_⟩
    rw [pow_zero,one_smul,pointCross,map_pow,map_pow,eval_X,eval_X,he,he,mul_comm]
  have hle : relations M p K 1 ≤ pointKernel M p K := fun _ hx => pairOver_zero hm le_rfl hx
  obtain ⟨m,y,hy,hag⟩ := (compatibleIff ..).mp (pencilLift hr (layerKills M p 1) hle hd
    (fun _ => q) v ha (fun r => ⟨q,v r,hv r,le_rfl,hw r,rfl⟩))
  apply (gluedPrescription_iff hm hr K).mp
  apply (compatibleIff ..).mpr
  refine ⟨m,y,fun r => ⟨⟨(hy r).1.1,by simpa only [zero_add] using (hy r).1.2.2⟩,
    (fractionZero ..).mpr ⟨0,by rw [pow_zero,one_smul]; exact (hy r).1.2.1⟩,?_⟩,hag⟩
  rintro rfl
  obtain ⟨e,he'⟩ := (sameChart ..).mp (hy 0).2
  have hu : (M.X 0 : ZMod p) ≠ 0 := by
    have h := hr.target
    rw [lambda,map_mul] at h
    simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
  have hu' : (M.X 0 : K) ≠ 0 := by simpa using (map_ne_zero (algebraMap (ZMod p) K)).mpr hu
  rw [smul_sub,← mul_smul,← mul_smul,pointCross,map_mul,map_mul,map_pow,map_pow,map_pow,
    eval_X,he,mul_assoc,mul_assoc] at he'
  apply mul_left_cancel₀ (pow_ne_zero q hu')
  exact (mul_left_cancel₀ (pow_ne_zero e hu') he').trans (mul_comm ..)

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- A representative in the old radial kernel lifts locally into the
exact radial kernel. Multiply by the pivot coordinate to power p, then
subtract the radial coefficient in that slot. -/
lemma radialLocalLift {r : Fin 4} {x : Vector5 K} {n : ℕ}
    (hn : p/20 ≤ n) (hw : weight p K (n-p/20) x)
    (hx : ∃ e : ℕ, X r^e * radial p K x ∈ ideal M K ^ j) :
    ∃ m : ℕ, ∃ y ∈ radialModule M p K (j+1), p/20 ≤ m ∧ weight p K (0+m-p/20) y ∧
      chartFraction (relations M p K j) (X r) m y =
        chartFraction (relations M p K j) (X r) n x := by
  let z : Vector5 K := Pi.single (some r) (radial p K x)
  have hz : weight p K (p+n-p/20) z := by
    have ht : (radial p K x).IsHomogeneous (n-p/20) := by
      have he := radialPart p (n-p/20) x
      rw [weightPart_of_weight hw,ite_eq_left rfl] at he
      exact he.symm ▸ homogeneousComponent_isHomogeneous _ _
    refine ⟨by simp [z,isHomogeneous_zero],fun i => ?_⟩
    by_cases hi : i = r
    · subst i
      exact Or.inr ⟨by omega,by simpa [z,show p+n-p/20-p = n-p/20 by omega] using ht⟩
    exact Or.inl (by simp [z,hi])
  let y := (X r^p : Ambient K) • x - z
  have hy : radial p K y = 0 := by
    simp only [radial,y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single r (f := fun i => X i ^ p * z (some i))]
    · simp only [z,Pi.single_eq_same,radial,Finset.mul_sum,sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    · intro i _ hi
      simp [z,hi]
    simp
  have hd := weight_pad (d₀ := 0) (by simpa using hw : weight p K (0+n-p/20) x) hn r p
  simp only [zero_add] at hd
  refine ⟨p+n,y,?_,by omega,by rw [zero_add]; exact (weight_add_sub hd hz).2,?_⟩
  · change radial p K y ∈ ideal M K ^ (j+1)
    rw [hy]
    exact Ideal.zero_mem _
  obtain ⟨e,he⟩ := hx
  have hz' : (X r^e : Ambient K) • z ∈ relations M p K j := by
    apply Submodule.subset_span
    left
    intro i
    by_cases hi : i = some r
    · subst i; simpa [z] using he
    simp [z,hi]
  refine Eq.trans ?_ (padChart _ _ _ p x)
  apply (sameChart ..).mpr
  refine ⟨e,?_⟩
  unfold y
  convert (relations M p K j).neg_mem ((relations M p K j).smul_mem (X r^(p+n)) hz') using 1
  module

/-- For each adjacent pair, the only remaining correction is the
difference map on the radial kernel of restriction. -/
lemma restrictFromDifference (hr : Reduction M p)
    (hd : pencilDifference p 0 (p/20) (relations M p K (j+1))
      (↑(radialModule M p K (j+1) ⊓ relations M p K j) : Set (Vector5 K))) :
    Function.Surjective (fun w : Glued M p (j+1) K => w.restrict (Nat.le_succ j)) := by
  intro z
  choose n x hw hk hx using z.property.1
  have ha (r s) := (overlapFraction ..).mp (z.property.2 r s _ _ _ _ (hx r) (hx s))
  obtain ⟨m,y,hy,hag⟩ := (compatibleIff ..).mp (pencilLift hr (layerKills M p (j+1))
    (relations_antitone M p K (Nat.le_succ j)) hd n x ha
    (fun r => radialLocalLift (hw r).1 (hw r).2 ((fractionZero ..).mp (hk r))))
  apply (gluedLift_iff z).mpr
  apply (compatibleIff ..).mpr
  exact ⟨m,y,fun r => ⟨⟨(hy r).1.1,by simpa only [zero_add] using (hy r).1.2.2⟩,
    (fractionZero ..).mpr ⟨0,by rw [pow_zero,one_smul]; exact (hy r).1.2.1⟩,
    (hy r).2.trans (hx r)⟩,hag⟩

end SectionObstructions

section PencilSeparation

variable {K : Type} [Field K] {q n t : ℕ} {S L : Submodule (Ambient K) (Vector5 K)}

/-- Numerators that split at one fixed pencil denominator. -/
def splitSpace (p q n : ℕ) (L S : Submodule (Ambient K) (Vector5 K)) :
    Submodule K (Vector5 K) where
  carrier := {x | ∃ a ∈ weightSlice p (n-q) S, ∃ c ∈ weightSlice p (n-q) S,
    x - ((X 1^n : Ambient K) • a - (X 0^n : Ambient K) • c) ∈ L}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,c,hc,hx⟩ ⟨b,hb,d,hd,hy⟩
    refine ⟨a+b,Submodule.add_mem _ ha hb,c+d,Submodule.add_mem _ hc hd,?_⟩
    convert L.add_mem hx hy using 1
    simp only [smul_add]
    abel
  smul_mem' := by
    rintro b x ⟨a,ha,c,hc,hx⟩
    refine ⟨b • a,Submodule.smul_mem _ _ ha,b • c,Submodule.smul_mem _ _ hc,?_⟩
    have h := (L.restrictScalars K).smul_mem b hx
    simp only [smul_sub,smul_comm b] at h
    exact h

/-- Obstructions are tested on sequences modulo eventual splittings.
This gives one compatible functional for all possible denominator increases. -/
def splitTail (p q : ℕ) (L S : Submodule (Ambient K) (Vector5 K)) :
    Submodule K (ℕ → Vector5 K) where
  carrier := {x | ∀ᶠ i : ℕ in atTop, x i ∈ splitSpace p q i L S}
  zero_mem' := Eventually.of_forall fun i => Submodule.zero_mem _
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with i hi hj
    exact Submodule.add_mem _ hi hj
  smul_mem' := by
    intro a x hx
    filter_upwards [hx] with i hi
    exact Submodule.smul_mem _ a hi

/-- Raise a numerator to every larger common denominator. -/
def raisePencil (K : Type) [Field K] (n : ℕ) : Vector5 K →ₗ[K] (ℕ → Vector5 K) where
  toFun x i := ((X 0*X 1)^(i-n) : Ambient K) • x
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

/-- A linear functional on the overlap vanishes on the two polynomial
lattices and is compatible with further powers of xy. -/
def pencilFunctional (p q : ℕ) (L S : Submodule (Ambient K) (Vector5 K))
    (φ : ℕ → Module.Dual K (Vector5 K)) : Prop :=
  (∀ n, ∀ x ∈ L, φ n x = 0) ∧
  (∀ n, q ≤ n → ∀ x ∈ S, weight p K (n-q) x →
    φ n ((X 0^n : Ambient K) • x) = 0 ∧ φ n ((X 1^n : Ambient K) • x) = 0) ∧
  ∀ n b x, φ (b+n) (((X 0*X 1)^b : Ambient K) • x) = φ n x

/-- If an overlap does not split, a single algebraic dual vector
detects it, simultaneously at every higher denominator. -/
lemma separatePencil (h : ¬ pencilDifference p 0 q L (↑S : Set (Vector5 K))) :
    ∃ φ, pencilFunctional p q L S φ ∧
      ∃ n, q ≤ n ∧ ∃ x ∈ S, weight p K (n+n-q) x ∧ φ n x ≠ 0 := by
  let U := splitTail p q L S
  let T (n : ℕ) := U.mkQ.comp (raisePencil K n)
  unfold pencilDifference at h
  push Not at h
  obtain ⟨n,hn,x,hx,hw,h⟩ := h
  have hnz : T n x ≠ 0 := by
    intro hz
    have hu : ∀ᶠ i : ℕ in atTop, raisePencil K n x i ∈ splitSpace p q i L S :=
      (Submodule.Quotient.mk_eq_zero U).mp hz
    obtain ⟨i,⟨a,ha,c,hc,he⟩,hi⟩ := (hu.and (eventually_ge_atTop n)).exists
    obtain ⟨ha,ha'⟩ := (mem_weightSlice _ _).mp ha
    obtain ⟨hc,hc'⟩ := (mem_weightSlice _ _).mp hc
    specialize h (i-n) a ha c hc
    rw [Nat.sub_add_cancel hi,zero_add] at h
    exact h ha' hc' he
  let f := LinearMap.toSpanSingleton K _ (T n x)
  have hf : f.ker = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    exact (smul_eq_zero.mp (show a • T n x = 0 from ha)).resolve_right hnz
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨fun i => g.comp (T i),⟨?_,?_,?_⟩,n,hn,x,hx,by simpa only [zero_add] using hw,?_⟩
  · intro i v hv
    apply (congrArg g (show T i v = 0 from ?_)).trans (map_zero g)
    apply (Submodule.Quotient.mk_eq_zero U).mpr
    exact Eventually.of_forall fun m => ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,
      by simp only [smul_zero,sub_zero]; exact L.smul_mem _ hv⟩
  · intro i hi v hv hd
    have ha (r : Fin 4) (m : ℕ) (hm : i ≤ m) :
        (X r^(m-i) : Ambient K) • v ∈ weightSlice p (m-q) S := by
      refine (mem_weightSlice _ _).mpr ⟨S.smul_mem _ hv,?_⟩
      rw [show m-q = (m-i)+(i-q) by omega]
      exact weight_smul_form hd (by simpa using (isHomogeneous_X K r).pow (m-i))
    constructor
    · apply (congrArg g (show T i ((X 0^i : Ambient K) • v) = 0 from ?_)).trans (map_zero g)
      apply (Submodule.Quotient.mk_eq_zero U).mpr
      change ∀ᶠ m : ℕ in atTop, _ ∈ splitSpace p q m L S
      filter_upwards [eventually_ge_atTop i] with m hm
      refine ⟨0,Submodule.zero_mem _,_,Submodule.neg_mem _ (ha 1 m hm),?_⟩
      simp only [raisePencil,LinearMap.coe_mk,AddHom.coe_mk,smul_zero,smul_neg,
        zero_sub,neg_neg,← mul_smul,mul_pow]
      rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hm,sub_self]
      exact L.zero_mem
    · apply (congrArg g (show T i ((X 1^i : Ambient K) • v) = 0 from ?_)).trans (map_zero g)
      apply (Submodule.Quotient.mk_eq_zero U).mpr
      change ∀ᶠ m : ℕ in atTop, _ ∈ splitSpace p q m L S
      filter_upwards [eventually_ge_atTop i] with m hm
      refine ⟨_,ha 0 m hm,0,Submodule.zero_mem _,?_⟩
      simp only [raisePencil,LinearMap.coe_mk,AddHom.coe_mk,smul_zero,sub_zero,
        ← mul_smul,mul_pow,mul_assoc,← pow_add,Nat.sub_add_cancel hm]
      rw [mul_comm,sub_self]
      exact L.zero_mem
  · intro i b v
    apply congrArg g
    apply (Submodule.Quotient.eq _).mpr
    change ∀ᶠ m : ℕ in atTop, _ ∈ splitSpace p q m L S
    filter_upwards [eventually_ge_atTop (b+i)] with m hm
    simp only [Pi.sub_apply,raisePencil,LinearMap.coe_mk,AddHom.coe_mk,← mul_smul,
      ← pow_add,show m-(b+i)+b = m-i by omega,sub_self,Submodule.zero_mem]
  · have he : g ((1 : K) • T n x) = (1 : K) := DFunLike.congr_fun hg 1
    rw [one_smul] at he
    exact he.symm ▸ one_ne_zero

variable {φ : ℕ → Module.Dual K (Vector5 K)}

/-- All scalar tests of the complementary degree, at one denominator.
There is no truncation when the degree would be negative. -/
def scalarTests (q t n : ℕ) (φ : ℕ → Module.Dual K (Vector5 K)) (x : Vector5 K) : Prop :=
  ∀ (m : ℕ), m+t+q = n+n → ∀ f : Ambient K, f.IsHomogeneous m → φ n (f • x) = 0

/-- Take the homogeneous annihilator of the compatible overlap functional
inside the submodule of sections satisfying the point condition. -/
def pencilAnnihilator (p q : ℕ) (S : Submodule (Ambient K) (Vector5 K))
    (φ : ℕ → Module.Dual K (Vector5 K)) : Submodule (Ambient K) (Vector5 K) :=
  Submodule.span (Ambient K) {x | x ∈ S ∧ ∃ t, weight p K t x ∧ ∀ n, scalarTests q t n φ x}

/-- On homogeneous vectors the annihilator is exactly the system of
scalar tests. Taking the span introduces no new homogeneous solutions. -/
lemma annihilator_test {x : Vector5 K} (hw : weight p K t x) :
    x ∈ pencilAnnihilator p q S φ ↔ x ∈ S ∧ ∀ n, scalarTests q t n φ x := by
  refine ⟨fun hx => ?_,fun h => Submodule.subset_span ⟨h.1,t,hw,h.2⟩⟩
  have hle : pencilAnnihilator p q S φ ≤ S := Submodule.span_le.mpr fun _ h => h.1
  refine ⟨hle hx,fun n m he f hf => ?_⟩
  suffices ∀ a : Ambient K, φ n (f • weightPart p t (a • x)) = 0 by
    simpa [weightPart_of_weight hw] using this 1
  clear hw
  unfold pencilAnnihilator at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨_,i,hi,ht⟩ := hy
    intro a
    rw [weightPart_smul hi]
    split
    · rw [← mul_smul]
      exact ht n (m+(t-i)) (by omega) _ (hf.mul (homogeneousComponent_isHomogeneous ..))
    simp
  | zero => simp
  | add x y _ _ h₁ h₂ =>
    intro a
    rw [smul_add,map_add,smul_add,map_add,h₁,h₂,add_zero]
  | smul a x _ h => intro b; rw [← mul_smul]; exact h _

/-- The annihilator is an admissible quotient in the original sense. -/
lemma annihilator_kernel [Fact p.Prime] [CharP K p]
    (hle : relations M p K 1 ≤ S) (hs : S ≤ radialModule M p K 1)
    (hφ : pencilFunctional p q (relations M p K 1) S φ) :
    QuotientKernel M p K (pencilAnnihilator p q S φ) := by
  let N := pencilAnnihilator p q S φ
  have hN : N ≤ S := Submodule.span_le.mpr fun _ h => h.1
  refine ⟨?_,fun x hx => hs (hN hx),le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.1)⟩
  · intro x hx
    obtain ⟨b,hb⟩ := sum_weightPart p x
    rw [← hb]
    refine N.sum_mem fun t _ => (annihilator_test (weightPart_degree ..)).mpr ?_
    have ht := (weightedRelations (K := K) M (Fact.out : p.Prime).pos).2 x hx t
    exact ⟨hle ht,fun n _ _ f _ => hφ.1 _ _ (Submodule.smul_mem _ f ht)⟩
  apply Submodule.span_le.mpr
  rintro x ⟨hx,t,hw,ht⟩
  exact Submodule.subset_span ⟨(annihilator_test hw).mpr ⟨hx,ht⟩,t,hw⟩

/-- No torsion class is detected on the overlap. If x₀ acts injectively
on the cyclic module, its powers span the tail by constant growth.
Otherwise pass to the larger colon and raise the denominator once. -/
lemma annihilator_torsion (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ u : ℕ in atTop, (cyclicDim (ideal M K) u : ℤ) = (M.D : ℤ)*u + 1 - M.g)
    (hφ : pencilFunctional p q L S φ)
    (J : Ideal (Ambient K)) (hj : closedParts J) (hlt : ideal M K < J)
    {x : Vector5 K} (hn : q ≤ n) (hx : x ∈ S) (hw : weight p K (n+n-q) x)
    (hkill : ∀ f ∈ J, f • x ∈ pencilAnnihilator p q S φ) : φ n x = 0 := by
  induction J using IsNoetherian.induction generalizing n x with
  | _ J ih =>
    have hle : J ≤ J.colon {X 0} := fun _ hx =>
      Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hx)
    rcases hle.eq_or_lt with h | h
    · have heq : J.colon {(X 0)^n} = J := by
        ext f
        rw [Submodule.mem_colon_singleton,smul_eq_mul]
        have aux (b : ℕ) : f * X 0^b ∈ J ↔ f ∈ J := by
          induction b with
          | zero => simp
          | succ b ih =>
            rw [pow_succ,← mul_assoc,← smul_eq_mul,← Submodule.mem_colon_singleton,← h,ih]
        exact aux n
      obtain ⟨c,hc⟩ := pencilTorsionTail M hi he J hj hlt
      obtain ⟨d,hd⟩ := eventually_atTop.mp hc
      let b := d+n
      have hd' := cyclicSplit hj (show ((X 0 : Ambient K)^n).IsHomogeneous n by
        simpa using (isHomogeneous_X K (0 : Fin 4)).pow n) d
      rw [heq,hd _ (by omega),hd _ le_rfl] at hd'
      let A := J ⊔ Ideal.span {(X 0)^n}
      have hz : cyclicDim A b = 0 := by unfold A b; omega
      let U := homogeneousSubmodule (Fin 4) K b
      let : Module.Finite K U := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
      have hz' : (cyclicTest A b).range = ⊥ := Submodule.finrank_eq_zero.mp hz
      have hy : (X 1 : Ambient K)^b ∈ A := by
        let v : U := ⟨X 1^b,(mem_homogeneousSubmodule _ _).mpr
          (by simpa using (isHomogeneous_X K (1 : Fin 4)).pow b)⟩
        apply (cyclicTest_zero A v).mp
        exact LinearMap.range_eq_bot.mp hz' ▸ rfl
      obtain ⟨j,hj',k,hk,he'⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hk
      let g := homogeneousComponent d a
      have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous ..
      have hb : (X 1 : Ambient K)^b - g * X 0^n ∈ J := by
        have hz := congrArg (homogeneousComponent b) he'
        have hy' : ((X 1 : Ambient K)^b).IsHomogeneous b := by
          simpa using (isHomogeneous_X K (1 : Fin 4)).pow b
        rw [map_add,part_mul_form (show ((X 0 : Ambient K)^n).IsHomogeneous n by
          simpa using (isHomogeneous_X K (0 : Fin 4)).pow n),ite_eq_left (by unfold b; omega),
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hy'),ite_eq_left rfl,
          show b-n = d by unfold b; omega] at hz
        rw [← hz,show g = homogeneousComponent d a from rfl,add_sub_cancel_right]
        exact hj _ hj' _
      let f := X 0^b * (X 1^b - g*X 0^n)
      have hf : f.IsHomogeneous (b+b) := by
        have hX (i : Fin 4) (m : ℕ) : ((X i : Ambient K)^m).IsHomogeneous m := by
          simpa using (isHomogeneous_X K i).pow m
        exact (hX 0 b).mul ((hX 1 b).sub (hg.mul (hX 0 n)))
      have hz := (annihilator_test (weight_smul_form hw hf)).mp
        (hkill f (Ideal.mul_mem_left _ _ hb))
      have hc := hz.2 (b+n) 0 (by omega) 1 (isHomogeneous_one ..)
      rw [one_smul,show f = (X 0*X 1)^b - X 0^(b+n)*g by
        unfold f; rw [mul_pow,pow_add]; ring,sub_smul,mul_smul,map_sub,hφ.2.2] at hc
      have hw' : weight p K (b+n-q) (g • x) := by
        rw [show b+n-q = d+(n+n-q) by unfold b; omega]
        exact weight_smul_form hw hg
      rwa [(hφ.2.1 _ (by omega) _ (S.smul_mem g hx) hw').1,sub_zero] at hc
    rw [← hφ.2.2 n 1 x,pow_one]
    refine ih _ h (closedParts_split hj (isHomogeneous_X K 0)).2 (hlt.trans h)
      (by omega) (S.smul_mem _ hx) ?_ ?_
    · rw [show 1+n+(1+n)-q = 1+1+(n+n-q) by omega]
      exact weight_smul_form hw ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1))
    intro f hf
    rw [← mul_smul,← mul_assoc,mul_comm _ (X 1),mul_smul]
    exact Submodule.smul_mem _ _ (hkill _ (Submodule.mem_colon_singleton.mp hf))

open ConeBasis

/-- Remaining scalar columns for the pairing after the two lattices
are removed. Their number is the dimension for the canonical twist. -/
abbrev dualColumns (T : M.Table) (u : ℕ) :=
  Σ i : Fin M.D, Fin (u + T.degree i - 1)

/-- Count the dual columns from the same table, including the shift
zero summand. Here u is positive. -/
lemma dualColumns_card (hm : M.Valid d a) {T : M.Table}
    (h : M.tables T (((d.size : ℝ)+2)^a)) {u : ℕ} (hu : 0 < u) :
    Fintype.card (dualColumns T u) + 1 = M.D*u + M.g := by
  have he : Fintype.card (dualColumns T u) + ∑ i, (2-T.degree i) = M.D*(u+1) := by
    unfold dualColumns
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin,← Finset.sum_add_distrib]
    have hh (i : Fin M.D) : u+T.degree i-1+(2-T.degree i) = u+1 := by
      have := (h.2.1 i).1
      omega
    simp [hh]
  rw [show ∑ i, (2-T.degree i) = 5*(M.g-1) from tableSeriesCount hm h 1,
    Nat.mul_succ] at he
  have := hm.genus
  unfold Model.D at *
  omega

variable [Fact p.Prime] [Algebra (ZMod p) K] {T : M.Table}
  {h : M.tables T (((d.size : ℝ)+2)^a)}

/-- At a fixed sufficiently large denominator, all scalar tests are
detected by the indicated finite list. Lift shifted basis vectors back
to the projected ring before pairing. -/
lemma scalarColumns (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hφ : pencilFunctional p q (relations M p K 1) S φ) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ F : dualColumns T (q+t) → Ambient K,
      ∀ x ∈ S, weight p K t x → (∀ i, φ n (F i • x) = 0) → scalarTests q t n φ x := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (projectedTail K hm hg hr)
  let π := fibreProjection M p K
  have lift (k : ℕ) (v : M.StdIndex) (hk : b ≤ k) (hv : degree T v = k) :
      ∃ f : Ambient K, f.IsHomogeneous k ∧ π f = fibreStandard T p K v := by
    have hu : fibreStandard T p K v ∈
        (homogeneousSubmodule (Fin 4) K k).map π.toLinearMap := by
      rw [show π = fibreProjection M p K from rfl,hb k hk,fibreDegreeSpan K hm hg]
      exact Submodule.subset_span ⟨v,hv,rfl⟩
    obtain ⟨f,hf,he⟩ := hu
    exact ⟨f,(mem_homogeneousSubmodule _ _).mp hf,he⟩
  filter_upwards [eventually_ge_atTop (b+q+t+2)] with n hn
  let idx (i : dualColumns T (q+t)) : M.StdIndex :=
    (n-1-i.2.val,n+1+i.2.val-(q+t+T.degree i.1),i.1)
  have hidx (i : dualColumns T (q+t)) : degree T (idx i) = n+n-q-t := by
    have := i.2.isLt
    have := (h.2.1 i.1).1
    simp only [idx,degree]
    omega
  choose F hF eF using fun i => lift _ _ (by omega) (hidx i)
  refine ⟨F,fun x hx hw htest m he f hf => ?_⟩
  have hv : π f ∈ Submodule.span K (fibreStandard T p K '' {v | degree T v = m}) := by
    rw [← fibreDegreeSpan K hm hg,← hb m (by omega)]
    exact ⟨f,(mem_homogeneousSubmodule _ _).mpr hf,rfl⟩
  have aux (y) (hy : y ∈ Submodule.span K (fibreStandard T p K '' {v | degree T v = m})) :
      ∃ g : Ambient K, π g = y ∧ φ n (g • x) = 0 := by
    induction hy using Submodule.span_induction with
    | zero => exact ⟨0,map_zero _,by simp⟩
    | add y z _ _ h₁ h₂ =>
      obtain ⟨a,rfl,ha⟩ := h₁
      obtain ⟨c,rfl,hc⟩ := h₂
      exact ⟨a+c,map_add ..,by rw [add_smul,map_add,ha,hc,add_zero]⟩
    | smul c y _ h =>
      obtain ⟨a,rfl,ha⟩ := h
      exact ⟨c • a,map_smul ..,by rw [smul_assoc,map_smul,ha,smul_zero]⟩
    | mem y hy =>
      obtain ⟨⟨r,s,i⟩,hd,rfl⟩ := hy
      change r+s+T.degree i = m at hd
      have ha (g : Ambient K) (hg' : g.IsHomogeneous (m-n)) :
          φ n ((X 0^n : Ambient K) • g • x) = 0 ∧
          φ n ((X 1^n : Ambient K) • g • x) = 0 :=
        hφ.2.1 n (by omega) _ (S.smul_mem _ hx)
          (by rw [show n-q = m-n+t by omega]; exact weight_smul_form hw hg')
      by_cases h₀ : n ≤ r
      · obtain ⟨g,hg',eg⟩ := lift (m-n) (r-n,s,i) (by omega) (by simp only [degree]; omega)
        refine ⟨X 0^n*g,?_,by rw [mul_smul]; exact (ha _ hg').1⟩
        rw [map_mul,eg]
        simpa only [pow_zero,mul_one,zero_add,Nat.add_sub_of_le h₀] using
          fibreShift (p := p) K T (r-n,s,i) n 0
      by_cases h₁ : n ≤ s
      · obtain ⟨g,hg',eg⟩ := lift (m-n) (r,s-n,i) (by omega) (by simp only [degree]; omega)
        refine ⟨X 1^n*g,?_,by rw [mul_smul]; exact (ha _ hg').2⟩
        rw [map_mul,eg]
        simpa only [pow_zero,one_mul,zero_add,Nat.add_sub_of_le h₁] using
          fibreShift (p := p) K T (r,s-n,i) 0 n
      let j : dualColumns T (q+t) := ⟨i,n-1-r,by omega⟩
      have ej : idx j = (r,s,i) := by
        simp only [j,idx,Prod.mk.injEq, and_true]
        omega
      exact ⟨F j,by rw [eF,ej],htest j⟩
  obtain ⟨g,eg,hg'⟩ := aux _ hv
  have hi : g-f ∈ ideal M K ^ 1 := by
    rw [pow_one,geometricProjection hr,Ideal.mem_comap]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (g-f) = 0
    rw [map_sub,eg,sub_self]
  have hz := hφ.1 n _ (layerKills M p 1 _ hi x)
  rwa [sub_smul,map_sub,hg',zero_sub,neg_eq_zero] at hz

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- In a fixed weight the scalar tests stabilize. Larger denominators
give decreasing kernels by compatibility, in a finite dimensional space. -/
lemma stableTests (hφ : pencilFunctional p q L S φ) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, weight p K t x → scalarTests q t n φ x →
      x ∈ pencilAnnihilator p q S φ := by
  let H := weightSlice p t S
  let : Module.Finite K H := weightSlice_finite ..
  let A (n : ℕ) : Submodule K H :=
    { carrier := {x | scalarTests q t n φ x.val}
      zero_mem' := by intro m he f hf; simp
      add_mem' := by
        intro x y hx hy m he f hf
        change φ n (f • (x.val+y.val)) = 0
        rw [smul_add,map_add,hx m he f hf,hy m he f hf,add_zero]
      smul_mem' := by
        intro c x hx m he f hf
        change φ n (f • c • x.val) = 0
        rw [smul_comm,map_smul,hx m he f hf,smul_zero] }
  have ha : Antitone A := by
    intro n l h x hx m he f hf
    obtain ⟨r,rfl⟩ : ∃ r, l = r+n := ⟨l-n,by omega⟩
    rw [← hφ.2.2 n r,← mul_smul]
    apply hx (2*r+m) (by omega)
    exact (show (((X 0*X 1)^r : Ambient K)).IsHomogeneous (2*r) by
      simpa [mul_comm] using ((isHomogeneous_X K (0 : Fin 4)).mul
        (isHomogeneous_X K 1)).pow r).mul hf
  let d (n) := Module.finrank K (A n)
  obtain ⟨k,hk⟩ := Nat.sInf_mem (Set.range_nonempty d)
  have hs (n) (hn : k ≤ n) : A n = A k :=
    Submodule.eq_of_le_of_finrank_le (ha hn)
      (show d k ≤ d n by rw [hk]; exact Nat.sInf_le (Set.mem_range_self n))
  filter_upwards [eventually_ge_atTop k] with n hn
  intro x hx hw h
  let v : H := ⟨x,(mem_weightSlice _ _).mpr ⟨hx,hw⟩⟩
  have hv : v ∈ A n := h
  rw [hs n hn] at hv
  refine (annihilator_test hw).mpr ⟨hx,fun i => ?_⟩
  change v ∈ A i
  rcases le_total i k with h | h
  · exact ha h hv
  rwa [hs i h]

/-- The image on degree t is bounded by the canonical dual columns,
plus one scalar for evaluation at the point. -/
lemma pointTestBound (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hφ : pencilFunctional p q (relations M p K 1)
      (radialModule M p K 1 ⊓ pointKernel M p K) φ)
    {t : ℕ} (ht : 0 < q+t) :
    quotientDimension M p K (pencilAnnihilator p q
      (radialModule M p K 1 ⊓ pointKernel M p K) φ) t ≤ M.D*(q+t)+M.g := by
  let S := radialModule M p K 1 ⊓ pointKernel M p K
  let N := pencilAnnihilator p q S φ
  let H := weightSlice p t (radialModule M p K 1)
  let : Module.Finite K H := weightSlice_finite ..
  obtain ⟨n,⟨F,hF⟩,hn⟩ := ((scalarColumns hm hg hr hφ t).and (stableTests hφ t)).exists
  let B := dualColumns T (q+t)
  let f : H →ₗ[K] (B → K) × K :=
    { toFun v := (fun i => φ n (F i • v.val), pairOver M p K v.val)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          change φ n (F i • (x.val+y.val)) = _
          rw [smul_add,map_add]
          rfl
        exact pairOver_add M x.val y.val
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext i
          change φ n (F i • c • x.val) = _
          rw [smul_comm,map_smul]
          rfl
        change pairOver M p K (c • x.val) = c * pairOver M p K x.val
        rw [show c • x.val = (C c : Ambient K) • x.val by
          funext i; rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_C_mul],
          pairOver_smul,eval_C] }
  let U := (weightSlice p t N).comap H.subtype
  have hle : f.ker ≤ U := by
    intro v hv
    obtain ⟨hx,hw⟩ := (mem_weightSlice _ _).mp v.property
    have hzero := LinearMap.mem_ker.mp hv
    have hx' : v.val ∈ S := ⟨hx,congrArg Prod.snd hzero⟩
    exact (mem_weightSlice _ _).mpr ⟨hn v.val hx' hw (hF _ hx' hw
      (fun i => congrFun (congrArg Prod.fst hzero) i)),hw⟩
  have hb := Submodule.finrank_mono hle
  have hd := Submodule.finrank_le f.range
  rw [Module.finrank_prod,Module.finrank_self,Module.finrank_pi,
    show Fintype.card B + 1 = M.D*(q+t)+M.g from dualColumns_card hm h ht] at hd
  have hu : quotientDimension M p K N t + Module.finrank K U = Module.finrank K H := by
    change Module.finrank K (weightImage M p t N) + _ = _
    rw [← (weightedPiece M p t N).finrank_eq]
    exact U.finrank_quotient_add_finrank
  have hf := f.finrank_range_add_finrank_ker
  change quotientDimension M p K N t ≤ _
  omega

/-- Proposition 4.3, first vanishing. A functional witnessing failure
of the point correction gives an actual positive-rank quotient. Its
degree is at most 2g−2+qD+1, contradicting the assumed slope. -/
lemma pointFunctionalZero [CharP K p] (hm : M.Valid d a) (hg : Good h p)
    (hr : Reduction M p) (hi : (ideal M K).IsPrime) (hs : SlopeBound M p K)
    (hmarg : 2*(M.g-1)+1+6*q*(M.g-1) < (p-1)*(M.g-1))
    (hφ : pencilFunctional p q (relations M p K 1)
      (radialModule M p K 1 ⊓ pointKernel M p K) φ)
    (hn : q ≤ n) {x : Vector5 K} (hx : x ∈ radialModule M p K 1 ⊓ pointKernel M p K)
    (hw : weight p K (n+n-q) x) : φ n x = 0 := by
  by_contra hne
  let S := radialModule M p K 1 ⊓ pointKernel M p K
  let N := pencilAnnihilator p q S φ
  have hle : relations M p K 1 ≤ S := fun _ hv =>
    ⟨(weightedRelations M (Fact.out : p.Prime).pos).1 hv,pairOver_zero hm le_rfl hv⟩
  have hN : QuotientKernel M p K N := annihilator_kernel hle inf_le_left hφ
  obtain ⟨r,hr',e,he,hs'⟩ := hs N hN
  have hcyc := cyclicProjected (K := K) hm hg hr
  have hr₀ : r ≠ 0 := by
    intro hz
    have hd : 0 < M.D := by have := hm.genus; unfold Model.D; omega
    obtain ⟨u,hu,hu'⟩ := lineDenominator hN hcyc hd (e := e) (by simpa [hz] using he)
      (show x ∈ S from hx).1 hw
    obtain ⟨hj,hij⟩ := quotientColon hN hw
    have hlt := lt_of_le_of_ne hij (fun e => hu (e.symm ▸
      (show u ∈ N.colon {x} from Submodule.mem_colon_singleton.mpr hu')))
    exact hne (annihilator_torsion hi hcyc hφ _ hj hlt hn hx hw
      (fun _ hv => Submodule.mem_colon_singleton.mp hv))
  have hupper (t : ℕ) (ht : 0 < t) :
      (quotientDimension M p K N t : ℤ) ≤ (M.D : ℤ)*(q : ℕ) + M.D*t + M.g := by
    rw [← mul_add]
    exact_mod_cast pointTestBound hm hg hr hφ (t := t) (by omega)
  have hlarge := hr.pLarge
  have hgenus := hm.genus
  have hpos : 0 < M.D := by unfold Model.D; omega
  obtain ⟨t,ht,ht'⟩ := (he.and (eventually_gt_atTop (M.g+1))).exists
  have hu := hupper t (by omega)
  rw [ht] at hu
  have ht₀ : 0 ≤ (M.D : ℤ)*t + 1 - M.g := by
    have hle : (t : ℤ) ≤ (M.D : ℤ)*t := by exact_mod_cast Nat.le_mul_of_pos_left t hpos
    omega
  have hr₁ : 1 ≤ (r : ℤ) := by omega
  have hbound : ((p : ℤ)-1)*((M.g : ℤ)-1) ≤ e := by
    have hsl := hs' (by omega)
    rw [mul_assoc] at hsl
    exact le_trans (le_mul_of_one_le_left (mul_nonneg (by omega) (by omega)) hr₁) hsl
  have hlt : 2*((M.g : ℤ)-1)+1+(M.D : ℤ)*(q : ℕ) <
      ((p : ℤ)-1)*((M.g : ℤ)-1) := by
    have hh : ((2*(M.g-1)+1+(6*q)*(M.g-1) : ℕ) : ℤ) <
        (((p-1)*(M.g-1) : ℕ) : ℤ) := by exact_mod_cast hmarg
    unfold Model.D
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ M.g),
      Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_ofNat,Nat.cast_one] at hh ⊢
    linarith
  have := le_mul_of_one_le_left ht₀ hr₁
  linarith

/-- The point obstruction vanishes at the twist in Proposition 4.3. -/
lemma pointDifference [CharP K p] (hm : M.Valid d a) (hg : Good h p)
    (hr : Reduction M p) (hi : (ideal M K).IsPrime) (hs : SlopeBound M p K)
    (hmarg : Margin M p) :
    pencilDifference p 0 (p/20) (relations M p K 1)
      (↑(radialModule M p K 1 ⊓ pointKernel M p K) : Set (Vector5 K)) := by
  by_contra hbad
  obtain ⟨φ,hφ,n,hn,x,hx,hw,hne⟩ := separatePencil hbad
  have hm' := hmarg 0 (by have := hr.pLarge; omega)
  simp only [Nat.mul_zero,Nat.add_zero] at hm'
  exact hne (pointFunctionalZero hm hg hr hi hs hm' hφ hn hx hw)

end PencilSeparation

section NormalTwists

open ConeBasis

variable {K : Type} [Field K] {b j w q : ℕ} {S L : Submodule (Ambient K) (Vector5 K)}
  {φ : ℕ → Module.Dual K (Vector5 K)}

/-- A section of the j-th normal layer of twist w on the two pencil
opens. Only the numerator on the first open enters the generic span. -/
def normalNumerator (I : Ideal (Ambient K)) (j w : ℕ) (f : Ambient K) : Prop :=
  f ∈ I^j ∧ ∃ b : ℕ, ∃ g ∈ I^j, f.IsHomogeneous (b+w) ∧ g.IsHomogeneous (b+w) ∧
    X 1^b * f - X 0^b * g ∈ I^(j+1)

/-- Take products before reducing to the next ordinary layer. -/
lemma normalProduct {I : Ideal (Ambient K)} {f g : Ambient K} {k v : ℕ}
    (hf : normalNumerator I j w f) (hg : normalNumerator I k v g) :
    normalNumerator I (j+k) (w+v) (f*g) := by
  obtain ⟨hf,b,x,hx,hf',hx',he⟩ := hf
  obtain ⟨hg,c,y,hy,hg',hy',he'⟩ := hg
  refine ⟨by rw [pow_add]; exact Ideal.mul_mem_mul hf hg,b+c,x*y,
    by rw [pow_add]; exact Ideal.mul_mem_mul hx hy,?_,?_,?_⟩
  · rw [add_add_add_comm]; exact hf'.mul hg'
  · rw [add_add_add_comm]; exact hx'.mul hy'
  have ha := Ideal.mul_mem_mul he (Ideal.mul_mem_left _ (X 1^c) hg)
  have hb := Ideal.mul_mem_mul (Ideal.mul_mem_left _ (X 0^b) hx) he'
  rw [← pow_add,show j+1+k = j+k+1 by omega] at ha
  rw [← pow_add,← add_assoc] at hb
  convert (I^(j+k+1)).add_mem ha hb using 1
  simp only [pow_add]
  ring

/-- Generic generation on the first conormal layer gives generic
generation on every ordinary layer by multiplication. Only surjectivity
of symmetric powers is needed for this direction. -/
lemma normalPowers {I : Ideal (Ambient K)} (hi : I.IsPrime)
    (h : I ≤ near hi (I^2 ⊔ Ideal.span {f | normalNumerator I 1 w f})) (j : ℕ) :
    I^j ≤ near hi (I^(j+1) ⊔ Ideal.span {f | normalNumerator I j (w*j) f}) := by
  let A (j : ℕ) := Ideal.span {f | normalNumerator I j (w*j) f}
  have hle (j) : A j ≤ I^j := Ideal.span_le.mpr fun _ hf => hf.1
  have h₁ : I ≤ near hi (I^2 ⊔ A 1) := by simpa only [A,mul_one] using h
  induction j with
  | zero =>
    have hunit : 1 ∈ A 0 := Ideal.subset_span
      (show normalNumerator I 0 (w*0) 1 from
        ⟨by simp,0,1,by simp,by simpa using isHomogeneous_one (Fin 4) K,
          by simpa using isHomogeneous_one (Fin 4) K,by simp⟩)
    change _ ≤ near hi (_ ⊔ A 0)
    rw [(Ideal.eq_top_iff_one _).mpr hunit,sup_top_eq]
    exact fun _ _ => memNear hi (Submodule.mem_top)
  | succ j ih =>
    have hp : A j*A 1 ≤ A (j+1) := by
      unfold A
      rw [Ideal.span_mul_span]
      apply Ideal.span_le.mpr
      rintro _ ⟨f,hf,g,hg,rfl⟩
      exact Ideal.subset_span (by rw [mul_add]; exact normalProduct hf hg)
    have hh : (I^(j+1) ⊔ A j)*(I^2 ⊔ A 1) ≤ I^(j+1+1) ⊔ A (j+1) := by
      rw [Ideal.sup_mul,Ideal.mul_sup (A j)]
      refine sup_le (le_trans ?_ le_sup_left) (sup_le (le_trans ?_ le_sup_left)
        (le_trans hp le_sup_right))
      · rw [pow_succ I (j+1)]
        exact Ideal.mul_mono le_rfl (sup_le (Ideal.pow_le_self (by decide))
          (by simpa using hle 1))
      rw [show j+1+1 = j+2 by omega,pow_add]
      exact Ideal.mul_mono (hle j) le_rfl
    rw [pow_succ I j,Ideal.mul_le]
    intro x hx y hy
    obtain ⟨s,hs,he⟩ := ih hx
    obtain ⟨t,ht,he'⟩ := h₁ hy
    exact ⟨s*t,hi.mul_notMem hs ht,by rw [mul_mul_mul_comm]; exact hh (Ideal.mul_mem_mul he he')⟩

/-- The functional kills every class that lies generically in its graded
annihilator, even if the original submodule was not saturated. -/
lemma pencilGenericZero (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ u : ℕ in atTop, (cyclicDim (ideal M K) u : ℤ) = (M.D : ℤ)*u + 1 - M.g)
    (hφ : pencilFunctional p q L S φ) {n : ℕ} {x : Vector5 K}
    (hn : q ≤ n) (hx : x ∈ S) (hw : weight p K (n+n-q) x)
    (hI : ∀ f ∈ ideal M K, f • x ∈ pencilAnnihilator p q S φ)
    (hgen : ∃ f ∉ ideal M K, f • x ∈ pencilAnnihilator p q S φ) : φ n x = 0 := by
  let N := pencilAnnihilator p q S φ
  obtain ⟨u,hu,hux⟩ := hgen
  have hle : ideal M K ≤ N.colon {x} := fun _ hf => Submodule.mem_colon_singleton.mpr (hI _ hf)
  have hlt := lt_of_le_of_ne hle fun e => hu (e.symm ▸
    (show u ∈ N.colon {x} from Submodule.mem_colon_singleton.mpr hux))
  refine annihilator_torsion hi he hφ _ ?_ hlt hn hx hw (fun _ h => Submodule.mem_colon_singleton.mp h)
  intro f hf t
  rw [Submodule.mem_colon_singleton] at hf ⊢
  have h := weightPart_mem_span (p := p) (fun _ hy => ⟨hy.2.choose,hy.2.choose_spec.1⟩)
    hf (t+(n+n-q))
  rwa [weightPart_smul hw,ite_eq_left (by omega),Nat.add_sub_cancel] at h

/-- The actual kernel of adjacent radial restrictions. -/
abbrev nextKernel (M : Model) (p : ℕ) (K : Type) [Field K] (j : ℕ) :=
  radialModule M p K (j+1) ⊓ relations M p K j

/-- Multiplication by a normal numerator sends reduced radial vectors
into the kernel on the next layer. -/
lemma normalRadial {x : Vector5 K} (hx : x ∈ radialModule M p K 1)
    {f : Ambient K} (hf : f ∈ ideal M K^j) : f • x ∈ nextKernel M p K j := by
  refine ⟨?_,layerKills _ _ _ f hf x⟩
  change radial p K (f • x) ∈ ideal M K^(j+1)
  change radial p K x ∈ ideal M K^1 at hx
  rw [pow_add,show radial p K (f • x) = f * radial p K x by
    simp only [radial,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _]
  exact Ideal.mul_mem_mul hf hx

/-- The same multiplication descends on the relation quotient. -/
lemma normalRelations {x : Vector5 K} (hx : x ∈ relations M p K 1)
    {f : Ambient K} (hf : f ∈ ideal M K^j) : f • x ∈ relations M p K (j+1) := by
  unfold relations at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · apply Submodule.subset_span
      left
      intro i
      rw [pow_add,Pi.smul_apply,smul_eq_mul]
      exact Ideal.mul_mem_mul hf (hy i)
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr hy))
  | zero => simp
  | add x y _ _ h₁ h₂ => rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a x _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h

variable [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] {T : M.Table}
  {h : M.tables T (((d.size : ℝ)+2)^a)}

/-- Pull an obstruction back along the two local representatives of a
normal section. Its twist is w, independent of the clearing exponent b. -/
lemma normalTest (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) (hs : SlopeBound M p K)
    (hmargin : 2*(M.g-1)+1+6*(q+w)*(M.g-1) < (p-1)*(M.g-1))
    (hφ : pencilFunctional p q (relations M p K (j+1)) (nextKernel M p K j) φ)
    {f : Ambient K} (hf : normalNumerator (ideal M K) j w f)
    {x : Vector5 K} {t : ℕ} (hx : x ∈ radialModule M p K 1 ⊓ pointKernel M p K)
    (hw : weight p K t x) :
    f • x ∈ pencilAnnihilator p q (nextKernel M p K j) φ := by
  obtain ⟨hf,b,g,hg',df,dg,he⟩ := hf
  let ψ (n : ℕ) : Module.Dual K (Vector5 K) :=
    { toFun v := φ (b+n) ((X 1^b*f) • v)
      map_add' := by intros; rw [smul_add,map_add]
      map_smul' := by intros; rw [smul_comm,map_smul]; rfl }
  have hψ : pencilFunctional p (q+w) (relations M p K 1)
      (radialModule M p K 1 ⊓ pointKernel M p K) ψ := by
    refine ⟨fun n y hy => hφ.1 _ _ (normalRelations hy (Ideal.mul_mem_left _ _ hf)),?_,?_⟩
    · intro n hn y hy dy
      have hsplit {a : Ambient K} (ha : a ∈ ideal M K^j) (da : a.IsHomogeneous (b+w)) :=
        hφ.2.1 (b+n) (by omega) _ (normalRadial hy.1 ha)
          (by rw [show b+n-q = b+w+(n-(q+w)) by omega]; exact weight_smul_form dy da)
      constructor
      · have hz := hφ.1 (b+n) _ (layerKills _ _ _ _ he ((X 0^n : Ambient K) • y))
        rw [sub_smul,map_sub,sub_eq_zero] at hz
        change φ _ ((X 1^b*f) • (X 0^n : Ambient K) • y) = 0
        rw [hz,← mul_smul,mul_right_comm,← pow_add,mul_smul]
        exact (hsplit hg' dg).1
      change φ _ ((X 1^b*f) • (X 1^n : Ambient K) • y) = 0
      rw [← mul_smul,mul_right_comm,← pow_add,mul_smul]
      exact (hsplit hf df).2
    intro n k v
    change φ (b+(k+n)) ((X 1^b*f) • ((X 0*X 1)^k : Ambient K) • v) = _
    rw [add_left_comm b,smul_comm,hφ.2.2]
    rfl
  refine (annihilator_test (weight_smul_form hw df)).mpr ⟨normalRadial hx.1 hf,?_⟩
  intro n m he a ha
  let l := q+w
  let r := ((X 0*X 1)^l * X 0^b * a)
  have dr : r.IsHomogeneous (l+l+b+m) := by
    have hxy : (((X 0*X 1)^l : Ambient K)).IsHomogeneous (l+l) := by
      simpa [two_mul] using ((isHomogeneous_X K (0 : Fin 4)).mul (isHomogeneous_X K 1)).pow l
    exact (hxy.mul (by simpa using (isHomogeneous_X K (0 : Fin 4)).pow b)).mul ha
  have hzero := pointFunctionalZero hm hg hr hi hs hmargin hψ
    (n := l+n) (by unfold l; omega) (Submodule.smul_mem _ r hx)
    (by rw [show l+n+(l+n)-(q+w) = l+l+b+m+t by omega]; exact weight_smul_form hw dr)
  change φ (b+(l+n)) ((X 1^b*f) • r • x) = 0 at hzero
  rw [← add_assoc,← mul_smul,show X 1^b*f*r = (X 0*X 1)^(b+l)*(a*f) by
    unfold r; rw [pow_add,mul_pow]; ring,mul_smul,hφ.2.2,mul_smul] at hzero
  exact hzero

/-- Section numerators that vanish after passing to a prime. -/
def nearVectors {P : Ideal (Ambient K)} (hp : P.IsPrime)
    (N : Submodule (Ambient K) (Vector5 K)) : Submodule (Ambient K) (Vector5 K) where
  carrier := {x | ∃ u ∉ P, u • x ∈ N}
  zero_mem' := ⟨1,fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h),by simp⟩
  add_mem' := by
    rintro x y ⟨s,hs,hx⟩ ⟨t,ht,hy⟩
    refine ⟨s*t,hp.mul_notMem hs ht,?_⟩
    rw [smul_add,mul_comm,mul_smul,mul_comm,mul_smul]
    exact N.add_mem (N.smul_mem _ hx) (N.smul_mem _ hy)
  smul_mem' := by
    rintro a x ⟨u,hu,hx⟩
    exact ⟨u,hu,by rw [smul_comm]; exact N.smul_mem _ hx⟩

omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
/-- Away from the vertex, any radial vector vanishing on the old
layer is a sum of normal multiples of the constant and ratio vectors. -/
lemma nextKernelNear (hi : (ideal M K).IsPrime) (h₀ : X 0 ∉ ideal M K)
    (hrel : relations M p K (j+1) ≤ radialModule M p K (j+1))
    (hL : relations M p K (j+1) ≤ L)
    (hmul : ∀ f ∈ ideal M K^j, ∀ x ∈ radialModule M p K 1, ∀ t, weight p K t x →
      f • x ∈ nearVectors hi L) :
    nextKernel M p K j ≤ nearVectors hi L := by
  let U := Submodule.pi Set.univ (fun _ : Option (Fin 4) => ideal M K ^ j)
  let R := relations M p K (j+1)
  let H := radialModule M p K (j+1)
  have h : relations M p K j ≤ U ⊔ R := by
    apply Submodule.span_le.mpr
    rintro v (hv | hv)
    · exact (show U ≤ U ⊔ R from le_sup_left) (fun i _ => hv i)
    exact (show R ≤ U ⊔ R from le_sup_right) (Submodule.subset_span (Or.inr hv))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (h hx.2)
  have hrad : y ∈ H := by simpa using H.sub_mem hx.1 (hrel hz)
  have hinc : L ≤ nearVectors hi L := fun v hv =>
    ⟨1,fun he => hi.ne_top ((Ideal.eq_top_iff_one _).mpr he),by rwa [one_smul]⟩
  refine Submodule.add_mem _ ?_ (hinc (hL hz))
  have hratio : (X 0^p : Ambient K) • y ∈ nearVectors hi L := by
    rw [ratioDecompose]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · apply hmul _ (Ideal.mul_mem_left _ _ (hy none (Set.mem_univ _))) _
        (by simp [radialModule,radialKernel,radial,constantVector]) 0
      exact ⟨isHomogeneous_one ..,fun _ => Or.inl rfl⟩
    · exact Submodule.sum_mem _ fun i _ => hmul _ (hy _ (Set.mem_univ _)) _
        (ratioVector_spec M p K 0 i).1 _ (ratioVector_spec M p K 0 i).2
    apply hinc
    apply hL
    apply Submodule.subset_span
    left
    intro i
    by_cases he : i = some 0
    · subst i; rw [Pi.single_eq_same]; exact hrad
    simp [he]
  obtain ⟨s,hs,he⟩ := hratio
  exact ⟨s*X 0^p,hi.mul_notMem hs (fun h => h₀ (hi.mem_of_pow_mem p h)),by rwa [mul_smul]⟩

omit [CharP K p] in
/-- A linear form vanishing at the marked point but nonzero on the
generic fibre. Differentiate to test nonvanishing. -/
lemma pointFactor (hm : M.Valid d a) (hr : Reduction M p) (hi : (ideal M K).IsPrime) :
    ∃ f ∉ ideal M K, f.IsHomogeneous 1 ∧ eval (fun i => (M.X i : K)) f = 0 := by
  have hu : (M.X 0 : ZMod p) ≠ 0 := by
    have h := hr.target
    rw [lambda,map_mul] at h
    simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
  have hu' : (M.X 0 : K) ≠ 0 := by simpa using (map_ne_zero (algebraMap (ZMod p) K)).mpr hu
  let c := (M.X 1 : K) / M.X 0
  refine ⟨X 1-C c*X 0,?_,(isHomogeneous_X K 1).sub
    (by simpa using (isHomogeneous_C (Fin 4) c).mul (isHomogeneous_X K 0)),?_⟩
  · obtain ⟨D,h₀,h₁,hD⟩ := pencilTangent hm hr hi
    intro h
    apply genericMinor (K := K) hm hr
    have hh := hD _ h
    rw [map_sub,h₁,Derivation.leibniz,h₀,show D (C c) = 0 from D.map_algebraMap _,
      smul_zero,smul_zero,add_zero,sub_zero] at hh
    exact hh
  rw [map_sub,map_mul,eval_X,eval_X,eval_C,div_mul_cancel₀ _ hu',sub_self]

/-- Adjacent restrictions follow from a pair of bounded conormal
generators at the generic point. No bound on their chart denominators
is required, and cokernels supported at finitely many points are allowed. -/
lemma normalDifference (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) (hs : SlopeBound M p K) (hj : j < p/200)
    (h : ideal M K ≤ near hi (ideal M K^2 ⊔
      Ideal.span {f | normalNumerator (ideal M K) 1 w f}))
    (hmargin : 2*(M.g-1)+1+6*(q+w*j)*(M.g-1) < (p-1)*(M.g-1)) :
    pencilDifference p 0 q (relations M p K (j+1)) (↑(nextKernel M p K j) : Set (Vector5 K)) := by
  by_contra hbad
  obtain ⟨φ,hφ,n,hn,x,hx,hw,hne⟩ := separatePencil hbad
  let N := pencilAnnihilator p q (nextKernel M p K j) φ
  have hrel := weightedRelations (K := K) M (show j+1 ≤ p by omega)
  have hL : relations M p K (j+1) ≤ N := by
    intro v hv
    obtain ⟨b,hb⟩ := sum_weightPart p v
    rw [← hb]
    apply N.sum_mem
    intro t _
    have ht := hrel.2 _ hv t
    exact (annihilator_test (weightPart_degree ..)).mpr ⟨⟨hrel.1 ht,
      relations_antitone M p K (Nat.le_succ j) ht⟩,
      fun i m _ f _ => hφ.1 _ _ (Submodule.smul_mem _ f ht)⟩
  apply hne
  refine pencilGenericZero hi (cyclicProjected hm hg hr) hφ hn hx hw ?_
    (nextKernelNear hi (fibrePencil_nonzero hm hg hr) hrel.1 hL ?_ hx)
  · intro f hf
    apply hL
    have hy := (show x ∈ nextKernel M p K j from hx).2
    clear hx hw hne
    unfold relations at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · apply Submodule.subset_span
        left
        intro i
        rw [pow_succ',Pi.smul_apply,smul_eq_mul]
        exact Ideal.mul_mem_mul hf (hy i)
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr hy))
    | zero => simp
    | add x y _ _ h₁ h₂ => rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a x _ h => rw [smul_comm]; exact Submodule.smul_mem _ _ h
  intro f hf v hv t ht
  obtain ⟨s,hs',he⟩ := normalPowers hi h j hf
  obtain ⟨a,ha,da,ea⟩ := pointFactor hm hr hi
  refine ⟨s*a,hi.mul_notMem hs' ha,?_⟩
  rw [← mul_smul,mul_right_comm,mul_smul]
  have hva : a • v ∈ radialModule M p K 1 ⊓ pointKernel M p K := by
    refine ⟨Submodule.smul_mem _ _ hv,?_⟩
    change pairOver M p K (a • v) = 0
    rw [pairOver_smul,ea,zero_mul]
  obtain ⟨r,hr',z,hz,he'⟩ := Submodule.mem_sup.mp he
  rw [← he',add_smul]
  refine N.add_mem (hL (layerKills _ _ _ _ hr' _)) ?_
  clear he'
  induction hz using Submodule.span_induction with
  | mem y hy => exact normalTest hm hg hr hi hs hmargin hφ hy hva (weight_smul_form ht da)
  | zero => simp
  | add x y _ _ h₁ h₂ => rw [add_smul]; exact N.add_mem h₁ h₂
  | smul c x _ h => rw [smul_eq_mul,mul_smul]; exact N.smul_mem _ h

end NormalTwists

section NormalTable

open ConeBasis
variable {T : M.Table} {P : ℝ} {h : M.tables T P} [Fact p.Prime]

/-- Extend a table match by an arbitrary integral polynomial in the
four projected coordinates. This works simultaneously for all equations. -/
lemma matchProjectedAction (hg : Good h p) {x : M.R} {y : RingP M p}
    (hm : Matches h x y) (f : IntegralForm) :
    Matches h (SixStep.ev (LocalizedRows.projected M) f * x)
      (SixStep.ev (projectP M p) f * y) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simpa [Int.cast_smul_eq_zsmul,zsmul_eq_mul] using hm.smul (redInt c)
  | add f g hf hg =>
    rw [map_add,map_add,add_mul,add_mul]
    exact hf.add hg
  | mul_X f i hf =>
    rw [mul_comm f,map_mul,map_mul,mul_assoc,mul_assoc,eval₂Hom_X',eval₂Hom_X']
    simp only [LocalizedRows.projected,projectP,Model.project,Finset.sum_mul,mul_assoc]
    apply matchesSum
    intro j _
    simpa [Int.cast_smul_eq_zsmul,zsmul_eq_mul] using (hf.mulCoord hg j).smul (redInt (M.proj i j))

/-- A finite table expansion reducing the zero class has zero value. -/
lemma matchZero {y : RingP M p} (hy : Matches h 0 y) : y = 0 := by
  obtain ⟨w,hw,rfl⟩ := hy
  rw [map_zero] at hw
  have hw₀ : w = 0 := by
    ext i
    simpa using (hw i).2.symm
  rw [hw₀,map_zero]

omit [Fact p.Prime] in
/-- Nonzero W survives on the same tail, directly in table coordinates.
Its nonzero evaluation at the primitive tuple fixes a nonzero class. -/
lemma tableSurvives (hm : M.Valid d a) (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      classP M p (residuePoly p T.W) ≠ 0 := by
  let b := (basisQ h).repr (M.classOf T.W)
  have hb : b ≠ 0 := by
    intro hz
    have he : M.classOf T.W = 0 := (basisQ h).repr.injective (hz.trans (map_zero _).symm)
    exact h.2.2.2.2.2.1 (by rw [← ConeTaylor.atClass hm.bounds,he,map_zero])
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hb
  have hi' := Finsupp.mem_support_iff.mp hi
  filter_upwards [eventually_gt_atTop (b i).num.natAbs,eventuallyPoly T.W] with p hp hw
  intro _ hg hz
  have hr : Red (b i) (readP h p (residuePoly p T.W) i) := readRed hg hw i
  rw [readIdeal hg (Ideal.Quotient.eq_zero_iff_mem.mp hz),Finsupp.zero_apply] at hr
  have hzero := hr.2
  rw [Rat.cast_def,div_eq_zero_iff] at hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hzero.resolve_right hr.1)
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hi'))
    (by simpa using Int.natAbs_dvd_natAbs.mpr hd))

omit [Fact p.Prime] in
/-- Differentiate an integral equation on the rational cone with one of
the two degree-six derivations. The chain rule holds in the cone ring. -/
lemma tableChain (D : Derivation ℚ M.R M.R) (f : IntegralForm) :
    let y := LocalizedRows.projected M
    D (SixStep.ev y f) = ∑ i, SixStep.ev y (pderiv i f) * D (y i) := by
  intro y
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg,add_mul,Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [map_mul,eval₂Hom_X',Derivation.leibniz,smul_eq_mul,hf,
      pderiv_X,Pi.single_apply,map_add,add_mul,Finset.sum_add_distrib]
    simp [apply_ite,ite_mul,Finset.mul_sum,mul_assoc]

/-- Evaluation map into the reduced full cone. -/
abbrev normalEval (M : Model) (p : ℕ) [Fact p.Prime] :=
  aeval (R := ZMod p) (projectP M p)

/-- The two degree-seven tangent columns on the full special fibre.
The first two coordinates give W times the identity matrix. -/
def tableTangent (M : Model) (p : ℕ) [Fact p.Prime] (W : RingP M p)
    (A : Fin 2 → Fin 4 → RingP M p) : Prop :=
  W ≠ 0 ∧ (∀ i j : Fin 2, A i (j.castLE (by decide)) = if i = j then W else 0) ∧
    (∀ i j, ∃ g : MvPolynomial M.Index (ZMod p),
      g.IsHomogeneous 7 ∧ classP M p g = A i j) ∧
    (∀ f ∈ Equations M, ∀ i : Fin 2, ∑ l, normalEval M p (pderiv l (reduce (ZMod p) f)) *
      A i l = 0)

/-- A table match is single valued on the special fibre. -/
lemma matchUnique {x : M.R} {y z : RingP M p} (hy : Matches h x y) (hz : Matches h x z) :
    y = z := by
  obtain ⟨v,hv,rfl⟩ := hy
  obtain ⟨w,hw,rfl⟩ := hz
  rw [(RedVec.eq hv).1,(RedVec.eq hw).1]

omit [Fact p.Prime] in
/-- Spread the two table derivations by reducing just eight entries.
All conormal equations then follow from the integral action on matches. -/
lemma tangentTail (hm : M.Valid d a) (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∃ W A, tableTangent M p W A := by
  let L := M.project (X : M.Index → M.Poly)
  have hl (j : Fin 4) : (L j).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro l _
    simpa using (isHomogeneous_C M.Index (M.proj j l : ℚ)).mul (isHomogeneous_X ℚ l)
  have hc (j) : M.classOf (L j) = LocalizedRows.projected M j := by
    simp [L,LocalizedRows.projected,Model.project]
  choose F hF eF using fun (i : Fin 2) j => h.2.2.2.2.2.2.2.1 i 1 (L j) (hl j)
  have ha := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    eventuallyMatches h (F i j)
  have hb := eventually_all.mpr fun i => eventually_all.mpr fun j => eventuallyPoly (F i j)
  filter_upwards [ha,hb,tableSurvives hm h,eventuallyMatches h T.W] with p ha hb hw hW
  intro hp hg
  let W := classP M p (residuePoly p T.W)
  let A (i : Fin 2) (j : Fin 4) := classP M p (residuePoly p (F i j))
  have hA (i : Fin 2) j : Matches h (T.diff i (LocalizedRows.projected M j)) (A i j) := by
    rw [← hc,eF]
    exact ha i j
  refine ⟨W,A,hw hg,?_,?_,?_⟩
  · intro i j
    have ha' : Matches h (T.diff i (M.pencil j)) (A i (j.castLE (by decide))) := hA i _
    rw [h.2.2.2.2.2.2.1 i j] at ha'
    by_cases hij : i = j
    · rw [ite_eq_left hij] at ha' ⊢
      exact matchUnique ha' hW
    rw [ite_eq_right hij] at ha' ⊢
    exact matchZero ha'
  · intro i j
    refine ⟨residuePoly p (F i j),?_,rfl⟩
    intro m hm
    exact hF i j (Finsupp.mem_support_iff.mp ((RedVec.eq (hb i j)).2
      (Finsupp.mem_support_iff.mpr hm)))
  intro f hf i
  have he := matchesSum (s := Finset.univ) (fun l _ =>
    matchProjectedAction hg (hA i l) (pderiv l f))
  have hz : SixStep.ev (LocalizedRows.projected M) f = 0 := hf.2
  rw [← tableChain,hz,map_zero] at he
  convert matchZero he using 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [reduce,pderiv_map,normalEval,aeval_eq_eval₂Hom,eval₂Hom_map_hom,
    RingHom.ext_int ((algebraMap (ZMod p) (RingP M p)).comp _) (Int.castRingHom _)]

variable {W : RingP M p} {A : Fin 2 → Fin 4 → RingP M p}

/-- The two complementary rows to the tangent columns. -/
def normalRows (W : RingP M p) (A : Fin 2 → Fin 4 → RingP M p) :
    Fin 2 → Fin 4 → RingP M p :=
  ![![-A 0 2,-A 1 2,W,0],![-A 0 3,-A 1 3,0,W]]

/-- All the entries of both conormal rows have full degree seven. -/
lemma normalRows_degree (ht : tableTangent M p W A) (k : Fin 2) (i : Fin 4) :
    ∃ g : MvPolynomial M.Index (ZMod p), g.IsHomogeneous 7 ∧
      classP M p g = normalRows W A k i := by
  have hn (u v) : ∃ g : MvPolynomial M.Index (ZMod p), g.IsHomogeneous 7 ∧
      classP M p g = -A u v := by
    obtain ⟨g,hg,he⟩ := ht.2.2.1 u v
    exact ⟨-g,hg.neg,by rw [map_neg,he]⟩
  have hw : ∃ g : MvPolynomial M.Index (ZMod p), g.IsHomogeneous 7 ∧ classP M p g = W := by
    obtain ⟨g,hg,he⟩ := ht.2.2.1 0 0
    exact ⟨g,hg,he.trans (ht.2.1 0 0)⟩
  fin_cases k <;> fin_cases i <;> first | exact hw | exact hn _ _ |
    exact ⟨0,isHomogeneous_zero ..,map_zero _⟩

/-- Gradient evaluated on the reduced full cone. -/
def coneGradient (M : Model) (p : ℕ) [Fact p.Prime] (f : Ambient (ZMod p)) (i : Fin 4) :=
  normalEval M p (pderiv i f)

/-- Multiplication of an equation only multiplies its conormal class. -/
lemma coneGradient_mul (hr : Reduction M p) {f : Ambient (ZMod p)}
    (hf : f ∈ ideal M (ZMod p)) (g : Ambient (ZMod p)) (i : Fin 4) :
    coneGradient M p (g*f) i = normalEval M p g * coneGradient M p f i := by
  have he : normalEval M p f = 0 := by rw [← hr.projected] at hf; exact hf
  rw [coneGradient,pderiv_mul,map_add,map_mul,map_mul,he,mul_zero,zero_add]
  rfl

/-- Conormal rows generate every equation gradient after multiplication
by W. This is an identity in the full ring, before choosing a chart. -/
lemma normalRows_span (ht : tableTangent M p W A)
    {f : IntegralForm} (hf : f ∈ Equations M) (i : Fin 4) :
    let d := coneGradient M p (reduce (ZMod p) f)
    W*d i = d 2 * normalRows W A 0 i + d 3 * normalRows W A 1 i := by
  intro d
  have hx : A 0 0 = W := ht.2.1 0 0
  have hy : A 0 1 = 0 := ht.2.1 0 1
  have hu : A 1 0 = 0 := ht.2.1 1 0
  have hv : A 1 1 = W := ht.2.1 1 1
  have he (k : Fin 2) : ∑ i, d i * A k i = 0 := ht.2.2.2 f hf k
  have h₀ := he 0
  have h₁ := he 1
  rw [Fin.sum_univ_four,hx,hy] at h₀
  rw [Fin.sum_univ_four,hu,hv] at h₁
  fin_cases i <;> simp [normalRows]
  · linear_combination h₀
  · linear_combination h₁
  all_goals ring

/-- Cramer's rule with the actual pivot minor. A row that is a
generic conormal combination needs only this local minor as denominator. -/
lemma normalCramer {R : Type} [CommRing R] [IsDomain R] {w : R} (hw : w ≠ 0)
    (f g a b : Fin 4 → R)
    (hf : ∀ i, w*f i = f 2*a i + f 3*b i) (hg : ∀ i, w*g i = g 2*a i + g 3*b i)
    (i j : Fin 4)
    (v : Fin 4 → R) (hv : v = a ∨ v = b) (l : Fin 4) :
    (f i*g j - f j*g i)*v l =
      (v i*g j - v j*g i)*f l + (f i*v j - f j*v i)*g l := by
  have hff (u v l : Fin 4) : w^2 * (f u*g v*a l) =
      (f 2*a u + f 3*b u)*(g 2*a v + g 3*b v)*a l := by rw [← hf,← hg]; ring
  have hgg (u v l : Fin 4) : w^2 * (f u*g v*b l) =
      (f 2*a u + f 3*b u)*(g 2*a v + g 3*b v)*b l := by rw [← hf,← hg]; ring
  apply mul_left_cancel₀ (pow_ne_zero 2 hw)
  rcases hv with rfl | rfl
  · linear_combination hff i j l - hff j i l - hff l j i + hff l i j - hff i l j + hff j l i
  · linear_combination hgg i j l - hgg j i l - hgg l j i + hgg l i j - hgg i l j + hgg j l i

/-- Denominators clearing a full conormal row into an equation.
Multiplying the equation by a scalar preserves its differential modulo I. -/
def normalDen (hr : Reduction M p) (v : Fin 4 → RingP M p) : Ideal (Ambient (ZMod p)) where
  carrier := {u | ∃ f ∈ ideal M (ZMod p), ∀ l, coneGradient M p f l = normalEval M p u * v l}
  zero_mem' := ⟨0,Ideal.zero_mem _,fun i => by simp [coneGradient]⟩
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    refine ⟨f+g,Ideal.add_mem _ hf hg,fun i => ?_⟩
    rw [show coneGradient M p (f+g) i = coneGradient M p f i + coneGradient M p g i by
      simp [coneGradient],ha,hb,map_add,add_mul]
  smul_mem' := by
    rintro a b ⟨f,hf,ha⟩
    exact ⟨a*f,Ideal.mul_mem_left _ _ hf,fun i => by
      rw [coneGradient_mul hr hf,ha,smul_eq_mul,map_mul,mul_assoc]⟩

/-- Clear a conormal row on any coordinate open. At each prime choose
a nonzero projected Jacobian minor and use its two equations. -/
lemma normalDen_chart (hr : Reduction M p) (ht : tableTangent M p W A)
    (k : Fin 2) (r : Fin 4) :
    X r ∈ (normalDen hr (normalRows W A k)).radical := by
  let : (idealP M p).IsPrime := hr.fullCone
  let v := normalRows W A k
  let π := normalEval M p
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro Q hQ
  by_contra hx
  have hi : ideal M (ZMod p) ≤ Q := by
    intro f hf
    have hz : π f = 0 := by rw [← hr.projected] at hf; exact hf
    exact hQ.1 (show f ∈ normalDen hr v from ⟨0,Ideal.zero_mem _,fun l => by
      change π (pderiv l 0) = π f * _
      rw [map_zero,map_zero,hz,zero_mul]⟩)
  obtain ⟨f,hf,g,hg,i,j,hd⟩ := hr.jacobian Q hQ.2 hi ⟨r,hx⟩
  let F := reduce (ZMod p) f
  let G := reduce (ZMod p) g
  have hF : F ∈ ideal M (ZMod p) := Ideal.subset_span ⟨f,hf,rfl⟩
  have hG : G ∈ ideal M (ZMod p) := Ideal.subset_span ⟨g,hg,rfl⟩
  let Δ := pderiv i F * pderiv j G - pderiv j F * pderiv i G
  have hΔ : Δ ∉ Q := by simpa only [Δ,F,G,reduce,pderiv_map,map_sub,map_mul] using hd
  obtain ⟨n,a,ha⟩ := inverseClass r (hr.inverse r)
    (v i * coneGradient M p G j - v j * coneGradient M p G i)
  obtain ⟨m,b,hb⟩ := inverseClass r (hr.inverse r)
    (coneGradient M p F i * v j - coneGradient M p F j * v i)
  have hz : X r^(n+m)*Δ ∉ Q :=
    hQ.2.mul_notMem (fun h => hx (hQ.2.mem_of_pow_mem _ h)) hΔ
  apply hz
  apply hQ.1
  refine ⟨(X r^m*a)*F+(X r^n*b)*G, Ideal.add_mem _ (Ideal.mul_mem_left _ _ hF)
    (Ideal.mul_mem_left _ _ hG),fun l => ?_⟩
  have eq := normalCramer ht.1 _ _ _ _ (normalRows_span ht hf) (normalRows_span ht hg)
    i j v (by fin_cases k <;> simp [v,normalRows]) l
  change coneGradient M p ((X r^m*a)*F+(X r^n*b)*G) l = _ * v l
  rw [show ∀ u w, coneGradient M p (u+w) l = coneGradient M p u l + coneGradient M p w l
    from fun u w => by simp [coneGradient],coneGradient_mul hr hF,coneGradient_mul hr hG,
    map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,pow_add]
  change π a = _ at ha
  change π b = _ at hb
  have he : π Δ = coneGradient M p F i*coneGradient M p G j -
      coneGradient M p F j*coneGradient M p G i := by simp [π,Δ,coneGradient]
  change π (X r) ^ m * π a * _ + π (X r) ^ n * π b * _ =
    π (X r) ^ n * π (X r) ^ m * π Δ * _
  rw [ha,hb,he,show π (X r) = projectP M p r from aeval_X _ _]
  change (coneGradient M p F i*coneGradient M p G j -
    coneGradient M p F j*coneGradient M p G i)*v l = _ at eq
  change _ = (v i*coneGradient M p G j - v j*coneGradient M p G i)*coneGradient M p F l +
    (coneGradient M p F i*v j - coneGradient M p F j*v i)*coneGradient M p G l at eq
  linear_combination -(projectP M p r ^ n * projectP M p r ^ m) * eq

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Extraction of a component commutes with the projection into the
full cone, for any homogeneous target of degree d. -/
lemma fullComponent (hm : M.Valid d a) {f : Ambient (ZMod p)}
    {g : MvPolynomial M.Index (ZMod p)} {n : ℕ} (hg : g.IsHomogeneous n)
    (he : normalEval M p f = classP M p g) :
    normalEval M p (homogeneousComponent n f) = classP M p g := by
  let Y := M.project (X : M.Index → MvPolynomial M.Index (ZMod p))
  have hy (l) : (Y l).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_C M.Index (M.proj l k : ZMod p)).mul (isHomogeneous_X _ k)
  have h (u : Ambient (ZMod p)) : classP M p (aeval Y u) = normalEval M p u := by
    have h : (classP M p).comp (aeval (R := ZMod p) Y) = normalEval M p := by
      ext k
      simp [Y,projectP,Model.project,normalEval]
    exact DFunLike.congr_fun h u
  have hhom : (idealP M p).IsHomogeneous (homogeneousSubmodule M.Index (ZMod p)) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨e,he⟩ := (hm.bounds.2.1 u hu).1
    exact ⟨e,(mem_homogeneousSubmodule _ _).mpr (he.map _)⟩
  have hc : homogeneousComponent n (aeval Y f) = aeval Y (homogeneousComponent n f) := by
    rw [← sum_homogeneousComponent f]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hd := (homogeneousComponent_isHomogeneous m f).aeval Y hy
    rw [one_mul] at hd
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd),
      homogeneousComponent_of_mem (homogeneousComponent_mem m f)]
    split <;> simp
  rw [← h] at he ⊢
  have h' := homogeneousComponent_mem_of_mem hhom (Ideal.Quotient.eq.mp he) n
  rw [map_sub,hc,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hg),
    ite_eq_left rfl] at h'
  exact Ideal.Quotient.eq.mpr h'

omit [Fact p.Prime] in
/-- Homogeneous extraction for the ordinary differential has a shift
of one, including when the original form has a constant term. -/
lemma gradientPart (f : Ambient (ZMod p)) (n : ℕ) (i : Fin 4) :
    pderiv i (homogeneousComponent (n+1) f) = homogeneousComponent n (pderiv i f) := by
  rw [← sum_homogeneousComponent f]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem m f)]
  cases m with
  | zero => simp [homogeneousComponent_zero]
  | succ m =>
    have hd : (pderiv i (homogeneousComponent (m+1) f)).IsHomogeneous m :=
      (homogeneousComponent_isHomogeneous _ _).pderiv
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd)]
    simp [eq_comm]
    split <;> simp

/-- A zero conormal differential vanishes modulo the square on each
coordinate chart. Local generation and the pivot minor give injectivity
for arbitrary elements of the ideal, not just the integral generators. -/
lemma gradientZero (hm : M.Valid d a) (hr : Reduction M p) {x : Ambient (ZMod p)}
    (hx : x ∈ ideal M (ZMod p)) (hd : ∀ i, coneGradient M p x i = 0) (r : Fin 4) :
    ∃ n : ℕ, X r^n*x ∈ ideal M (ZMod p)^2 := by
  let I := ideal M (ZMod p)
  suffices X r ∈ ((I^2).colon {x}).radical by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,Submodule.mem_colon_singleton.mp hn⟩
  rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
  intro Q hQ
  by_contra haway
  have hle : I ≤ Q := fun f hf => hQ.1 (Submodule.mem_colon_singleton.mpr
    (by rw [pow_two]; exact Ideal.mul_mem_mul hf hx))
  obtain ⟨f,hf,g,hg,i,j,hij⟩ := hr.jacobian Q hQ.2 hle ⟨r,haway⟩
  let F := reduce (ZMod p) f
  let G := reduce (ZMod p) g
  have hF : F ∈ I := Ideal.subset_span ⟨_,hf,rfl⟩
  have hG : G ∈ I := Ideal.subset_span ⟨_,hg,rfl⟩
  have hgen : I ≤ near hQ.2 (I^2 ⊔ Ideal.span {F,G}) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨s,hs,a,b,he⟩ := generatesAtJacobian hm hr hQ.2 hle hf hg hij z hz
    refine ⟨s,hs,Submodule.mem_sup.mpr ⟨_,he,a*F+b*G,
      Ideal.mem_span_pair.mpr ⟨a,b,rfl⟩,?_⟩⟩
    unfold F G
    ring
  obtain ⟨s,hs,he⟩ := hgen hx
  obtain ⟨z,hz,t,ht,he⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp ht
  have hdz (l : Fin 4) : pderiv l z ∈ I := by
    rw [pow_two] at hz
    clear he
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      rw [pderiv_mul]
      exact I.add_mem (I.mul_mem_left _ hv) (Ideal.mul_mem_right _ _ hu)
    intro u v hu hv
    rw [map_add]
    exact I.add_mem hu hv
  have hd' (l : Fin 4) : a*pderiv l F + b*pderiv l G ∈ near hQ.2 I := by
    have hx' : pderiv l x ∈ I := by
      change pderiv l x ∈ ideal M (ZMod p)
      rw [← hr.projected]
      exact hd l
    have h := congrArg (pderiv l) he
    rw [map_add,map_add,pderiv_mul,pderiv_mul,pderiv_mul] at h
    apply memNear hQ.2
    convert I.sub_mem (I.add_mem (I.mul_mem_left s hx') (I.mul_mem_left (pderiv l s) hx))
      (I.add_mem (hdz l) (I.add_mem (I.mul_mem_left (pderiv l a) hF)
        (I.mul_mem_left (pderiv l b) hG))) using 1
    linear_combination h
  have hΔ : pderiv i F*pderiv j G - pderiv j F*pderiv i G ∉ Q := by
    simpa only [F,G,reduce,pderiv_map,map_sub,map_mul] using hij
  obtain ⟨⟨u,hu,ha⟩,⟨v,hv,hb⟩⟩ := cancelMinor hQ.2 hΔ (hd' i) (hd' j)
  apply hQ.2.mul_notMem (hQ.2.mul_notMem hu hv) hs
  apply hQ.1
  rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_assoc,← he]
  rw [pow_two] at hz ⊢
  convert (I*I).add_mem (Ideal.mul_mem_left _ (u*v) hz)
    ((I*I).add_mem (Ideal.mul_mem_left _ v (Ideal.mul_mem_mul ha hF))
      (Ideal.mul_mem_left _ u (Ideal.mul_mem_mul hb hG))) using 1
  ring

/-- Each conormal row admits an ordinary homogeneous equation representative
of degree eight plus the chosen chart denominator. -/
lemma rowOnChart (hm : M.Valid d a) (hr : Reduction M p)
    (ht : tableTangent M p W A) (k : Fin 2) (r : Fin 4) :
    ∀ᶠ n : ℕ in atTop, ∃ f ∈ ideal M (ZMod p), f.IsHomogeneous (n+8) ∧
      ∀ l, coneGradient M p f l = projectP M p r ^ n * normalRows W A k l := by
  obtain ⟨b,hb⟩ := normalDen_chart hr ht k r
  filter_upwards [eventually_ge_atTop b] with n hn
  have h : X r^n ∈ normalDen hr (normalRows W A k) := by
    rw [← Nat.sub_add_cancel hn,pow_add]
    exact Ideal.mul_mem_left _ _ hb
  obtain ⟨f,hf,he⟩ := h
  refine ⟨homogeneousComponent (n+7+1) f,?_,homogeneousComponent_isHomogeneous ..,fun l => ?_⟩
  · have hh := layerHomogeneous M (ZMod p) 1
    rw [pow_one] at hh
    exact homogeneousComponent_mem_of_mem hh hf _
  obtain ⟨g,hg,eg⟩ := normalRows_degree ht k l
  let Y := M.project (X : M.Index → MvPolynomial M.Index (ZMod p)) r
  have hy : Y.IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro k _
    simpa using (isHomogeneous_C M.Index (M.proj r k : ZMod p)).mul (isHomogeneous_X _ k)
  have hd : (Y^n*g).IsHomogeneous (n+7) := by simpa using (hy.pow n).mul hg
  have ey : classP M p Y = projectP M p r := by simp [Y,projectP,Model.project]
  rw [coneGradient,gradientPart,← ey,← eg,← map_pow,← map_mul]
  apply fullComponent hm hd
  rw [map_mul,map_pow,ey,eg]
  simpa only [coneGradient,normalEval,map_pow,aeval_X] using he l

/-- The local equations agree in I/I² after a simultaneous increase of
the denominators. The first numerator still represents the specified row. -/
lemma rowSection (hm : M.Valid d a) (hr : Reduction M p)
    (ht : tableTangent M p W A) (k : Fin 2) :
    ∃ b : ℕ, ∃ f : Ambient (ZMod p), normalNumerator (ideal M (ZMod p)) 1 8 f ∧
      ∀ l, coneGradient M p f l = projectP M p 0 ^ b * normalRows W A k l := by
  obtain ⟨n,⟨f,hf,df,ef⟩,⟨g,hg,dg,eg⟩⟩ :=
    ((rowOnChart hm hr ht k 0).and (rowOnChart hm hr ht k 1)).exists
  let I := ideal M (ZMod p)
  have hz : X 1^n*f-X 0^n*g ∈ I := I.sub_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hg)
  have hd (l : Fin 4) : coneGradient M p (X 1^n*f-X 0^n*g) l = 0 := by
    rw [show ∀ x y, coneGradient M p (x-y) l = coneGradient M p x l - coneGradient M p y l
      from fun x y => by simp [coneGradient],coneGradient_mul hr hf,coneGradient_mul hr hg,
      ef,eg,map_pow,map_pow]
    simp only [normalEval,aeval_X,mul_left_comm,sub_self]
  obtain ⟨a,ha⟩ := gradientZero hm hr hz hd 0
  refine ⟨a+n,X 0^a*f,⟨by rw [pow_one]; exact Ideal.mul_mem_left _ _ hf,
    a+n,X 1^a*g,by rw [pow_one]; exact Ideal.mul_mem_left _ _ hg,?_,?_,?_⟩,fun l => ?_⟩
  · simpa only [one_mul,add_assoc] using ((isHomogeneous_X (ZMod p) 0).pow a).mul df
  · simpa only [one_mul,add_assoc] using ((isHomogeneous_X (ZMod p) 1).pow a).mul dg
  · convert Ideal.mul_mem_left _ (X 1^a) ha using 1
    simp only [pow_add]
    ring
  rw [coneGradient_mul hr hf,ef,map_pow,pow_add,mul_assoc]
  simp [normalEval]

/-- The two conormal sections of twist eight generate at the generic
point. Combine their actual equation representatives, then apply
injectivity of the conormal differential to the residual equation. -/
lemma normalSectionsPrime (hm : M.Valid d a) (hr : Reduction M p)
    (ht : tableTangent M p W A) (hx : (X 0 : Ambient (ZMod p)) ∉ ideal M (ZMod p))
    (hi : (ideal M (ZMod p)).IsPrime) :
    ideal M (ZMod p) ≤ near hi (ideal M (ZMod p)^2 ⊔
      Ideal.span {f | normalNumerator (ideal M (ZMod p)) 1 8 f}) := by
  let : (idealP M p).IsPrime := hr.fullCone
  let I := ideal M (ZMod p)
  let J := Ideal.span {f | normalNumerator I 1 8 f}
  let U := near hi (I^2 ⊔ J)
  obtain ⟨b,f,hf,ef⟩ := rowSection hm hr ht 0
  obtain ⟨c,g,hg,eg⟩ := rowSection hm hr ht 1
  have hf' : f ∈ I := by simpa using hf.1
  have hg' : g ∈ I := by simpa using hg.1
  obtain ⟨n,u,eu⟩ := inverseClass 0 (hr.inverse 0) W
  have h₀ : projectP M p 0 ≠ 0 := by
    intro hz
    apply hx
    rw [← hr.projected,RingHom.mem_ker]
    simpa using hz
  have hu : u ∉ I := by
    intro h
    have hz : normalEval M p u = 0 := by
      change u ∈ ideal M (ZMod p) at h
      rw [← hr.projected] at h
      exact h
    exact mul_ne_zero (pow_ne_zero _ h₀) ht.1 (eu.symm.trans hz)
  apply Ideal.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  let H := reduce (ZMod p) z
  have hh : H ∈ I := Ideal.subset_span ⟨_,hz,rfl⟩
  let d := X 0^(b+c) * u
  let v := X 0^(n+c) * pderiv 2 H
  let w := X 0^(n+b) * pderiv 3 H
  have hres : d*H-v*f-w*g ∈ I :=
    I.sub_mem (I.sub_mem (I.mul_mem_left _ hh) (I.mul_mem_left _ hf')) (I.mul_mem_left _ hg')
  have hd (l : Fin 4) : coneGradient M p (d*H-v*f-w*g) l = 0 := by
    have sub (x y) : coneGradient M p (x-y) l =
        coneGradient M p x l - coneGradient M p y l := by simp [coneGradient]
    rw [sub,sub,coneGradient_mul hr hh,coneGradient_mul hr hf',coneGradient_mul hr hg',ef,eg]
    have he : W * coneGradient M p H l =
        coneGradient M p H 2 * normalRows W A 0 l + coneGradient M p H 3 * normalRows W A 1 l :=
      normalRows_span ht hz l
    unfold d v w
    simp only [normalEval,coneGradient,map_mul,map_pow,aeval_X,eu,pow_add] at he ⊢
    linear_combination (projectP M p 0^b*projectP M p 0^c*projectP M p 0^n)*he
  obtain ⟨s,hs⟩ := gradientZero hm hr hres hd 0
  have he : d*H-v*f-w*g ∈ U := ⟨_,fun h => hx (hi.mem_of_pow_mem s h),
    (show I^2 ≤ I^2 ⊔ J from le_sup_left) hs⟩
  have hJ : J ≤ U := fun _ h => memNear hi ((show J ≤ I^2 ⊔ J from le_sup_right) h)
  apply cancelNear hi (hi.mul_notMem (fun h => hx (hi.mem_of_pow_mem (b+c) h)) hu)
  simpa only [sub_add_cancel] using U.add_mem
    (U.add_mem he (U.mul_mem_left w (hJ (Ideal.subset_span hg))))
      (U.mul_mem_left v (hJ (Ideal.subset_span hf)))

variable {K : Type} [Field K] [Algebra (ZMod p) K] [CharP K p]

/-- The chart numerator and its full agreement modulo the next power
survive coefficient extension. -/
lemma normalBaseChange {j w : ℕ} {f : Ambient (ZMod p)}
    (hf : normalNumerator (ideal M (ZMod p)) j w f) :
    normalNumerator (ideal M K) j w (MvPolynomial.map (algebraMap (ZMod p) K) f) := by
  let ι := algebraMap (ZMod p) K
  obtain ⟨hf,b,g,hg,df,dg,he⟩ := hf
  refine ⟨extendIdeal ι _ hf,b,_,extendIdeal ι _ hg,df.map ι,dg.map ι,?_⟩
  simpa only [map_sub,map_mul,map_pow,map_X] using extendIdeal ι _ he

/-- The same two normal sections generate at the geometric generic
point. Projection to the prime field preserves nonzero denominators. -/
lemma geometricNormalSections (hm : M.Valid d a)
    {h : M.tables T (((d.size : ℝ)+2)^a)} (hg : Good h p) (hr : Reduction M p)
    (ht : tableTangent M p W A) (hi : (ideal M K).IsPrime) :
    ideal M K ≤ near hi (ideal M K^2 ⊔
      Ideal.span {f | normalNumerator (ideal M K) 1 8 f}) := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have he : Ideal.map ι (ideal M (ZMod p)) = ideal M K := by
    simpa only [pow_one] using fibreIdeal (k := ZMod p) (K := K) M 1
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  have hsurv (s : Ambient (ZMod p)) (hs : s ∉ ideal M (ZMod p)) : ι s ∉ ideal M K := by
    intro hz
    rw [← he] at hz
    have h := (fibrePart_mem_iff _ _).mp hz L
    exact hs (by simpa only [ι,fibrePart_left L hL] using h)
  let J (F : Type) [Field F] := Ideal.span {f | normalNumerator (ideal M F) 1 8 f}
  have hj : Ideal.map ι (J (ZMod p)) ≤ J K := by
    rw [Ideal.map_le_iff_le_comap]
    exact Ideal.span_le.mpr fun _ hf => Ideal.subset_span (normalBaseChange hf)
  have hgen := normalSectionsPrime hm hr ht (fibrePencil_nonzero hm hg hr) (projectedGeneric hm hr).1
  conv_lhs => rw [← he]
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  obtain ⟨s,hs,hsf⟩ := hgen hf
  refine ⟨ι s,hsurv s hs,?_⟩
  rw [← map_mul]
  have hmem := Ideal.mem_map_of_mem ι hsf
  rw [Ideal.map_sup,Ideal.map_pow,he] at hmem
  exact (show ideal M K^2 ⊔ Ideal.map ι (J (ZMod p)) ≤ ideal M K^2 ⊔ J K from
    sup_le_sup_left hj _) hmem

omit [Fact p.Prime] [Algebra (ZMod p) K] [CharP K p] in
/-- Even the twist eight obtained directly from the cone derivations
fits the available adjacent-layer margin for all j below ℓ. -/
lemma normalMargin (hm : M.Valid d a) {j : ℕ} (hj : j < p/200) :
    2*(M.g-1)+1+6*(p/20+8*j)*(M.g-1) < (p-1)*(M.g-1) := by
  have h := hm.genus
  have h' : (2+1+6*(p/20+8*j))*(M.g-1) < (p-1)*(M.g-1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [add_mul,add_mul,one_mul] at h'
  omega

end NormalTable

/-- The two Serre-duality applications in the proof of Proposition 4.3.
The first uses the point twist, the second the conormal filtration. -/
theorem prescribeAndLift (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      Reduction M p → Bundle M p (ZMod p) →
      SlopeBound M p (AlgebraicClosure (ZMod p)) → Margin M p →
      (∃ σ : Section M p 1, σ.nonzero) ∧
      ∀ j : ℕ, 1 ≤ j → j < p / 200 → ∀ σ : Section M p j, σ.nonzero →
        ∃ τ : Section M p (j+1), τ.lifts σ ∧ τ.nonzero := by
  -- Proposition 4.3, pp. 18–19. Descend on representatives by a
  -- coefficient retraction fixing the given point and lower section.
  obtain ⟨T,hT⟩ := hm.freeBasis
  filter_upwards [eventually_gt_atTop M.D,geometricProjectedPrime hm,ConeBasis.eventuallyGood hT,
    tangentTail hm hT] with p hD hi hg ht
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  intro hr hb hslope margin
  let K := AlgebraicClosure (ZMod p)
  have hprime : (ideal M K).IsPrime := hi hr
  have hbundle : Bundle M p K := (lemma41 hm hr).2
  have hexclude (j : ℕ) (hj : j < p/200) :=
    canonicalImageExcluded hm hslope margin hj
  suffices surj :
      sectionClasses M p 1 (fun r n x => r = 0 → liftPair M p x =
        (M.X 0 : ZMod p)^n * liftPair M p (constantVector (ZMod p))) ∧
      (∀ j : ℕ, 1 ≤ j → j < p/200 → ∀ σ : Section M p j,
        sectionClasses M p (j+1) (fun r n x =>
          chartFraction (relations M p (ZMod p) j) (X r) n x =
          chartFraction (relations M p (ZMod p) j) (X r) (σ.n r) (σ.x r))) by
    obtain ⟨initial,step⟩ := surj
    obtain ⟨σ,hσ⟩ := (sectionClassesIff ..).mp initial
    refine ⟨⟨σ,?_⟩,?_⟩
    · have hu : (M.X 0 : ZMod p) ≠ 0 := by
        have h := hr.target
        rw [lambda,map_mul] at h
        simpa [Y,point,hm.bounds.2.2.2.1,Model.project] using left_ne_zero_of_mul h
      change liftPair M p (σ.x 0) ≠ 0
      rw [hσ 0 rfl]
      simp [liftPair,constantVector,hu]
    · intro j hj hl σ hs
      obtain ⟨τ,hτ⟩ := (liftingClassesIff σ).mp (step j hj hl σ)
      exact ⟨τ,hτ,(nonzeroLift hm hr hj hτ).mpr hs⟩
  rw [prescribeOver_iff M p K]
  simp only [liftOver_iff (K := K)]
  rw [gluedPrescription_iff hm hr K]
  suffices evalAndRestrict :
      (∃ z : Glued M p 1 K, ∀ n x, chartFraction (relations M p K 1) (X 0) n x = z.val 0 →
        pairOver M p K x / (M.X 0 : K)^n = 1) ∧
      ∀ j : ℕ, 1 ≤ j → j < p/200 →
        Function.Surjective (fun w : Glued M p (j+1) K => w.restrict (Nat.le_succ j)) from
    ⟨evalAndRestrict.1,fun j hj hl σ => liftFromGlued σ (evalAndRestrict.2 j hj hl)⟩
  refine ⟨prescribeFromDifference hm hr (pointDifference hm hg hr hprime hslope margin),?_⟩
  intro j hj hl
  apply restrictFromDifference hr
  obtain ⟨W,A,ht⟩ := ht hg
  exact normalDifference hm hg hr hprime hslope hl
    (geometricNormalSections hm hg hr ht hprime) (normalMargin hm hl)

/-- Iterate the successive lifts, keeping the specified nonvanishing. -/
theorem throughLayers (hr : Reduction M p)
    (start : ∃ σ : Section M p 1, σ.nonzero)
    (step : ∀ j : ℕ, 1 ≤ j → j < p / 200 → ∀ σ : Section M p j, σ.nonzero →
        ∃ τ : Section M p (j+1), τ.lifts σ ∧ τ.nonzero) :
    ∃ σ : Section M p (p / 200), σ.nonzero := by
  suffices ∀ j, 1 ≤ j → j ≤ p / 200 → ∃ σ : Section M p j, σ.nonzero by
    exact this _ (by have := hr.pLarge; omega) le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ => start
  | succ j hj ih =>
    intro hj'
    obtain ⟨σ, hs⟩ := ih (by omega)
    obtain ⟨τ, _, ht⟩ := step j hj hj' σ hs
    exact ⟨τ, ht⟩

/-- Frobenius inverse image, cut out by I^[p] rather than I^ℓ. -/
def frobeniusIdeal (M : Model) (p : ℕ) : Ideal (Ambient (ZMod p)) :=
  Ideal.span {x | ∃ f ∈ ideal M (ZMod p), x = f ^ p}

/-- A lift through (4.2) whose coefficients have been extended to C^[p].
These are sections of the free twisted ambient summands. There is no
conormal correction term in their overlap equality. -/
structure Extended (M : Model) (p : ℕ) where
  n : Fin 4 → ℕ
  x : Fin 4 → Vector5 (ZMod p)
  degree : ∀ r, weight p (ZMod p) (100 * p - p / 20 + n r) (x r)
  agreement : ∀ r s i, ∃ e : ℕ, (X r * X s) ^ e *
    (X s ^ n s * x r i - X r ^ n r * x s i) ∈ frobeniusIdeal M p

/-- The extension restricts in the quotient bundle to Uᵢ^(mp) σ on C_ℓ. -/
def Extended.restricts (w : Extended M p) (σ : Section M p (p / 200)) (i : Fin 4) : Prop :=
  ∀ r, ∃ e : ℕ, (X r ^ e : Ambient (ZMod p)) •
    ((X r ^ σ.n r : Ambient (ZMod p)) • w.x r -
      (X r ^ w.n r * X i ^ (100*p) : Ambient (ZMod p)) • σ.x r)
        ∈ relations M p (ZMod p) (p / 200)

/-- The graph identifying the projected coordinates of the full cone
with Uᵢ^p. Reduction by this ideal interprets the sᵢ,ₐ,ₑ in (4.5). -/
def graph (M : Model) (p : ℕ) : Ideal (Poly M p) :=
  cone M p ⊔ Ideal.span (Set.range fun i => U M p i ^ p - Y M p i)

def asPolynomial (M : Model) (p : ℕ) (x : Vector5 (ZMod p)) : Poly M p :=
  aeval (U M p) (x none) + ∑ i, aeval (U M p) (x (some i)) * V M p i

def Extended.expansion (w : Extended M p) (A : Poly M p) : Prop :=
  Shape M p A ∧ ∀ r, ∃ e : ℕ,
    U M p r ^ e * (U M p r ^ w.n r * A - asPolynomial M p (w.x r)) ∈ graph M p

/-- Two representatives of **one** section. No localized equality from
§5 is assumed here. The two equalities are imposed on all four opens. -/
structure Represents (σ : Section M p (p / 200)) (A : Fin 2 → Poly M p) : Prop where
  nonzero : σ.nonzero
  two : ∀ i : Fin 2, ∃ w : Extended M p,
    w.restricts σ (i.castLE (by decide)) ∧ w.expansion (A i)
  atTarget : eval (point M p) (A 0) ≠ 0

section ExtensionLayers
variable {R : Type} [CommRing R]

/-- Products of total degree n in the pair suffice to kill the entire
ordinary n-th power. The extra factor accounts for the induction step. -/
lemma pairPower (x : Fin 2 → R) (n : ℕ) (c : R)
    (h : ∀ a ≤ n, c * (x 0 ^ a * x 1 ^ (n - a)) = 0) :
    ∀ z ∈ Ideal.span (Set.range x) ^ n, c * z = 0 := by
  induction n generalizing c with
  | zero =>
    have hc : c = 0 := by simpa using h 0 le_rfl
    intro z _
    rw [hc, zero_mul]
  | succ n ih =>
    have step (i : Fin 2) : ∀ z ∈ Ideal.span (Set.range x) ^ n, c * x i * z = 0 := by
      apply ih
      intro a ha
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have hh := h (a+1) (by omega)
        rw [Nat.succ_sub_succ, pow_succ] at hh
        convert hh using 1
        ring
      · have hh := h a (by omega)
        rw [show n+1-a = n-a+1 by omega, pow_succ] at hh
        convert hh using 1
        ring
    change Ideal.span (Set.range x) ^ (n+1) ≤ LinearMap.ker (LinearMap.mul R R c)
    rw [pow_succ, Ideal.mul_le]
    intro z hz b hb
    change c * (z * b) = 0
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [mul_comm z, ← mul_assoc, step _ z hz]
    | zero => simp
    | add y w _ _ hy hw => rw [mul_add, mul_add, hy, hw, zero_add]
    | smul t y _ hy => rw [smul_eq_mul, mul_left_comm z, mul_left_comm c, hy, mul_zero]

/-- An inclusion in a localized ideal persists in each ordinary power. -/
lemma powersNear {k : Type} [CommRing k] {Q I J : Ideal (Ambient k)}
    (hq : Q.IsPrime) (h : I ≤ near hq J) (n : ℕ) : I^n ≤ near hq (J^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact fun _ hx => memNear hq hx
  | succ n ih =>
    rw [pow_succ,pow_succ,Ideal.mul_le]
    intro x hx y hy
    obtain ⟨s,hs,he⟩ := ih hx
    obtain ⟨t,ht,hf⟩ := h hy
    exact ⟨s*t,hq.mul_notMem hs ht,by rw [mul_mul_mul_comm]; exact Ideal.mul_mem_mul he hf⟩

/-- Iterate conormal generation until a power of I is absorbed in F.
This form of Nakayama keeps all denominators outside the given prime. -/
lemma generateNear {k : Type} [CommRing k] {Q I J F : Ideal (Ambient k)}
    (hq : Q.IsPrime) (h : I ≤ near hq (I^2 ⊔ J)) {n : ℕ} (hn : I^n ≤ F) :
    I ≤ near hq (F ⊔ J) := by
  suffices aux : ∀ m : ℕ, I ≤ near hq (I^m ⊔ J) by
    intro x hx
    obtain ⟨u,hu,he⟩ := aux n hx
    exact ⟨u,hu,sup_le_sup_right hn J he⟩
  intro m
  induction m with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,top_sup_eq]
    exact fun x _ => memNear hq (Submodule.mem_top)
  | succ m ih =>
    let N := near hq (I^(m+1) ⊔ J)
    have hJ : J ≤ N := fun _ hx => memNear hq ((show J ≤ I^(m+1) ⊔ J from le_sup_right) hx)
    have h₂ : I^2 ≤ N := by
      rw [sq,Ideal.mul_le]
      intro x hx y hy
      obtain ⟨t,ht,he⟩ := ih hx
      apply cancelNear hq ht
      rw [← mul_assoc]
      apply memNear hq
      have hmul := Ideal.mul_mem_mul he hy
      rw [Ideal.sup_mul,← pow_succ] at hmul
      exact (sup_le_sup_left (Ideal.mul_le_left : J * I ≤ J) _) hmul
    intro x hx
    obtain ⟨u,hu,he⟩ := h hx
    exact cancelNear hq hu (sup_le h₂ hJ he)

/-- Two p-nilpotent normal coordinates kill the power of order 2p−1. -/
lemma pairCutoff (x : Fin 2 → R) (F : Ideal R) (hp : 0 < p) (h : ∀ i, x i ^ p ∈ F) :
    Ideal.span (Set.range x) ^ (2*(p-1)+1) ≤ F := by
  let ρ := Ideal.Quotient.mk F
  have he (i) {n : ℕ} (hn : p ≤ n) : ρ (x i) ^ n = 0 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add,← map_pow,show ρ (x i ^ p) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (h i),
      zero_mul]
  intro z hz
  have hm := Ideal.mem_map_of_mem ρ hz
  rw [Ideal.map_pow,Ideal.map_span,← Set.range_comp] at hm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ρ z = 0
  rw [← one_mul (ρ z)]
  refine pairPower (ρ ∘ x) _ 1 ?_ _ hm
  intro a ha
  simp only [Function.comp_apply,one_mul]
  by_cases h : p ≤ a
  · rw [he 0 h,zero_mul]
  · rw [he 1 (by omega : p ≤ 2*(p-1)+1-a),mul_zero]

/-- On a nonvertex chart the conormal pair bounds the last nonzero
layer of the Frobenius inverse image, as in Proposition 4.3, p. 19. -/
lemma localCutoff [Fact p.Prime] (hb : Bundle M p (ZMod p))
    {Q : Ideal (Ambient (ZMod p))} (hq : Q.IsPrime) (away : ∃ i, X i ∉ Q) :
    ideal M (ZMod p) ^ (2*(p-1)+1) ≤ near hq (frobeniusIdeal M p) := by
  let I := ideal M (ZMod p)
  let F := frobeniusIdeal M p
  have hpow (x) (hx : x ∈ I) : x^p ∈ F := Ideal.subset_span ⟨x,hx,rfl⟩
  by_cases hle : I ≤ Q
  · obtain ⟨f,hf,g,hg,hc,_⟩ := hb Q hq hle away
    let x : Fin 2 → Ambient (ZMod p) := ![reduce (ZMod p) f,reduce (ZMod p) g]
    let J := Ideal.span (Set.range x)
    have gen : I ≤ near hq (I^2 ⊔ J) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨r,hr,rfl⟩
      obtain ⟨u,hu,a,b,t,ht,he⟩ := hc.generate r hr
      apply cancelNear hq hu
      let N := near hq (I^2 ⊔ J)
      have h₁ : u * reduce (ZMod p) r - a * x 0 - b * x 1 ∈ N :=
        ⟨t,ht,(show I^2 ≤ I^2 ⊔ J from le_sup_left) he⟩
      have h₂ (i) : x i ∈ N := memNear hq ((show J ≤ I^2 ⊔ J from le_sup_right)
        (Ideal.subset_span ⟨i,rfl⟩))
      simpa only [sub_add_cancel] using N.add_mem (N.add_mem h₁ (N.mul_mem_left b (h₂ 1)))
        (N.mul_mem_left a (h₂ 0))
    have hj : J ≤ I := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Ideal.subset_span ⟨_,hf,rfl⟩
      · exact Ideal.subset_span ⟨_,hg,rfl⟩
    have hk := pairCutoff x F (Fact.out : p.Prime).pos (fun i =>
      hpow _ (hj (Ideal.subset_span ⟨i,rfl⟩)))
    have hrad : I ≤ F.radical := fun y hy => ⟨p,hpow y hy⟩
    obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad I.fg_of_isNoetherianRing
    have hN := generateNear hq gen hn
    have hJF : (F ⊔ J) ^ (2*(p-1)+1) ≤ F := by
      have step (m : ℕ) : (F ⊔ J)^m ≤ F ⊔ J^m := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ,pow_succ]
          rw [mul_comm ((F ⊔ J)^m)]
          refine (Ideal.mul_mono le_rfl ih).trans ?_
          rw [Ideal.mul_sup,Ideal.sup_mul,Ideal.sup_mul,mul_comm J (J^m)]
          exact sup_le (sup_le (Ideal.mul_le_right.trans le_sup_left)
            (Ideal.mul_le_right.trans le_sup_left))
            (sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right)
      exact (step _).trans (sup_le le_rfl hk)
    intro z hz
    obtain ⟨s,hs,he⟩ := powersNear hq hN _ hz
    exact ⟨s,hs,hJF he⟩
  have hex : ∃ x ∈ I, x ∉ Q := by
    by_contra! h
    exact hle (fun _ hx => h _ hx)
  obtain ⟨x,hx,hout⟩ := hex
  intro y _
  exact ⟨x^p,fun h => hout (hq.mem_of_pow_mem p h),Ideal.mul_mem_right _ _ (hpow x hx)⟩

/-- The last filtration ideal and the Frobenius ideal impose exactly
the same agreement on an overlap. Detect chart vanishing by the
radical of the ideal of denominators. -/
lemma cutoffAgreement [Fact p.Prime] (hb : Bundle M p (ZMod p))
    (r s : Fin 4) (w : Ambient (ZMod p)) :
    (∃ e : ℕ, (X r * X s)^e * w ∈
      ideal M (ZMod p) ^ (2*(p-1)+1) ⊔ frobeniusIdeal M p) ↔
    (∃ e : ℕ, (X r * X s)^e * w ∈ frobeniusIdeal M p) := by
  let F := frobeniusIdeal M p
  let I := ideal M (ZMod p) ^ (2*(p-1)+1)
  let J : Ideal (Ambient (ZMod p)) := {
    carrier := {t | t*w ∈ F}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change (x+y)*w ∈ F
      rw [add_mul]
      exact F.add_mem hx hy
    smul_mem' := by
      intro x y hy
      change (x*y)*w ∈ F
      rw [mul_assoc]
      exact F.mul_mem_left _ hy }
  constructor
  · rintro ⟨e,he⟩
    change X r * X s ∈ J.radical
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro Q hQ
    by_contra hout
    have hq : Q.IsPrime := hQ.2
    have hn : X r ∉ Q := fun h => hout (Ideal.mul_mem_right _ _ h)
    have hle : I ⊔ F ≤ near hq F :=
      sup_le (localCutoff hb hq ⟨r,hn⟩) (fun _ h => memNear hq h)
    obtain ⟨t,ht,hf⟩ := hle he
    exact ht ((hq.mem_or_mem (hQ.1 (show t*(X r*X s)^e ∈ J from
      (show t*(X r*X s)^e*w ∈ F by rwa [mul_assoc])))).resolve_right
        (fun h => hout (hq.mem_of_pow_mem e h)))
  · rintro ⟨e,he⟩
    exact ⟨e,(show F ≤ I ⊔ F from le_sup_right) he⟩

/-- Free coefficients on the intermediate thickening cut out by
I^j + I^[p], still restricting to the specified multiple of σ. -/
def coefficientLayer (σ : Section M p (p/200)) (i : Fin 4) (j : ℕ) : Prop :=
  ∃ (n : Fin 4 → ℕ) (x : Fin 4 → Vector5 (ZMod p)),
    (∀ r, weight p (ZMod p) (100*p-p/20+n r) (x r)) ∧
    (∀ r s k, ∃ e : ℕ, (X r * X s)^e * (X s ^ n s * x r k - X r ^ n r * x s k) ∈
      ideal M (ZMod p)^j ⊔ frobeniusIdeal M p) ∧
    ∀ r, ∃ e : ℕ, (X r ^ e : Ambient (ZMod p)) •
      ((X r ^ σ.n r : Ambient (ZMod p)) • x r -
       (X r ^ n r * X i ^ (100*p) : Ambient (ZMod p)) • σ.x r)
        ∈ relations M p (ZMod p) (p/200)

/-- The last coefficient layer is equivalent to the required extension
on the Frobenius inverse image. Both directions preserve all numerators. -/
lemma lastLayer [Fact p.Prime] (hb : Bundle M p (ZMod p)) (σ : Section M p (p/200))
    (i : Fin 4) : coefficientLayer σ i (2*(p-1)+1) ↔
      ∃ w : Extended M p, w.restricts σ i := by
  constructor
  · rintro ⟨n,x,hd,ha,hr⟩
    exact ⟨⟨n,x,hd,fun r s k => (cutoffAgreement hb r s _).mp (ha r s k)⟩,hr⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.n,w.x,w.degree,fun r s k =>
      (cutoffAgreement hb r s _).mpr (w.agreement r s k),hw⟩

/-- On the first coefficient layer the filtration ideal is the ordinary power. -/
lemma initialLayerIdeal (M : Model) (p : ℕ) :
    ideal M (ZMod p)^(p/200) ⊔ frobeniusIdeal M p = ideal M (ZMod p)^(p/200) := by
  apply sup_eq_left.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  exact (Ideal.pow_le_pow_right (Nat.div_le_self p 200)) (Ideal.pow_mem_pow hf p)

end ExtensionLayers

/-- Free coefficient vectors modulo a layer ideal. Taking a common
power to clear five denominators is equivalent to clearing each one. -/
lemma freeAgreement (I : Ideal (Ambient (ZMod p))) (u : Ambient (ZMod p))
    (x : Vector5 (ZMod p)) :
    (∃ e : ℕ, u^e • x ∈ Submodule.pi Set.univ (fun _ => I)) ↔
      ∀ i, ∃ e : ℕ, u^e * x i ∈ I := by
  constructor
  · rintro ⟨e,he⟩ i
    exact ⟨e,he i (Set.mem_univ _)⟩
  · intro h
    choose e he using h
    let n := Finset.univ.sup e
    refine ⟨n,fun i _ => ?_⟩
    change u^n * x i ∈ I
    have hi : e i ≤ n := Finset.le_sup (Finset.mem_univ i)
    rw [← Nat.sub_add_cancel hi,pow_add,mul_assoc]
    exact I.mul_mem_left _ (he i)

/-- Free twisted coefficients on the indicated ideal, mapping in
the conormal quotient to the same multiple of the original σ. -/
def freeClasses (σ : Section M p (p/200)) (i : Fin 4) (I : Ideal (Ambient (ZMod p))) : Prop :=
  compatibleClasses (V := Vector5 (ZMod p)) (Submodule.pi Set.univ (fun _ => I)) X
    fun r n x => weight p (ZMod p) (100*p-p/20+n) x ∧
      chartFraction (relations M p (ZMod p) (p/200)) (X r) n x =
      chartFraction (relations M p (ZMod p) (p/200)) (X r) (σ.n r)
        ((X i ^ (100*p) : Ambient (ZMod p)) • σ.x r)

/-- Compare the free localized classes with the filtration by ordinary
powers plus the Frobenius ideal in both directions. -/
lemma freeClassesIff (σ : Section M p (p/200)) (i : Fin 4) (j : ℕ) :
    freeClasses σ i (ideal M (ZMod p)^j ⊔ frobeniusIdeal M p) ↔
      coefficientLayer σ i j := by
  rw [freeClasses,compatibleIff,coefficientLayer]
  simp only [freeAgreement,sameChart,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    ← mul_smul]
  constructor
  · rintro ⟨n,x,h,ha⟩
    exact ⟨n,x,fun r => (h r).1,ha,fun r => (h r).2⟩
  · rintro ⟨n,x,hd,ha,h⟩
    exact ⟨n,x,fun r => ⟨hd r,h r⟩,ha⟩

section FreeDescent

variable [Fact p.Prime]

/-- Free coefficients over an extension field. The layer ideal is
extended as a whole. Agreement on this layer has no conormal correction. -/
def freeOver (σ : Section M p (p/200)) (i : Fin 4) (I : Ideal (Ambient (ZMod p)))
    (K : Type) [Field K] [Algebra (ZMod p) K] : Prop :=
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  compatibleClasses (V := Vector5 K) (Submodule.pi Set.univ (fun _ => I.map ι)) X
    fun r n x => weight p K (100*p-p/20+n) x ∧
      chartFraction (relations M p K (p/200)) (X r) n x =
      chartFraction (relations M p K (p/200)) (X r) (σ.n r)
        ((X i ^ (100*p) : Ambient K) • (ι ∘ σ.x r))

/-- Proposition 4.3, p. 19. The geometric and prime-field existence
tests agree for every layer and the very same multiple of σ. -/
lemma freeOver_iff (σ : Section M p (p/200)) (i : Fin 4) (I : Ideal (Ambient (ZMod p)))
    (K : Type) [Field K] [Algebra (ZMod p) K] :
    freeClasses σ i I ↔ freeOver σ i I K := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have he (r) : ι ∘ ((X i ^ (100*p) : Ambient (ZMod p)) • σ.x r) =
      (X i ^ (100*p) : Ambient K) • (ι ∘ σ.x r) := by
    funext j
    simp [ι]
  unfold freeOver freeClasses
  dsimp only
  constructor
  · have h := extensionTransfers (k := ZMod p) (K := K) M p
    apply h.classes
    · exact fun x hx j hj => Ideal.mem_map_of_mem ι (hx j hj)
    rintro r n x ⟨hw,hx⟩
    refine ⟨h.weight hw,?_⟩
    rw [← he]
    exact h.same hx
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  have h := projectionTransfers M p L
  apply h.classes
  · exact fun x hx j hj => (fibrePart_mem_iff I _).mp (hx j hj) L
  rintro r n x ⟨hw,hx⟩
  refine ⟨h.weight hw,?_⟩
  rw [← he] at hx
  have e (v : Vector5 (ZMod p)) : fibrePart L ∘ (ι ∘ v) = v :=
    funext fun j => fibrePart_left L hL _
  have ht := h.same hx
  rwa [e] at ht

/-- Base change identifies the Frobenius inverse image ideal, since
the pth power of a sum in the extended ideal has no mixed terms. -/
lemma frobeniusBaseChange (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Algebra (ZMod p) K] [CharP K p] :
    Ideal.map (MvPolynomial.map (algebraMap (ZMod p) K)) (frobeniusIdeal M p) =
      Ideal.span {x | ∃ f ∈ ideal M K, x = f ^ p} := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  let I := Ideal.map ι (frobeniusIdeal M p)
  have he : Ideal.map ι (ideal M (ZMod p)) = ideal M K := by
    simpa only [pow_one] using fibreIdeal (k := ZMod p) (K := K) M 1
  apply le_antisymm
  · rw [frobeniusIdeal,Ideal.map_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact Ideal.subset_span ⟨ι f,he ▸ Ideal.mem_map_of_mem ι hf,map_pow ι f p⟩
  apply Ideal.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  change f^p ∈ I
  rw [← he,Ideal.map] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [← map_pow]
    exact Ideal.mem_map_of_mem ι (Ideal.subset_span ⟨g,hg,rfl⟩)
  | zero => rw [zero_pow (Fact.out : p.Prime).ne_zero]; exact I.zero_mem
  | add a b _ _ ha hb => rw [add_pow_char]; exact I.add_mem ha hb
  | smul a b _ hb => rw [smul_eq_mul,mul_pow]; exact I.mul_mem_left _ hb

variable {K : Type} [Field K]

/-- Surjectivity on twisted local classes for a quotient of the
free presentation. The source is free modulo I. The target may also
include the conormal relations. -/
def twistedSurjection (p : ℕ) (I : Ideal (Ambient K))
    (N : Submodule (Ambient K) (Vector5 K)) : Prop :=
  (Submodule.pi Set.univ (fun _ => I) : Submodule (Ambient K) (Vector5 K)) ≤ N ∧
  ∀ (n : Fin 4 → ℕ) (x : Fin 4 → Vector5 K),
    (∀ r, weight p K (100*p-p/20+n r) (x r)) →
    (∀ r s, ∃ e : ℕ, ((X r * X s)^e : Ambient K) •
      ((X s ^ n s : Ambient K) • x r - (X r ^ n r : Ambient K) • x s) ∈ N) →
    compatibleClasses (V := Vector5 K) (Submodule.pi Set.univ (fun _ => I)) X
      fun r m y => weight p K (100*p-p/20+m) y ∧
        chartFraction N (X r) m y = chartFraction N (X r) (n r) (x r)

omit [Fact p.Prime] in
/-- Multiplication by a form of degree d shifts each of the five
weights by d, including the p-shifted components. -/
lemma weight_mul {n d : ℕ} {x : Vector5 K} {f : Ambient K}
    (hx : weight p K n x) (hf : f.IsHomogeneous d) : weight p K (d+n) (f • x) := by
  refine ⟨hf.mul hx.1,fun i => ?_⟩
  rcases hx.2 i with h | ⟨h,he⟩
  · exact Or.inl (by simp [h])
  refine Or.inr ⟨by omega,?_⟩
  rw [show d+n-p = d+(n-p) by omega]
  exact hf.mul he

variable [Algebra (ZMod p) K]

/-- The first surjection lifts the given multiple of σ. Both its
twist and overlap equation are checked before taking the lift. -/
lemma initialFreeFromSurjection (σ : Section M p (p/200)) (i : Fin 4)
    (h : twistedSurjection p (ideal M K^(p/200)) (relations M p K (p/200))) :
    freeOver σ i (ideal M (ZMod p)^(p/200)) K := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  let f : Ambient K := X i ^ (100*p)
  let x := fun r => f • (ι ∘ σ.x r)
  have hf : f.IsHomogeneous (100*p) := by simpa using (isHomogeneous_X K i).pow (100*p)
  have ht := extensionTransfers (k := ZMod p) (K := K) M p
  unfold freeOver
  dsimp only
  rw [fibreIdeal]
  apply h.2 σ.n x
  · intro r
    obtain ⟨hn,hd⟩ := σ.degree r
    rw [show 100*p-p/20+σ.n r = 100*p+(σ.n r-p/20) by omega]
    exact weight_mul (ht.weight hd) hf
  intro r s
  obtain ⟨e,he⟩ := σ.agreement r s
  refine ⟨e,?_⟩
  have hi : ι ∘ (((X r * X s)^e : Ambient (ZMod p)) •
      ((X s ^ σ.n s : Ambient (ZMod p)) • σ.x r -
       (X r ^ σ.n r : Ambient (ZMod p)) • σ.x s)) ∈ relations M p K (p/200) := ht.rel he
  convert Submodule.smul_mem _ f hi using 1
  ext k : 1
  simp only [x,Function.comp_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    ι,map_mul,map_pow,map_X,map_sub]
  ring

/-- A lift of the free class across J' ≤ J keeps its restriction
to the conormal quotient because J is already inside the ordinary
layer ideal. -/
lemma nextFreeFromSurjection (σ : Section M p (p/200)) (i : Fin 4)
    (I J : Ideal (Ambient (ZMod p))) (hle : J ≤ ideal M (ZMod p)^(p/200))
    (h : let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
         twistedSurjection p (I.map ι) (Submodule.pi Set.univ (fun _ => J.map ι)))
    (hw : freeOver σ i J K) : freeOver σ i I K := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have hs : J.map ι ≤ ideal M K^(p/200) := by
    rw [← fibreIdeal (k := ZMod p)]
    exact Ideal.map_mono hle
  obtain ⟨n,x,hx,ha⟩ := (compatibleIff ..).mp hw
  obtain ⟨m,y,hy,hb⟩ := (compatibleIff ..).mp (h.2 n x (fun r => (hx r).1) ha)
  apply (compatibleIff ..).mpr
  refine ⟨m,y,fun r => ⟨(hy r).1,Eq.trans ?_ (hx r).2⟩,hb⟩
  obtain ⟨e,he⟩ := (sameChart ..).mp (hy r).2
  exact (sameChart ..).mpr ⟨e,Submodule.subset_span
    (Or.inl fun k => hs (he k (Set.mem_univ _)))⟩

/-- Every successive Frobenius layer is an image of the corresponding
ordinary layer. Equality of two representatives modulo I^(j+1)
implies equality modulo J_(j+1). -/
lemma layerImage (I F : Ideal (Ambient K)) (j : ℕ) :
    (∀ x ∈ I^j ⊔ F, ∃ y ∈ I^j, x-y ∈ I^(j+1) ⊔ F) ∧
      ∀ x y : Ambient K, x-y ∈ I^(j+1) → x-y ∈ I^(j+1) ⊔ F := by
  refine ⟨?_,fun _ _ h => (show I^(j+1) ≤ I^(j+1) ⊔ F from le_sup_left) h⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨y,hy,?_⟩
  rw [add_sub_cancel_left]
  exact (show F ≤ I^(j+1) ⊔ F from le_sup_right) hz


end FreeDescent

section FreeObstructions

variable {K : Type} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Free coefficients lift locally with unchanged numerators. Patching
only requires splitting the difference in the kernel of the given quotient. -/
lemma twistedFromDifference (hr : Reduction M p) {j : ℕ} {I : Ideal (Ambient K)}
    (hi : ideal M K^j ≤ I) {N : Submodule (Ambient K) (Vector5 K)}
    (hle : (Submodule.pi Set.univ (fun _ => I) : Submodule (Ambient K) (Vector5 K)) ≤ N)
    (hd : pencilDifference p (100*p-p/20) 0
      (Submodule.pi Set.univ (fun _ => I)) (N : Set (Vector5 K))) :
    twistedSurjection p I N := by
  let L : Submodule (Ambient K) (Vector5 K) := Submodule.pi Set.univ (fun _ => I)
  have hL (f) (hf : f ∈ ideal M K^j) (v : Vector5 K) : f • v ∈ L :=
    fun _ _ => Ideal.mul_mem_right _ _ (hi hf)
  refine ⟨hle,?_⟩
  intro n x hw ha
  have hd' : pencilDifference p (100*p-p/20) 0 L
      (↑((⊤ : Submodule (Ambient K) (Vector5 K)) ⊓ N) : Set (Vector5 K)) := by
    rwa [top_inf_eq]
  obtain ⟨m,y,hy,he⟩ := (compatibleIff ..).mp (pencilLift hr hL hle hd' n x ha
    (fun r => ⟨n r,x r,trivial,Nat.zero_le _,by simpa using hw r,rfl⟩))
  exact (compatibleIff ..).mpr ⟨m,y,fun r => ⟨by simpa using (hy r).1.2.2,(hy r).2⟩,he⟩

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Only the image of the ordinary normal layer needs to be corrected.
Project its chosen preimage back to the prescribed weight before splitting. -/
lemma imageDifference {j : ℕ} {F : Ideal (Ambient K)} (hf : closedParts F)
    (hd : pencilDifference p (100*p-p/20) 0
      (Submodule.pi Set.univ (fun _ => ideal M K^(j+1)))
      (↑(Submodule.pi Set.univ (fun _ => ideal M K^j) :
        Submodule (Ambient K) (Vector5 K)) : Set (Vector5 K))) :
    pencilDifference p (100*p-p/20) 0
      (Submodule.pi Set.univ (fun _ => ideal M K^(j+1) ⊔ F))
      (↑(Submodule.pi Set.univ (fun _ => ideal M K^j ⊔ F) :
        Submodule (Ambient K) (Vector5 K)) : Set (Vector5 K)) := by
  intro n hn x hx hw
  let t := 100*p-p/20+(n+n)-0
  have aux (i) : ∃ a ∈ ideal M K^j, x i - a ∈ F := by
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (hx i (Set.mem_univ i))
    exact ⟨_,ha,by rw [← he,add_sub_cancel_left]; exact hb⟩
  choose y hy hxy using aux
  have hpart (I : Ideal (Ambient K)) (hc : closedParts I)
      (z : Vector5 K) (hz : ∀ i, z i ∈ I) (i) : weightPart p t z i ∈ I := by
    cases i with
    | none => exact hc _ (hz _) t
    | some i =>
      by_cases h : p ≤ t
      · simpa only [weightPart,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left h] using
          hc _ (hz (some i)) (t-p)
      simp [weightPart,h]
  let y' := weightPart p t y
  have hy' (i) : y' i ∈ ideal M K^j :=
    hpart _ (fun _ hz t => homogeneousComponent_mem_of_mem (layerHomogeneous M K j) hz t) y hy i
  have he (i) : (x-y') i ∈ F := by
    have hx' := hpart F hf (x-y) hxy i
    rw [map_sub,weightPart_of_weight hw,ite_eq_left rfl] at hx'
    exact hx'
  obtain ⟨b,a,ha,c,hc,da,dc,hac⟩ := hd n hn y' (fun i _ => hy' i) (weightPart_degree ..)
  refine ⟨b,a,fun i hi => (show ideal M K^j ≤ ideal M K^j ⊔ F from le_sup_left) (ha i hi),
    c,fun i hi => (show ideal M K^j ≤ ideal M K^j ⊔ F from le_sup_left) (hc i hi),da,dc,?_⟩
  intro i hi
  refine Submodule.mem_sup.mpr ⟨_,hac i hi,_,F.mul_mem_left ((X 0*X 1)^b) (he i),?_⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The Frobenius ideal is generated by homogeneous powers. This uses
the decomposition into ordinary components before taking p-th powers. -/
lemma frobeniusParts (M : Model) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    closedParts (Ideal.span {x | ∃ f ∈ ideal M K, x = f ^ p}) := by
  let F := Ideal.span {x | ∃ f ∈ ideal M K, x = f ^ p}
  have h (f : Ambient K) (hf : f ∈ ideal M K) (a : Ambient K) (t : ℕ) :
      homogeneousComponent t (a*f^p) ∈ F := by
    rw [← sum_homogeneousComponent f,sum_pow_char,Finset.mul_sum,map_sum]
    apply Ideal.sum_mem
    intro m _
    rw [part_mul_form ((homogeneousComponent_isHomogeneous m f).pow p)]
    split
    · have hh := layerHomogeneous M K 1
      rw [pow_one] at hh
      exact F.mul_mem_left _ (Ideal.subset_span
        ⟨_,homogeneousComponent_mem_of_mem hh hf m,rfl⟩)
    exact F.zero_mem
  intro x hx t
  suffices ∀ a : Ambient K, homogeneousComponent t (a*x) ∈ F by simpa using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    exact fun a => h f hf a t
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add,map_add]
    exact F.add_mem (hx a) (hy a)
  | smul a x _ ih => intro c; rw [smul_eq_mul,← mul_assoc]; exact ih _

end FreeObstructions

section PositiveTwists

open ConeBasis
variable {K : Type} [Field K] {n t b w j : ℕ}
  {S L : Submodule (Ambient K) (Vector5 K)}

/-- Correction at one pencil denominator before extracting the
prescribed weight. The correction powers form an increasing family. -/
def correctable (L S : Submodule (Ambient K) (Vector5 K)) (n : ℕ) :
    Submodule (Ambient K) (Vector5 K) where
  carrier := {x | ∀ᶠ b : ℕ in atTop, ∃ a ∈ S, ∃ c ∈ S,
    ((X 0*X 1)^b : Ambient K) • x -
      ((X 1^(b+n) : Ambient K) • a - (X 0^(b+n) : Ambient K) • c) ∈ L}
  zero_mem' := Eventually.of_forall fun _ => ⟨0,S.zero_mem,0,S.zero_mem,by simp⟩
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with b hb hb'
    obtain ⟨a,ha,c,hc,he⟩ := hb
    obtain ⟨u,hu,v,hv,hf⟩ := hb'
    refine ⟨a+u,S.add_mem ha hu,c+v,S.add_mem hc hv,?_⟩
    convert L.add_mem he hf using 1
    simp only [smul_add]
    abel
  smul_mem' := by
    intro f x hx
    filter_upwards [hx] with b hb
    obtain ⟨a,ha,c,hc,he⟩ := hb
    refine ⟨f • a,S.smul_mem _ ha,f • c,S.smul_mem _ hc,?_⟩
    simpa only [smul_sub,smul_comm f] using L.smul_mem f he

/-- One successful correction suffices at every higher denominator. -/
lemma correct_once {x a c : Vector5 K} (ha : a ∈ S) (hc : c ∈ S)
    (he : ((X 0*X 1)^b : Ambient K) • x -
      ((X 1^(b+n) : Ambient K) • a - (X 0^(b+n) : Ambient K) • c) ∈ L) :
    x ∈ correctable L S n := by
  change ∀ᶠ l : ℕ in atTop, ∃ a ∈ S, ∃ c ∈ S, _
  filter_upwards [eventually_ge_atTop b] with l hl
  obtain ⟨d,rfl⟩ : ∃ d, l = d+b := ⟨l-b,by omega⟩
  refine ⟨_,S.smul_mem (X 0^d) ha,_,S.smul_mem (X 1^d) hc,?_⟩
  convert L.smul_mem ((X 0*X 1)^d) he using 1
  simp only [mul_pow,pow_add]
  module

/-- Remove a common padding power after solving a difference. -/
lemma correct_unpad {x : Vector5 K}
    (h : ((X 0*X 1)^b : Ambient K) • x ∈ correctable L S (b+n)) :
    x ∈ correctable L S n := by
  obtain ⟨k,a,ha,c,hc,he⟩ := Eventually.exists h
  exact correct_once (b := k+b) ha hc (by rw [pow_add,mul_smul,add_assoc]; exact he)

/-- Every zero class is correctable. -/
lemma correct_zero (L S : Submodule (Ambient K) (Vector5 K)) (n : ℕ) :
    L ≤ correctable L S n := fun _ hx => correct_once (b := 0) S.zero_mem S.zero_mem
      (by simpa using hx)

/-- A multiple of the first denominator needs no overlap correction. -/
lemma correct_first (L : Submodule (Ambient K) (Vector5 K)) (n : ℕ)
    {x : Vector5 K} (hx : x ∈ S) : (X 0^n : Ambient K) • x ∈ correctable L S n :=
  correct_once (b := 0) S.zero_mem (S.neg_mem hx) (by simp)

/-- Projection of a shifted numerator commutes with the shift. -/
lemma partShift (p : ℕ) (f : Ambient K) (hf : f.IsHomogeneous n) (x : Vector5 K) (t : ℕ) :
    weightPart p (n+t) (f • x) = f • weightPart p t x := by
  obtain ⟨k,hk⟩ := sum_weightPart p x
  rw [← hk,Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightPart_of_weight (weight_smul_form (weightPart_degree ..) hf),
    weightPart_of_weight (weightPart_degree ..)]
  simp only [Nat.add_right_inj]
  split <;> simp

/-- Recover the precise chart weights after correcting ungraded. -/
lemma positiveDifference
    (hs : ∀ x ∈ S, ∀ t, weightPart p t x ∈ S)
    (hl : ∀ x ∈ L, ∀ t, weightPart p t x ∈ L)
    (h : ∀ n, ∀ x ∈ S, weight p K (t+(n+n)) x → x ∈ correctable L S n) :
    pencilDifference p t 0 L (↑S : Set (Vector5 K)) := by
  intro n _ x hx hw
  obtain ⟨b,a,ha,c,hc,he⟩ := Eventually.exists (h n x hx hw)
  refine ⟨b,_,hs a ha (t+(b+n)),_,hs c hc (t+(b+n)),weightPart_degree ..,weightPart_degree ..,?_⟩
  have hz := hl _ he (b+n+(t+(b+n)))
  have hw' : weight p K (b+n+(t+(b+n))) (((X 0*X 1)^b : Ambient K) • x) := by
    rw [show b+n+(t+(b+n)) = (1+1)*b+(t+(n+n)) by omega]
    exact weight_smul_form hw (((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)).pow b)
  rw [map_sub,map_sub,weightPart_of_weight hw',ite_eq_left rfl,
    partShift p _ (by simpa using (isHomogeneous_X K (1 : Fin 4)).pow (b+n)),
    partShift p _ (by simpa using (isHomogeneous_X K (0 : Fin 4)).pow (b+n))] at hz
  exact hz

/-- An extension of modules with surjective pencil differences again
has surjective difference. Both corrections may increase denominators. -/
lemma positiveExtension {U : Submodule (Ambient K) (Vector5 K)} (hle : L ≤ S)
    (hs : ∀ x ∈ S, ∀ t, weightPart p t x ∈ S)
    (hu : ∀ x ∈ U, ∀ t, weightPart p t x ∈ U)
    (h₀ : pencilDifference p t 0 L (↑S : Set (Vector5 K)))
    (h₁ : pencilDifference p t 0 U (↑L : Set (Vector5 K))) :
    pencilDifference p t 0 U (↑S : Set (Vector5 K)) := by
  apply positiveDifference hs hu
  intro n x hx hw
  obtain ⟨b,a,ha,c,hc,da,dc,he⟩ := h₀ n (by omega) x hx hw
  have hw' : weight p K (t+(b+n+(b+n))) (((X 0*X 1)^b : Ambient K) • x -
      ((X 1^(b+n) : Ambient K) • a - (X 0^(b+n) : Ambient K) • c)) := by
    apply (weight_add_sub _ _).2
    · rw [show t+(b+n+(b+n)) = (1+1)*b+(t+(n+n)) by omega]
      exact weight_smul_form hw (((isHomogeneous_X K 0).mul (isHomogeneous_X K 1)).pow b)
    rw [show t+(b+n+(b+n)) = 1*(b+n)+(t+(b+n)) by omega]
    exact (weight_add_sub (weight_smul_form da ((isHomogeneous_X K 1).pow _))
      (weight_smul_form dc ((isHomogeneous_X K 0).pow _))).2
  obtain ⟨k,u,hu',v,hv,_,_,he'⟩ := h₁ _ (by omega) _ he hw'
  apply correct_unpad (b := b)
  apply correct_once (b := k) (S.add_mem (hle hu') (S.smul_mem (X 0^k) ha))
    (S.add_mem (hle hv) (S.smul_mem (X 1^k) hc))
  convert he' using 1
  simp only [pow_add,mul_pow]
  module

variable [Fact p.Prime] [Algebra (ZMod p) K] {T : M.Table}
  {h : M.tables T (((d.size : ℝ)+2)^a)}

/-- Above twist zero the shifted pencil columns leave no overlap
coefficients. This assertion is in the actual projected polynomial ring. -/
lemma scalarPositive (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ f : Ambient K, f.IsHomogeneous (n+n+t) →
      f ∈ ideal M K ⊔ Ideal.span {X 0^n,X 1^n} := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (projectedTail K hm hg hr)
  filter_upwards [eventually_ge_atTop b] with n hn
  intro f hf
  let π := fibreProjection M p K
  let J := Ideal.span {(X 0 : Ambient K)^n,X 1^n}
  have hl (r s : ℕ) (i : Fin M.D) (hd : r+s+T.degree i = n+n+t) :
      ∃ g ∈ J, π g = fibreStandard T p K (r,s,i) := by
    have lift (u v : ℕ) (hu : u+v+T.degree i = n+t) :
        ∃ g : Ambient K, π g = fibreStandard T p K (u,v,i) := by
      have h : fibreStandard T p K (u,v,i) ∈
          (homogeneousSubmodule (Fin 4) K (n+t)).map (fibreProjection M p K).toLinearMap := by
        rw [hb _ (by omega),fibreDegreeSpan K hm hg]
        exact Submodule.subset_span ⟨(u,v,i),hu,rfl⟩
      obtain ⟨g,_,he⟩ := h
      exact ⟨g,he⟩
    by_cases h₀ : n ≤ r
    · obtain ⟨g,eg⟩ := lift (r-n) s (by omega)
      refine ⟨X 0^n*g,Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),?_⟩
      rw [map_mul,eg]
      simpa only [pow_zero,mul_one,zero_add,Nat.add_sub_of_le h₀] using
        fibreShift (p := p) K T (r-n,s,i) n 0
    have h₁ : n ≤ s := by have := (h.2.1 i).1; omega
    obtain ⟨g,eg⟩ := lift r (s-n) (by omega)
    refine ⟨X 1^n*g,Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)),?_⟩
    rw [map_mul,eg]
    simpa only [pow_zero,one_mul,zero_add,Nat.add_sub_of_le h₁] using
      fibreShift (p := p) K T (r,s-n,i) 0 n
  have hle : (homogeneousSubmodule (Fin 4) K (n+n+t)).map π.toLinearMap ≤
      (J.restrictScalars K).map π.toLinearMap := by
    rw [show π = fibreProjection M p K from rfl,hb _ (by omega),fibreDegreeSpan K hm hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨r,s,i⟩,hd,rfl⟩
    exact hl r s i hd
  obtain ⟨g,hg',eg⟩ := hle (show π f ∈ _ from ⟨f,(mem_homogeneousSubmodule _ _).mpr hf,rfl⟩)
  refine Submodule.mem_sup.mpr ⟨f-g,?_,g,hg',sub_add_cancel ..⟩
  rw [geometricProjection hr,Ideal.mem_comap]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (f-g) = 0
  rw [map_sub,show π g = π f from eg,sub_self]

/-- Elements whose every homogeneous multiple of the relevant weight
can be split. This is a polynomial submodule, with no finiteness hypothesis. -/
def positiveKernel (p t : ℕ) (L S : Submodule (Ambient K) (Vector5 K)) :
    Submodule (Ambient K) (Vector5 K) where
  carrier := {x | ∀ (f : Ambient K) (n : ℕ),
    weightPart p (t+(n+n)) (f • x) ∈ correctable L S n}
  zero_mem' := by intros f n; simp
  add_mem' := by
    intro x y hx hy f n
    rw [smul_add,map_add]
    exact Submodule.add_mem _ (hx f n) (hy f n)
  smul_mem' := by intro g x hx f n; rw [← mul_smul]; exact hx _ _

/-- Homogeneous generators of bounded twist on the two charts. -/
def positiveSection (p w : ℕ) (L S : Submodule (Ambient K) (Vector5 K))
    (v : Vector5 K) : Prop :=
  v ∈ S ∧ ∃ b : ℕ, ∃ u ∈ S, weight p K (b+w) v ∧ weight p K (b+w) u ∧
    (X 1^b : Ambient K) • v - (X 0^b : Ambient K) • u ∈ L

/-- A line generated in twist w contributes no obstruction above w.
Remove the chart clearing exponent from both denominators before
applying the scalar computation. -/
lemma positiveSection_mem (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : ∀ f ∈ ideal M K, ∀ x ∈ S, f • x ∈ L) (hw : w < t)
    {v : Vector5 K} (hv : positiveSection p w L S v) :
    v ∈ positiveKernel p t L S := by
  obtain ⟨hv,b,u,hu,dv,du,he⟩ := hv
  intro f n
  rw [weightPart_smul dv]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i hd
  let g := homogeneousComponent (t+(n+n)-(b+w)) f
  obtain ⟨B,hB⟩ := eventually_atTop.mp (scalarPositive (K := K) hm hg hr (Nat.sub_pos_of_lt hw))
  let z := X 0^(b+B) * X 1^B * g
  have dz : z.IsHomogeneous (B+n+(B+n)+(t-w)) := by
    rw [show B+n+(B+n)+(t-w) = 1*(b+B)+1*B+(t+(n+n)-(b+w)) by omega]
    exact (((isHomogeneous_X K 0).pow _).mul ((isHomogeneous_X K 1).pow _)).mul
      (homogeneousComponent_isHomogeneous ..)
  obtain ⟨r,hr',s,hs,ez⟩ := Submodule.mem_sup.mp (hB (B+n) (by omega) z dz)
  obtain ⟨c,a,rfl⟩ := Ideal.mem_span_pair.mp hs
  apply correct_once (b := b+B) (S.smul_mem a hv) (S.neg_mem (S.smul_mem c hu))
  change ((X 0*X 1)^(b+B) : Ambient K) • g • v - _ ∈ L
  have h₀ : (X 0*X 1)^(b+B) * g = X 1^b * (r + (c*X 0^(B+n) + a*X 1^(B+n))) := by
    rw [ez]
    unfold z
    rw [mul_pow,pow_add (X 1)]
    ring
  rw [← mul_smul,h₀]
  convert L.add_mem (L.smul_mem (X 1^b) (hi _ hr' _ hv))
    (L.smul_mem (c*X 0^(B+n)) he) using 1
  simp only [pow_add]
  module

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- The zero class and all homogeneous projections of it contribute
nothing to the correction problem. -/
lemma positiveKernel_zero (hl : ∀ x ∈ L, ∀ t, weightPart p t x ∈ L) :
    L ≤ positiveKernel p t L S :=
  fun _ hx _ _ => correct_zero _ _ _ (hl _ (L.smul_mem _ hx) _)

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Annihilators of homogeneous classes in the correction problem are
homogeneous, even though an arbitrary numerator need not be homogeneous. -/
lemma positiveColon {x : Vector5 K} (hw : weight p K w x) :
    closedParts ((positiveKernel p t L S).colon {x}) := by
  intro f hf r
  rw [Submodule.mem_colon_singleton] at hf ⊢
  intro g n
  have dh := weight_smul_form hw (homogeneousComponent_isHomogeneous r f)
  rw [weightPart_smul dh]
  split
  case isFalse => exact Submodule.zero_mem _
  rename_i hd
  have h := hf (homogeneousComponent (t+(n+n)-(r+w)) g) n
  rw [show t+(n+n) = (t+(n+n)-(r+w))+(r+w) by omega,
    Nat.add_sub_cancel,partShift p _ (homogeneousComponent_isHomogeneous ..),
    weightPart_smul hw,ite_eq_left (by omega),Nat.add_sub_cancel] at h
  exact h

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- A positive-twist obstruction supported at points is zero. After
saturating by the first coordinate, use the stationary cyclic dimension
to write a large pure power of the second coordinate in the first ideal. -/
lemma positiveTorsion (hi : (ideal M K).IsPrime)
    (he : ∀ᶠ u : ℕ in atTop, (cyclicDim (ideal M K) u : ℤ) = (M.D : ℤ)*u + 1 - M.g)
    (J : Ideal (Ambient K)) (hj : closedParts J) (hlt : ideal M K < J)
    {x : Vector5 K} (hx : x ∈ S) (hw : weight p K (t+(n+n)) x)
    (hkill : ∀ f ∈ J, f • x ∈ positiveKernel p t L S) : x ∈ correctable L S n := by
  induction J using IsNoetherian.induction generalizing n x with
  | _ J ih =>
    have hle : J ≤ J.colon {X 0} := fun _ hx =>
      Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_right _ _ hx)
    rcases hle.eq_or_lt with h | h
    · have heq : J.colon {(X 0)^n} = J := by
        ext f
        rw [Submodule.mem_colon_singleton,smul_eq_mul]
        have aux (b : ℕ) : f * X 0^b ∈ J ↔ f ∈ J := by
          induction b with
          | zero => simp
          | succ b ih =>
            rw [pow_succ,← mul_assoc,← smul_eq_mul,← Submodule.mem_colon_singleton,← h,ih]
        exact aux n
      obtain ⟨c,hc⟩ := pencilTorsionTail M hi he J hj hlt
      obtain ⟨d,hd⟩ := eventually_atTop.mp hc
      let b := d+n
      have hd' := cyclicSplit hj (show ((X 0 : Ambient K)^n).IsHomogeneous n by
        simpa using (isHomogeneous_X K (0 : Fin 4)).pow n) d
      rw [heq,hd _ (by omega),hd _ le_rfl] at hd'
      let A := J ⊔ Ideal.span {(X 0)^n}
      have hz : cyclicDim A b = 0 := by unfold A b; omega
      let U := homogeneousSubmodule (Fin 4) K b
      let : Module.Finite K U := Module.Finite.of_fg (homogeneousSubmodule_fg ..)
      have hz' : (cyclicTest A b).range = ⊥ := Submodule.finrank_eq_zero.mp hz
      have hy : (X 1 : Ambient K)^b ∈ A := by
        let v : U := ⟨X 1^b,(mem_homogeneousSubmodule _ _).mpr
          (by simpa using (isHomogeneous_X K (1 : Fin 4)).pow b)⟩
        apply (cyclicTest_zero A v).mp
        exact LinearMap.range_eq_bot.mp hz' ▸ rfl
      obtain ⟨j,hj',k,hk,he'⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hk
      let g := homogeneousComponent d a
      have hg : g.IsHomogeneous d := homogeneousComponent_isHomogeneous ..
      have hb : (X 1 : Ambient K)^b - g * X 0^n ∈ J := by
        have hz := congrArg (homogeneousComponent b) he'
        have hy' : ((X 1 : Ambient K)^b).IsHomogeneous b := by
          simpa using (isHomogeneous_X K (1 : Fin 4)).pow b
        rw [map_add,part_mul_form (show ((X 0 : Ambient K)^n).IsHomogeneous n by
          simpa using (isHomogeneous_X K (0 : Fin 4)).pow n),ite_eq_left (by unfold b; omega),
          homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hy'),ite_eq_left rfl,
          show b-n = d by unfold b; omega] at hz
        rw [← hz,show g = homogeneousComponent d a from rfl,add_sub_cancel_right]
        exact hj _ hj' _
      let f := X 0^b * (X 1^b - g*X 0^n)
      have hf : f.IsHomogeneous (b+b) := by
        have hX (i : Fin 4) (m : ℕ) : ((X i : Ambient K)^m).IsHomogeneous m := by
          simpa using (isHomogeneous_X K i).pow m
        exact (hX 0 b).mul ((hX 1 b).sub (hg.mul (hX 0 n)))
      have hz := hkill f (Ideal.mul_mem_left _ _ hb) 1 (b+n)
      rw [one_smul,show t+(b+n+(b+n)) = b+b+(t+(n+n)) by omega,
        weightPart_of_weight (weight_smul_form hw hf),ite_eq_left rfl] at hz
      apply correct_unpad (b := b)
      convert (correctable L S (b+n)).add_mem hz
        (correct_first L (b+n) (S.smul_mem g hx)) using 1
      unfold f
      simp only [mul_pow,pow_add]
      module
    apply correct_unpad (b := 1)
    rw [pow_one]
    refine ih _ h (closedParts_split hj (isHomogeneous_X K 0)).2 (hlt.trans h)
      (S.smul_mem _ hx) ?_ ?_
    · rw [show t+(1+n+(1+n)) = 1+1+(t+(n+n)) by omega]
      exact weight_smul_form hw ((isHomogeneous_X K 0).mul (isHomogeneous_X K 1))
    intro f hf
    rw [← mul_smul,← mul_assoc,mul_comm _ (X 1),mul_smul]
    exact Submodule.smul_mem _ _ (hkill _ (Submodule.mem_colon_singleton.mp hf))

/-- Generic generation suffices on a reduced layer: the residual
cokernel, supported at points, has no remaining obstruction. -/
lemma positiveGeneric (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) (hs : ∀ x ∈ S, ∀ t, weightPart p t x ∈ S)
    (hl : ∀ x ∈ L, ∀ t, weightPart p t x ∈ L)
    (hI : ∀ f ∈ ideal M K, ∀ x ∈ S, f • x ∈ L)
    (hgen : S ≤ nearVectors hi (positiveKernel p t L S)) :
    pencilDifference p t 0 L (↑S : Set (Vector5 K)) := by
  apply positiveDifference hs hl
  intro n x hx hw
  obtain ⟨r,hr',hrx⟩ := hgen hx
  have hle : ideal M K ≤ (positiveKernel p t L S).colon {x} := fun _ hf =>
    Submodule.mem_colon_singleton.mpr (positiveKernel_zero hl (hI _ hf _ hx))
  have hlt := lt_of_le_of_ne hle fun e => hr' (e.symm ▸
    (show r ∈ (positiveKernel p t L S).colon {x} from Submodule.mem_colon_singleton.mpr hrx))
  exact positiveTorsion hi (cyclicProjected hm hg hr) _ (positiveColon hw) hlt hx hw
    (fun _ h => Submodule.mem_colon_singleton.mp h)

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Weight projections preserve a module after multiplication by an
ordinary layer ideal. -/
lemma productParts (M : Model) (j : ℕ) (hs : ∀ x ∈ S, ∀ t, weightPart p t x ∈ S)
    (x : Vector5 K) (hx : x ∈ ideal M K^j • S) (t : ℕ) :
    weightPart p t x ∈ ideal M K^j • S := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y hy
    obtain ⟨b,hb⟩ := sum_weightPart p y
    rw [← hb,Finset.smul_sum,map_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [weightPart_smul (weightPart_degree ..)]
    split
    · exact Submodule.smul_mem_smul
        (homogeneousComponent_mem_of_mem (layerHomogeneous M K j) ha _) (hs _ hy _)
    exact Submodule.zero_mem _
  intro a b ha hb
  rw [map_add]
  exact Submodule.add_mem _ ha hb

/-- The filtration on a free or conormal kernel, keeping U fixed. -/
def normalStep (I : Ideal (Ambient K)) (U D : Submodule (Ambient K) (Vector5 K)) (j : ℕ) :=
  U ⊔ I^j • D

variable {U D : Submodule (Ambient K) (Vector5 K)}

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Homogeneity of each filtration term. -/
lemma stepParts (M : Model) (j : ℕ)
    (hu : ∀ x ∈ U, ∀ t, weightPart p t x ∈ U)
    (hd : ∀ x ∈ D, ∀ t, weightPart p t x ∈ D) :
    ∀ x ∈ normalStep (ideal M K) U D j, ∀ t,
      weightPart p t x ∈ normalStep (ideal M K) U D j := by
  intro x hx t
  obtain ⟨u,hu',v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,hu u hu' t,_,productParts M j hd _ hv t,rfl⟩

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- The next term absorbs multiplication by the reduced ideal. -/
lemma stepAction (I : Ideal (Ambient K)) (U D : Submodule (Ambient K) (Vector5 K))
    (j : ℕ) (f : Ambient K) (hf : f ∈ I) (x : Vector5 K)
    (hx : x ∈ normalStep I U D j) : f • x ∈ normalStep I U D (j+1) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  rw [smul_add]
  refine Submodule.mem_sup.mpr ⟨_,U.smul_mem _ hu,_,?_,rfl⟩
  rw [pow_succ']
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha y hy
    rw [← mul_smul]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hf ha) hy
  intro a b ha hb
  rw [smul_add]
  exact Submodule.add_mem _ ha hb

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- A section of the normal power and a section of the coefficient
kernel multiply to a section on the corresponding graded factor. -/
lemma productSection {I : Ideal (Ambient K)} {f : Ambient K} {x : Vector5 K}
    (hf : normalNumerator I j (8*j) f) (hx : positiveSection p w U D x) :
    positiveSection p (8*j+w) (normalStep I U D (j+1)) (normalStep I U D j) (f • x) := by
  obtain ⟨hf,b,g,hg,df,dg,he⟩ := hf
  obtain ⟨hx,c,y,hy,dx,dy,he'⟩ := hx
  have hle : I^j • D ≤ normalStep I U D j := le_sup_right
  refine ⟨hle (Submodule.smul_mem_smul hf hx),b+c,_,hle (Submodule.smul_mem_smul hg hy),
    ?_,?_,?_⟩
  · rw [add_add_add_comm]; exact weight_smul_form dx df
  · rw [add_add_add_comm]; exact weight_smul_form dy dg
  refine Submodule.mem_sup.mpr ⟨_,U.smul_mem (X 1^b*f) he',_,
    Submodule.smul_mem_smul he (D.smul_mem (X 0^c) hy),?_⟩
  simp only [pow_add]
  module

/-- On either coefficient kernel a twist larger than 8j+w is enough
for the j-th factor. Generation is needed only at the geometric generic
point, and the two denominator exponents are allowed to grow. -/
lemma stepDifference (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime)
    (hgen : ideal M K ≤ near hi (ideal M K^2 ⊔
      Ideal.span {f | normalNumerator (ideal M K) 1 8 f}))
    (hu : ∀ x ∈ U, ∀ t, weightPart p t x ∈ U)
    (hd : ∀ x ∈ D, ∀ t, weightPart p t x ∈ D)
    (hv : D ≤ nearVectors hi (U ⊔ Submodule.span (Ambient K) {x |
      ∃ w' ≤ w, positiveSection p w' U D x}))
    (ht : 8*j+w < t) :
    pencilDifference p t 0 (normalStep (ideal M K) U D (j+1))
      (↑(normalStep (ideal M K) U D j) : Set (Vector5 K)) := by
  let I := ideal M K
  let L := normalStep I U D (j+1)
  let S := normalStep I U D j
  let N := positiveKernel p t L S
  have hl : L ≤ N := positiveKernel_zero (stepParts M _ hu hd)
  have hu' : U ≤ N := le_trans (show U ≤ L from le_sup_left) hl
  have hn : N ≤ nearVectors hi N := fun x hx =>
    ⟨1,fun h => hi.ne_top ((Ideal.eq_top_iff_one _).mpr h),by rwa [one_smul]⟩
  have ha := stepAction I U D j
  apply positiveGeneric hm hg hr hi (stepParts M _ hu hd) (stepParts M _ hu hd) ha
  refine sup_le (hu'.trans hn) (Submodule.smul_le.mpr ?_)
  intro f hf x hx
  obtain ⟨a,ha',he⟩ := normalPowers hi hgen j hf
  obtain ⟨r,hr',g,hg',he⟩ := Submodule.mem_sup.mp he
  obtain ⟨b,hb,hbx⟩ := hv hx
  refine ⟨a*b,hi.mul_notMem ha' hb,?_⟩
  rw [← mul_smul,mul_right_comm,mul_smul,← he,add_smul]
  refine N.add_mem (hl ((show I^(j+1) • D ≤ L from le_sup_right)
    (Submodule.smul_mem_smul hr' (D.smul_mem _ hx)))) ?_
  clear he
  induction hg' using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => rw [add_smul]; exact N.add_mem hy hz
  | smul c y _ hy => rw [smul_eq_mul,mul_smul]; exact N.smul_mem _ hy
  | mem g hg' =>
    obtain ⟨u,hu'',v,hv',e⟩ := Submodule.mem_sup.mp hbx
    rw [← e,smul_add]
    refine N.add_mem (hu' (U.smul_mem _ hu'')) ?_
    clear e
    induction hv' using Submodule.span_induction with
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact N.add_mem hy hz
    | smul c y _ hy => rw [smul_comm]; exact N.smul_mem _ hy
    | mem y hy =>
      obtain ⟨w',hw',hy⟩ := hy
      exact positiveSection_mem hm hg hr ha (by omega : 8*j+w' < t) (productSection hg' hy)

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Multiplication by an ideal in the free coefficient module is
coordinatewise membership. -/
lemma freeProduct (I : Ideal (Ambient K)) :
    I • (⊤ : Submodule (Ambient K) (Vector5 K)) =
      Submodule.pi Set.univ (fun _ => I) := by
  apply le_antisymm
  · exact Submodule.smul_le.mpr fun f hf x _ i _ => Ideal.mul_mem_right _ _ hf
  intro x hx
  rw [show x = ∑ i, x i • (Pi.single i 1 : Vector5 K) from by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i (Set.mem_univ i)) trivial

omit [Fact p.Prime] [Algebra (ZMod p) K] in
/-- Each free coordinate is a global section of twist zero or p. -/
lemma freeSection (p : ℕ) (K : Type) [Field K] (i : Option (Fin 4)) :
    ∃ w ≤ p, positiveSection p w ⊥ ⊤ (Pi.single i 1 : Vector5 K) := by
  suffices ∃ w ≤ p, weight p K w (Pi.single i 1) by
    obtain ⟨w,hw,hd⟩ := this
    exact ⟨w,hw,trivial,0,Pi.single i 1,trivial,by simpa,by simpa,by simp⟩
  cases i with
  | none => exact ⟨0,by omega,by simpa using isHomogeneous_one (Fin 4) K,fun _ => Or.inl (by simp)⟩
  | some i =>
    refine ⟨p,le_rfl,by simp [isHomogeneous_zero],fun j => ?_⟩
    by_cases h : j = i
    · subst j; exact Or.inr ⟨le_rfl,by simpa using isHomogeneous_one (Fin 4) K⟩
    exact Or.inl (by simp [h])

/-- Both free twists are large enough for every ordinary layer up to
the two-parameter Frobenius cutoff. -/
lemma freeDifference (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime)
    (hgen : ideal M K ≤ near hi (ideal M K^2 ⊔
      Ideal.span {f | normalNumerator (ideal M K) 1 8 f}))
    (hj : j ≤ 2*(p-1)) :
    pencilDifference p (100*p-p/20) 0
      (Submodule.pi Set.univ (fun _ => ideal M K^(j+1)))
      (↑(Submodule.pi Set.univ (fun _ => ideal M K^j) :
        Submodule (Ambient K) (Vector5 K)) : Set (Vector5 K)) := by
  have hu : ∀ x ∈ (⊥ : Submodule (Ambient K) (Vector5 K)), ∀ t, weightPart p t x ∈
      (⊥ : Submodule (Ambient K) (Vector5 K)) := by simp
  have hd : ∀ x ∈ (⊤ : Submodule (Ambient K) (Vector5 K)), ∀ t, weightPart p t x ∈
      (⊤ : Submodule (Ambient K) (Vector5 K)) := by simp
  have hv : (⊤ : Submodule (Ambient K) (Vector5 K)) ≤ nearVectors hi
      (⊥ ⊔ Submodule.span (Ambient K) {x | ∃ w ≤ p, positiveSection p w ⊥ ⊤ x}) := by
    intro x hx
    refine ⟨1,fun h => hi.ne_top ((Ideal.eq_top_iff_one _).mpr h),?_⟩
    rw [one_smul,bot_sup_eq,show x = ∑ i, x i • (Pi.single i 1 : Vector5 K) from by
      funext j; simp [Finset.sum_apply,Pi.single_apply,mul_ite]]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (freeSection p K i))
  simpa only [normalStep,bot_sup_eq,freeProduct] using
    stepDifference hm hg hr hi hgen hu hd hv
      (by have := hr.pLarge; omega : 8*j+p < 100*p-p/20)

omit [Algebra (ZMod p) K] in
/-- A homogeneous conormal numerator over the prime field lifts to
an integral equation of the same degree by flat graded reduction. -/
lemma liftNormal (hm : M.Valid d a) {f : Ambient (ZMod p)} (hf : f ∈ ideal M (ZMod p))
    (hd : f.IsHomogeneous n) :
    ∃ F ∈ Equations M, F.IsHomogeneous n ∧ reduce (ZMod p) F = f := by
  let ι := MvPolynomial.map (σ := Fin 4) (Int.castRingHom (ZMod p))
  rw [← idealMap,Ideal.mem_map_iff_of_surjective ι
    (MvPolynomial.map_surjective _ ZMod.intCast_surjective)] at hf
  obtain ⟨F,hF,rfl⟩ := hf
  refine ⟨homogeneousComponent n F,⟨⟨n,homogeneousComponent_isHomogeneous ..⟩,?_⟩,
    homogeneousComponent_isHomogeneous ..,?_⟩
  · rw [integralKernel hm] at hF
    have hF' : inFull M F ∈ M.ideal := Ideal.Quotient.eq_zero_iff_mem.mp
      (show M.classOf (inFull M F) = 0 by rw [classInFull]; exact hF)
    change SixStep.ev (LocalizedRows.projected M) _ = 0
    rw [← classInFull,componentFull]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (homogeneousComponent_mem_of_mem (idealHomogeneous hm.bounds) hF' n)
  have he : ι (homogeneousComponent n F) = homogeneousComponent n (ι F) := by
    rw [← sum_homogeneousComponent F]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem m F),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
        ((homogeneousComponent_isHomogeneous m F).map (Int.castRingHom (ZMod p))))]
    split <;> simp [ι]
  exact he.trans (by rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hd),
    ite_eq_left rfl])

variable [CharP K p] {W : RingP M p} {A : Fin 2 → Fin 4 → RingP M p}

/-- The five free coordinates modulo the last ordinary power. -/
abbrev freeLast (M : Model) (p : ℕ) (K : Type) [Field K] :
    Submodule (Ambient K) (Vector5 K) :=
  Submodule.pi Set.univ (fun _ => ideal M K^(p/200))

/-- The Witt lift of a conormal section has twist 8p. The agreement
uses the whole semilinear rule, including the carry in the first slot. -/
lemma wittNormalSection (hm : M.Valid d a) (hr : Reduction M p)
    {f : Ambient (ZMod p)} (hf : normalNumerator (ideal M (ZMod p)) 1 8 f) :
    ∃ F ∈ Equations M, reduce (ZMod p) F = f ∧ positiveSection p (8*p) (freeLast M p K)
      (relations M p K (p/200)) (vector p K F) := by
  obtain ⟨hf,b,g,hg,df,dg,he⟩ := hf
  rw [pow_one] at hf hg
  obtain ⟨F,hF,dF,rfl⟩ := liftNormal hm hf df
  obtain ⟨G,hG,dG,rfl⟩ := liftNormal hm hg dg
  have hv (H) (hh : H ∈ Equations M) : vector p K H ∈ relations M p K (p/200) :=
    Submodule.subset_span (Or.inr ⟨H,hh,rfl⟩)
  refine ⟨F,hF,rfl,hv _ hF,b*p,_,hv _ hG,?_,?_,?_⟩
  · simpa only [mul_comm p (b+8),add_mul] using vectorWeight dF p K
  · simpa only [mul_comm p (b+8),add_mul] using vectorWeight dG p K
  intro i _
  have hzero := primePullback hr hG hG hF (X 1^b) (X 0^b) 0 (by simpa using he) i
  have h := extendIdeal (algebraMap (ZMod p) K) _ hzero
  simp only [map_sub,map_mul,map_pow,map_X,mapWittVector,
    zero_pow (Fact.out : p.Prime).ne_zero,zero_mul,sub_zero,← pow_mul] at h
  exact h

omit [CharP K p] [Algebra (ZMod p) K] in
/-- A cleared expression in the two fixed rows, retaining the multipliers
for taking Frobenius powers. The error is in the ordinary square. -/
lemma normalCombination (hm : M.Valid d a) (hr : Reduction M p)
    (ht : tableTangent M p W A) (hx : (X 0 : Ambient (ZMod p)) ∉ ideal M (ZMod p))
    {H : IntegralForm} (hh : H ∈ Equations M) :
    ∃ f g : Ambient (ZMod p), normalNumerator (ideal M (ZMod p)) 1 8 f ∧
      normalNumerator (ideal M (ZMod p)) 1 8 g ∧ ∃ u ∉ ideal M (ZMod p),
        ∃ a b : Ambient (ZMod p), u * reduce (ZMod p) H - a*f - b*g ∈ ideal M (ZMod p)^2 := by
  let : (idealP M p).IsPrime := hr.fullCone
  let I := ideal M (ZMod p)
  have hi := (projectedGeneric hm hr).1
  obtain ⟨b,f,hf,ef⟩ := rowSection hm hr ht 0
  obtain ⟨c,g,hg,eg⟩ := rowSection hm hr ht 1
  have hf' : f ∈ I := by simpa using hf.1
  have hg' : g ∈ I := by simpa using hg.1
  obtain ⟨n,u,eu⟩ := inverseClass 0 (hr.inverse 0) W
  have h₀ : projectP M p 0 ≠ 0 := by
    intro hz
    apply hx
    rw [← hr.projected,RingHom.mem_ker]
    simpa using hz
  have hu : u ∉ I := by
    intro h
    have hz : normalEval M p u = 0 := by
      change u ∈ ideal M (ZMod p) at h
      rw [← hr.projected] at h
      exact h
    exact mul_ne_zero (pow_ne_zero _ h₀) ht.1 (eu.symm.trans hz)
  let z := reduce (ZMod p) H
  have hz : z ∈ I := Ideal.subset_span ⟨_,hh,rfl⟩
  let d := X 0^(b+c) * u
  let v := X 0^(n+c) * pderiv 2 z
  let w := X 0^(n+b) * pderiv 3 z
  have hres : d*z-v*f-w*g ∈ I :=
    I.sub_mem (I.sub_mem (I.mul_mem_left _ hz) (I.mul_mem_left _ hf')) (I.mul_mem_left _ hg')
  have hd (l : Fin 4) : coneGradient M p (d*z-v*f-w*g) l = 0 := by
    have sub (x y) : coneGradient M p (x-y) l =
        coneGradient M p x l - coneGradient M p y l := by simp [coneGradient]
    rw [sub,sub,coneGradient_mul hr hz,coneGradient_mul hr hf',coneGradient_mul hr hg',ef,eg]
    have he : W * coneGradient M p z l =
        coneGradient M p z 2 * normalRows W A 0 l + coneGradient M p z 3 * normalRows W A 1 l :=
      normalRows_span ht hh l
    unfold d v w
    simp only [normalEval,coneGradient,map_mul,map_pow,aeval_X,eu,pow_add] at he ⊢
    linear_combination (projectP M p 0^b*projectP M p 0^c*projectP M p 0^n)*he
  obtain ⟨s,hs⟩ := gradientZero hm hr hres hd 0
  have hd' : d ∉ I := hi.mul_notMem (fun h => hx (hi.mem_of_pow_mem _ h)) hu
  refine ⟨f,g,hf,hg,X 0^s*d,hi.mul_notMem (fun h => hx (hi.mem_of_pow_mem s h)) hd',
    X 0^s*v,X 0^s*w,?_⟩
  simpa only [mul_sub,← mul_assoc] using hs

/-- Generic generation of the full conormal kernel in twist 8p. No
component, including the first, is dropped on the thickening. -/
lemma wittNormalSpan (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) (ht : tableTangent M p W A) :
    relations M p K (p/200) ≤ nearVectors hi (freeLast M p K ⊔
      Submodule.span (Ambient K) {x | ∃ w ≤ 8*p, positiveSection p w (freeLast M p K)
        (relations M p K (p/200)) x}) := by
  let ι := MvPolynomial.map (σ := Fin 4) (algebraMap (ZMod p) K)
  have he : Ideal.map ι (ideal M (ZMod p)) = ideal M K := by
    simpa only [pow_one] using fibreIdeal (k := ZMod p) (K := K) M 1
  obtain ⟨L,hL⟩ := (Algebra.linearMap (ZMod p) K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) K).injective)
  have hsurv (s : Ambient (ZMod p)) (hs : s ∉ ideal M (ZMod p)) : ι s ∉ ideal M K := by
    intro hz
    rw [← he] at hz
    have h := (fibrePart_mem_iff _ _).mp hz L
    exact hs (by simpa only [ι,fibrePart_left L hL] using h)
  apply Submodule.span_le.mpr
  rintro x (hx | ⟨H,hH,rfl⟩)
  · refine ⟨1,fun h => hi.ne_top ((Ideal.eq_top_iff_one _).mpr h),?_⟩
    rw [one_smul]
    exact Submodule.mem_sup_left (fun i _ => hx i)
  obtain ⟨f,g,hf,hg',u,hu,a,b,eh⟩ :=
    normalCombination hm hr ht (fibrePencil_nonzero hm hg hr) hH
  obtain ⟨F,hF,rfl,dF⟩ := wittNormalSection (K := K) hm hr hf
  obtain ⟨G,hG,rfl,dG⟩ := wittNormalSection (K := K) hm hr hg'
  have hz : (ι u^p) • vector p K H - (ι a^p) • vector p K F - (ι b^p) • vector p K G ∈
      freeLast M p K := by
    intro i _
    have h := extendIdeal (algebraMap (ZMod p) K) _ (primePullback hr hF hG hH u a b eh i)
    simp only [map_sub,map_mul,map_pow,mapWittVector] at h
    exact h
  refine ⟨ι u^p,fun h => hsurv u hu (hi.mem_of_pow_mem p h),Submodule.mem_sup.mpr
    ⟨_,hz,_,Submodule.add_mem _ (Submodule.smul_mem _ (ι b^p)
      (Submodule.subset_span ⟨8*p,le_rfl,dG⟩)) (Submodule.smul_mem _ (ι a^p)
      (Submodule.subset_span ⟨8*p,le_rfl,dF⟩)),?_⟩⟩
  abel

/-- Successive normal factors lift the coefficient representative from
the relation quotient to the five free coefficients modulo I^ℓ. -/
lemma wittDifference (hm : M.Valid d a) (hg : Good h p) (hr : Reduction M p)
    (hi : (ideal M K).IsPrime) (ht : tableTangent M p W A) :
    pencilDifference p (100*p-p/20) 0 (freeLast M p K)
      (↑(relations M p K (p/200)) : Set (Vector5 K)) := by
  let I := ideal M K
  let U := freeLast M p K
  let D := relations M p K (p/200)
  let s := normalStep I U D
  have hU : ∀ x ∈ U, ∀ t, weightPart p t x ∈ U := by
    unfold U freeLast
    rw [← freeProduct]
    exact productParts M _ (by simp)
  have hD : ∀ x ∈ D, ∀ t, weightPart p t x ∈ D :=
    (weightedRelations (K := K) M (by omega : p/200 ≤ p)).2
  have hs (j : ℕ) : ∀ x ∈ s j, ∀ t, weightPart p t x ∈ s j := stepParts M j hU hD
  have he : s (p/200) = U := by
    unfold s normalStep
    rw [sup_eq_left]
    exact Submodule.smul_le.mpr fun f hf x hx i _ => Ideal.mul_mem_right _ _ hf
  have h₀ : s 0 = D := by
    unfold s normalStep
    rw [pow_zero,one_smul,sup_eq_right]
    exact fun x hx => Submodule.subset_span (Or.inl fun i => hx i (Set.mem_univ _))
  have hgen := geometricNormalSections hm hg hr ht hi
  have hv := wittNormalSpan hm hg hr hi ht
  have hp := hr.pLarge
  have hall (j : ℕ) (hj : j ≤ p/200) :
      pencilDifference p (100*p-p/20) 0 U (↑(s j) : Set (Vector5 K)) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [he]
      exact positiveDifference hU hU (fun n x hx _ => correct_zero _ _ n hx)
    | of_succ j hj ih =>
      have hle : s (j+1) ≤ s j := by
        refine sup_le_sup le_rfl (Submodule.smul_le.mpr ?_)
        exact fun _ hf _ hx => Submodule.smul_mem_smul
          (Ideal.pow_le_pow_right (Nat.le_succ j) hf) hx
      exact positiveExtension hle (hs j) hU
        (stepDifference hm hg hr hi hgen hU hD hv (by omega)) ih
  simpa only [h₀] using hall 0 (Nat.zero_le _)

end PositiveTwists

/-- Twist (4.2) and extend from C_ℓ to C^[p]. -/
theorem extendCoefficients (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, Reduction M p → Bundle M p (ZMod p) →
      ∀ σ : Section M p (p / 200), ∀ i : Fin 2, ∃ w : Extended M p,
        w.restricts σ (i.castLE (by decide)) := by
  -- Proposition 4.3, p. 19. Separate the ordinary conormal lift from
  -- the free restrictions for J_j, which keep the same multiple of σ.
  obtain ⟨T,hT⟩ := hm.freeBasis
  filter_upwards [eventually_gt_atTop M.D,geometricProjectedPrime hm,ConeBasis.eventuallyGood hT,
    tangentTail hm hT] with p hD hi hg ht
  intro hr hb σ i
  let : Fact p.Prime := ⟨hr.prime⟩
  let K := AlgebraicClosure (ZMod p)
  have hprime : (ideal M K).IsPrime := hi hr
  have hbundle : Bundle M p K := (lemma41 hm hr).2
  let k : Fin 4 := i.castLE (by decide)
  have hp := hr.pLarge
  apply (lastLayer hb σ k).mp
  suffices lifts : coefficientLayer σ k (p/200) ∧
      (∀ j, p/200 ≤ j → j ≤ 2*(p-1) → coefficientLayer σ k j →
        coefficientLayer σ k (j+1)) by
    suffices ∀ j, p/200 ≤ j → j ≤ 2*(p-1)+1 → coefficientLayer σ k j from
      this _ (by omega) le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => lifts.1
    | succ j hj ih => exact fun h => lifts.2 j hj (by omega) (ih (by omega))
  have htwist (j : ℕ) (hj : j < p/200) :
      26*p+26*j+2 < 6*(100*p-p/20) := by omega
  have hfree (j : ℕ) (hj : j ≤ 2*(p-1)) :
      26*j+2 < 6*(100*p-p/20-p) := by omega
  simp only [← freeClassesIff]
  rw [initialLayerIdeal]
  simp only [freeOver_iff (K := K)]
  have hF := frobeniusBaseChange M p K
  let F : Ideal (Ambient K) := Ideal.span {x | ∃ f ∈ ideal M K, x = f ^ p}
  let J (j : ℕ) := ideal M K ^ j ⊔ F
  have hquot := layerImage (ideal M K) F
  suffices surjections :
      twistedSurjection p (ideal M K^(p/200)) (relations M p K (p/200)) ∧
      ∀ j, p/200 ≤ j → j ≤ 2*(p-1) →
        twistedSurjection p (J (j+1)) (Submodule.pi Set.univ (fun _ => J j)) by
    refine ⟨initialFreeFromSurjection σ k surjections.1,?_⟩
    intro j hj hu
    apply nextFreeFromSurjection
    · exact sup_le (Ideal.pow_le_pow_right hj) (sup_eq_left.mp (initialLayerIdeal M p))
    dsimp only
    rw [Ideal.map_sup,Ideal.map_sup,fibreIdeal,fibreIdeal,hF]
    exact surjections.2 j hj hu
  -- Work on the ordinary layers before taking their Frobenius images.
  let U (j : ℕ) : Submodule (Ambient K) (Vector5 K) :=
    Submodule.pi Set.univ (fun _ => ideal M K ^ j)
  suffices differences :
      pencilDifference p (100*p-p/20) 0 (U (p/200))
        (↑(relations M p K (p/200)) : Set (Vector5 K)) ∧
      ∀ j, p/200 ≤ j → j ≤ 2*(p-1) →
        pencilDifference p (100*p-p/20) 0 (U (j+1)) (↑(U j) : Set (Vector5 K)) by
    constructor
    · apply twistedFromDifference hr (j := p/200) le_rfl _ differences.1
      exact fun x hx => Submodule.subset_span (Or.inl fun i => hx i (Set.mem_univ _))
    intro j hj hu
    refine twistedFromDifference hr (j := j+1) le_sup_left ?_
      (imageDifference (frobeniusParts M p K) (differences.2 j hj hu))
    intro v hv i hi
    exact (show J (j+1) ≤ J j from sup_le_sup_right (Ideal.pow_le_pow_right (Nat.le_succ j)) F)
      (hv i hi)
  obtain ⟨W,A,ht⟩ := ht hg
  exact ⟨wittDifference hm hg hr hprime ht,fun j _ hj =>
    freeDifference hm hg hr hprime (geometricNormalSections hm hg hr ht hprime) hj⟩

section Residues

open ConeBasis
variable [Fact p.Prime]

/-- A tuple in the p-box viewed as a monomial exponent. -/
def boxExp (α : Fin 4 → Fin p) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (α i).val

/-- Remainders of the four first-slot exponents. -/
def remainders (p : ℕ) [Fact p.Prime] (m : Fin 4 →₀ ℕ) : Fin 4 → Fin p :=
  fun i => ⟨m i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩

/-- The exponents transferred to the cone by the graph relations. -/
def quotients (p : ℕ) (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m i / p

/-- Euclidean division in all four coordinates. -/
lemma splitBox (p : ℕ) [Fact p.Prime] (m : Fin 4 →₀ ℕ) :
    boxExp (remainders p m) + p • quotients p m = m := by
  ext i
  exact Nat.mod_add_div (m i) p

/-- Select one residue class and divide its remaining exponents by p. -/
def part (k : Type) [CommRing k] (α : Fin 4 → Fin p) : Ambient k →ₗ[k] Ambient k :=
  (basisMonomials (Fin 4) k).constr k fun m =>
    if remainders p m = α then monomial (quotients p m) 1 else 0

/-- The splitting map acts on each monomial without changing its coefficient. -/
lemma partMonomial (α : Fin 4 → Fin p) (m : Fin 4 →₀ ℕ) (c : k) :
    part k α (monomial m c) =
      if remainders p m = α then monomial (quotients p m) c else 0 := by
  have h : part k α (monomial m 1) =
      if remainders p m = α then monomial (quotients p m) 1 else 0 :=
    (basisMonomials (Fin 4) k).constr_basis k
      (fun n => if remainders p n = α then monomial (quotients p n) 1 else 0) m
  rw [show monomial m c = c • monomial m (1 : k) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, h]
  split <;> simp [smul_monomial]

/-- Splitting is linear over the polynomial subring in p-th powers. -/
lemma partExpand (α : Fin 4 → Fin p) (f g : Ambient k) :
    part k α (f * expand p g) = part k α f * g := by
  rw [f.as_sum, g.as_sum, map_sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hr : remainders p (m + p • n) = remainders p m := by
    ext i
    exact Nat.add_mul_mod_self_left (m i) p (n i)
  have hq : quotients p (m + p • n) = quotients p m + n := by
    ext i
    exact Nat.add_mul_div_left (m i) (n i) (Fact.out : p.Prime).pos
  rw [expand_monomial, monomial_mul_monomial, partMonomial, partMonomial, hr, hq]
  split <;> simp only [monomial_mul_monomial, zero_mul]

/-- Exact monomial decomposition before any quotient is taken. -/
lemma sumParts (p : ℕ) [Fact p.Prime] (f : Ambient k) :
    ∑ α : Fin 4 → Fin p, monomial (boxExp α) (1 : k) * expand p (part k α f) = f := by
  rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single (remainders p m)]
  · rw [partMonomial, ite_eq_left rfl, expand_monomial, monomial_mul_monomial,
      one_mul, splitBox]
  · intro α _ h
    rw [partMonomial, ite_eq_right (Ne.symm h), map_zero, mul_zero]
  · simp

/-- Over the prime field, expansion of variables is the Frobenius map. -/
lemma expandPrime (f : Ambient (ZMod p)) : expand p f = f ^ p := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [expand_C, ← map_pow, ZMod.pow_card]
  | add f g hf hg => rw [map_add, hf, hg, add_pow_char]
  | mul_X f i hf => rw [map_mul, hf, expand_X, mul_pow]

/-- Equality modulo the Frobenius ideal is detected in every residue by
the original projected kernel. This is the full kernel test for the splitting. -/
lemma frobeniusTest (hr : Reduction M p) (f : Ambient (ZMod p)) :
    f ∈ frobeniusIdeal M p ↔
      ∀ α : Fin 4 → Fin p, aeval (projectP M p) (part (ZMod p) α f) = 0 := by
  constructor
  · intro hf α
    suffices ∀ b, aeval (projectP M p) (part (ZMod p) α (b * f)) = 0 by
      simpa only [one_mul] using this 1
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [← hr.projected] at hg
      have he : aeval (projectP M p) g = 0 := hg
      intro b
      rw [← expandPrime, partExpand, map_mul, he, mul_zero]
    | zero => intro b; rw [mul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => intro b; rw [mul_add, map_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc, hx]
  · intro h
    rw [← sumParts (ZMod p) p f]
    refine Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ ?_
    rw [expandPrime]
    apply Ideal.subset_span
    refine ⟨part (ZMod p) α f, ?_, rfl⟩
    rw [← hr.projected]
    exact h α

variable {T : M.Table} {P : ℝ} {h : M.tables T P}

/-- The two pencil coordinates translate the two independent basis indices. -/
lemma pencilShift (hg : Good h p) (a b : ℕ) (v : M.StdIndex) :
    (projectP M p 0 ^ a * projectP M p 1 ^ b) * basisP hg v =
      basisP hg (a + v.1, b + v.2.1, v.2.2) := by
  have he (i : Fin 2) : classP M p (MvPolynomial.map (Int.castRingHom (ZMod p))
      (pencilForm M i)) = projectP M p (i.castLE (by decide)) := by
    simp only [pencilForm, projectP, Model.project, map_sum, map_mul, map_X, map_intCast]
  simp only [basisP_apply, standardP, standardPolyP, map_mul, map_pow, he, pow_add]
  change (_ * _) * (projectP M p 0 ^ v.1 * projectP M p 1 ^ v.2.1 * _) =
    (projectP M p 0 ^ a * projectP M p 0 ^ v.1) *
    (projectP M p 1 ^ b * projectP M p 1 ^ v.2.1) * _
  ring

/-- Reading a shifted coefficient recovers the original coefficient. -/
lemma readShift (hg : Good h p) (a b : ℕ) (x : RingP M p) (v : M.StdIndex) :
    (basisP hg).repr ((projectP M p 0 ^ a * projectP M p 1 ^ b) * x)
      (a + v.1, b + v.2.1, v.2.2) = (basisP hg).repr x v := by
  have hx : x = ∑ w ∈ ((basisP hg).repr x).support,
      (basisP hg).repr x w • basisP hg w := ((basisP hg).linearCombination_repr _).symm
  rw [hx, Finset.mul_sum, map_sum, map_sum, Finset.sum_apply', Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_smul_comm, pencilShift, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
    Module.Basis.repr_self, Module.Basis.repr_self]
  rcases w with ⟨i,j,l⟩
  rcases v with ⟨r,s,m⟩
  simp [Finsupp.single_apply]

/-- Each pencil monomial acts injectively, even with no chart hypotheses. -/
lemma cancelPencil (hg : Good h p) (a b : ℕ) {x y : RingP M p}
    (he : (projectP M p 0 ^ a * projectP M p 1 ^ b) * x =
      (projectP M p 0 ^ a * projectP M p 1 ^ b) * y) : x = y := by
  apply (basisP hg).repr.injective
  ext v
  rw [← readShift hg a b x v, ← readShift hg a b y v, he]

/-- On the overlap of the pencil charts, divisibility by the first pencil
power survives deleting a factor in the second variable. -/
lemma pencilDivide (hg : Good h p) (a b : ℕ) {x y : RingP M p}
    (he : projectP M p 1 ^ b * x = projectP M p 0 ^ a * y) :
    ∃ z : RingP M p, projectP M p 0 ^ a * z = x := by
  have lower (v : M.StdIndex) (hv : v ∈ ((basisP hg).repr x).support) : a ≤ v.1 := by
    by_contra hlt
    apply Finsupp.mem_support_iff.mp hv
    rw [← readShift hg 0 b x v, pow_zero, one_mul, he]
    have hy : y = ∑ w ∈ ((basisP hg).repr y).support,
        (basisP hg).repr y w • basisP hg w := ((basisP hg).linearCombination_repr _).symm
    conv_lhs => arg 1; arg 2; rw [hy]
    rw [Finset.mul_sum, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun w _ => ?_
    have hne : a + w.1 ≠ v.1 := by omega
    rw [mul_smul_comm, ← mul_one (projectP M p 0 ^ a), ← pow_zero (projectP M p 1),
      pencilShift, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
    simp [hne]
  refine ⟨∑ v ∈ ((basisP hg).repr x).support,
    (basisP hg).repr x v • basisP hg (v.1 - a, v.2), ?_⟩
  conv_rhs => rw [← (basisP hg).linearCombination_repr x]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mul_smul_comm, ← mul_one (projectP M p 0 ^ a), ← pow_zero (projectP M p 1),
    pencilShift, Nat.add_sub_of_le (lower v hv), zero_add]
  rfl

/-- Round the denominator exponent up to p times its old value by
multiplying the numerator by the complementary power. -/
def padded (w : Extended M p) (r : Fin 4) (i : Option (Fin 4)) : Ambient (ZMod p) :=
  X r ^ (p * w.n r - w.n r) * w.x r i

/-- The rounded chart numerator read in one residue of the full cone. -/
def chartPart (w : Extended M p) (r : Fin 4) (i : Option (Fin 4))
    (α : Fin 4 → Fin p) : RingP M p :=
  aeval (projectP M p) (part (ZMod p) α (padded w r i))

/-- Clearing both rounded denominators preserves the original congruence. -/
lemma paddedAgreement (w : Extended M p) (r s : Fin 4) (i : Option (Fin 4)) :
    ∃ e : ℕ, ((X r * X s) ^ e : Ambient (ZMod p)) ^ p *
      ((X s ^ w.n s) ^ p * padded w r i - (X r ^ w.n r) ^ p * padded w s i)
        ∈ frobeniusIdeal M p := by
  obtain ⟨e, he⟩ := w.agreement r s i
  have hh (n : ℕ) : p * n - n + n = p * n :=
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (Fact.out : p.Prime).pos)
  have eq (j : Fin 4) : (X j ^ w.n j : Ambient (ZMod p)) ^ p =
      X j ^ (p * w.n j - w.n j) * X j ^ w.n j := by
    rw [← pow_mul, ← pow_add, hh, Nat.mul_comm]
  refine ⟨e, ?_⟩
  have H := (frobeniusIdeal M p).mul_mem_left
    ((X r * X s) ^ (p * e - e) * X r ^ (p * w.n r - w.n r) *
      X s ^ (p * w.n s - w.n s)) he
  rw [← pow_mul, Nat.mul_comm e, eq, eq, padded, padded]
  rw [← hh e, pow_add]
  convert H using 1
  ring

/-- The same overlap exponent works in every residue class of one slot. -/
lemma chartAgreement (hr : Reduction M p) (w : Extended M p) (r s : Fin 4)
    (i : Option (Fin 4)) : ∃ e : ℕ, ∀ α,
    (projectP M p r * projectP M p s) ^ e *
      (projectP M p s ^ w.n s * chartPart w r i α -
        projectP M p r ^ w.n r * chartPart w s i α) = 0 := by
  obtain ⟨e, he⟩ := paddedAgreement w r s i
  refine ⟨e, fun α => ?_⟩
  have H := (frobeniusTest hr _).mp he α
  have hpow (f g : Ambient (ZMod p)) :
      part (ZMod p) α (f ^ p * g) = f * part (ZMod p) α g := by
    rw [mul_comm, ← expandPrime, partExpand, mul_comm]
  simp only [hpow, map_sub, map_mul, map_pow, aeval_X] at H
  exact H

/-- Use the independent shifts to glue one slot. Other charts retain
their own extra power, even if their coordinate is a zero divisor. -/
lemma gluePart (hg : Good h p) (hr : Reduction M p) (w : Extended M p)
    (i : Option (Fin 4)) :
    ∃ z : (Fin 4 → Fin p) → RingP M p,
      (∀ α, projectP M p 0 ^ w.n 0 * z α = chartPart w 0 i α) ∧
      ∀ r, ∃ e : ℕ, ∀ α, projectP M p r ^ e *
        (projectP M p r ^ w.n r * z α - chartPart w r i α) = 0 := by
  obtain ⟨b, hb⟩ := chartAgreement hr w 0 1 i
  have div (α) : ∃ z, projectP M p 0 ^ w.n 0 * z = chartPart w 0 i α := by
    apply pencilDivide hg (w.n 0) (w.n 1) (y := chartPart w 1 i α)
    apply sub_eq_zero.mp
    apply cancelPencil hg b b
    rw [← mul_pow, hb, mul_zero]
  choose z hz using div
  refine ⟨z, hz, fun r => ?_⟩
  obtain ⟨e, he⟩ := chartAgreement hr w 0 r i
  refine ⟨e, fun α => ?_⟩
  apply cancelPencil hg (e + w.n 0) 0
  have H := he α
  rw [mul_pow, ← hz] at H
  rw [pow_zero, mul_one, mul_zero, pow_add, ← H]
  ring

/-- Substitution of the four linear forms followed by the full cone quotient
is evaluation at the four projected classes. -/
lemma projectClass (M : Model) (f : Ambient (ZMod p)) :
    classP M p (aeval (M.project (X : M.Index → MvPolynomial M.Index (ZMod p))) f) =
      aeval (projectP M p) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, AlgHom.commutes]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]
    simp only [projectP, Model.project, map_sum, map_mul, map_intCast]

/-- Every surviving full-cone coefficient has the degree dictated by the
residue and the original homogeneous weight. -/
lemma partDegree (hg : Good h p) (hl : M.liftBounds P) {t : ℕ}
    {f : Ambient (ZMod p)} (hf : f.IsHomogeneous t)
    (α : Fin 4 → Fin p) (v : M.StdIndex)
    (hv : (basisP hg).repr (aeval (projectP M p) (part (ZMod p) α f)) v ≠ 0) :
    (boxExp α).degree + p * degree T v = t := by
  rw [f.as_sum, map_sum, map_sum, map_sum, Finset.sum_apply'] at hv
  obtain ⟨m, hm, hmv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [partMonomial] at hmv
  split at hmv
  next he =>
    subst α
    rw [← projectClass] at hmv
    have hq : (monomial (quotients p m) (f.coeff m)).IsHomogeneous
        (quotients p m).degree :=
      isWeightedHomogeneous_monomial 1 _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
    have hpj (j) : (M.project (X : M.Index → MvPolynomial M.Index (ZMod p)) j).IsHomogeneous 1 := by
      apply IsHomogeneous.sum
      intro l _
      simpa using (isHomogeneous_C M.Index (M.proj j l : ZMod p)).mul
        (isHomogeneous_X (ZMod p) l)
    rw [degreeP hg hl (hq.aeval _ hpj) hmv, one_mul]
    have ht : m.degree = t := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.mp hm)
    rw [← ht, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.mod_add_div (m i) p
  next => simp at hmv

/-- Lift a full-cone class through its homogeneous standard representatives.
Only support can be lost on reducing the rational table polynomials. -/
lemma liftPart (hg : Good h p) (z : RingP M p) (α : Fin 4 → Fin p) (t : ℕ)
    (hz : ∀ v, (basisP hg).repr z v ≠ 0 → (boxExp α).degree + p * degree T v = t) :
    ∃ F : MvPolynomial M.Index (ZMod p), classP M p F = z ∧
      ∀ m ∈ F.support, (boxExp α).degree + p * m.degree = t := by
  let c := (basisP hg).repr z
  refine ⟨∑ v ∈ c.support, c v • standardPolyP T p v, ?_, ?_⟩
  · have hb (v) : classP M p (standardPolyP T p v) = basisP hg v :=
      (basisP_apply hg v).symm
    simp only [map_sum, map_smul, hb]
    exact (basisP hg).linearCombination_repr _
  · intro m hm
    rw [mem_support_iff, coeff_sum] at hm
    obtain ⟨v, hv, hmv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_smul] at hmv
    have hq : (standardPoly T v).coeff m ≠ 0 :=
      Finsupp.mem_support_iff.mp ((RedVec.eq (standardRed hg.1 v)).2
        (Finsupp.mem_support_iff.mpr (right_ne_zero_of_smul hmv)))
    have hd : m.degree = degree T v := by
      rw [Finsupp.degree_eq_weight_one]
      exact standardHomogeneous h v hq
    rw [hd, hz v (Finsupp.mem_support_iff.mp hv)]

/-- After removing the first chart denominator each residue can be lifted
in precisely the required degree. -/
lemma slotParts (hg : Good h p) (hl : M.liftBounds P) (hr : Reduction M p)
    (w : Extended M p) (i : Option (Fin 4)) (t : ℕ)
    (hd : (w.x 0 i).IsHomogeneous (t + w.n 0)) :
    ∃ F : (Fin 4 → Fin p) → MvPolynomial M.Index (ZMod p),
      (∀ α, ∀ m ∈ (F α).support, (boxExp α).degree + p * m.degree = t) ∧
      ∀ r, ∃ e : ℕ, ∀ α, projectP M p r ^ e *
        (projectP M p r ^ w.n r * classP M p (F α) - chartPart w r i α) = 0 := by
  obtain ⟨z, hz, hz'⟩ := gluePart hg hr w i
  have hp : (padded w 0 i).IsHomogeneous (t + p * w.n 0) := by
    have hb := Nat.le_mul_of_pos_left (w.n 0) (Fact.out : p.Prime).pos
    convert ((isHomogeneous_X (ZMod p) (0 : Fin 4)).pow (p * w.n 0 - w.n 0)).mul hd using 1
    rfl
    omega
  have hdeg (α) (v : M.StdIndex) (hv : (basisP hg).repr (z α) v ≠ 0) :
      (boxExp α).degree + p * degree T v = t := by
    rw [← readShift hg (w.n 0) 0 _ v, pow_zero, mul_one, hz] at hv
    have he := partDegree hg hl hp α _ hv
    simp only [degree, zero_add, Nat.mul_add] at he ⊢
    omega
  choose F he hdF using fun α => liftPart hg (z α) α t (hdeg α)
  refine ⟨F, hdF, ?_⟩
  simp only [he]
  exact hz'

/-- The original graph quotient map. -/
abbrev graphMap (M : Model) (p : ℕ) := Ideal.Quotient.mk (graph M p)

/-- Include the full cone variables in the given chart polynomial ring. -/
abbrev placeY (M : Model) (p : ℕ) :
    MvPolynomial M.Index (ZMod p) →ₐ[ZMod p] Poly M p := rename Sum.inr

/-- The full-cone relations already belong to the defining graph ideal. -/
lemma placeRelations (M : Model) (p : ℕ) :
    idealP M p ≤ RingHom.ker ((graphMap M p).comp (placeY M p).toRingHom) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  change graphMap M p (rename Sum.inr (MvPolynomial.map (Int.castRingHom (ZMod p)) f)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (show cone M p ≤ graph M p from le_sup_left)
  apply Ideal.subset_span
  refine ⟨f, hf, ?_⟩
  rw [rename_eq_aeval, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    RingHom.ext_int ((algebraMap (ZMod p) (Poly M p)).comp _) (Int.castRingHom _)]
  rfl

/-- Send a class on the full cone into the actual graph quotient. -/
def onGraph (M : Model) (p : ℕ) : RingP M p →+* (Poly M p ⧸ graph M p) :=
  Ideal.Quotient.lift (idealP M p) ((graphMap M p).comp (placeY M p).toRingHom)
    (fun _ hx => placeRelations M p hx)

/-- On the graph the four images of the pencil and projection forms are Uᵢ^p. -/
lemma onGraphProject (M : Model) (p : ℕ) (r : Fin 4) :
    onGraph M p (projectP M p r) = graphMap M p (U M p r) ^ p := by
  have he : graphMap M p (U M p r ^ p) = graphMap M p (Y M p r) :=
    Ideal.Quotient.eq.mpr ((show Ideal.span (Set.range fun i => U M p i ^ p - Y M p i) ≤
      graph M p from le_sup_right) (Ideal.subset_span ⟨r, rfl⟩))
  have hx (j : M.Index) : onGraph M p (classP M p (X j)) =
      graphMap M p (X (.inr j)) := by
    change graphMap M p (rename Sum.inr (X j)) = _
    rw [rename_X]
  rw [← map_pow, he]
  simp only [projectP, Model.project, map_sum, map_mul, map_intCast, hx, Y]

/-- The graph identifies the expanded polynomial with the projected
section-ring value. No surjectivity of the four linear forms is needed. -/
lemma onGraphExpand (M : Model) (p : ℕ) (f : Ambient (ZMod p)) :
    onGraph M p (aeval (projectP M p) f) =
      graphMap M p (aeval (U M p) (expand p f)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [expand_C, aeval_C, aeval_C]
    change graphMap M p (placeY M p (C c)) = graphMap M p (C c)
    rw [placeY, rename_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, map_pow, expand_X, aeval_X, onGraphProject, hf]

/-- Reassemble the residues using the original first slots and the full
set of cone variables. -/
def assemble (M : Model) (p : ℕ)
    (F : (Fin 4 → Fin p) → MvPolynomial M.Index (ZMod p)) : Poly M p :=
  ∑ α, aeval (U M p) (monomial (boxExp α) (1 : ZMod p)) * placeY M p (F α)

/-- Return from the rounded fractions to the required graph congruence,
retaining the added chart power in the allowed extra exponent. -/
lemma assembleChart (w : Extended M p) (i : Option (Fin 4)) (r : Fin 4)
    (F : (Fin 4 → Fin p) → MvPolynomial M.Index (ZMod p)) (e : ℕ)
    (he : ∀ α, projectP M p r ^ e *
      (projectP M p r ^ w.n r * classP M p (F α) - chartPart w r i α) = 0) :
    ∃ b : ℕ, U M p r ^ b * (U M p r ^ w.n r * assemble M p F -
      aeval (U M p) (w.x r i)) ∈ graph M p := by
  let u := U M p r
  let n := w.n r
  have hh : p * n - n + n = p * n :=
    Nat.sub_add_cancel (Nat.le_mul_of_pos_left n (Fact.out : p.Prime).pos)
  refine ⟨p * e + (p * n - n), ?_⟩
  have hpow : u ^ (p * e + (p * n - n)) *
      (u ^ n * assemble M p F - aeval (U M p) (w.x r i)) =
      u ^ (p * e) * (u ^ (p * n) * assemble M p F - aeval (U M p) (padded w r i)) := by
    rw [padded, map_mul, map_pow, aeval_X, pow_add, mul_assoc, mul_sub,
      ← mul_assoc, ← pow_add, hh]
  rw [hpow, assemble]
  rw [← sumParts (ZMod p) p (padded w r i), map_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Ideal.sum_mem
  intro α _
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have H := congrArg (onGraph M p) (he α)
  have hF : onGraph M p (classP M p (F α)) = graphMap M p (placeY M p (F α)) := rfl
  simp only [chartPart, map_mul, map_pow, map_sub, map_zero, hF, onGraphProject,
    onGraphExpand] at H
  simp only [map_mul, map_pow, map_sub, u, n, pow_mul]
  unfold graphMap at H
  rw [mul_left_comm _ (Ideal.Quotient.mk (graph M p)
    (aeval (U M p) (monomial (boxExp α) (1 : ZMod p)))), ← mul_sub, mul_left_comm, H, mul_zero]

/-- In each slot the reassembled monomials have no second coordinate,
and their U and full-cone exponents have the prescribed total weight. -/
lemma assembleDegree (F : (Fin 4 → Fin p) → MvPolynomial M.Index (ZMod p)) (t : ℕ)
    (hd : ∀ α, ∀ m ∈ (F α).support, (boxExp α).degree + p * m.degree = t)
    (m) (hm : m ∈ (assemble M p F).support) :
    vdeg M m = 0 ∧ (∀ j, m (.inl (j, 0)) < p) ∧ udeg M m + p * ydeg M m = t := by
  let u : Fin 4 → Variable M := fun j => .inl (j, 0)
  have hu : Function.Injective u := fun _ _ e => congrArg Prod.fst (Sum.inl.inj e)
  let y : M.Index → Variable M := Sum.inr
  have hy : Function.Injective y := Sum.inr_injective
  rw [mem_support_iff, assemble, coeff_sum] at hm
  obtain ⟨α, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [(F α).as_sum, map_sum, Finset.mul_sum, coeff_sum] at ha
  obtain ⟨q, hq, hmq⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hU : aeval (U M p) = rename (R := ZMod p) u := by rw [rename_eq_aeval]; rfl
  rw [hU, placeY, rename_monomial, rename_monomial, monomial_mul_monomial,
    coeff_monomial] at hmq
  split at hmq
  next he =>
    subst m
    have hu₀ (j) : (boxExp α).mapDomain u (.inl (j, 0)) = boxExp α j :=
      Finsupp.mapDomain_apply_of_injective hu _ _
    have hu₁ (j) : (boxExp α).mapDomain u (.inl (j, 1)) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp [u])
    have huy (j) : (boxExp α).mapDomain u (.inr j) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp [u])
    have hyu (j : Fin 4 × Fin 2) : q.mapDomain (Sum.inr : M.Index → Variable M) (.inl j) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    have hy' (j) : q.mapDomain (Sum.inr : M.Index → Variable M) (.inr j) = q j :=
      Finsupp.mapDomain_apply_of_injective hy _ _
    simp only [udeg, vdeg, ydeg, Finsupp.add_apply, hu₀, hu₁, huy, hyu, hy',
      add_zero, zero_add, Finset.sum_const_zero, ← Finsupp.degree_eq_sum]
    exact ⟨trivial, fun j => (α j).isLt, hd α q hq⟩
  next => contradiction

/-- The polynomial for a single coefficient, with all chart congruences. -/
lemma slotExpansion (hg : Good h p) (hl : M.liftBounds P) (hr : Reduction M p)
    (w : Extended M p) (i : Option (Fin 4)) (t : ℕ)
    (hd : (w.x 0 i).IsHomogeneous (t + w.n 0)) :
    ∃ B : Poly M p, (∀ m ∈ B.support, vdeg M m = 0 ∧ (∀ j, m (.inl (j, 0)) < p) ∧
      udeg M m + p * ydeg M m = t) ∧
      ∀ r, ∃ e : ℕ, U M p r ^ e * (U M p r ^ w.n r * B -
        aeval (U M p) (w.x r i)) ∈ graph M p := by
  obtain ⟨F, hdF, he⟩ := slotParts hg hl hr w i t hd
  refine ⟨assemble M p F, assembleDegree F t hdF, fun r => ?_⟩
  obtain ⟨e, hh⟩ := he r
  exact assembleChart w i r F e hh

end Residues

/-- Multiplication by one V variable restores the shift in the corresponding
free summand and leaves the first and full-cone indices unchanged. -/
lemma slotShape (i : Fin 4) {B : Poly M p}
    (hB : ∀ m ∈ B.support, vdeg M m = 0 ∧ (∀ j, m (.inl (j, 0)) < p) ∧
      udeg M m + p * ydeg M m = 100 * p - p / 20 - p) :
    Shape M p (B * V M p i) := by
  intro e he
  obtain ⟨m, hm, n, hn, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  have hn' : n = Finsupp.single (.inl (i, 1)) 1 := by
    rw [V, X, mem_support_iff, coeff_monomial] at hn
    split at hn
    · exact Eq.symm (by assumption)
    · contradiction
  subst n
  obtain ⟨hv, hu, hy⟩ := hB m hm
  have hh : vdeg M (m + Finsupp.single (.inl (i, 1)) 1) = 1 := by
    unfold vdeg at hv ⊢
    simp [Finsupp.single_apply, Finset.sum_add_distrib, hv]
  rw [hh, mul_one]
  refine ⟨le_rfl, fun j => ?_, ?_⟩
  · simpa [Finsupp.single_apply] using hu j
  · simp only [udeg, ydeg, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq,
      Prod.mk.injEq, one_ne_zero, and_false, ↓reduceIte, reduceCtorEq, add_zero]
    unfold udeg ydeg at hy
    omega

/-- Enlarge a clearing exponent while keeping the same chart. -/
lemma raiseChart {r : Fin 4} {m n : ℕ} {B : Poly M p} (h : m ≤ n)
    (he : U M p r ^ m * B ∈ graph M p) : U M p r ^ n * B ∈ graph M p := by
  rw [← Nat.sub_add_cancel h, pow_add, mul_assoc]
  exact (graph M p).mul_mem_left _ he

/-- Zhang–Xuan v3, (4.5), pp. 18–19. Round chart denominators to multiples
of p and split each numerator by its four residues. Two independent pencil
shifts on the full cone remove the denominators, without assuming generation
of the full section ring by the projected coordinates. Only the fixed table
determines the extra prime threshold. -/
theorem residueExpansion (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, Reduction M p → ∀ w : Extended M p, ∃ A, w.expansion A := by
  obtain ⟨T, h⟩ := hm.freeBasis
  filter_upwards [ConeBasis.eventuallyGood h] with p good
  intro hr w
  let : Fact p.Prime := ⟨hr.prime⟩
  have hg : ConeBasis.Good h p := good
  obtain ⟨A, hA, h₀⟩ := slotExpansion hg hm.bounds hr w none (100 * p - p / 20)
    (w.degree 0).1
  have hd (i : Fin 4) : (w.x 0 (some i)).IsHomogeneous
      (100 * p - p / 20 - p + w.n 0) := by
    rcases (w.degree 0).2 i with he | ⟨_, he⟩
    · rw [he]
      exact isHomogeneous_zero _ _ _
    · rw [show 100 * p - p / 20 - p + w.n 0 = 100 * p - p / 20 + w.n 0 - p by omega]
      exact he
  choose B hB h₁ using fun i => slotExpansion hg hm.bounds hr w (some i)
    (100 * p - p / 20 - p) (hd i)
  refine ⟨A + ∑ i, B i * V M p i, ?_, ?_⟩
  · intro m hm'
    rcases Finset.mem_union.mp (support_add hm') with ha | hb
    · obtain ⟨hv, hu, hy⟩ := hA m ha
      rw [hv, mul_zero, add_zero]
      exact ⟨Nat.zero_le _, hu, hy⟩
    · rw [mem_support_iff, coeff_sum] at hb
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      exact slotShape i (hB i) m (mem_support_iff.mpr hi)
  · intro r
    obtain ⟨a, ha⟩ := h₀ r
    choose b hb using fun i => h₁ i r
    let n := max a (Finset.univ.sup b)
    refine ⟨n, ?_⟩
    rw [asPolynomial, mul_add, Finset.mul_sum, add_sub_add_comm, mul_add,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (graph M p).add_mem (raiseChart (le_max_left _ _) ha) (Ideal.sum_mem _ ?_)
    intro i _
    have hle : b i ≤ n := le_trans (Finset.le_sup (f := b) (Finset.mem_univ i))
      (le_max_right _ _)
    rw [← mul_assoc, ← sub_mul, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (raiseChart hle (hb i))


/-- Evaluation of (4.1) after substituting the four U variables. -/
lemma polynomialVector (M : Model) (p : ℕ) (f : IntegralForm) :
    asPolynomial M p (vector p (ZMod p) f) = second M p f := by
  have h (g : IntegralForm) : aeval (U M p) (reduce (ZMod p) g) =
      liftFour M p g (U M p) := by
    rw [reduce, aeval_eq_eval₂Hom, eval₂Hom_map_hom, liftFour]
    rw [RingHom.ext_int ((algebraMap (ZMod p) (Poly M p)).comp _) (Int.castRingHom _)]
    rfl
  simp only [asPolynomial, vector, h, map_pow, second]

/-- The pairing with (1,V) respects both subtraction and polynomial scaling. -/
lemma polynomialSub (M : Model) (p : ℕ) (x y : Vector5 (ZMod p)) :
    asPolynomial M p (x - y) = asPolynomial M p x - asPolynomial M p y := by
  simp only [asPolynomial, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

/-- Polynomial scalar multiplication on the five slots becomes multiplication
by the same scalar evaluated at U. -/
lemma polynomialSmul (M : Model) (p : ℕ) (b : Ambient (ZMod p)) (x : Vector5 (ZMod p)) :
    asPolynomial M p (b • x) = aeval (U M p) b * asPolynomial M p x := by
  simp only [asPolynomial, Pi.smul_apply, smul_eq_mul, map_mul, mul_add,
    Finset.mul_sum, mul_assoc]

/-- A specialization killing the two families of generators kills all
pairings on the specified ordinary thickening. -/
lemma relationsVanish {R : Type} [CommRing R] (ρ : Poly M p →+* R)
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (hf : ∀ f ∈ Equations M, ρ (second M p f) = 0)
    {x : Vector5 (ZMod p)} (hx : x ∈ relations M p (ZMod p) (p / 200)) :
    ρ (asPolynomial M p x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with hy | ⟨f, h, rfl⟩
    · have h (i) : ρ (aeval (U M p) (y i)) = 0 := hI (hy i)
      simp only [asPolynomial, map_add, map_sum, map_mul, h, zero_mul, Finset.sum_const_zero,
        add_zero]
    · rw [polynomialVector, hf f h]
  | zero => simp [asPolynomial]
  | add y z _ _ hy hz =>
    have hadd : asPolynomial M p (y + z) = asPolynomial M p y + asPolynomial M p z := by
      simp only [asPolynomial, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      abel
    rw [hadd, map_add, hy, hz, add_zero]
  | smul b y _ hy => rw [polynomialSmul, map_mul, hy, mul_zero]


/-- Compare the two chart-zero fractions in any target ring killing the
graph and (4.1) on the thickening. Only the zeroth U coordinate must be a unit. -/
lemma compareFractions {R : Type} [CommRing R] (ρ : Poly M p →+* R)
    (hg : graph M p ≤ RingHom.ker ρ)
    (hu : IsUnit (ρ (U M p 0)))
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (hf : ∀ f ∈ Equations M, ρ (second M p f) = 0)
    {σ : Section M p (p / 200)} {w : Extended M p} {i : Fin 4} {A : Poly M p}
    (hw : w.restricts σ i) (ha : w.expansion A) :
    ρ (U M p 0) ^ σ.n 0 * ρ A =
      ρ (U M p i) ^ (100 * p) * ρ (asPolynomial M p (σ.x 0)) := by
  obtain ⟨e, he⟩ := ha.2 0
  have h₁ := RingHom.mem_ker.mp (hg he)
  rw [map_mul, map_sub, map_mul, map_pow, map_pow] at h₁
  have hA := sub_eq_zero.mp ((hu.pow e).mul_right_eq_zero.mp h₁)
  obtain ⟨b, hb⟩ := hw 0
  have h₂ := relationsVanish ρ hI hf hb
  simp only [polynomialSmul, polynomialSub, map_mul, map_sub, map_pow, aeval_X] at h₂
  have hx := sub_eq_zero.mp ((hu.pow b).mul_right_eq_zero.mp h₂)
  rw [← hA, mul_left_comm, mul_assoc] at hx
  exact (hu.pow (w.n 0)).mul_left_cancel hx

/-- Zhang–Xuan v3, Proposition 4.3, pp. 18–19. Polynomial evaluation tests
both the graph and the conormal relations at the specified integral lift.
The two chart-zero denominators cancel because the target avoids Λ = 0. -/
theorem expansionNonzero (hm : M.Valid d a) (hr : Reduction M p)
    (σ : Section M p (p / 200)) (hs : σ.nonzero) (w : Extended M p)
    (hw : w.restricts σ 0) (A : Poly M p) (ha : w.expansion A) :
    eval (point M p) A ≠ 0 := by
  let : Fact p.Prime := ⟨hr.prime⟩
  let ρ := eval (point M p)
  let u : Fin 4 → ZMod p := fun i => M.X i
  have hU (i) : ρ (U M p i) = u i := eval_X _
  have hY (i) : ρ (Y M p i) = u i := by
    simp [ρ, u, hm.bounds.2.2.2.1, Y, point, Model.project]
  have hu : ρ (U M p 0) ≠ 0 := by
    have ht : ρ (lambda M p) ≠ 0 := hr.target
    rw [lambda, map_mul, hY] at ht
    rw [hU]
    exact left_ne_zero_of_mul ht
  have hg : graph M p ≤ RingHom.ker ρ := by
    apply sup_le
    · apply Ideal.span_le.mpr
      rintro _ ⟨F, hF, rfl⟩
      change ρ (SixStep.ev (fun j : Coord M => X (.inr j)) F) = 0
      rw [SixStep.evMap]
      simp only [ρ, eval_X, point]
      change eval₂ (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p) ∘ M.Y) F = 0
      rw [← eval₂_comp, (hm.bounds.2.1 F hF).2, map_zero]
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, hU, hY, ZMod.pow_card, sub_self]
  have hev (g : Ambient (ZMod p)) : ρ (aeval (U M p) g) = eval u g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp [ρ]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, map_mul, aeval_X, hf, hU, eval_X]
  have hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom) := by
    refine le_trans (Ideal.pow_le_self (by have := hr.pLarge; omega)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨f, hf, rfl⟩
    change ρ (aeval (U M p) (reduce (ZMod p) f)) = 0
    rw [hev, reduce, ← eval₂_eq_eval_map]
    exact (eval₂_comp (Int.castRingHom (ZMod p)) M.X f).symm.trans
      (by rw [equationAtLift hm hf, map_zero])
  have he := compareFractions ρ hg (isUnit_iff_ne_zero.mpr hu) hI
    (fun _ hf => secondAtLift (equationAtLift hm hf)) hw ha
  intro hz
  change ρ A = 0 at hz
  rw [hz, mul_zero] at he
  have hσ := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hu)
  simp only [asPolynomial, map_add, map_sum, map_mul, hev] at hσ
  apply hs
  simp only [ρ, V, eval_X] at hσ
  exact hσ

/-- Proposition 4.3, p. 18. -/
theorem proposition43 (hm : M.Valid d a) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ σ : Section M p (p / 200), ∃ A, Represents σ A := by
  filter_upwards [eventuallyReduced hm, lemma42 hm, prescribeAndLift hm,
    extendCoefficients hm, residueExpansion hm] with p good slope steps ext expand
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have hr := good hp
  obtain ⟨hb, hbGeom⟩ := lemma41 hm hr
  have hslope := slope hp hr hbGeom
  obtain ⟨start, step⟩ := steps hp hr hb hslope
    (fun j hj => slopeMargin M.g p j hm.genus hr.pLarge hj)
  obtain ⟨σ, hs⟩ := throughLayers hr start step
  choose w hw using ext hr hb σ
  choose A hA using fun i => expand hr (w i)
  exact ⟨σ, A, hs, fun i => ⟨w i, hw i, hA i⟩,
    expansionNonzero hm hr σ hs (w 0) (hw 0) (A 0) (hA 0)⟩

/-! ## §5. The localized identity and its effective form -/

variable (M p)

abbrev ConePoly := Poly M p ⧸ cone M p
def lambdaBar : ConePoly M p := Ideal.Quotient.mk (cone M p) (lambda M p)
abbrev LocalRing := Localization.Away (lambdaBar M p)

/-- Rₚ[U,V] localized at Λ. -/
def loc : Poly M p →+* LocalRing M p :=
  (algebraMap (ConePoly M p) (LocalRing M p)).comp (Ideal.Quotient.mk (cone M p))

/-- Formula (5.1) in the actual localized ring. -/
def Member (A : Fin 2 → Poly M p) : Prop :=
  loc M p (difference M p A) ∈ Ideal.span (loc M p '' generators M p)

/-- Degree bookkeeping on a single product in the localized ring. -/
def Cost (N : ℕ) (z : LocalRing M p) : Prop :=
  ∃ b ≤ N, ∃ w : Poly M p,
    (loc M p (lambda M p)) ^ b * z = loc M p w ∧
    ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N

/-- Terms are generator times multiplier, with separate bounds on the
products including the denominator exponent, as on p. 20. -/
def Effective (N : ℕ) (A : Fin 2 → Poly M p) : Prop :=
  ∃ n : ℕ, ∃ f : Fin n → Poly M p, ∃ q : Fin n → LocalRing M p,
    loc M p (difference M p A) = ∑ i, loc M p (f i) * q i ∧
    ∀ i, f i ∈ generators M p ∧ Cost M p N (loc M p (f i) * q i)

/-! The algebra A and its two bases in the proof of Lemma 5.1. -/
def deltaP : ConeBasis.RingP M p := eval₂ (Int.castRingHom _) (projectP M p) M.minor
abbrev Base := Localization.Away (projectP M p 0 * deltaP M p)
def Yloc (i : Fin 4) : Base M p := algebraMap _ _ (projectP M p i)
def fiberRelations : Ideal (Ambient (Base M p)) :=
  Ideal.span (Set.range fun i => X i ^ p - C (Yloc M p i))
abbrev Fiber := Ambient (Base M p) ⧸ fiberRelations M p

def uCoord (i : Fin 4) : Fiber M p := Ideal.Quotient.mk (fiberRelations M p) (X i)
def tCoord : Fin 4 → Fiber M p :=
  ![uCoord M p 0, uCoord M p 1,
    eval₂ (Int.castRingHom _) (uCoord M p) (M.eqn 0),
    eval₂ (Int.castRingHom _) (uCoord M p) (M.eqn 1)]

abbrev Multi (p : ℕ) := Fin 4 → Fin p
abbrev FiberBasis := Module.Basis (Multi p) (Base M p) (Fiber M p)
def powerProduct (x : Fin 4 → Fiber M p) (α : Multi p) : Fiber M p :=
  ∏ i, x i ^ (α i).val

/-- The monomial bases in U and t in the rank-p⁴ algebra. -/
def Bases (B T : FiberBasis M p) : Prop :=
  (∀ α, B α = powerProduct M p (uCoord M p) α) ∧
  (∀ α, T α = powerProduct M p (tCoord M p) α)

def topIndex (hp : 0 < p) : Multi p := fun _ => ⟨p - 1, by omega⟩

/-- (5.2). The coefficient functional is normalized in the U basis. -/
def JacobianFormula (B : FiberBasis M p) (hp : 0 < p) : Prop :=
  ∀ β : Multi p,
    B.repr (eval₂ (Int.castRingHom _) (uCoord M p) M.minor *
      powerProduct M p (tCoord M p) β) (topIndex p hp) =
        if β = topIndex p hp then algebraMap _ _ (deltaP M p) else 0

variable {M p}

section LocalGenerators

variable {R : Type} [CommRing R]

/-- Test membership by clearing a denominator at every maximal ideal.
The ideal of all admissible multipliers must contain one. -/
lemma memByMaximal (J : Ideal R) (x : R)
    (h : ∀ P : Ideal R, P.IsMaximal → ∃ t ∉ P, t * x ∈ J) : x ∈ J := by
  let K : Ideal R := Submodule.comap (LinearMap.mul R R x) J
  have ht : K = ⊤ := by
    by_contra hn
    obtain ⟨P, hp, hle⟩ := Ideal.exists_le_maximal K hn
    obtain ⟨t, htp, ht⟩ := h P hp
    apply htp
    apply hle
    change x * t ∈ J
    rw [mul_comm]
    exact ht
  have h1 : x * 1 ∈ J := (Ideal.eq_top_iff_one K).mp ht
  simpa using h1

/-- Under any map where the projected ideal becomes nil and the chosen minor
is invertible, the two equations generate at each contracted maximal ideal. -/
lemma chartGenerators (hr : Reduction M p) (φ : Ambient (ZMod p) →+* R)
    (hn : ∀ f ∈ ideal M (ZMod p), φ f ^ p = 0)
    (hu : IsUnit (φ (reduce (ZMod p) M.minor)))
    (P : Ideal R) (hp : P.IsMaximal) {f} (hf : f ∈ ideal M (ZMod p)) :
    ∃ t, φ t ∉ P ∧ t * f ∈ Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i)) := by
  have hle : ideal M (ZMod p) ≤ Ideal.comap φ P := by
    intro g hg
    exact hp.isPrime.mem_of_pow_mem p (by rw [hn _ hg]; exact P.zero_mem)
  have hm : reduce (ZMod p) M.minor ∉ Ideal.comap φ P := by
    intro h
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P h hu)
  exact hr.generate _ (Ideal.comap_isPrime φ P) hle hm _ hf

/-- The mapped ordinary ideal is generated by the specified pair on the minor open. -/
lemma mapProjected (hr : Reduction M p) (φ : Ambient (ZMod p) →+* R)
    (hn : ∀ f ∈ ideal M (ZMod p), φ f ^ p = 0)
    (hu : IsUnit (φ (reduce (ZMod p) M.minor))) :
    Ideal.map φ (ideal M (ZMod p)) =
      Ideal.span (Set.range fun i => φ (reduce (ZMod p) (M.eqn i))) := by
  let J := Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))
  have he : Ideal.map φ J = Ideal.span (Set.range fun i => φ (reduce (ZMod p) (M.eqn i))) := by
    unfold J
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [← he]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono (Ideal.span_le.mpr ?_))
  · intro f hf
    apply memByMaximal (Ideal.map φ J) (φ f)
    intro P hp
    obtain ⟨t, ht, he⟩ := chartGenerators hr φ hn hu P hp hf
    exact ⟨φ t, ht, by rw [← map_mul]; exact Ideal.mem_map_of_mem φ he⟩
  · rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨_, hr.equations i, rfl⟩


/-- In the graph quotient every member of the projected ideal has zero
p-th power, by the given full-cone kernel equality. -/
lemma nilProjected [Fact p.Prime] (hr : Reduction M p) (ρ : Poly M p →+* R)
    (hg : graph M p ≤ RingHom.ker ρ) (f) (hf : f ∈ ideal M (ZMod p)) :
    ρ (aeval (U M p) f) ^ p = 0 := by
  rw [← hr.projected] at hf
  have he : aeval (projectP M p) f = 0 := hf
  have hh := onGraphExpand M p f
  rw [he, map_zero, expandPrime, map_pow] at hh
  rw [← map_pow]
  exact hg (Ideal.Quotient.eq_zero_iff_mem.mp hh.symm)

/-- Reduction followed by substitution at U agrees with integral evaluation. -/
lemma reduceAtU (M : Model) (p : ℕ) (f : IntegralForm) :
    aeval (U M p) (reduce (ZMod p) f) = SixStep.ev (U M p) f := by
  rw [reduce, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
    RingHom.ext_int ((algebraMap (ZMod p) (Poly M p)).comp _) (Int.castRingHom _)]

/-- The (4.1) pairing satisfies the Witt addition and product laws, including
the entire correction term in the addition law. -/
lemma secondLaws (M : Model) (p : ℕ) [Fact p.Prime] (f g : IntegralForm) :
    second M p (f + g) = second M p f + second M p g -
      SixStep.ev (U M p) (SixStep.cross p f g) ∧
    second M p (f * g) = SixStep.ev (U M p) f ^ p * second M p g +
      SixStep.ev (U M p) g ^ p * second M p f := by
  let E := SixStep.ev (U M p)
  have D (q : IntegralForm) : second M p q =
      E (carry p q) + ∑ i, E (pderiv i q) ^ p * V M p i := rfl
  constructor
  · change _ = _ - E _
    simp only [D, (carryLaws p f g).1, map_sub, map_add, add_pow_char, add_mul,
      Finset.sum_add_distrib]
    abel
  · have he : E (bind₁ (fun i => X i ^ p) g) = E g ^ p := by
      rw [SixStep.evBind, SixStep.evFrob, SixStep.evVars]
    change _ = E f ^ p * _ + E g ^ p * _
    simp only [D, (carryLaws p f g).2, map_add, map_mul, he, map_pow, Derivation.leibniz,
      smul_eq_mul, add_pow_char, mul_pow, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
    abel

/-- On the ordinary thickening the mixed terms in Witt addition vanish
since each term has p factors from I. -/
lemma secondAdd [Fact p.Prime] (ρ : Poly M p →+* R)
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    {f g : IntegralForm} (hf : reduce (ZMod p) f ∈ ideal M (ZMod p))
    (hg : reduce (ZMod p) g ∈ ideal M (ZMod p)) :
    ρ (second M p (f + g)) = ρ (second M p f) + ρ (second M p g) := by
  have hc : reduce (ZMod p) (SixStep.cross p f g) ∈ ideal M (ZMod p) ^ p := by
    rw [SixStep.cross, reduce, map_sum]
    apply Ideal.sum_mem
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).2
    rw [map_mul, map_mul, map_pow, map_pow, mul_assoc]
    apply Ideal.mul_mem_left
    have H := Ideal.mul_mem_mul (Ideal.pow_mem_pow hf (p-i)) (Ideal.pow_mem_pow hg i)
    rw [← pow_add, Nat.sub_add_cancel hi'.le] at H
    exact H
  have hz : ρ (aeval (U M p) (reduce (ZMod p) (SixStep.cross p f g))) = 0 :=
    hI (Ideal.pow_le_pow_right (by omega : p / 200 ≤ p) hc)
  rw [reduceAtU] at hz
  rw [(secondLaws M p f g).1, map_sub, map_add, hz, sub_zero]

/-- On the same thickening multiplication by any integral scalar polynomial
acts on the second coordinate of a relation via its p-th power. -/
lemma secondMul [Fact p.Prime] (ρ : Poly M p →+* R)
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (b : IntegralForm) {g : IntegralForm} (hg : reduce (ZMod p) g ∈ ideal M (ZMod p)) :
    ρ (second M p (b * g)) =
      ρ (aeval (U M p) (reduce (ZMod p) b)) ^ p * ρ (second M p g) := by
  have hz : ρ (aeval (U M p) (reduce (ZMod p) g ^ p)) = 0 :=
    hI (Ideal.pow_le_pow_right (by omega : p / 200 ≤ p) (Ideal.pow_mem_pow hg p))
  rw [map_pow, reduceAtU] at hz
  rw [(secondLaws M p b g).2, reduceAtU, map_add, map_mul, map_mul, hz, zero_mul,
    add_zero, map_pow]

/-- Lift a combination of the pair with integral multipliers, keeping its
relation modulo p² as well as the vanishing of the second coordinate. -/
lemma pairLift [Fact p.Prime] (hr : Reduction M p) (ρ : Poly M p →+* R)
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (hs : ∀ j, ρ (second M p (M.eqn j)) = 0)
    {x} (hx : x ∈ Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))) :
    ∃ f : IntegralForm, reduce (ZMod p) f = x ∧ reduce (ZMod p) f ∈ ideal M (ZMod p) ∧
      reduce (ZMod (p^2)) f ∈ ideal M (ZMod (p^2)) ∧ ρ (second M p f) = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ⟨M.eqn j, rfl, Ideal.subset_span ⟨_, hr.equations j, rfl⟩,
      Ideal.subset_span ⟨_, hr.equations j, rfl⟩, hs j⟩
  | zero =>
    have hz : reduce (ZMod p) 0 ∈ ideal M (ZMod p) := by simp [reduce]
    have he := secondAdd ρ hI hz hz
    rw [zero_add] at he
    exact ⟨0, map_zero _, hz, by simp [reduce], add_left_cancel (he.symm.trans
      (add_zero _).symm)⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, rfl, hf, hf', hfs⟩ := hx
    obtain ⟨g, rfl, hg, hg', hgs⟩ := hy
    refine ⟨f + g, map_add _ _ _, ?_, ?_, ?_⟩
    · rw [reduce, map_add]; exact Ideal.add_mem _ hf hg
    · rw [reduce, map_add]; exact Ideal.add_mem _ hf' hg'
    · rw [secondAdd ρ hI hf hg, hfs, hgs, zero_add]
  | smul a x _ hx =>
    obtain ⟨f, rfl, hf, hf', hfs⟩ := hx
    obtain ⟨b, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
      ZMod.intCast_surjective a
    refine ⟨b * f, map_mul _ _ _, ?_, ?_, ?_⟩
    · rw [reduce, map_mul]; exact Ideal.mul_mem_left _ _ hf
    · rw [reduce, map_mul]; exact Ideal.mul_mem_left _ _ hf'
    · rw [secondMul ρ hI b hf, hfs, mul_zero]

/-- Lemma 4.1 on the minor open. A local combination of the two equations
has the expected second coordinate, since its integral error is p times
a relation modulo p by the flatness clause. -/
lemma secondOfPair [Fact p.Prime] (hr : Reduction M p) (ρ : Poly M p →+* R)
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (hs : ∀ j, ρ (second M p (M.eqn j)) = 0)
    {f : IntegralForm} (hf : reduce (ZMod (p^2)) f ∈ ideal M (ZMod (p^2)))
    (hx : reduce (ZMod p) f ∈ Ideal.span (Set.range fun i => reduce (ZMod p) (M.eqn i))) :
    ρ (second M p f) = 0 := by
  obtain ⟨g, he, hg, hg', hgs⟩ := pairLift hr ρ hI hs hx
  obtain ⟨q, hq⟩ := divideReduction p (f - g) (by
    rw [reduce, map_sub]; exact sub_eq_zero.mpr he.symm)
  have hdiv := dividedRelation hr q (by
    rw [← hq, reduce, map_sub]; exact Ideal.sub_mem _ hf hg')
  have hp : reduce (ZMod p) (p * q) = 0 := by
    rw [reduce, map_mul, map_natCast, CharP.cast_eq_zero _ p, zero_mul]
  rw [sub_eq_iff_eq_add.mp hq, secondAdd ρ hI (by rw [hp]; exact Ideal.zero_mem _) hg,
    hgs, add_zero, secondMul ρ hI _ hdiv, reduce, map_natCast, CharP.cast_eq_zero _ p,
    map_zero, map_zero, zero_pow hr.prime.ne_zero, zero_mul]

/-- All conormal pairings vanish after imposing the two pairings and
the ordinary power on the open where the minor is invertible. -/
lemma allSeconds [Fact p.Prime] (hr : Reduction M p) (ρ : Poly M p →+* R)
    (hn : ∀ f ∈ ideal M (ZMod p), ρ (aeval (U M p) f) ^ p = 0)
    (hu : IsUnit (ρ (aeval (U M p) (reduce (ZMod p) M.minor))))
    (hI : ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker (ρ.comp (aeval (U M p)).toRingHom))
    (hs : ∀ j, ρ (second M p (M.eqn j)) = 0)
    (f : IntegralForm) (hf : f ∈ Equations M) : ρ (second M p f) = 0 := by
  let φ : Ambient (ZMod p) →+* R := ρ.comp (aeval (U M p)).toRingHom
  have hfp : reduce (ZMod p) f ∈ ideal M (ZMod p) := Ideal.subset_span ⟨_, hf, rfl⟩
  change ρ (second M p f) ∈ (⊥ : Ideal R)
  apply memByMaximal
  intro P hp
  obtain ⟨t, ht, htf⟩ := chartGenerators hr φ hn hu P hp hfp
  obtain ⟨b, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective t
  refine ⟨φ (reduce (ZMod p) b) ^ p, fun h => ht (hp.isPrime.mem_of_pow_mem p h), ?_⟩
  change ρ (aeval (U M p) (reduce (ZMod p) b)) ^ p * ρ (second M p f) = 0
  rw [← secondMul ρ hI b hfp]
  apply secondOfPair hr ρ hI hs
  · rw [reduce, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, hf, rfl⟩)
  · rw [reduce, map_mul]
    exact htf

/-- The (5.1) products annihilate the entire ordinary power on the minor open. -/
lemma ordinaryPower (hr : Reduction M p) (φ : Ambient (ZMod p) →+* R)
    (hn : ∀ f ∈ ideal M (ZMod p), φ f ^ p = 0)
    (hu : IsUnit (φ (reduce (ZMod p) M.minor)))
    (hh : ∀ a ≤ p / 200, φ (reduce (ZMod p) (M.eqn 0)) ^ a *
      φ (reduce (ZMod p) (M.eqn 1)) ^ (p / 200 - a) = 0) :
    ideal M (ZMod p) ^ (p / 200) ≤ RingHom.ker φ := by
  intro f hf
  have hm := Ideal.mem_map_of_mem φ hf
  rw [Ideal.map_pow, mapProjected hr φ hn hu] at hm
  exact (one_mul _).symm.trans (pairPower _ _ 1 (fun a ha => (one_mul _).trans (hh a ha))
    _ hm)

/-- A unit p-th power forces the base to be a unit. -/
lemma unitOfPower {x : R} (hp : 0 < p) (h : IsUnit (x ^ p)) : IsUnit x := by
  rw [← Nat.sub_add_cancel hp, pow_succ] at h
  exact (IsUnit.mul_iff.mp h).2

/-- Both U₀ and the minor at U are units over D(Λ). The p-th power of
the latter is computed before passing to the possibly trivial quotient. -/
lemma graphUnits [Fact p.Prime] (ρ : Poly M p →+* R)
    (hl : IsUnit (ρ (lambda M p))) (hy : ∀ i, ρ (U M p i) ^ p = ρ (Y M p i)) :
    IsUnit (ρ (U M p 0)) ∧ IsUnit (ρ (aeval (U M p) (reduce (ZMod p) M.minor))) := by
  rw [lambda, map_mul, IsUnit.mul_iff] at hl
  refine ⟨unitOfPower (Fact.out : p.Prime).pos (by rw [hy]; exact hl.1),
    unitOfPower (Fact.out : p.Prime).pos ?_⟩
  rw [reduceAtU, ← map_pow, ← SixStep.evFrob, SixStep.evMap]
  simp only [map_pow, hy]
  have H : IsUnit (ρ (SixStep.ev (Y M p) M.minor)) := hl.2
  rw [SixStep.evMap] at H
  exact H

/-- (5.1) after mapping to any ring killing the graph and generators
and inverting Λ. Both applications of the fraction comparison use σ. -/
lemma differenceZero [Fact p.Prime] (hr : Reduction M p)
    {σ : Section M p (p / 200)} {A : Fin 2 → Poly M p} (ha : Represents σ A)
    (ρ : Poly M p →+* R) (hc : cone M p ≤ RingHom.ker ρ)
    (hl : IsUnit (ρ (lambda M p))) (hgen : ∀ g ∈ generators M p, ρ g = 0) :
    ρ (difference M p A) = 0 := by
  have hrel (i) : ρ (U M p i ^ p - Y M p i) = 0 :=
    hgen _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have hy (i) : ρ (U M p i) ^ p = ρ (Y M p i) := by
    have he := hrel i
    rwa [map_sub, map_pow, sub_eq_zero] at he
  have hg : graph M p ≤ RingHom.ker ρ := by
    refine sup_le hc (Ideal.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hrel i
  obtain ⟨hu, hminor⟩ := graphUnits ρ hl hy
  have hn := nilProjected hr ρ hg
  have hI := ordinaryPower hr (ρ.comp (aeval (U M p)).toRingHom) hn hminor (by
    intro a ha
    have he := hgen _ (Or.inr ⟨a, ha, rfl⟩)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      reduceAtU]
    rw [map_mul, map_pow, map_pow] at he
    exact he)
  have hs := allSeconds hr ρ hn hminor hI (fun j => hgen _ (Or.inl (Or.inr ⟨j, rfl⟩)))
  have hA (i : Fin 2) : ρ (U M p 0) ^ σ.n 0 * ρ (A i) =
      ρ (Y M p (i.castLE (by decide))) ^ 100 * ρ (asPolynomial M p (σ.x 0)) := by
    obtain ⟨w, hw, he⟩ := ha.two i
    rw [compareFractions ρ hg hu hI hs hw he, Nat.mul_comm 100 p, pow_mul, hy]
  have h₀ : ρ (U M p 0) ^ σ.n 0 * ρ (A 0) =
      ρ (Y M p 0) ^ 100 * ρ (asPolynomial M p (σ.x 0)) := hA 0
  have h₁ : ρ (U M p 0) ^ σ.n 0 * ρ (A 1) =
      ρ (Y M p 1) ^ 100 * ρ (asPolynomial M p (σ.x 0)) := hA 1
  apply (hu.pow (σ.n 0)).mul_right_eq_zero.mp
  rw [difference, map_sub, map_mul, map_mul, map_pow, map_pow, mul_sub,
    mul_left_comm _ _ (ρ (A 0)), mul_left_comm _ _ (ρ (A 1)), h₀, h₁,
    mul_left_comm, sub_self]

end LocalGenerators

set_option linter.unusedVariables false in
/-- §5, first paragraph of the proof of Lemma 5.1. Identify the two
multiples of σ on D(Λ), using the local generators from the projection. -/
theorem localizedIdentity (hm : M.Valid d a) (hr : Reduction M p)
    {σ : Section M p (p / 200)} {A : Fin 2 → Poly M p} (ha : Represents σ A) :
    Member M p A := by
  let : Fact p.Prime := ⟨hr.prime⟩
  let J := Ideal.span (loc M p '' generators M p)
  let ρ := (Ideal.Quotient.mk J).comp (loc M p)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply differenceZero hr ha ρ
  · intro f hf
    change ρ f = 0
    simp only [ρ, loc, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  · have h : IsUnit (loc M p (lambda M p)) :=
      IsLocalization.Away.algebraMap_isUnit (S := LocalRing M p) (lambdaBar M p)
    exact h.map (Ideal.Quotient.mk J)
  · intro g hg
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨g, hg, rfl⟩)

section FiberCoordinates

variable [Fact p.Prime]

/-- The residue of a box monomial is its index, with no power transferred. -/
lemma partBox (α β : Multi p) (c : k) :
    part k α (monomial (boxExp β) c) = if β = α then C c else 0 := by
  have hr : remainders p (boxExp β) = β := by
    ext i
    exact Nat.mod_eq_of_lt (β i).isLt
  have hq : quotients p (boxExp β) = 0 := by
    ext i
    exact Nat.div_eq_of_lt (β i).isLt
  rw [partMonomial, hr, hq]
  rfl

/-- Substitute any four p-th roots. Expansion of variables then lands
in the scalar subring. -/
lemma evalExpand {S A : Type} [CommRing S] [CommRing A] [Algebra S A]
    (p : ℕ) (x : Fin 4 → A) (y : Fin 4 → S)
    (hy : ∀ i, x i ^ p = algebraMap S A (y i)) (f : Ambient S) :
    aeval x (expand p f) = algebraMap S A (eval y f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [expand_C, aeval_C, eval_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, expand_X, map_pow, hf, aeval_X, hy, eval_X]

omit [Fact p.Prime] in
/-- Evaluate a reduced monomial in the same order as the relative basis. -/
lemma evalBox (x : Fin 4 → Fiber M p) (α : Multi p) (c : Base M p) :
    aeval x (monomial (boxExp α) c) = c • powerProduct M p x α := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  exact (Algebra.smul_def c (powerProduct M p x α)).symm

/-- An arbitrary coordinate system which generates the algebra and has
scalar p-th powers is spanned by its reduced power products. -/
lemma spanBox (x : Fin 4 → Fiber M p) (y : Fin 4 → Base M p)
    (hy : ∀ i, x i ^ p = algebraMap (Base M p) (Fiber M p) (y i))
    (hs : Function.Surjective (aeval (R := Base M p) x)) :
    ⊤ ≤ Submodule.span (Base M p) (Set.range (powerProduct M p x)) := by
  intro z _
  obtain ⟨f, rfl⟩ := hs z
  rw [← sumParts (Base M p) p f, map_sum]
  apply Submodule.sum_mem
  intro α _
  rw [map_mul, evalBox, one_smul, evalExpand p x y hy, mul_comm (powerProduct M p x α),
    ← Algebra.smul_def (eval y (part (Base M p) α f)) (powerProduct M p x α)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- Evaluation at the given residue classes is the defining quotient map. -/
lemma fiberEval (M : Model) (p : ℕ) :
    aeval (R := Base M p) (uCoord M p) =
      Ideal.Quotient.mkₐ (Base M p) (fiberRelations M p) := by
  ext i
  rw [aeval_X]
  rfl

/-- The first-slot p-th powers in the relative algebra are the four Y's. -/
lemma uPower (M : Model) (p : ℕ) (i : Fin 4) :
    uCoord M p i ^ p = algebraMap (Base M p) (Fiber M p) (Yloc M p i) := by
  have he : Ideal.Quotient.mk (fiberRelations M p) (X i ^ p) =
      Ideal.Quotient.mk (fiberRelations M p) (C (Yloc M p i)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_pow] at he
  exact he

/-- The full kernel of simultaneous monic reduction in the relative
polynomial ring. Coefficient evaluation takes place over the localized base. -/
lemma fiberTest (f : Ambient (Base M p)) :
    f ∈ fiberRelations M p ↔
      ∀ α : Multi p, eval (Yloc M p) (part (Base M p) α f) = 0 := by
  constructor
  · intro hf α
    suffices ∀ b, eval (Yloc M p) (part (Base M p) α (b * f)) = 0 by
      simpa only [one_mul] using this 1
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro b
      rw [mul_sub, ← expand_X, ← expand_C p (Yloc M p j), map_sub, partExpand,
        partExpand, map_sub, map_mul, map_mul, eval_X, eval_C, sub_self]
    | zero => intro b; rw [mul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => intro b; rw [mul_add, map_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc, hx]
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Ideal.Quotient.mkₐ (Base M p) (fiberRelations M p)) f = 0
    rw [← fiberEval, ← sumParts (Base M p) p f, map_sum]
    exact Finset.sum_eq_zero fun α _ => by
      rw [map_mul, evalExpand p _ _ (uPower M p), h, map_zero, mul_zero]

/-- The first basis in Lemma 5.1, with linear independence from the
complete kernel test and spanning from monomial decomposition. -/
lemma firstBasis (M : Model) (p : ℕ) [Fact p.Prime] :
    ∃ B : FiberBasis M p, ∀ α, B α = powerProduct M p (uCoord M p) α := by
  have hs : Function.Surjective (aeval (R := Base M p) (uCoord M p)) := by
    rw [fiberEval]
    exact Ideal.Quotient.mk_surjective
  have hspan := spanBox _ _ (uPower M p) hs
  have hlin : LinearIndependent (Base M p) (powerProduct M p (uCoord M p)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc α
    have hz : (∑ β, monomial (boxExp β) (c β)) ∈ fiberRelations M p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change (Ideal.Quotient.mkₐ (Base M p) (fiberRelations M p)) _ = 0
      rw [← fiberEval, map_sum]
      simp only [evalBox]
      exact hc
    have he := (fiberTest _).mp hz α
    simpa [map_sum, partBox, apply_ite (eval (Yloc M p))] using he
  exact ⟨Module.Basis.mk hlin hspan, fun α => Module.Basis.mk_apply _ _ _⟩

variable {R : Type} [CommRing R]

/-- First order comparison modulo the square of the difference ideal.
Only the last two coordinates vary. -/
lemma lastTwoTaylor (x y : Fin 4 → R) (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (J : Ideal R) (hx : ∀ i, x i - y i ∈ J) (f : IntegralForm) :
    SixStep.ev x f - SixStep.ev y f -
      (SixStep.ev y (pderiv 2 f) * (x 2 - y 2) +
       SixStep.ev y (pderiv 3 f) * (x 3 - y 3)) ∈ J ^ 2 := by
  let L (f : IntegralForm) := SixStep.ev y (pderiv 2 f) * (x 2 - y 2) +
    SixStep.ev y (pderiv 3 f) * (x 3 - y 3)
  have hm (f) : L f ∈ J :=
    J.add_mem (J.mul_mem_left _ (hx 2)) (J.mul_mem_left _ (hx 3))
  change SixStep.ev x f - SixStep.ev y f - L f ∈ J ^ 2
  induction f using MvPolynomial.induction_on with
  | C c => simp [L, SixStep.ev]
  | add f g hf hg =>
    have ha : L (f + g) = L f + L g := by
      simp only [L, map_add, add_mul]
      ring
    rw [map_add, map_add, ha]
    convert (J ^ 2).add_mem hf hg using 1
    ring
  | mul_X f i hf =>
    have hL : L (f * X i) = y i * L f + SixStep.ev y f * (x i - y i) := by
      fin_cases i <;> simp [L, pderiv_X, SixStep.ev, h₀, h₁] <;> ring
    have he : (x i - y i) * L f ∈ J ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hx i) (hm f)
    rw [map_mul, map_mul, hL]
    simp only [SixStep.ev, eval₂Hom_X']
    convert (J ^ 2).add_mem ((J ^ 2).mul_mem_left (x i) hf) he using 1
    ring

/-- If the two tuples have identical equation values and the Jacobian minor
is a unit then their nilpotent coordinate differences vanish. This uses the
same first graded piece as the geometric-fibre argument of Lemma 5.1. -/
lemma jacobianUnique (M : Model) (x y : Fin 4 → R)
    (h₀ : x 0 = y 0) (h₁ : x 1 = y 1)
    (he : ∀ i, SixStep.ev x (M.eqn i) = SixStep.ev y (M.eqn i))
    (hu : IsUnit (SixStep.ev y M.minor))
    (hn : ∀ i, IsNilpotent (x i - y i)) : x = y := by
  let J : Ideal R := Ideal.span (Set.range fun i => x i - y i)
  have hx (i) : x i - y i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  have hl (i) := lastTwoTaylor x y h₀ h₁ J hx (M.eqn i)
  simp only [he, sub_self, zero_sub, neg_mem_iff] at hl
  have hsq : J ≤ J ^ 2 := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change x i - y i ∈ J ^ 2
    suffices SixStep.ev y M.minor * (x i - y i) ∈ J ^ 2 by
      obtain ⟨v, hv⟩ := hu
      rw [← hv] at this
      simpa using (J ^ 2).mul_mem_left (↑v⁻¹ : R) this
    let d (i : Fin 2) (j : Fin 4) := SixStep.ev y (pderiv j (M.eqn i))
    rw [Model.minor, map_sub, map_mul, map_mul]
    change (d 0 2 * d 1 3 - d 0 3 * d 1 2) * (x i - y i) ∈ J ^ 2
    fin_cases i
    · simp [h₀]
    · simp [h₁]
    · convert (J ^ 2).sub_mem ((J ^ 2).mul_mem_left (d 1 3) (hl 0))
        ((J ^ 2).mul_mem_left (d 0 3) (hl 1)) using 1
      dsimp [d]
      ring
    · convert (J ^ 2).sub_mem ((J ^ 2).mul_mem_left (d 0 2) (hl 1))
        ((J ^ 2).mul_mem_left (d 1 2) (hl 0)) using 1
      dsimp [d]
      ring
  have hr : J ≤ (⊥ : Ideal R).radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, h⟩ := hn i
    exact ⟨n, h⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr
    (Submodule.fg_span (Set.finite_range _))
  have hall (m : ℕ) : J ≤ J ^ (m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      exact hsq.trans (by rw [pow_two, pow_succ J (m+1)]; exact mul_le_mul' ih le_rfl)
  have hz := (hall n).trans ((Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn)
  exact funext fun i => sub_eq_zero.mp (hz (hx i))

/-- The relative algebra is killed by p, including the degenerate case. -/
lemma fiberChar (M : Model) (p : ℕ) : (p : Fiber M p) = 0 := by
  rw [← map_natCast (algebraMap (Base M p) (Fiber M p)),
    ← map_natCast (algebraMap (ConeBasis.RingP M p) (Base M p)),
    ← map_natCast (algebraMap (ZMod p) (ConeBasis.RingP M p)), ZMod.natCast_self,
    map_zero, map_zero, map_zero]

/-- Frobenius of every integral polynomial in U is its evaluation on Y.
Using the integral carry formula avoids a nontriviality assumption on the base. -/
lemma fiberFrob (M : Model) (p : ℕ) [Fact p.Prime] (f : IntegralForm) :
    SixStep.ev (uCoord M p) f ^ p =
      algebraMap (Base M p) (Fiber M p) (SixStep.ev (Yloc M p) f) := by
  have he := congrArg (SixStep.ev (uCoord M p)) (SixStep.carryExact (p := p) f)
  rw [map_mul, map_natCast, fiberChar, zero_mul, map_sub, map_pow, SixStep.evBind] at he
  simp only [SixStep.ev, eval₂Hom_X', uPower] at he
  rw [SixStep.evMap]
  exact sub_eq_zero.mp he.symm |>.symm

/-- The determinant at U is a unit because its p-th power is the image
of the inverted minor on the full reduced cone. -/
lemma fiberUnit (M : Model) (p : ℕ) [Fact p.Prime] :
    IsUnit (SixStep.ev (uCoord M p) M.minor) := by
  apply unitOfPower (Fact.out : p.Prime).pos
  rw [fiberFrob]
  apply IsUnit.map
  have h := IsLocalization.Away.algebraMap_isUnit (S := Base M p) (projectP M p 0 * deltaP M p)
  rw [map_mul, IsUnit.mul_iff] at h
  have hd : IsUnit (algebraMap (ConeBasis.RingP M p) (Base M p)
      (SixStep.ev (projectP M p) M.minor)) := h.2
  rw [SixStep.evMap] at hd
  exact hd

/-- The t system has scalar p-th powers as well. -/
lemma tPower (M : Model) (p : ℕ) [Fact p.Prime] :
    ∃ y : Fin 4 → Base M p, ∀ i, tCoord M p i ^ p =
      algebraMap (Base M p) (Fiber M p) (y i) := by
  refine ⟨![Yloc M p 0, Yloc M p 1, SixStep.ev (Yloc M p) (M.eqn 0),
    SixStep.ev (Yloc M p) (M.eqn 1)], ?_⟩
  intro i
  fin_cases i
  · exact uPower M p 0
  · exact uPower M p 1
  · exact fiberFrob M p (M.eqn 0)
  · exact fiberFrob M p (M.eqn 1)

/-- Two maps agreeing on scalars and t agree on every U, by the difference
ideal calculation with the invertible Jacobian. -/
lemma determineU (M : Model) (p : ℕ) [Fact p.Prime] (f g : Fiber M p →+* R)
    (hb : ∀ c, f (algebraMap (Base M p) (Fiber M p) c) =
      g (algebraMap (Base M p) (Fiber M p) c))
    (ht : ∀ i, f (tCoord M p i) = g (tCoord M p i)) :
    (fun i => f (uCoord M p i)) = fun i => g (uCoord M p i) := by
  apply jacobianUnique M _ _ (ht 0) (ht 1)
  · intro i
    rw [← SixStep.evMap, ← SixStep.evMap]
    fin_cases i
    · exact ht 2
    · exact ht 3
  · rw [← SixStep.evMap]
    exact (fiberUnit M p).map g
  · intro i
    have hp : (p : R) = 0 := by rw [← map_natCast f, fiberChar, map_zero]
    have hh := SixStep.crossIdentity (p := p)
      (f (uCoord M p i) - g (uCoord M p i)) (g (uCoord M p i))
    rw [sub_add_cancel, hp, zero_mul, add_zero, ← map_pow g, ← map_pow f, uPower, hb] at hh
    exact ⟨p, add_right_cancel (hh.symm.trans (zero_add _).symm)⟩

/-- Apply descent to the actual image of polynomial evaluation at t. -/
lemma tSurjective (M : Model) (p : ℕ) [Fact p.Prime] (B : FiberBasis M p) :
    Function.Surjective (aeval (R := Base M p) (tCoord M p)) := by
  let : Module.Finite (Base M p) (Fiber M p) := Module.Finite.of_basis B
  let S := (aeval (R := Base M p) (tCoord M p)).range
  suffices ∀ z : Fiber M p, z ∈ S from this
  apply finiteDescent
  intro D _ f g he
  have hb (c : Base M p) := he _ (S.algebraMap_mem c)
  have ht (i) : f (tCoord M p i) = g (tCoord M p i) := he _ ⟨X i, aeval_X _ _⟩
  have hx (i) := congrFun (determineU M p f g hb ht) i
  intro z
  have hs : Function.Surjective (aeval (R := Base M p) (uCoord M p)) := by
    rw [fiberEval]
    exact Ideal.Quotient.mk_surjective
  obtain ⟨F, rfl⟩ := hs z
  induction F using MvPolynomial.induction_on with
  | C c => rw [aeval_C, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, aeval_X, hx]

/-- A spanning family indexed by the basis set of a finite free module
over a commutative ring is a basis, including when the ring is trivial. -/
lemma basisFromSpan {S A ι : Type} [CommRing S] [AddCommGroup A] [Module S A]
    [Fintype ι] (B : Module.Basis ι S A) (v : ι → A)
    (hv : ⊤ ≤ Submodule.span S (Set.range v)) :
    ∃ T : Module.Basis ι S A, ∀ α, T α = v α := by
  cases subsingleton_or_nontrivial S with
  | inl h =>
    have : Subsingleton A := Module.subsingleton S A
    exact ⟨B, fun _ => Subsingleton.elim _ _⟩
  | inr h =>
    have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hv
      (Module.finrank_eq_card_basis B).symm
    exact ⟨Module.Basis.mk hi hv, fun α => Module.Basis.mk_apply _ _ _⟩

end FiberCoordinates

set_option linter.unusedVariables false in
/-- §5, pp. 20–21. The Jacobian is a unit in each geometric fiber.
Apply the linear part argument to the ideal of differences between two
maps agreeing on t. This works over the base itself, and finite epimorphism
descent gives generation without choosing roots in geometric fibres. -/
theorem twoBases (hm : M.Valid d a) (hr : Reduction M p) :
    ∃ B T, Bases M p B T := by
  let : Fact p.Prime := ⟨hr.prime⟩
  obtain ⟨B, hB⟩ := firstBasis M p
  obtain ⟨y, hy⟩ := tPower M p
  obtain ⟨T, hT⟩ := basisFromSpan B _ (spanBox _ y hy (tSurjective M p B))
  exact ⟨B, T, hB, hT⟩

section TopCoefficient

open SixStep (ev)
variable [Fact p.Prime]

/-- Read any coefficient of an ambient polynomial in a supplied U basis.
Expansion of the residue part is scalar in the fibre. -/
lemma readBox {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α) (α : Multi p)
    (f : Ambient (Base M p)) :
    B.coord α (aeval (uCoord M p) f) = eval (Yloc M p) (part (Base M p) α f) := by
  conv_lhs => rw [← sumParts (Base M p) p f, map_sum, map_sum]
  rw [Finset.sum_eq_single α]
  · rw [map_mul, evalBox, one_smul, evalExpand p _ _ (uPower M p),
      mul_comm (powerProduct M p (uCoord M p) α), ← hB]
    have hs (c : Base M p) : algebraMap (Base M p) (Fiber M p) c * B α = c • B α :=
      (Algebra.smul_def _ _).symm
    rw [hs, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro β _ hne
    rw [map_mul, evalBox, one_smul, evalExpand p _ _ (uPower M p),
      mul_comm (powerProduct M p (uCoord M p) β), ← hB]
    have hs (c : Base M p) : algebraMap (Base M p) (Fiber M p) c * B β = c • B β :=
      (Algebra.smul_def _ _).symm
    rw [hs, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
  · simp

/-- The coefficient ring of the fibre is killed by p. -/
lemma baseChar (M : Model) (p : ℕ) : (p : Base M p) = 0 := by
  rw [← map_natCast (algebraMap (ConeBasis.RingP M p) (Base M p)),
    ← map_natCast (algebraMap (ZMod p) (ConeBasis.RingP M p)), ZMod.natCast_self,
    map_zero, map_zero]

/-- The top coefficient kills derivatives. If lowering an exponent by one
lands at p−1 modulo p, the old exponent was a multiple of p. -/
lemma topDerivative {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α)
    (hp : 0 < p) (i : Fin 4) (f : IntegralForm) :
    B.coord (topIndex p hp) (ev (uCoord M p) (pderiv i f)) = 0 := by
  have he (g : IntegralForm) : ev (uCoord M p) g =
      aeval (uCoord M p) (reduce (Base M p) g) := by
    rw [reduce, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (Base M p) (Fiber M p)).comp _) (Int.castRingHom _)]
  rw [he, readBox hB, reduce, ← pderiv_map]
  generalize MvPolynomial.map (Int.castRingHom (Base M p)) f = g
  rw [g.as_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro m _
  rw [pderiv_monomial, partMonomial]
  split
  next hm =>
    have hd : p ∣ m i := by
      by_cases h : m i = 0
      · rw [h]; exact dvd_zero p
      have hr : (m i - 1) % p = p - 1 := by
        have h' := congrArg (fun α : Multi p => (α i).val) hm
        change (m - Finsupp.single i 1 : Fin 4 →₀ ℕ) i % p = p - 1 at h'
        simpa using h'
      refine ⟨1 + (m i - 1) / p, ?_⟩
      have HH := Nat.mod_add_div (m i - 1) p
      rw [hr] at HH
      rw [Nat.mul_add, Nat.mul_one]
      omega
    obtain ⟨d, hd⟩ := hd
    rw [hd, Nat.cast_mul, baseChar, zero_mul, mul_zero, map_zero, map_zero]
  next => rw [map_zero]

/-- Mixed polynomial partial derivatives commute over the integers. -/
lemma mixedPartials (i j : Fin 4) (f : IntegralForm) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    have h (a b : Fin 4) : pderiv a (pderiv b (X l : IntegralForm)) = 0 := by
      rw [pderiv_X, Pi.single_apply]
      split <;> simp
    simp only [pderiv_mul, map_add, h, hf]
    ring


/-- Components in the last two directions of f^a df. -/
def formEntry (f : IntegralForm) (a : ℕ) (i : Fin 4) : IntegralForm :=
  f ^ a * pderiv i f

/-- For the top exponent keep the Cartier representative. Lower exponents
have an exact primitive after multiplication by a unit. -/
def retained (p : ℕ) (f : IntegralForm) (a : Fin p) (i : Fin 4) : IntegralForm :=
  if a.val = p - 1 then X i ^ (p-1) * bind₁ (fun j => X j ^ p) (pderiv i f) else 0

/-- The retained components differ from the original ones by a single
exact differential, up to a scalar between 1 and p−1. -/
lemma exactCorrection (f : IntegralForm) (a : Fin p) :
    ∃ n : ℕ, 0 < n ∧ n < p ∧ ∃ H : IntegralForm, ∀ i,
      n * (formEntry f a.val i - retained p f a i) = pderiv i H := by
  by_cases ha : a.val = p - 1
  · refine ⟨1, by decide, (Fact.out : p.Prime).one_lt, -carry p f, fun i => ?_⟩
    rw [retained, ite_eq_left ha, formEntry, ha, map_neg, carryDerivative, Nat.cast_one, one_mul,
      neg_sub]
  · refine ⟨a.val + 1, by omega, by omega, f ^ (a.val + 1), fun i => ?_⟩
    rw [retained, ite_eq_right ha, sub_zero, formEntry, pderiv_pow, Nat.add_sub_cancel,
      mul_assoc]

/-- Closedness of the power times a differential, in the two directions
needed for the determinant. -/
lemma formClosed (f : IntegralForm) (a : ℕ) :
    pderiv 2 (formEntry f a 3) = pderiv 3 (formEntry f a 2) := by
  rw [formEntry, formEntry, pderiv_mul, pderiv_mul, pderiv_pow, pderiv_pow,
    mixedPartials 2 3]
  ring

/-- Closedness is preserved by removing the exact correction. -/
lemma retainedClosed (f : IntegralForm) (a : Fin p) :
    pderiv 2 (retained p f a 3) = pderiv 3 (retained p f a 2) := by
  obtain ⟨n, hn, _, H, he⟩ := exactCorrection f a
  have hd := mixedPartials 2 3 H
  rw [← he 3, ← he 2, pderiv_mul, pderiv_mul, Derivation.map_natCast, Derivation.map_natCast,
    zero_mul, zero_mul, zero_add, zero_add, map_sub, map_sub, formClosed] at hd
  have heq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne' : (n : IntegralForm) ≠ 0) hd
  exact sub_right_injective heq

/-- The alternating coefficient of the two last differentials. -/
def wedge (u v : Fin 4 → IntegralForm) : IntegralForm := u 2 * v 3 - u 3 * v 2

/-- An exact form paired with a closed one yields a divergence, even after
multiplication by a polynomial in the two pencil variables. -/
lemma exactWedge {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α) (hp : 0 < p)
    (c : IntegralForm) (hc₂ : pderiv 2 c = 0) (hc₃ : pderiv 3 c = 0)
    (v : Fin 4 → IntegralForm) (hv : pderiv 2 (v 3) = pderiv 3 (v 2)) (H : IntegralForm) :
    B.coord (topIndex p hp) (ev (uCoord M p) (c * wedge (fun i => pderiv i H) v)) = 0 := by
  have he : c * wedge (fun i => pderiv i H) v =
      pderiv 2 (c * H * v 3) - pderiv 3 (c * H * v 2) := by
    simp only [wedge, pderiv_mul, hc₂, hc₃, hv]
    ring
  rw [he, map_sub, map_sub, topDerivative hB, topDerivative hB, sub_zero]

/-- Remove one exact correction inside the top-coefficient pairing. -/
lemma replaceForm {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α) (hp : 0 < p)
    (c : IntegralForm) (hc₂ : pderiv 2 c = 0) (hc₃ : pderiv 3 c = 0)
    (v : Fin 4 → IntegralForm) (hv : pderiv 2 (v 3) = pderiv 3 (v 2))
    (f : IntegralForm) (a : Fin p) :
    B.coord (topIndex p hp) (ev (uCoord M p) (c * wedge (formEntry f a.val) v)) =
    B.coord (topIndex p hp) (ev (uCoord M p) (c * wedge (retained p f a) v)) := by
  obtain ⟨n, hn, hnp, H, he⟩ := exactCorrection f a
  have hunit : IsUnit (n : Base M p) := by
    have hu : IsUnit (n : ZMod p) := isUnit_iff_ne_zero.mpr
      (mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hnp))
    simpa only [map_natCast] using (hu.map (algebraMap (ZMod p) (ConeBasis.RingP M p))).map
      (algebraMap (ConeBasis.RingP M p) (Base M p))
  have hdiff : c * wedge (fun i => pderiv i H) v = (n : IntegralForm) *
      (c * wedge (formEntry f a.val) v - c * wedge (retained p f a) v) := by
    simp only [wedge, ← he]
    ring
  have hz := exactWedge hB hp c hc₂ hc₃ v hv H
  rw [hdiff, ← nsmul_eq_mul, map_nsmul, map_nsmul, nsmul_eq_mul,
    map_sub, map_sub] at hz
  exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hz)

/-- Apply the exact-form calculation to both factors of the determinant. -/
lemma replaceBoth {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α) (hp : 0 < p)
    (c : IntegralForm) (hc₂ : pderiv 2 c = 0) (hc₃ : pderiv 3 c = 0)
    (f g : IntegralForm) (a b : Fin p) :
    B.coord (topIndex p hp) (ev (uCoord M p)
      (c * wedge (formEntry f a.val) (formEntry g b.val))) =
    B.coord (topIndex p hp) (ev (uCoord M p)
      (c * wedge (retained p f a) (retained p g b))) := by
  rw [replaceForm hB hp c hc₂ hc₃ _ (formClosed g b.val)]
  have swap (u v : Fin 4 → IntegralForm) : c * wedge u v = -(c * wedge v u) := by
    unfold wedge
    ring
  rw [swap, map_neg, map_neg, replaceForm hB hp c hc₂ hc₃ _ (retainedClosed f a),
    swap, map_neg, map_neg, neg_neg]

/-- After the two corrections only the top exponents of the last two
variables survive. The remaining determinant is the p-th power substitution. -/
lemma retainedMinor (M : Model) (p : ℕ) (a b : Fin p) :
    wedge (retained p (M.eqn 0) a) (retained p (M.eqn 1) b) =
      if a.val = p-1 ∧ b.val = p-1 then
        X 2 ^ (p-1) * X 3 ^ (p-1) *
          bind₁ (fun j => X j ^ p) M.minor else 0 := by
  by_cases ha : a.val = p-1 <;> by_cases hb : b.val = p-1 <;>
    simp only [wedge, retained, ha, hb, and_self, false_and, and_false, ↓reduceIte,
      Model.minor, map_sub, map_mul] <;> ring

/-- The four reduced exponents form the basis monomial in explicit order. -/
lemma productFour (M : Model) (p : ℕ) (x : Fin 4 → Fiber M p) (β : Multi p) :
    powerProduct M p x β =
      x 0 ^ (β 0).val * x 1 ^ (β 1).val * (x 2 ^ (β 2).val * x 3 ^ (β 3).val) := by
  rw [powerProduct, Fin.prod_univ_four]
  ring

/-- Extracting the coefficient on the surviving term is now scalar
multiplication by the localized determinant followed by the basis test. -/
lemma topMinor {B : FiberBasis M p}
    (hB : ∀ α, B α = powerProduct M p (uCoord M p) α) (hp : 0 < p) (β : Multi p) :
    B.coord (topIndex p hp) (ev (uCoord M p)
      ((X 0 ^ (β 0).val * X 1 ^ (β 1).val) *
        wedge (retained p (M.eqn 0) (β 2)) (retained p (M.eqn 1) (β 3)))) =
      if β = topIndex p hp then algebraMap _ _ (deltaP M p) else 0 := by
  rw [retainedMinor]
  split
  next h =>
    have he : ev (uCoord M p) (bind₁ (fun i => X i ^ p) M.minor) =
        algebraMap (Base M p) (Fiber M p) (algebraMap _ _ (deltaP M p)) := by
      rw [SixStep.evBind]
      simp only [ev, eval₂Hom_X', uPower]
      change ev (fun i => algebraMap (Base M p) (Fiber M p) (Yloc M p i)) _ =
        algebraMap (Base M p) (Fiber M p) (algebraMap (ConeBasis.RingP M p) (Base M p)
          (ev (projectP M p) M.minor))
      rw [SixStep.evMap, SixStep.evMap]
      rfl
    have hh : ev (uCoord M p)
        ((X 0 ^ (β 0).val * X 1 ^ (β 1).val) *
          (X 2 ^ (p-1) * X 3 ^ (p-1) * bind₁ (fun i => X i ^ p) M.minor)) =
        (algebraMap (ConeBasis.RingP M p) (Base M p) (deltaP M p)) • B β := by
      rw [map_mul, map_mul, map_mul, he, hB, productFour, h.1, h.2]
      simp only [map_mul, map_pow, ev, eval₂Hom_X']
      refine Eq.trans ?_ (Algebra.smul_def (algebraMap (ConeBasis.RingP M p)
        (Base M p) (deltaP M p)) (_ : Fiber M p)).symm
      ring
    rw [hh, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  next h =>
    have hne : β ≠ topIndex p hp := by
      rintro rfl
      exact h ⟨rfl, rfl⟩
    rw [mul_zero, map_zero, map_zero, ite_eq_right hne]

end TopCoefficient

set_option linter.unusedVariables false in
/-- Zhang–Xuan v3, (5.2), p. 21. Extract top U-degree on the exact
relative forms and the determinant term. Differentiating the integral
carry gives a primitive for the top-exponent correction, so the computation
of the determinant works directly over the base. -/
theorem formula52 (hm : M.Valid d a) (hr : Reduction M p)
    {B T : FiberBasis M p} (h : Bases M p B T) :
    JacobianFormula M p B hr.prime.pos := by
  let : Fact p.Prime := ⟨hr.prime⟩
  intro β
  let c : IntegralForm := X 0 ^ (β 0).val * X 1 ^ (β 1).val
  have hc₂ : pderiv 2 c = 0 := by simp [c]
  have hc₃ : pderiv 3 c = 0 := by simp [c]
  have he : eval₂ (Int.castRingHom _) (uCoord M p) M.minor *
      powerProduct M p (tCoord M p) β =
      SixStep.ev (uCoord M p) (c * wedge (formEntry (M.eqn 0) (β 2).val)
        (formEntry (M.eqn 1) (β 3).val)) := by
    rw [productFour]
    change SixStep.ev (uCoord M p) M.minor * (uCoord M p 0 ^ (β 0).val *
      uCoord M p 1 ^ (β 1).val * (SixStep.ev (uCoord M p) (M.eqn 0) ^ (β 2).val *
      SixStep.ev (uCoord M p) (M.eqn 1) ^ (β 3).val)) = _
    simp only [Model.minor, c, wedge, formEntry, map_sub, map_mul, map_pow,
      SixStep.ev, eval₂Hom_X']
    ring
  rw [he, ← Module.Basis.coord_apply, replaceBoth h.1 hr.prime.pos c hc₂ hc₃]
  exact topMinor h.1 hr.prime.pos β

section DualDivision

variable [Fact p.Prime] {B T : FiberBasis M p}

/-- The complementary exponent used in the coefficient formula after (5.2). -/
def complementIndex (α : Multi p) : Multi p :=
  fun i => ⟨p - 1 - (α i).val, by have := (α i).isLt; omega⟩

/-- Reduce one product of two box monomials. A carry in any coordinate
leaves an exponent strictly below p−1 in that coordinate. -/
lemma complementProduct (M : Model) (α β : Multi p) :
    ∃ (c : Base M p) (γ : Multi p),
      powerProduct M p (tCoord M p) (complementIndex α) *
        powerProduct M p (tCoord M p) β = c • powerProduct M p (tCoord M p) γ ∧
      (γ = topIndex p (Fact.out : p.Prime).pos ↔ α = β) ∧ (α = β → c = 1) := by
  obtain ⟨y,hy⟩ := tPower M p
  let n (i : Fin 4) := p-1-(α i).val+(β i).val
  let c (i : Fin 4) := if n i < p then (1 : Base M p) else y i
  let γ : Multi p := fun i => ⟨if n i < p then n i else n i - p, by
    have := (α i).isLt
    have := (β i).isLt
    unfold n
    split <;> omega⟩
  refine ⟨∏ i, c i, γ, ?_, ?_, ?_⟩
  · have ha (z : Base M p) (b : Fiber M p) : z • b = algebraMap (Base M p) (Fiber M p) z * b :=
      Algebra.smul_def z b
    rw [powerProduct,powerProduct,powerProduct,ha,map_prod,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_add]
    change tCoord M p i ^ n i = _ * tCoord M p i ^ (γ i).val
    by_cases h : n i < p
    · simp [c,γ,h]
    · simp only [c,γ,ite_eq_right h,← hy,← pow_add,Nat.add_sub_of_le (le_of_not_gt h)]
  · constructor
    · intro h
      funext i
      have he := congrArg Fin.val (congrFun h i)
      apply Fin.ext
      simp only [γ,topIndex,n] at he
      split at he <;> omega
    · rintro rfl
      funext i
      apply Fin.ext
      simp only [γ,topIndex,n]
      split <;> omega
  · rintro rfl
    apply Finset.prod_eq_one
    intro i _
    exact ite_eq_left (by unfold n; omega)

/-- The Jacobian pairing with a complementary power is diagonal, with
the same unit on every diagonal entry. -/
lemma dualEntry (h : Bases M p B T) (hp : 0 < p) (hj : JacobianFormula M p B hp)
    (α β : Multi p) :
    B.coord (topIndex p hp) (SixStep.ev (uCoord M p) M.minor *
      (powerProduct M p (tCoord M p) (complementIndex α) * T β)) =
      if α = β then algebraMap _ _ (deltaP M p) else 0 := by
  obtain ⟨c,γ,he,hγ,hc⟩ := complementProduct M α β
  rw [h.2,he,mul_smul_comm,map_smul,Module.Basis.coord_apply]
  change c • B.repr (eval₂ (Int.castRingHom _) (uCoord M p) M.minor *
    powerProduct M p (tCoord M p) γ) (topIndex p hp) = _
  rw [hj]
  simp only [hγ]
  split
  · rw [hc (by assumption),one_smul]
  · rw [smul_zero]

/-- Zhang–Xuan v3, p. 21. Extract any t coefficient from one U coefficient,
keeping the single factor of Δ(Y) on the right. -/
lemma dualCoefficient (h : Bases M p B T) (hp : 0 < p) (hj : JacobianFormula M p B hp)
    (α : Multi p) (E : Fiber M p) :
    B.coord (topIndex p hp) (SixStep.ev (uCoord M p) M.minor *
      (powerProduct M p (tCoord M p) (complementIndex α) * E)) =
      T.repr E α * algebraMap _ _ (deltaP M p) := by
  conv_lhs => rw [← T.sum_repr E]
  rw [Finset.mul_sum,Finset.mul_sum,map_sum]
  simp only [mul_smul_comm, map_smul, dualEntry h hp hj, smul_eq_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The last two coordinates are nilpotent of order at most p by the
projected kernel test, before imposing the ordinary power. -/
lemma tNil (hr : Reduction M p) : tCoord M p 2 ^ p = 0 ∧ tCoord M p 3 ^ p = 0 := by
  have h (i : Fin 2) : SixStep.ev (uCoord M p) (M.eqn i) ^ p = 0 := by
    have hx : reduce (ZMod p) (M.eqn i) ∈ ideal M (ZMod p) :=
      Ideal.subset_span ⟨_,hr.equations i,rfl⟩
    rw [← hr.projected] at hx
    change aeval (projectP M p) _ = 0 at hx
    rw [reduce, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (ZMod p) (ConeBasis.RingP M p)).comp _) (Int.castRingHom _)] at hx
    have he := congrArg (algebraMap (ConeBasis.RingP M p) (Base M p))
      (show SixStep.ev (projectP M p) (M.eqn i) = 0 from hx)
    rw [SixStep.evMap,map_zero] at he
    rw [fiberFrob,show SixStep.ev (Yloc M p) (M.eqn i) = 0 from he,map_zero]
  exact ⟨h 0,h 1⟩

/-- On low indices the complementary power annihilates the ordinary
power ideal, by testing the mixed generators separately. -/
lemma complementKills (hr : Reduction M p) (α : Multi p) (n : ℕ)
    (hlow : (α 2).val + (α 3).val < n) (E : Fiber M p)
    (he : E ∈ Ideal.span ({tCoord M p 2, tCoord M p 3} : Set (Fiber M p)) ^ n) :
    powerProduct M p (tCoord M p) (complementIndex α) * E = 0 := by
  let x : Fin 2 → Fiber M p := ![tCoord M p 2,tCoord M p 3]
  have hs : Set.range x = {tCoord M p 2,tCoord M p 3} := by
    ext z
    simp [x, or_comm]
  rw [← hs] at he
  refine pairPower x n _ ?_ E he
  intro a ha
  rw [show x 0 = tCoord M p 2 from rfl, show x 1 = tCoord M p 3 from rfl,
    productFour,mul_assoc, mul_mul_mul_comm (tCoord M p 2 ^ _), ← pow_add, ← pow_add]
  have hnil := tNil hr
  by_cases h : (α 2).val < a
  · have h' : p ≤ (complementIndex α 2).val + a := by simp only [complementIndex]; omega
    rw [pow_eq_zero_of_le h' hnil.1,zero_mul,mul_zero]
  · have h' : p ≤ (complementIndex α 3).val + (n-a) := by simp only [complementIndex]; omega
    rw [pow_eq_zero_of_le h' hnil.2,mul_zero,mul_zero]

/-- Exact ordinary-power membership criterion in the specified t basis.
The converse uses the actual monomial products and does not invert a matrix. -/
lemma powerMembership (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos) (n : ℕ) (E : Fiber M p) :
    E ∈ Ideal.span ({tCoord M p 2, tCoord M p 3} : Set (Fiber M p)) ^ n ↔
      ∀ α : Multi p, (α 2).val + (α 3).val < n → T.repr E α = 0 := by
  let J := Ideal.span ({tCoord M p 2,tCoord M p 3} : Set (Fiber M p))
  constructor
  · intro he α hα
    have hx := dualCoefficient h hr.prime.pos hj α E
    rw [complementKills hr α n hα E he,mul_zero,map_zero] at hx
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Base M p)
      (projectP M p 0 * deltaP M p)
    rw [map_mul, IsUnit.mul_iff] at hu
    exact hu.2.mul_left_eq_zero.mp hx.symm
  · intro hc
    rw [← T.sum_repr E]
    apply Ideal.sum_mem
    intro α _
    by_cases hα : (α 2).val + (α 3).val < n
    · rw [hc α hα,zero_smul]
      exact Ideal.zero_mem _
    rw [h.2, productFour]
    apply (J^n).smul_of_tower_mem
    apply Ideal.mul_mem_left
    apply Ideal.pow_le_pow_right (le_of_not_gt hα)
    have h₂ : tCoord M p 2 ∈ J := Ideal.subset_span (by simp)
    have h₃ : tCoord M p 3 ∈ J := Ideal.subset_span (by simp)
    exact pow_add J (α 2).val (α 3).val ▸
      Ideal.mul_mem_mul (Ideal.pow_mem_pow h₂ (α 2).val) (Ideal.pow_mem_pow h₃ (α 3).val)

omit [Fact p.Prime] in
/-- Split off the mixed generator selected by min(α₂,n). The quotient
has only smaller nonnegative exponents. -/
lemma factorMixed (M : Model) (α : Multi p) (n : ℕ)
    (ha : n ≤ (α 2).val + (α 3).val) :
    let t := tCoord M p
    let a := min (α 2).val n
    powerProduct M p t α = t 2 ^ a * t 3 ^ (n-a) *
      (t 0 ^ (α 0).val * t 1 ^ (α 1).val * (t 2 ^ ((α 2).val-a) * t 3 ^ ((α 3).val-(n-a)))) := by
  intro t a
  rw [productFour,mul_left_comm (t 2 ^ a * _),mul_mul_mul_comm (t 2 ^ a),
    ← pow_add, ← pow_add, Nat.add_sub_of_le (show a ≤ (α 2).val from min_le_left _ _),
    Nat.add_sub_of_le (show n-a ≤ (α 3).val by unfold a; omega)]

/-- The unnormalized division identity on p. 21. Only high t indices
survive. Each coefficient is obtained by one top U coefficient extraction,
with a single common scalar Δ(Y). -/
lemma fiberDivision (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos) (n : ℕ) (E : Fiber M p)
    (he : E ∈ Ideal.span ({tCoord M p 2, tCoord M p 3} : Set (Fiber M p)) ^ n) :
    let t := tCoord M p
    (algebraMap (ConeBasis.RingP M p) (Base M p) (deltaP M p)) • E =
      ∑ α : Multi p with n ≤ (α 2).val + (α 3).val,
        B.coord (topIndex p hr.prime.pos) (SixStep.ev (uCoord M p) M.minor *
          (powerProduct M p t (complementIndex α) * E)) •
        (t 2 ^ min (α 2).val n * t 3 ^ (n-min (α 2).val n) *
          (t 0 ^ (α 0).val * t 1 ^ (α 1).val *
            (t 2 ^ ((α 2).val-min (α 2).val n) *
              t 3 ^ ((α 3).val-(n-min (α 2).val n))))) := by
  intro t
  conv_lhs => rw [← T.sum_repr E]
  rw [Finset.smul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α _
  split
  next hα =>
    rw [dualCoefficient h hr.prime.pos hj, h.2, factorMixed M α n hα, mul_comm (T.repr E α), mul_smul]
  next hα =>
    rw [(powerMembership hr h hj n E).mp he α (by omega),zero_smul,smul_zero]

/-- The two second equations eliminate both final V coefficients with
one denominator. The determinant is evaluated at Y by Frobenius. -/
lemma eliminatePair (M : Model) (p : ℕ) [Fact p.Prime] (b₂ b₃ : Fiber M p) :
    let h (i : Fin 2) (j : Fin 4) := SixStep.ev (uCoord M p) (pderiv j (M.eqn i)) ^ p
    let Δ := algebraMap (Base M p) (Fiber M p) (algebraMap _ _ (deltaP M p))
    let c := b₂*h 1 3 - b₃*h 1 2
    let d := b₃*h 0 2 - b₂*h 0 3
    IsUnit Δ ∧ c * h 0 2 + d * h 1 2 = Δ*b₂ ∧ c * h 0 3 + d * h 1 3 = Δ*b₃ := by
  intro h Δ c d
  have he : Δ = SixStep.ev (uCoord M p) M.minor ^ p := by
    rw [fiberFrob]
    change algebraMap (Base M p) (Fiber M p) (algebraMap (ConeBasis.RingP M p) (Base M p)
      (SixStep.ev (projectP M p) M.minor)) = _
    rw [SixStep.evMap]
    rfl
  refine ⟨he.symm ▸ (fiberUnit M p).pow p, ?_⟩
  have hdet : Δ = h 0 2 * h 1 3 - h 0 3 * h 1 2 := by
    rw [he,Model.minor,map_sub,map_mul,map_mul]
    let u := SixStep.ev (uCoord M p) (pderiv 2 (M.eqn 0)) *
      SixStep.ev (uCoord M p) (pderiv 3 (M.eqn 1))
    let v := SixStep.ev (uCoord M p) (pderiv 3 (M.eqn 0)) *
      SixStep.ev (uCoord M p) (pderiv 2 (M.eqn 1))
    have H := SixStep.crossIdentity (p := p) (u-v) v
    rw [sub_add_cancel,fiberChar,zero_mul,add_zero] at H
    change (u-v)^p = _
    rw [eq_sub_of_add_eq H.symm]
    simp only [u,v,h,mul_pow]
  rw [hdet]
  dsimp only [c,d]
  constructor <;> ring

end DualDivision

/-- Package a sum over any finite set of indices as the required list of
products. Enlarge all four bounds without changing the multipliers. -/
lemma effectiveOfIndexed {A : Fin 2 → Poly M p} {N L : ℕ} (hNL : N ≤ L)
    (h : ∃ (ι : Type) (_ : Fintype ι) (f : ι → Poly M p) (q : ι → LocalRing M p),
      loc M p (difference M p A) = ∑ i, loc M p (f i) * q i ∧
        ∀ i, f i ∈ generators M p ∧ Cost M p N (loc M p (f i) * q i)) :
    Effective M p L A := by
  obtain ⟨ι,hι,f,q,he,hf⟩ := h
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,f ∘ e,q ∘ e,he.trans (Equiv.sum_comp e
    (fun i => loc M p (f i) * q i)).symm, fun i => ?_⟩
  obtain ⟨hgen,b,hb,w,hw,hd⟩ := hf (e i)
  refine ⟨hgen,b,hb.trans hNL,w,hw,fun m hm => ?_⟩
  obtain ⟨hv,hu,hy⟩ := hd m hm
  exact ⟨hv,hu.trans (Nat.mul_le_mul_right _ hNL),hy.trans hNL⟩

section Division
open ConeBasis
open SixStep (ev)

/-- The full chart ideal is precisely extension of the full cone ideal
along the inclusion of the Y variables. -/
lemma chartIdeal (M : Model) (p : ℕ) :
    cone M p = Ideal.map (placeY M p).toRingHom (idealP M p) := by
  rw [idealP, Ideal.map_span, Set.image_image]
  unfold cone
  congr 1
  have he (f : MvPolynomial M.Index ℤ) :
      (placeY M p).toRingHom (MvPolynomial.map (Int.castRingHom (ZMod p)) f) =
        eval₂ (Int.castRingHom (Poly M p)) (fun j : Coord M => X (.inr j)) f := by
    change rename Sum.inr _ = _
    rw [rename_eq_aeval, aeval_eq_eval₂Hom, eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap (ZMod p) (Poly M p)).comp _) (Int.castRingHom _)]
    rfl
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image, he, Finset.mem_coe, eq_comm]

/-- Remove all complete blocks of p copies of the chosen U coordinate. -/
def trimU (p : ℕ) (i : Fin 4) (m : Variable M →₀ ℕ) : Variable M →₀ ℕ :=
  m - Finsupp.single (.inl (i,0)) (p * (m (.inl (i,0)) / p))

/-- Remainder of monic division by a single graph generator in the original
polynomial ring. Only the selected U exponent is changed. -/
def remU (M : Model) (p : ℕ) (i : Fin 4) : Poly M p →ₗ[ZMod p] Poly M p :=
  (basisMonomials (Variable M) (ZMod p)).constr (ZMod p) fun m =>
    monomial (trimU p i m) 1 * Y M p i ^ (m (.inl (i,0)) / p)

/-- The prime-field coefficient is unaffected by reduction. -/
lemma remUMonomial (i : Fin 4) (m : Variable M →₀ ℕ) (c : ZMod p) :
    remU M p i (monomial m c) =
      monomial (trimU p i m) c * Y M p i ^ (m (.inl (i,0)) / p) := by
  have h : remU M p i (monomial m 1) =
      monomial (trimU p i m) 1 * Y M p i ^ (m (.inl (i,0)) / p) :=
    (basisMonomials (Variable M) (ZMod p)).constr_basis (ZMod p)
      (fun e => monomial (trimU p i e) 1 * Y M p i ^ (e (.inl (i,0)) / p)) m
  rw [show monomial m c = c • monomial m (1 : ZMod p) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, h, ← smul_mul_assoc,
    smul_monomial, smul_eq_mul, mul_one]

/-- The subtraction from a monomial is an honest multiple of the same
graph generator. Summing gives divisibility before passage to the cone. -/
lemma remUDvd (i : Fin 4) (w : Poly M p) :
    U M p i ^ p - Y M p i ∣ w - remU M p i w := by
  rw [w.as_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro m _
  let n := m (.inl (i,0)) / p
  have he : trimU p i m + Finsupp.single (.inl (i,0)) (p*n) = m := by
    apply tsub_add_cancel_of_le
    intro j
    by_cases hj : (.inl (i,0) : Variable M) = j
    · subst j
      rw [Finsupp.single_eq_same]
      exact Nat.mul_div_le _ _
    · simp [hj]
  have hx : monomial (trimU p i m) (w.coeff m) * (U M p i ^ p) ^ n =
      monomial m (w.coeff m) := by
    rw [← pow_mul, U, X_pow_eq_monomial, monomial_mul_monomial, he, mul_one]
  rw [remUMonomial, ← hx, ← mul_sub]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ n) _

/-- The division is linear over the full polynomial ring in Y. -/
lemma remUCoeff (i : Fin 4) (w : Poly M p) (F : MvPolynomial M.Index (ZMod p)) :
    remU M p i (w * placeY M p F) = remU M p i w * placeY M p F := by
  rw [w.as_sum, F.as_sum, map_sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  let e := n.mapDomain (Sum.inr : M.Index → Variable M)
  have hz : e (.inl (i,0)) = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have he : trimU p i (m + e) = trimU p i m + e := by
    ext j
    simp only [trimU, Finsupp.tsub_apply, Finsupp.add_apply, hz, add_zero]
    by_cases hj : (.inl (i,0) : Variable M) = j
    · subst j
      rw [hz, add_zero, add_zero]
    · simp [hj]
  rw [placeY, rename_monomial, monomial_mul_monomial, remUMonomial, remUMonomial,
    mul_right_comm (monomial _ _), monomial_mul_monomial, he, Finsupp.add_apply, hz, add_zero]

/-- A projected form is a polynomial of degree at most one over the full
variables, independently of its vanishing modulo p. -/
lemma projectLinear (M : Model) (p : ℕ) [Fact p.Prime] (i : Fin 4) :
    ∃ F : MvPolynomial M.Index (ZMod p), placeY M p F = Y M p i ∧ F.totalDegree ≤ 1 := by
  refine ⟨M.project X i, ?_, ?_⟩
  · simp only [Model.project, placeY, map_sum, map_mul, map_intCast, rename_X, Y]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ZMod p →+* MvPolynomial M.Index (ZMod p)), totalDegree_C,
    totalDegree_X, zero_add]

/-- Each block removed costs one extra Y degree and changes no V
degree, so the charge is at most N. -/
lemma remUBound [Fact p.Prime] (i : Fin 4) {w : Poly M p} {N L : ℕ}
    (hw : ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧ ydeg M m ≤ L) :
    ∀ m ∈ (remU M p i w).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧ ydeg M m ≤ L+N := by
  obtain ⟨F,hF,hdeg⟩ := projectLinear M p i
  intro m hm
  rw [mem_support_iff, w.as_sum, map_sum, coeff_sum] at hm
  obtain ⟨s,hs,hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [remUMonomial, ← hF, ← map_pow, ← mem_support_iff] at hsm
  obtain ⟨t,ht,r,hr,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hsm)
  have ht' : t = trimU p i s := by
    rw [mem_support_iff, coeff_monomial] at ht
    split at ht
    · exact Eq.symm (by assumption)
    · contradiction
  subst t
  rw [placeY, support_rename_of_injective Sum.inr_injective] at hr
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  have hs' : s (.inl (i,0)) ≤ N*p :=
    (Finset.single_le_sum (f := fun j => s (.inl (j,0))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hw s hs).2.1
  have hn : s (.inl (i,0)) / p ≤ N :=
    Nat.div_le_of_le_mul (by rwa [mul_comm])
  have hy : q.degree ≤ N := (le_totalDegree hq).trans ((totalDegree_pow F _).trans
    ((Nat.mul_le_mul hn hdeg).trans_eq (Nat.mul_one _)))
  have hu (j : Fin 4 × Fin 2) :
      q.mapDomain (Sum.inr : M.Index → Variable M) (.inl j) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have hq' (j) : q.mapDomain (Sum.inr : M.Index → Variable M) (.inr j) = q j :=
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _
  have hle : trimU p i s ≤ s := tsub_le_self
  simp only [vdeg, udeg, ydeg, Finsupp.add_apply, hu, hq', add_zero,
    Finset.sum_add_distrib, ← Finsupp.degree_eq_sum]
  exact ⟨(Finset.sum_le_sum (fun j _ => hle (.inl (j,1)))).trans (hw s hs).1,
    (Finset.sum_le_sum (fun j _ => hle (.inl (j,0)))).trans (hw s hs).2.1,
    Nat.add_le_add ((Finset.sum_le_sum (fun j _ => hle (.inr j))).trans (hw s hs).2.2) hy⟩

/-- Separate support bounds in the original chart, before any quotients. -/
def Bounds (v u y : ℕ) (w : Poly M p) : Prop :=
  ∀ m ∈ w.support, vdeg M m ≤ v ∧ udeg M m ≤ u ∧ ydeg M m ≤ y

variable {v u y v' u' y' : ℕ} {w z : Poly M p}

/-- Increase any of the three degree bounds. -/
lemma Bounds.mono (h : Bounds v u y w) (hv : v ≤ v') (hu : u ≤ u') (hy : y ≤ y') :
    Bounds v' u' y' w := fun m hm =>
  ⟨(h m hm).1.trans hv, (h m hm).2.1.trans hu, (h m hm).2.2.trans hy⟩

/-- Differences preserve common bounds. -/
lemma Bounds.sub (h : Bounds v u y w) (g : Bounds v u y z) : Bounds v u y (w-z) :=
  fun m hm => (Finset.mem_union.mp (support_sub _ _ _ hm)).elim (h m) (g m)

/-- Every exponent in a sum occurs in one of its terms. -/
lemma boundsSum {ι : Type} {s : Finset ι} {f : ι → Poly M p}
    (h : ∀ i ∈ s, Bounds v u y (f i)) : Bounds v u y (∑ i ∈ s, f i) := by
  intro m hm
  rw [mem_support_iff, coeff_sum] at hm
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact h i hi m (mem_support_iff.mpr he)

/-- Convolution adds the three degrees separately. -/
lemma Bounds.mul (h : Bounds v u y w) (g : Bounds v' u' y' z) :
    Bounds (v+v') (u+u') (y+y') (w*z) := by
  intro m hm
  obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  simpa only [vdeg,udeg,ydeg,Finsupp.add_apply,Finset.sum_add_distrib] using
    And.intro (Nat.add_le_add (h i hi).1 (g j hj).1)
      (And.intro (Nat.add_le_add (h i hi).2.1 (g j hj).2.1)
        (Nat.add_le_add (h i hi).2.2 (g j hj).2.2))

/-- Constants introduce no variables. -/
lemma boundsC (c : ZMod p) : Bounds (M := M) 0 0 0 (C c) := by
  intro m hm
  rw [mem_support_iff, coeff_C] at hm
  split at hm
  · subst m
    simp [vdeg,udeg,ydeg]
  · contradiction

/-- Raise a bounded polynomial to a natural power. -/
lemma Bounds.pow (h : Bounds v u y w) (n : ℕ) :
    Bounds (n*v) (n*u) (n*y) (w^n) := by
  induction n with
  | zero => simpa using (boundsC (M := M) (1 : ZMod p))
  | succ n ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul h

/-- Products add the bounds of all factors. -/
lemma boundsProd {ι : Type} {s : Finset ι} {f : ι → Poly M p} {V U Y : ι → ℕ}
    (h : ∀ i ∈ s, Bounds (V i) (U i) (Y i) (f i)) :
    Bounds (∑ i ∈ s, V i) (∑ i ∈ s, U i) (∑ i ∈ s, Y i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boundsC (M := M) (1 : ZMod p))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

/-- Total degree controls substitutions of integral polynomials. -/
lemma boundsEval {f : IntegralForm} {D : ℕ} (hf : f.totalDegree ≤ D)
    {x : Fin 4 → Poly M p} (hx : ∀ i, Bounds v u y (x i)) :
    Bounds (D*v) (D*u) (D*y) (ev x f) := by
  rw [f.as_sum, map_sum]
  apply boundsSum
  intro m hm
  rw [SixStep.ev, eval₂Hom_monomial, Finsupp.prod_fintype m _ (by simp)]
  have hc : Bounds 0 0 0 (Int.castRingHom (Poly M p) (f.coeff m)) := by
    simpa using (boundsC (M := M) (f.coeff m : ZMod p))
  have H := hc.mul (boundsProd (s := Finset.univ) (f := fun i => x i ^ m i)
    (V := fun i => m i*v) (U := fun i => m i*u) (Y := fun i => m i*y)
    (fun i _ => (hx i).pow _))
  simp only [zero_add, ← Finset.sum_mul, ← Finsupp.degree_eq_sum] at H
  have h := (le_totalDegree hm).trans hf
  exact H.mono (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h)

variable [Fact p.Prime]

/-- A first coordinate has U-degree one only. -/
lemma boundsU (M : Model) (p : ℕ) [Fact p.Prime] (i : Fin 4) :
    Bounds 0 1 0 (U M p i) := by
  intro m hm
  rw [U, support_X, Finset.mem_singleton] at hm
  subst m
  simp [vdeg,udeg,ydeg,Finsupp.single_apply]

/-- A full polynomial contributes only its full-cone degree. -/
lemma boundsFull {F : MvPolynomial M.Index (ZMod p)} (h : F.totalDegree ≤ y) :
    Bounds 0 0 y (placeY M p F) := by
  intro m hm
  rw [placeY, support_rename_of_injective Sum.inr_injective] at hm
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hm
  have hu (j : Fin 4 × Fin 2) :
      q.mapDomain (Sum.inr : M.Index → Variable M) (.inl j) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have hy (j) : q.mapDomain (Sum.inr : M.Index → Variable M) (.inr j) = q j :=
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _
  simp only [vdeg,udeg,ydeg,hu,hy,Finset.sum_const_zero,← Finsupp.degree_eq_sum]
  exact ⟨le_rfl,le_rfl,(le_totalDegree hq).trans h⟩

/-- A projected linear form costs one in the full variables. -/
lemma boundsY (M : Model) (p : ℕ) [Fact p.Prime] (i : Fin 4) :
    Bounds 0 0 1 (Y M p i) := by
  obtain ⟨F,he,hd⟩ := projectLinear M p i
  rw [← he]
  exact boundsFull hd

/-- The integral carry has support inside the two terms of its numerator. -/
lemma carryDegree (p : ℕ) (f : IntegralForm) :
    (carry p f).totalDegree ≤ f.totalDegree * p := by
  let b := expand p f - f^p
  have hb : b.totalDegree ≤ f.totalDegree * p := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_expand]
    · exact (totalDegree_pow _ _).trans_eq (Nat.mul_comm _ _)
  change (∑ m ∈ b.support, monomial m (b.coeff m / (p : ℤ))).totalDegree ≤ _
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm =>
    (totalDegree_monomial_le _ _).trans ((le_totalDegree hm).trans hb))

/-- Constant slot followed by the four second coordinates. -/
def slot (M : Model) (p : ℕ) : Option (Fin 4) → Poly M p
  | none => 1
  | some i => V M p i

/-- Restoring a slot costs at most one V. -/
lemma boundsSlot (M : Model) (p : ℕ) [Fact p.Prime] (k : Option (Fin 4)) :
    Bounds 1 0 0 (slot M p k) := by
  cases k with
  | none =>
    simpa [slot] using (boundsC (M := M) (1 : ZMod p)).mono (by decide : 0 ≤ 1) le_rfl le_rfl
  | some i =>
    intro m hm
    rw [slot, V, support_X, Finset.mem_singleton] at hm
    subst m
    simp [vdeg,udeg,ydeg,Finsupp.single_apply]

/-- Separate a chart monomial into the full variables and its U and V powers. -/
lemma splitChartMonomial (m : Variable M →₀ ℕ) (c : ZMod p) :
    ∃ F : MvPolynomial M.Index (ZMod p), F.totalDegree ≤ ydeg M m ∧
      monomial m c = placeY M p F * (∏ i : Fin 4, U M p i ^ m (.inl (i,0))) *
        (∏ i : Fin 4, V M p i ^ m (.inl (i,1))) := by
  let q : M.Index →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => m (.inr j))
  refine ⟨monomial q c,(totalDegree_monomial_le _ _).trans_eq ?_,?_⟩
  · change q.degree = _
    rw [Finsupp.degree_eq_sum]
    rfl
  have hq (i) : q i = m (.inr i) := rfl
  rw [monomial_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype q _ (by simp), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,Finset.prod_mul_distrib,placeY,map_mul,map_prod,map_pow,
    rename_X,rename_C,hq,U,V]
  ring

omit [Fact p.Prime] in
/-- A V exponent of degree at most one selects just one of the five slots. -/
lemma selectSlot (m : Variable M →₀ ℕ) (h : vdeg M m ≤ 1) :
    ∃ k, (∏ i : Fin 4, V M p i ^ m (.inl (i,1))) = slot M p k := by
  by_cases hz : ∀ i : Fin 4, m (.inl (i,1)) = 0
  · exact ⟨none, by simp [hz,slot]⟩
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have he := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => m (.inl (j,1)))
    (Finset.mem_univ i)
  unfold vdeg at h
  refine ⟨some i,?_⟩
  rw [Finset.prod_eq_single i]
  · rw [show m (.inl (i,1)) = 1 by omega,pow_one,slot]
  · intro j hj hji
    have hh := Finset.single_le_sum (f := fun j : Fin 4 => m (.inl (j,1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji,hj⟩)
    rw [show m (.inl (j,1)) = 0 by omega,pow_zero]
  · simp

omit [Fact p.Prime] in
/-- Group a finite sum by the single factor selected in each summand. -/
lemma collectSlots {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Poly M p)
    (W : κ → Poly M p)
    (h : ∀ i ∈ s, ∃ k b, Bounds 0 u y b ∧ f i = b * W k) :
    ∃ b : κ → Poly M p, (∀ k, Bounds 0 u y (b k)) ∧
      ∑ i ∈ s, f i = ∑ k, b k * W k := by
  classical
  choose k b hb he using fun i : s => h i i.property
  refine ⟨fun j => ∑ i : s with k i = j, b i,
    fun j => boundsSum fun i _ => hb i,?_⟩
  simp only [Finset.sum_mul,Finset.sum_filter]
  rw [Finset.sum_comm, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun i _ => by simp [he i]

/-- Split an affine input without changing either of the other degree bounds. -/
lemma splitAffine (h : Bounds 1 u y w) :
    ∃ b : Option (Fin 4) → Poly M p, (∀ k, Bounds 0 u y (b k)) ∧
      w = ∑ k, b k * slot M p k := by
  rw [w.as_sum]
  apply collectSlots
  intro m hm
  obtain ⟨F,hd,he⟩ := splitChartMonomial m (w.coeff m)
  obtain ⟨k,hk⟩ := selectSlot (p := p) m (h m hm).1
  rw [hk] at he
  refine ⟨k,_,?_,he⟩
  have H := (boundsFull hd).mul (boundsProd (s := Finset.univ)
    (f := fun i : Fin 4 => U M p i ^ m (.inl (i,0)))
    (V := fun i => m (.inl (i,0))*0) (U := fun i => m (.inl (i,0))*1)
    (Y := fun i => m (.inl (i,0))*0) (fun i _ => (boundsU M p i).pow _))
  simp only [mul_zero,mul_one,Finset.sum_const_zero,zero_add,add_zero] at H
  exact H.mono le_rfl (h m hm).2.1 (h m hm).2.2

/-- The full-cone coefficient map into the localized base. -/
def baseCoeff (M : Model) (p : ℕ) : MvPolynomial M.Index (ZMod p) →+* Base M p :=
  (algebraMap (RingP M p) (Base M p)).comp (classP M p).toRingHom

/-- Evaluate a chart polynomial in the relative algebra at chosen V values. -/
def atFiber (v : Fin 4 → Fiber M p) : Poly M p →+* Fiber M p :=
  let ρ := (algebraMap (Base M p) (Fiber M p)).comp (baseCoeff M p)
  eval₂Hom (ρ.comp C) (Sum.elim (fun ij => if ij.2 = 0 then uCoord M p ij.1 else v ij.1)
    (fun j => ρ (X j)))

omit [Fact p.Prime] in
/-- First coordinates always map to the universal U tuple. -/
lemma atFiberU (x : Fin 4 → Fiber M p) (i : Fin 4) :
    atFiber x (U M p i) = uCoord M p i := by
  simp [atFiber,U]

omit [Fact p.Prime] in
/-- Second coordinates may be freely prescribed before imposing the equations. -/
lemma atFiberV (x : Fin 4 → Fiber M p) (i : Fin 4) :
    atFiber x (V M p i) = x i := by
  simp [atFiber,V]

/-- Full polynomials evaluate through the localized coefficient ring. -/
lemma atFiberFull (x : Fin 4 → Fiber M p) (F : MvPolynomial M.Index (ZMod p)) :
    atFiber x (placeY M p F) = algebraMap (Base M p) (Fiber M p) (baseCoeff M p F) := by
  have he : (atFiber x).comp (placeY M p).toRingHom =
      (algebraMap (Base M p) (Fiber M p)).comp (baseCoeff M p) := by
    ext j : 2 <;> simp [atFiber,placeY]
  exact DFunLike.congr_fun he F

/-- Evaluation of each projected linear form on the full cone. -/
lemma atFiberY (x : Fin 4 → Fiber M p) (i : Fin 4) :
    atFiber x (Y M p i) = algebraMap (Base M p) (Fiber M p) (Yloc M p i) := by
  have he (j : M.Index) : atFiber x (X (.inr j)) =
      algebraMap (Base M p) (Fiber M p) (baseCoeff M p (X j)) := by
    simpa [placeY] using atFiberFull x (X j)
  simp only [Y,map_sum,map_mul,he,Yloc,projectP,Model.project,map_intCast]
  simp [baseCoeff]

/-- Substitution at Y followed by reduction is scalar evaluation. -/
lemma atFiberEv (x : Fin 4 → Fiber M p) (f : IntegralForm) :
    atFiber x (ev (Y M p) f) = algebraMap (Base M p) (Fiber M p)
      (algebraMap (RingP M p) (Base M p) (ev (projectP M p) f)) := by
  simp only [SixStep.evMap,atFiberY,Yloc]

/-- The chart evaluation extends across both the cone and Λ localization. -/
lemma atFiberLift (x : Fin 4 → Fiber M p) :
    ∃ ρ : LocalRing M p →+* Fiber M p, ∀ w, ρ (loc M p w) = atFiber x w := by
  have hc : cone M p ≤ RingHom.ker (atFiber x) := by
    rw [chartIdeal,Ideal.map_le_iff_le_comap]
    intro F hF
    change atFiber x (placeY M p F) = 0
    rw [atFiberFull]
    have hz : classP M p F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hF
    simp [baseCoeff,hz]
  let φ := Ideal.Quotient.lift (cone M p) (atFiber x) (fun _ h => hc h)
  have hφ : IsUnit (φ (lambdaBar M p)) := by
    change IsUnit (atFiber x (Y M p 0 * ev (Y M p) M.minor))
    rw [map_mul, atFiberY, atFiberEv, ← map_mul]
    apply IsUnit.map
    change IsUnit (algebraMap (RingP M p) (Base M p) (projectP M p 0) *
      algebraMap (RingP M p) (Base M p) (deltaP M p))
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine ⟨IsLocalization.Away.lift _ hφ,fun w => ?_⟩
  rw [loc,RingHom.comp_apply,IsLocalization.Away.lift_eq]
  rfl

/-- The canonical map from the localized full cone to the chart localization. -/
lemma baseToChart (M : Model) (p : ℕ) :
    ∃ ρ : Base M p →+* LocalRing M p, ∀ F, ρ (baseCoeff M p F) = loc M p (placeY M p F) := by
  let φ : RingP M p →+* LocalRing M p := Ideal.Quotient.lift (idealP M p)
    ((loc M p).comp (placeY M p).toRingHom) (by
      intro F hF
      have he : placeY M p F ∈ cone M p := by
        rw [chartIdeal]
        exact Ideal.mem_map_of_mem (placeY M p).toRingHom hF
      simp [loc,Ideal.Quotient.eq_zero_iff_mem.mpr he])
  have he (j : M.Index) : φ (classP M p (X j)) = loc M p (X (.inr j)) := by
    change loc M p (placeY M p (X j)) = _
    rw [placeY,rename_X]
  have hy (i) : φ (projectP M p i) = loc M p (Y M p i) := by
    simp only [projectP,Model.project,map_sum,map_mul,map_intCast,he,Y]
  have hφ : IsUnit (φ (projectP M p 0 * deltaP M p)) := by
    change IsUnit (φ (projectP M p 0 * ev (projectP M p) M.minor))
    rw [map_mul,hy,SixStep.evMap]
    simp only [hy]
    rw [← SixStep.evMap,← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (S := LocalRing M p) (lambdaBar M p)
  refine ⟨IsLocalization.Away.lift _ hφ,fun F => ?_⟩
  rw [baseCoeff,RingHom.comp_apply,IsLocalization.Away.lift_eq]
  rfl

omit [Fact p.Prime] in
/-- A zero bound forces each exponent in that group to vanish. -/
lemma slotFree {m : Variable M →₀ ℕ} (h : vdeg M m ≤ 0) (i : Fin 4) :
    m (.inl (i,1)) = 0 :=
  Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j => m (.inl (j,1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

/-- No second variable occurs in a coefficient of the affine expansion. -/
lemma Bounds.independent (h : Bounds 0 u y w) (x : Fin 4 → Fiber M p) :
    atFiber x w = atFiber 0 w := by
  rw [w.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨F,_,he⟩ := splitChartMonomial m (w.coeff m)
  rw [he]
  simp only [slotFree (h m hm).1,pow_zero,Finset.prod_const_one,mul_one,
    map_mul,map_prod,map_pow,atFiberU,atFiberFull]

variable {B T : FiberBasis M p} {N L : ℕ}

/-- In the U box the coordinates of a single scalar multiple are Kronecker deltas. -/
lemma readScalar (B : FiberBasis M p) (α β : Multi p) (c : Base M p) :
    B.coord β (algebraMap (Base M p) (Fiber M p) c * B α) = if α = β then c else 0 := by
  rw [← Algebra.smul_def, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases h : α = β
  · simp [h]
  · simp [h,Finsupp.single_eq_of_ne (Ne.symm h)]

/-- On each V-free monomial reduce U exponents modulo p, charging one
full linear factor for each removed block of p. -/
lemma liftCoordinate (h : Bases M p B T) (hw : Bounds 0 (N*p) L w) (β : Multi p) :
    ∃ F : MvPolynomial M.Index (ZMod p), F.totalDegree ≤ L+N ∧
      baseCoeff M p F = B.coord β (atFiber 0 w) := by
  classical
  have oneTerm (m : w.support) :
      ∃ F : MvPolynomial M.Index (ZMod p), F.totalDegree ≤ L+N ∧
        baseCoeff M p F = B.coord β (atFiber 0 (monomial m.val (w.coeff m.val))) := by
    obtain ⟨hv,hu,hy⟩ := hw m m.property
    obtain ⟨F,hF,he⟩ := splitChartMonomial m.val (w.coeff m.val)
    let n (i : Fin 4) := m.val (.inl (i,0))
    let q (i) := n i / p
    let α : Multi p := fun i => ⟨n i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
    choose Y' hY hdeg using projectLinear M p
    let G := F * ∏ i, Y' i ^ q i
    have hG : G.totalDegree ≤ L+N := by
      refine (totalDegree_mul _ _).trans (Nat.add_le_add (hF.trans hy)
        ((totalDegree_finsetProd _ _).trans ?_))
      refine (Finset.sum_le_sum (g := q) fun i _ => (totalDegree_pow _ _).trans
        ((Nat.mul_le_mul_left _ (hdeg i)).trans_eq (Nat.mul_one _))).trans ?_
      apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
      rw [Finset.mul_sum, Nat.mul_comm p N]
      exact (Finset.sum_le_sum (fun i _ => Nat.mul_div_le (n i) p)).trans hu
    have hm (i) : uCoord M p i ^ n i =
        algebraMap (Base M p) (Fiber M p) (baseCoeff M p (Y' i ^ q i)) *
          uCoord M p i ^ (α i).val := by
      rw [← atFiberFull 0, map_pow, hY, map_pow, atFiberY, ← uPower, ← pow_mul, ← pow_add]
      exact congrArg (uCoord M p i ^ ·) (Nat.div_add_mod (n i) p).symm
    have hv' : atFiber 0 (monomial m.val (w.coeff m.val)) =
        algebraMap (Base M p) (Fiber M p) (baseCoeff M p G) * B α := by
      rw [he]
      simp only [slotFree hv,pow_zero,Finset.prod_const_one,mul_one,map_mul,atFiberFull,
        map_prod,map_pow,atFiberU]
      change _ * (∏ i, uCoord M p i ^ n i) = _
      simp only [hm,Finset.prod_mul_distrib,h.1,powerProduct,G,map_mul,map_prod,map_pow,mul_assoc]
    rw [hv',readScalar]
    split
    · exact ⟨G,hG,rfl⟩
    · exact ⟨0,by simp,map_zero _⟩
  choose F hd he using oneTerm
  refine ⟨∑ i, F i,(totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => hd i),?_⟩
  conv_rhs => rw [w.as_sum,← Finset.sum_coe_sort]
  simp only [map_sum,he]

/-- A U-box polynomial independent of V whose coordinates vanish has
zero image in the actual chart localization. -/
lemma boxZero (h : Bases M p B T) (hw : Bounds 0 u y w)
    (hb : ∀ m ∈ w.support, ∀ i : Fin 4, m (.inl (i,0)) < p)
    (hz : atFiber 0 w = 0) : loc M p w = 0 := by
  classical
  obtain ⟨ρ,hρ⟩ := baseToChart M p
  let Xb (α : Multi p) := ∏ i, loc M p (U M p i) ^ (α i).val
  have he : loc M p w = ∑ β, ρ (B.coord β (atFiber 0 w)) * Xb β := by
    rw [w.as_sum,map_sum,map_sum]
    simp only [map_sum,Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ)]
    apply Finset.sum_congr rfl
    intro m hm
    obtain ⟨F,_,hf⟩ := splitChartMonomial m (w.coeff m)
    let α : Multi p := fun i => ⟨m (.inl (i,0)),hb m hm i⟩
    rw [hf]
    simp only [slotFree (hw m hm).1,pow_zero,Finset.prod_const_one,mul_one,map_mul,
      atFiberFull,map_prod,map_pow,atFiberU]
    have he' : (∏ i, uCoord M p i ^ m (.inl (i,0))) = B α := (h.1 α).symm
    rw [he']
    simp only [readScalar,apply_ite ρ,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,hρ]
    rfl
  simp [he,hz]

/-- A monic remainder preserves all V-free and previously reduced slots,
and puts its own exponent below p. -/
lemma remUBox (i : Fin 4) (hw : Bounds 0 (N*p) L w) :
    Bounds 0 (N*p) (L+N) (remU M p i w) ∧
      ∀ m ∈ (remU M p i w).support, ∀ j : Fin 4, j = i ∨
        (∀ s ∈ w.support, s (.inl (j,0)) < p) → m (.inl (j,0)) < p := by
  have h := remUBound i (N := N) (L := L) (hw.mono (by decide : 0 ≤ 1) le_rfl le_rfl)
  have hs (m) (hm : m ∈ (remU M p i w).support) :
      ∃ s ∈ w.support, ∀ j : Fin 4 × Fin 2, m (.inl j) = trimU p i s (.inl j) := by
    obtain ⟨F,hF,_⟩ := projectLinear M p i
    rw [mem_support_iff,w.as_sum,map_sum,coeff_sum] at hm
    obtain ⟨s,hs,hsm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [remUMonomial, ← hF, ← map_pow, ← mem_support_iff] at hsm
    obtain ⟨t,ht,r,hr,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hsm)
    rw [mem_support_iff,coeff_monomial] at ht
    split at ht
    · subst t
      rw [placeY,support_rename_of_injective Sum.inr_injective] at hr
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨s,hs,fun j => by rw [Finsupp.add_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp),add_zero]⟩
    · contradiction
  constructor
  · intro m hm
    obtain ⟨s,h' ,he⟩ := hs m hm
    refine ⟨?_,(h m hm).2⟩
    simp only [vdeg,he]
    exact (Finset.sum_le_sum fun j _ =>
      (show trimU p i s ≤ s from tsub_le_self) (.inl (j,1))).trans (hw s h').1
  intro m hm j hj
  obtain ⟨s,h',he⟩ := hs m hm
  rw [he]
  rcases hj with rfl | hj
  · rw [trimU,Finsupp.tsub_apply,Finsupp.single_eq_same,← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ (Fact.out : p.Prime).pos
  · exact lt_of_le_of_lt ((show trimU p i s ≤ s from tsub_le_self) _) (hj s h')

/-- Exact graph kernel on V-free polynomials with a bounded witness.
The additive monoid records any further common multiplier on the four
products. Its membership is a consequence of the same four divisions. -/
lemma graphKernel (h : Bases M p B T) (hw : Bounds 0 (N*p) L w)
    (S : AddSubmonoid (LocalRing M p)) (r : LocalRing M p)
    (hs : ∀ (i : Fin 4) (z : Poly M p), U M p i ^ p - Y M p i ∣ z →
      Bounds 0 (N*p) (L+4*N) z → r * loc M p z ∈ S) :
    let G := Ideal.span (Set.range fun i => loc M p (U M p i ^ p - Y M p i))
    (atFiber 0 w = 0 ↔ loc M p w ∈ G) ∧ (loc M p w ∈ G → r * loc M p w ∈ S) := by
  intro G
  obtain ⟨ρ,hρ⟩ := atFiberLift (M := M) (p := p) 0
  have hk : G ≤ RingHom.ker ρ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ρ (loc M p (U M p i ^ p - Y M p i)) = 0
    rw [hρ,map_sub,map_pow,atFiberU,atFiberY,uPower,sub_self]
  have back (he : loc M p w ∈ G) : atFiber 0 w = 0 := by
    rw [← hρ]
    exact hk he
  suffices main : atFiber 0 w = 0 → loc M p w ∈ G ∧ r * loc M p w ∈ S from
    ⟨⟨fun h => (main h).1,back⟩,fun h => (main (back h)).2⟩
  have step {z : Poly M p} {l : ℕ} (i : Fin 4) (hz : Bounds 0 (N*p) l z)
      (hl : l+N ≤ L+4*N) (he : atFiber 0 z = 0) :
      let z' := remU M p i z
      atFiber 0 z' = 0 ∧ (loc M p z' ∈ G ∧ r * loc M p z' ∈ S →
        loc M p z ∈ G ∧ r * loc M p z ∈ S) := by
    intro z'
    have hd : U M p i ^ p - Y M p i ∣ z-z' := remUDvd i z
    have hg : loc M p (z-z') ∈ G := by
      obtain ⟨q,hq⟩ := hd
      rw [hq,map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i,rfl⟩)
    have ha := hs i _ hd (((hz.mono le_rfl le_rfl (Nat.le_add_right l N)).sub
      (remUBox i hz).1).mono le_rfl le_rfl hl)
    have hk' : ρ (loc M p (z-z')) = 0 := hk hg
    rw [hρ,map_sub,he,zero_sub,neg_eq_zero] at hk'
    refine ⟨hk',fun ⟨h₁,h₂⟩ => ?_⟩
    rw [map_sub] at hg ha
    rw [mul_sub] at ha
    exact ⟨by simpa using G.add_mem hg h₁,by simpa using S.add_mem ha h₂⟩
  intro he
  obtain ⟨b₀,r₀⟩ := remUBox 0 hw
  obtain ⟨b₁,r₁⟩ := remUBox 1 b₀
  obtain ⟨b₂,r₂⟩ := remUBox 2 b₁
  obtain ⟨b₃,r₃⟩ := remUBox 3 b₂
  obtain ⟨e₀,f₀⟩ := step 0 hw (by omega) he
  obtain ⟨e₁,f₁⟩ := step 1 b₀ (by omega) e₀
  obtain ⟨e₂,f₂⟩ := step 2 b₁ (by omega) e₁
  obtain ⟨e₃,f₃⟩ := step 3 b₂ (by omega) e₂
  apply f₀
  apply f₁
  apply f₂
  apply f₃
  have hz := boxZero h b₃ (fun m hm i => r₃ m hm i (or_iff_not_imp_left.mpr fun h₃ s hs =>
    r₂ s hs i (or_iff_not_imp_left.mpr fun h₂ t ht =>
      r₁ t ht i (or_iff_not_imp_left.mpr fun h₁ q hq => r₀ q hq i (.inl (by omega)))))) e₃
  rw [hz,mul_zero]
  exact ⟨G.zero_mem,S.zero_mem⟩

/-- Coordinates of the second basis before either quotient. -/
def chartT (M : Model) (p : ℕ) : Fin 4 → Poly M p :=
  ![U M p 0,U M p 1,ev (U M p) (M.eqn 0),ev (U M p) (M.eqn 1)]

/-- A lifted box monomial in the second coordinates. -/
def chartPower (M : Model) (p : ℕ) (α : Multi p) : Poly M p :=
  ∏ i, chartT M p i ^ (α i).val

omit [Fact p.Prime] in
/-- Evaluation sends the lifted box to the prescribed second basis. -/
lemma chartPowerEval (M : Model) (p : ℕ) (α : Multi p) :
    atFiber 0 (chartPower M p α) = powerProduct M p (tCoord M p) α := by
  have he (i) : atFiber 0 (chartT M p i) = tCoord M p i := by
    have hf (j) : atFiber 0 (ev (U M p) (M.eqn j)) = ev (uCoord M p) (M.eqn j) := by
      simp only [SixStep.evMap,atFiberU]
    fin_cases i
    · exact atFiberU 0 0
    · exact atFiberU 0 1
    · exact hf 0
    · exact hf 1
  simp only [chartPower,map_prod,map_pow,he,powerProduct]

/-- Each second-basis monomial has controlled U-degree. -/
lemma chartPowerBounds (hm : M.Valid d a) (α : Multi p) :
    Bounds 0 ((2+2*M.D)*(p-1)) 0 (chartPower M p α) := by
  have hf (i : Fin 2) : Bounds 0 M.D 0 (ev (U M p) (M.eqn i)) := by
    simpa using boundsEval (hm.localEquations.1 i).1.totalDegree_le (boundsU M p)
  rw [chartPower,Fin.prod_univ_four]
  have H := ((((boundsU M p 0).pow (α 0).val).mul ((boundsU M p 1).pow (α 1).val)).mul
    ((hf 0).pow (α 2).val)).mul ((hf 1).pow (α 3).val)
  simp only [mul_zero,add_zero,mul_one] at H
  apply H.mono le_rfl _ le_rfl
  have ha (i) : (α i).val ≤ p-1 := Nat.le_sub_one_of_lt (α i).isLt
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ha 0) (ha 1))
    (Nat.mul_le_mul_right M.D (ha 2))) (Nat.mul_le_mul_right M.D (ha 3))).trans_eq (by ring)

omit [Fact p.Prime] in
/-- Split the mixed generator before passing to the fibre. -/
lemma mixedDvd (M : Model) (p : ℕ) (α : Multi p)
    (ha : p/200 ≤ (α 2).val + (α 3).val) :
    ∃ g ∈ generators M p, g ∣ chartPower M p α := by
  let n := p/200
  let a := min (α 2).val n
  let t := chartT M p
  refine ⟨t 2 ^ a * t 3 ^ (n-a),.inr ⟨a,min_le_right _ _,rfl⟩,
    t 0 ^ (α 0).val * t 1 ^ (α 1).val * (t 2 ^ ((α 2).val-a) * t 3 ^ ((α 3).val-(n-a))),?_⟩
  rw [chartPower,Fin.prod_univ_four,mul_left_comm (t 2 ^ a * _),mul_mul_mul_comm (t 2 ^ a),
    ← pow_add, ← pow_add,Nat.add_sub_of_le (show a ≤ (α 2).val from min_le_left _ _),
    Nat.add_sub_of_le (show n-a ≤ (α 3).val by unfold a n; omega)]
  exact mul_assoc _ _ _

/-- Ordinary power on the prescribed layer of the relative algebra. -/
def layerIdeal (M : Model) (p : ℕ) : Ideal (Fiber M p) :=
  Ideal.span ({tCoord M p 2,tCoord M p 3} : Set (Fiber M p)) ^ (p/200)

/-- §5, p. 21. Lift the extracted coefficients by monomial reduction,
then divide the remaining polynomial by the four monic graph equations.
The parameter r keeps track of the chosen slot and common denominator. -/
lemma divideCoefficient (hm : M.Valid d a) (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos)
    (hw : Bounds 0 ((M.D+4)*p) (200+2*M.D) w) (he : atFiber 0 w ∈ layerIdeal M p)
    (S : AddSubmonoid (LocalRing M p)) (r : LocalRing M p)
    (hs : ∀ g ∈ generators M p, ∀ z, g ∣ z →
      Bounds 0 ((2*M.D+6)*p) (13*M.D+230) z → r * loc M p z ∈ S) :
    r * loc M p (ev (Y M p) M.minor * w) ∈ S := by
  let δ := ev (Y M p) M.minor
  let P (α : Multi p) := ev (U M p) M.minor * (chartPower M p (complementIndex α) * w)
  have hp : 0 < p := hr.prime.pos
  have hd : Bounds 0 (2*M.D) 0 (ev (U M p) M.minor) := by
    simpa using boundsEval (SixStep.minorDegree hm) (boundsU M p)
  have hδ : Bounds 0 0 (2*M.D) δ := by
    simpa [δ] using boundsEval (SixStep.minorDegree hm) (boundsY M p)
  have hP (α) : Bounds 0 ((3*M.D+6)*p) (200+2*M.D) (P α) := by
    apply (hd.mul ((chartPowerBounds hm (complementIndex α)).mul hw)).mono le_rfl _ (by omega)
    have hk := Nat.sub_add_cancel hp
    calc
      _ ≤ 2*M.D + ((2+2*M.D)*(p-1) + (M.D+4)*p) + 2 := by omega
      _ = (2+2*M.D)*(p-1+1) + (M.D+4)*p := by ring
      _ = _ := by rw [hk]; ring
  choose F hF hf using fun α => liftCoordinate h (hP α) (topIndex p hp)
  let s := Finset.univ.filter (fun α : Multi p => p/200 ≤ (α 2).val + (α 3).val)
  let Q (α) := placeY M p (F α) * chartPower M p α
  have hQ (α) : Bounds 0 ((2*M.D+6)*p) (5*M.D+206) (Q α) := by
    apply ((boundsFull (hF α)).mul (chartPowerBounds hm α)).mono le_rfl _ (by omega)
    rw [zero_add]
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have hsum : atFiber 0 (δ*w - ∑ α ∈ s, Q α) = 0 := by
    rw [map_sub,sub_eq_zero,map_mul,atFiberEv,map_sum]
    change algebraMap (Base M p) (Fiber M p) (algebraMap _ _ (deltaP M p)) *
      atFiber 0 w = _
    rw [← Algebra.smul_def,fiberDivision hr h hj (p/200) _ he]
    apply Finset.sum_congr rfl
    intro α hα
    have ha := (Finset.mem_filter.mp hα).2
    dsimp only [Q]
    rw [map_mul (atFiber (M := M) (p := p) 0),atFiberFull,chartPowerEval,
      factorMixed M α _ ha,hf,← Algebra.smul_def]
    simp only [P,map_mul,SixStep.evMap,atFiberU,chartPowerEval]
  have hR : Bounds 0 ((2*M.D+6)*p) (5*M.D+206) (δ*w - ∑ α ∈ s, Q α) := by
    refine ((hδ.mul hw).mono le_rfl ?_ (by omega)).sub (boundsSum fun α _ => hQ α)
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have hg := graphKernel h hR S r (fun i z hz hb =>
    hs _ (.inl (.inl ⟨i,rfl⟩)) z hz (hb.mono le_rfl le_rfl (by omega)))
  have hres := hg.2 (hg.1.mp hsum)
  have hmixed : r * loc M p (∑ α ∈ s, Q α) ∈ S := by
    rw [map_sum,Finset.mul_sum]
    apply S.sum_mem
    intro α hα
    obtain ⟨g,hg,hd⟩ := mixedDvd M p α (Finset.mem_filter.mp hα).2
    exact hs g hg _ (dvd_mul_of_dvd_right hd _) ((hQ α).mono le_rfl le_rfl (by omega))
  rw [map_sub,mul_sub] at hres
  simpa only [sub_add_cancel] using S.add_mem hres hmixed

/-- Coefficients of the two second equations in the five slots. -/
def secondRow (M : Model) (p : ℕ) (j : Fin 2) : Option (Fin 4) → Poly M p
  | none => ev (U M p) (carry p (M.eqn j))
  | some i => ev (U M p) (pderiv i (M.eqn j)) ^ p

omit [Fact p.Prime] in
/-- Recover a second equation from its row without a quotient. -/
lemma rowSum (M : Model) (p : ℕ) (j : Fin 2) :
    ∑ k, secondRow M p j k * slot M p k = second M p (M.eqn j) := by
  rw [Fintype.sum_option,slot,mul_one]
  rfl

/-- Each entry of the second equation has U-degree at most Dp. -/
lemma rowBounds (hm : M.Valid d a) (j : Fin 2) (k : Option (Fin 4)) :
    Bounds 0 (M.D*p) 0 (secondRow M p j k) := by
  have hd := (hm.localEquations.1 j).1.totalDegree_le
  cases k with
  | none =>
    simpa [secondRow] using boundsEval ((carryDegree p _).trans
      (Nat.mul_le_mul_right _ hd)) (boundsU M p)
  | some i =>
    simpa [secondRow,Nat.mul_comm p] using
      (boundsEval ((SixStep.partialDegree _ i).trans hd) (boundsU M p)).pow p

/-- Degree of the entire second equation, including the derivative slots. -/
lemma secondBounds (hm : M.Valid d a) (j : Fin 2) :
    Bounds 1 (M.D*p) 0 (second M p (M.eqn j)) := by
  rw [← rowSum]
  exact boundsSum fun k _ => (rowBounds hm j k).mul (boundsSlot M p k)

omit [Fact p.Prime] in
/-- Solve two equations with an invertible two-by-two minor in a commutative ring. -/
lemma solvePair {R : Type} [CommRing R] (a b c d e f : R) (hu : IsUnit (a*d-b*c)) :
    ∃ x y, e+a*x+b*y = 0 ∧ f+c*x+d*y = 0 := by
  obtain ⟨u,hu⟩ := hu
  refine ⟨↑u⁻¹ * (b*f-d*e),↑u⁻¹ * (c*e-a*f),?_⟩
  have hx : (a*d-b*c)*(↑u⁻¹ : R) = 1 := by rw [← hu,Units.mul_inv]
  constructor
  · linear_combination -e * hx
  · linear_combination -f * hx

set_option maxHeartbeats 600000 in
/-- Three prescribed pairs will suffice. In fact every pair of first
V coordinates extends to an exact zero of both equations in the fibre. -/
lemma solveSeconds (s t : Fiber M p) :
    ∃ x : Fin 4 → Fiber M p, x 0 = s ∧ x 1 = t ∧
      ∀ j, atFiber x (second M p (M.eqn j)) = 0 := by
  let H (j : Fin 2) (i : Fin 4) := ev (uCoord M p) (pderiv i (M.eqn j)) ^ p
  let E (j : Fin 2) := ev (uCoord M p) (carry p (M.eqn j)) + H j 0*s + H j 1*t
  have hu : IsUnit (H 0 2 * H 1 3 - H 0 3 * H 1 2) := by
    obtain ⟨hu,he,_⟩ := eliminatePair M p 1 0
    rw [mul_one] at he
    rw [← he] at hu
    convert hu using 1
    dsimp only [H]
    ring
  obtain ⟨x,y,hx,hy⟩ := solvePair _ _ _ _ (E 0) (E 1) hu
  let z := ![s,t,x,y]
  refine ⟨z,rfl,rfl,fun j => ?_⟩
  have hh : E j + H j 2*x + H j 3*y = 0 := by fin_cases j <;> assumption
  rw [← rowSum, Fintype.sum_option,Fin.sum_univ_four]
  simp only [secondRow,slot,mul_one,map_add,map_mul,map_pow,SixStep.evMap,atFiberU,atFiberV]
  change ev (uCoord M p) (carry p (M.eqn j)) + (H j 0*s + H j 1*t + H j 2*x + H j 3*y) = 0
  simpa only [E,add_assoc] using hh

/-- Any solution of the two equations kills the localized ideal modulo
the mixed power. The quotient is taken after inverting Λ. -/
lemma evaluateMember (x : Fin 4 → Fiber M p) (hx : ∀ j, atFiber x (second M p (M.eqn j)) = 0)
    (hw : loc M p w ∈ Ideal.span (loc M p '' generators M p)) :
    atFiber x w ∈ layerIdeal M p := by
  obtain ⟨ρ,hρ⟩ := atFiberLift x
  suffices h : Ideal.span (loc M p '' generators M p) ≤ Ideal.comap ρ (layerIdeal M p) by
    rw [← hρ]
    exact h hw
  apply Ideal.span_le.mpr
  rintro _ ⟨g,hg,rfl⟩
  change ρ (loc M p g) ∈ layerIdeal M p
  rw [hρ]
  rcases hg with ((⟨i,rfl⟩ | ⟨j,rfl⟩) | ⟨a,ha,rfl⟩)
  · rw [map_sub,map_pow,atFiberU,atFiberY,uPower,sub_self]
    exact Ideal.zero_mem _
  · rw [hx]
    exact Ideal.zero_mem _
  · change atFiber x (ev (U M p) (M.eqn 0) ^ a *
      ev (U M p) (M.eqn 1) ^ (p/200-a)) ∈ _
    simp only [map_mul,map_pow,SixStep.evMap,atFiberU]
    let I := Ideal.span ({tCoord M p 2,tCoord M p 3} : Set (Fiber M p))
    have hf : tCoord M p 2 ∈ I := Ideal.subset_span (by simp)
    have hg : tCoord M p 3 ∈ I := Ideal.subset_span (by simp)
    have hz := Ideal.mul_mem_mul (Ideal.pow_mem_pow hf a) (Ideal.pow_mem_pow hg (p/200-a))
    rw [← pow_add I,Nat.add_sub_of_le ha] at hz
    exact hz

/-- The three evaluations are exact for affine inputs whose last two
coefficients vanish in the fibre. In the reverse direction the lifted
mixed terms and graph kernel produce actual membership in the chart. -/
lemma affineTest (hm : M.Valid d a) (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos) (E : Option (Fin 4) → Poly M p)
    (hb : ∀ k, Bounds 0 ((M.D+4)*p) (200+2*M.D) (E k))
    (h₂ : atFiber 0 (E (some 2)) = 0) (h₃ : atFiber 0 (E (some 3)) = 0) :
    loc M p (∑ k, E k * slot M p k) ∈ Ideal.span (loc M p '' generators M p) ↔
      ∀ k, atFiber 0 (E k) ∈ layerIdeal M p := by
  let I := Ideal.span (loc M p '' generators M p)
  let J := layerIdeal M p
  let e (k) := atFiber 0 (E k)
  constructor
  · intro hw
    have hv (s t : Fiber M p) : e none + (e (some 0)*s + e (some 1)*t) ∈ J := by
      obtain ⟨x,hx,hy,hg⟩ := solveSeconds s t
      have he := evaluateMember x hg hw
      rw [Fintype.sum_option,Fin.sum_univ_four] at he
      simp only [slot,map_add,map_mul,mul_one,atFiberV,fun k => (hb k).independent x,
        h₂,h₃,zero_mul,add_zero,hx,hy] at he
      exact he
    have hc : e none ∈ J := by simpa using hv 0 0
    have h₀ : e (some 0) ∈ J := by simpa using J.sub_mem (hv 1 0) hc
    have h₁ : e (some 1) ∈ J := by simpa using J.sub_mem (hv 0 1) hc
    rintro (_ | i)
    · exact hc
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂.symm ▸ J.zero_mem
    · exact h₃.symm ▸ J.zero_mem
  intro he
  have hu : IsUnit (loc M p (Y M p 0 * ev (Y M p) M.minor)) :=
    IsLocalization.Away.algebraMap_isUnit (S := LocalRing M p) (lambdaBar M p)
  rw [map_mul,IsUnit.mul_iff] at hu
  rw [map_sum]
  apply I.sum_mem
  intro k _
  have hz := divideCoefficient hm hr h hj (hb k) (he k) I.toAddSubmonoid
    (loc M p (slot M p k)) (by
      rintro g hg _ ⟨q,rfl⟩ _
      rw [map_mul]
      exact I.mul_mem_left _ (I.mul_mem_right _ (Ideal.subset_span ⟨g,hg,rfl⟩)))
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  apply (hu.2.map (Ideal.Quotient.mk I)).mul_right_eq_zero.mp
  rw [← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [map_mul,mul_comm _ (loc M p (slot M p k)),mul_left_comm,← map_mul]
  exact hz

/-- The first and second representatives each contribute at most 4p
in U and 100 in full degree before multiplying by the opposite pencil. -/
lemma differenceBounds {A : Fin 2 → Poly M p} (h : ∀ i, Shape M p (A i)) :
    Bounds 1 (4*p) 200 (difference M p A) := by
  have ha (i) : Bounds 1 (4*p) 100 (A i) := by
    intro m hm
    obtain ⟨hv,hu,hy⟩ := h i m hm
    refine ⟨hv,?_,?_⟩
    · simpa [udeg] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hu j).le)
    · apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
      rw [Nat.mul_comm p 100]
      omega
  simpa [difference] using (((boundsY M p 1).pow 100).mul (ha 0)).sub
    (((boundsY M p 0).pow 100).mul (ha 1))

set_option maxHeartbeats 600000 in
/-- §5, p. 20. Multiply the final two coefficients by the adjugate
at Y, keeping the polynomial residual even in the two eliminated slots. -/
lemma eliminateAffine (hm : M.Valid d a) (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos) (hw : Bounds 1 (4*p) 200 w)
    (hmem : loc M p w ∈ Ideal.span (loc M p '' generators M p)) :
    ∃ c d : Poly M p, ∃ E : Option (Fin 4) → Poly M p,
      Bounds 0 (4*p) (200+M.D) c ∧ Bounds 0 (4*p) (200+M.D) d ∧
      (∀ k, Bounds 0 ((M.D+4)*p) (200+2*M.D) (E k)) ∧
      (∀ k, atFiber 0 (E k) ∈ layerIdeal M p) ∧
      ev (Y M p) M.minor * w = c * second M p (M.eqn 0) + d * second M p (M.eqn 1) +
        ∑ k, E k * slot M p k := by
  obtain ⟨b,hb,hb'⟩ := splitAffine hw
  let H (j : Fin 2) (i : Fin 4) := ev (Y M p) (pderiv i (M.eqn j))
  let δ := ev (Y M p) M.minor
  let c := b (some 2)*H 1 3 - b (some 3)*H 1 2
  let d := b (some 3)*H 0 2 - b (some 2)*H 0 3
  let E (k) := δ*b k - (c*secondRow M p 0 k + d*secondRow M p 1 k)
  have hH (j i) : Bounds 0 0 M.D (H j i) := by
    simpa [H] using boundsEval ((SixStep.partialDegree _ i).trans
      (hm.localEquations.1 j).1.totalDegree_le) (boundsY M p)
  have hc : Bounds 0 (4*p) (200+M.D) c :=
    ((hb _).mul (hH _ _)).sub ((hb _).mul (hH _ _))
  have hd : Bounds 0 (4*p) (200+M.D) d :=
    ((hb _).mul (hH _ _)).sub ((hb _).mul (hH _ _))
  have hδ : Bounds 0 0 (2*M.D) δ := by
    simpa [δ] using boundsEval (SixStep.minorDegree hm) (boundsY M p)
  have hE (k) : Bounds 0 ((M.D+4)*p) (200+2*M.D) (E k) := by
    apply ((hδ.mul (hb k)).mono le_rfl (by rw [Nat.add_mul]; omega) (by omega)).sub
    have ha := hc.mul (rowBounds hm 0 k)
    have hb := hd.mul (rowBounds hm 1 k)
    apply Bounds.mono (v := 0) (u := 4*p + M.D*p) (y := 200+M.D+0) _
      le_rfl (by rw [Nat.add_mul,Nat.add_comm]) (by omega)
    intro m hmem
    exact (Finset.mem_union.mp (support_add hmem)).elim (ha m) (hb m)
  have he : (∑ k, E k * slot M p k) =
      δ*w - (c*second M p (M.eqn 0) + d*second M p (M.eqn 1)) := by
    rw [hb',← rowSum,← rowSum]
    simp only [E,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.mul_sum]
  refine ⟨c,d,E,hc,hd,hE,?_,by rw [he,add_comm,sub_add_cancel]⟩
  have hφ (j i) : atFiber 0 (H j i) = ev (uCoord M p) (pderiv i (M.eqn j)) ^ p := by
    rw [fiberFrob,atFiberEv,SixStep.evMap (algebraMap (RingP M p) (Base M p))]
    rfl
  have hδ' : atFiber 0 δ = algebraMap (Base M p) (Fiber M p)
      (algebraMap _ _ (deltaP M p)) := atFiberEv _ _
  obtain ⟨_,h₂,h₃⟩ := eliminatePair M p (atFiber 0 (b (some 2))) (atFiber 0 (b (some 3)))
  have hh : atFiber 0 (E (some 2)) = 0 ∧ atFiber 0 (E (some 3)) = 0 := by
    simp only [E,c,d,secondRow,map_sub,map_mul,map_add,map_pow,hφ,hδ',SixStep.evMap,
      atFiberU,sub_eq_zero]
    exact ⟨h₂.symm,h₃.symm⟩
  apply (affineTest hm hr h hj E hE hh.1 hh.2).mp
  let I := Ideal.span (loc M p '' generators M p)
  have mem (j) : loc M p (second M p (M.eqn j)) ∈ I :=
    Ideal.subset_span ⟨_,.inl (.inr ⟨j,rfl⟩),rfl⟩
  rw [he,map_sub,map_add,map_mul,map_mul,map_mul]
  exact I.sub_mem (I.mul_mem_left _ hmem)
    (I.add_mem (I.mul_mem_left _ (mem 0)) (I.mul_mem_left _ (mem 1)))

/-- Finite sums of products satisfying the separate cost bounds.
Addition concatenates the two index types and leaves the products intact. -/
def products (M : Model) (p N : ℕ) : AddSubmonoid (LocalRing M p) where
  carrier := {x | ∃ (ι : Type) (_ : Fintype ι) (f : ι → Poly M p) (q : ι → LocalRing M p),
      x = ∑ i, loc M p (f i) * q i ∧
        ∀ i, f i ∈ generators M p ∧ Cost M p N (loc M p (f i) * q i)}
  zero_mem' := ⟨Fin 0,inferInstance,0,0,by simp,fun i => Fin.elim0 i⟩
  add_mem' := by
    rintro _ _ ⟨ι,hι,f,q,rfl,hf⟩ ⟨κ,hκ,g,s,rfl,hg⟩
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim f g,Sum.elim q s,?_,?_⟩
    · rw [Fintype.sum_sum_type]
      rfl
    · rintro (i|j)
      · exact hf i
      · exact hg j

/-- A numerator multiple divided by δ² is represented with denominator
Λ² by restoring Y₀², which costs two full-cone degrees. -/
lemma productCost (hN : 13*M.D+232 ≤ N) {r : LocalRing M p}
    (hr : r * loc M p (ev (Y M p) M.minor) ^ 2 = 1)
    {g : Poly M p} (hg : g ∈ generators M p) (hd : g ∣ w)
    (hw : Bounds 1 ((2*M.D+6)*p) (13*M.D+230) w) :
    r * loc M p w ∈ products M p N := by
  obtain ⟨z,hz⟩ := hd
  have he : r * loc M p w = loc M p g * (r * loc M p z) := by
    rw [hz,map_mul,mul_left_comm]
  refine ⟨Unit,inferInstance,fun _ => g,fun _ => r * loc M p z,by simpa using he,
    fun _ => ⟨hg,2,by omega,Y M p 0 ^ 2 * w,?_,?_⟩⟩
  · change loc M p (Y M p 0 * ev (Y M p) M.minor) ^ 2 *
      (loc M p g * (r * loc M p z)) = _
    rw [← he,map_mul,mul_pow,map_mul,map_pow]
    calc
      _ = (loc M p (Y M p 0) ^ 2 * loc M p w) *
          (r * loc M p (ev (Y M p) M.minor) ^ 2) := by ring
      _ = _ := by rw [hr,mul_one]
  · apply (((boundsY M p 0).pow 2).mul hw).mono (by decide) _ (by omega)
    simpa using Nat.mul_le_mul_right p (show 2*M.D+6 ≤ N by omega)

set_option maxHeartbeats 600000 in
/-- Zhang–Xuan v3, Lemma 5.1, pp. 20–21. Keep integral numerators to
control each product before localization. The two uses of the minor,
for elimination and (5.2), give the common pole bound two. -/
lemma boundedDivision (hm : M.Valid d a) (hr : Reduction M p) (h : Bases M p B T)
    (hj : JacobianFormula M p B hr.prime.pos) (hw : Bounds 1 (4*p) 200 w)
    (hmem : loc M p w ∈ Ideal.span (loc M p '' generators M p))
    (hN : 13*M.D+232 ≤ N) : loc M p w ∈ products M p N := by
  obtain ⟨c,d,E,hc,hd,hE,hJ,he⟩ := eliminateAffine hm hr h hj hw hmem
  let δ := ev (Y M p) M.minor
  have hu : IsUnit (loc M p (Y M p 0 * δ)) :=
    IsLocalization.Away.algebraMap_isUnit (S := LocalRing M p) (lambdaBar M p)
  rw [map_mul,IsUnit.mul_iff] at hu
  obtain ⟨u,hu'⟩ := hu.2.pow 2
  let r := (↑u⁻¹ : LocalRing M p)
  have hr' : r * loc M p δ ^ 2 = 1 := by rw [← hu',Units.inv_mul]
  let S := products M p N
  have hδ : Bounds 0 0 (2*M.D) δ := by
    simpa [δ] using boundsEval (SixStep.minorDegree hm) (boundsY M p)
  have hsec (i : Fin 2) (q : Poly M p) (hq : Bounds 0 (4*p) (200+M.D) q) :
      r * loc M p (δ * (q * second M p (M.eqn i))) ∈ S := by
    refine productCost hN hr' (.inl (.inr ⟨i,rfl⟩))
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) ?_
    apply (hδ.mul (hq.mul (secondBounds hm i))).mono le_rfl _ (by omega)
    rw [zero_add,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hslot (k) : r * loc M p (δ * (E k * slot M p k)) ∈ S := by
    rw [← mul_assoc,mul_comm _ (slot M p k),map_mul,← mul_assoc]
    apply divideCoefficient hm hr h hj (hE k) (hJ k)
    intro g hg z hz hb
    rw [mul_assoc,← map_mul]
    exact productCost hN hr' hg (dvd_mul_of_dvd_right hz _)
      (((boundsSlot M p k).mul hb).mono le_rfl (by omega) (by omega))
  have hh : loc M p w = r * loc M p (δ * (δ * w)) := by
    rw [← mul_assoc,← sq,map_mul,map_pow,← mul_assoc,hr',one_mul]
  rw [hh,he,mul_add,mul_add,Finset.mul_sum,map_add,map_add,map_sum,mul_add,mul_add,Finset.mul_sum]
  exact S.add_mem (S.add_mem (hsec 0 c hc) (hsec 1 d hd)) (S.sum_mem fun k _ => hslot k)

end Division

/-- §5, p. 21. Eliminate the last two V-slots and use (5.2) to divide in
t-coordinates. Undo monic reductions Uᵢ^p → Yᵢ, tracking both degrees.
Only the representatives of Proposition 4.3 are quantified. -/
theorem effectiveDivision (a : ℕ) :
    ∃ b : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      ∀ᶠ p : ℕ in atTop, ∀ hr : Reduction M p, ∀ B T, Bases M p B T →
        JacobianFormula M p B hr.prime.pos →
        ∀ (σ : Section M p (p / 200)) (A : Fin 2 → Poly M p),
          Represents σ A → Member M p A → Effective M p ((d.size + 2) ^ b) A := by
  refine ⟨26,fun d M hm => ?_⟩
  let N := (2*M.D+1+M.D+1202)*(2*M.D+1)+M.D+1202
  have hN : N ≤ (d.size+2)^26 := by
    have h₀ : 2*M.D+1+M.D+1202 ≤ (d.size+2)^13 := by
      simpa using (SixStep.costBound hm 0).2
    refine le_trans ?_ (SixStep.costBound hm 13).2
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right (2*M.D+1) h₀) le_rfl) le_rfl
  filter_upwards with p
  intro hr B T h hj σ A ha hmem
  let : Fact p.Prime := ⟨hr.prime⟩
  have shape (i : Fin 2) : Shape M p (A i) := by
    obtain ⟨_,_,he⟩ := ha.two i
    exact he.1
  apply effectiveOfIndexed hN
  have hbudget : 13*M.D+232 ≤ N := by
    unfold N
    nlinarith
  exact boundedDivision hm hr h hj (differenceBounds shape) hmem hbudget

/-- Lemma 5.1, combining qualitative membership and degree control. -/
theorem lemma51 (a : ℕ) :
    ∃ b : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      ∀ᶠ p : ℕ in atTop, p.Prime →
        ∀ (σ : Section M p (p / 200)) (A : Fin 2 → Poly M p),
          Represents σ A → Member M p A ∧ Effective M p ((d.size + 2) ^ b) A := by
  obtain ⟨b, div⟩ := effectiveDivision a
  refine ⟨b, fun d M hm => ?_⟩
  filter_upwards [eventuallyReduced hm, div d M hm] with p good hd
  intro hp σ A ha
  have hr := good hp
  have mem := localizedIdentity hm hr ha
  obtain ⟨B, T, hBT⟩ := twoBases hm hr
  exact ⟨mem, hd hr B T hBT (formula52 hm hr hBT) σ A ha mem⟩

/-- Exact kernel test for the actual map into the Λ localization.
An unbounded extra power is necessary until saturation is established. -/
lemma locZero {w : Poly M p} :
    loc M p w = 0 ↔ ∃ n : ℕ, lambda M p ^ n * w ∈ cone M p := by
  rw [loc, RingHom.comp_apply, IsLocalization.map_eq_zero_iff
    (Submonoid.powers (lambdaBar M p))]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    refine ⟨n, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact h
  · rintro ⟨n, hn⟩
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hn
    rw [map_mul, map_pow] at h
    exact ⟨⟨_, n, rfl⟩, h⟩

section ConeClearing
open ConeBasis


/-- Keep U,V as indeterminates and reduce just the coefficients. The
whole kernel is the chart cone ideal, including in nonhomogeneous degrees. -/
lemma chartKernel (M : Model) (p : ℕ) :
    RingHom.ker ((MvPolynomial.map (classP M p).toRingHom).comp
      (sumRingEquiv (ZMod p) (Fin 4 × Fin 2) M.Index).toRingHom) = cone M p := by
  let ι := (sumRingEquiv (ZMod p) (Fin 4 × Fin 2) M.Index).toRingHom
  have hb : Function.Bijective ι := (sumRingEquiv (ZMod p) (Fin 4 × Fin 2) M.Index).bijective
  have he : ι.comp (placeY M p).toRingHom = C := by
    ext j : 2 <;> simp [ι,placeY]
  have hk : RingHom.ker (classP M p).toRingHom = idealP M p :=
    Ideal.Quotient.mkₐ_ker (ZMod p) (idealP M p)
  change Ideal.comap ι (RingHom.ker (MvPolynomial.map (classP M p).toRingHom)) = _
  rw [MvPolynomial.ker_map, hk, ← he, ← Ideal.map_map,
    Ideal.comap_map_of_bijective ι hb, chartIdeal]

/-- Apply the torsion bound to the fixed integral form Λ. Nonvanishing
at the designated point ensures the form does not belong to the cone ideal. -/
lemma eventuallyLambda (hm : M.Valid d a) {T : M.Table} {P : ℝ} (h : M.tables T P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p →
      ∃ F : MvPolynomial M.Index (ZMod p), placeY M p F = lambda M p ∧
        ∀ (e : ℕ) (x : RingP M p), classP M p F ^ e * x = 0 → x = 0 := by
  let y := M.project (X : M.Index → MvPolynomial M.Index ℤ)
  let L := y 0 * SixStep.ev y M.minor
  filter_upwards [regularReduction hm h L, eventuallyTarget hm] with p reg ht
  intro _ hg
  let F := MvPolynomial.map (Int.castRingHom (ZMod p)) L
  have hF : placeY M p F = lambda M p := by
    unfold F L
    rw [map_mul, map_mul, SixStep.evMap]
    change _ * (placeY M p).toRingHom (SixStep.ev _ _) = _
    rw [SixStep.evMap]
    simp only [y, Model.project, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      placeY, map_sum, map_mul, map_intCast, map_X, rename_X, lambda, Y]
    rfl
  have hv : cone M p ≤ RingHom.ker (eval (point M p)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨F, hF, rfl⟩
    change eval (point M p) (SixStep.ev (fun j : Coord M => X (.inr j)) F) = 0
    rw [SixStep.evMap]
    simp only [eval_X, point]
    change eval₂ (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p) ∘ M.Y) F = 0
    rw [← eval₂_comp, (hm.bounds.2.1 F hF).2, map_zero]
  have hn : F ∉ idealP M p := by
    intro he
    apply ht
    apply hv
    rw [← hF, chartIdeal]
    exact Ideal.mem_map_of_mem _ he
  refine ⟨F,hF,?_⟩
  intro e x he
  induction e with
  | zero => simpa using he
  | succ e ih =>
    rw [pow_succ', mul_assoc] at he
    exact ih (reg hg hn _ he)

end ConeClearing

/-- Λ only uses full cone variables and has degree at most 2D+1.
This coarser bound avoids any cancellation assumption in the minor. -/
lemma lambdaDegree [Fact p.Prime] (hm : M.Valid d a) :
    ∃ F : MvPolynomial M.Index (ZMod p), placeY M p F = lambda M p ∧
      F.totalDegree ≤ 2 * M.D + 1 := by
  let y := M.project (X : M.Index → MvPolynomial M.Index (ZMod p))
  have hy (i) : placeY M p (y i) = Y M p i := by
    simp only [y, Model.project, placeY, map_sum, map_mul, map_intCast, rename_X, Y]
  have hd (i) : (y i).totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [← map_intCast (C : ZMod p →+* MvPolynomial M.Index (ZMod p)), totalDegree_C,
      totalDegree_X, zero_add]
  refine ⟨y 0 * SixStep.ev y M.minor, ?_, ?_⟩
  · rw [map_mul, hy, lambda]
    congr 1
    change (placeY M p).toRingHom (SixStep.ev y M.minor) = _
    rw [SixStep.evMap]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hy]
    rfl
  refine (totalDegree_mul _ _).trans ?_
  rw [Nat.add_comm (2 * M.D)]
  refine Nat.add_le_add (hd 0) (le_trans ?_ (SixStep.minorDegree hm))
  conv_lhs => rw [M.minor.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm' => ?_)
  rw [SixStep.ev, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  refine (totalDegree_mul _ _).trans ?_
  simp only [Int.coe_castRingHom]
  rw [← map_intCast (C : ZMod p →+* MvPolynomial M.Index (ZMod p)),
    totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hdeg : ∑ i, m i ≤ M.minor.totalDegree := by
    rw [← Finsupp.degree_eq_sum]
    exact le_totalDegree hm'
  exact (Finset.sum_le_sum fun i _ => (totalDegree_pow (y i) (m i)).trans
    ((Nat.mul_le_mul_left _ (hd i)).trans_eq (Nat.mul_one _))).trans hdeg

/-- Clearing a single product to a common exponent only charges the
full-cone degree. The multiplier of the generator need not have bounded cost. -/
lemma costNumerator [Fact p.Prime] (hm : M.Valid d a) {N : ℕ} {z : LocalRing M p}
    (hz : Cost M p N z) :
    ∃ P : Poly M p, loc M p P = loc M p (lambda M p) ^ N * z ∧
      ∀ m ∈ P.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧
        ydeg M m ≤ N * (2 * M.D + 1) + N := by
  obtain ⟨b,hb,w,he,hw⟩ := hz
  obtain ⟨F,hF,hd⟩ := lambdaDegree (p := p) hm
  refine ⟨placeY M p (F ^ (N-b)) * w, ?_, ?_⟩
  · rw [map_mul, map_pow, hF, map_pow, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  intro m hm'
  obtain ⟨r,hr,s,hs,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm')
  rw [placeY, support_rename_of_injective Sum.inr_injective] at hr
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  have hy : q.degree ≤ N * (2 * M.D + 1) :=
    (le_totalDegree hq).trans ((totalDegree_pow F _).trans (Nat.mul_le_mul
      (Nat.sub_le _ _) hd))
  have hu (i : Fin 4 × Fin 2) :
      q.mapDomain (Sum.inr : M.Index → Variable M) (.inl i) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have hq' (i) : q.mapDomain (Sum.inr : M.Index → Variable M) (.inr i) = q i :=
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ _
  simp only [vdeg, udeg, ydeg, Finsupp.add_apply, hu, hq', zero_add,
    Finset.sum_add_distrib, ← Finsupp.degree_eq_sum]
  exact ⟨(hw s hs).1, (hw s hs).2.1, Nat.add_le_add hy (hw s hs).2.2⟩

section MonicLift

/-- Clear a single divisibility in the localization, without imposing any
degree bound on its multiplier or on the resulting power. -/
lemma clearProduct {q : LocalRing M p} {f w : Poly M p}
    (hw : loc M p w = loc M p f * q) :
    ∃ e : ℕ, ∃ g, w * lambda M p ^ e - g * f ∈ cone M p := by
  obtain ⟨e,x,hx⟩ := IsLocalization.Away.surj (lambdaBar M p) q
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
  change q * loc M p (lambda M p) ^ e = loc M p g at hx
  have hz : loc M p (w * lambda M p ^ e - g * f) = 0 := by
    rw [map_sub, map_mul, map_pow, map_mul, hw, mul_assoc, hx, mul_comm, sub_self]
  obtain ⟨k,hk⟩ := locZero.mp hz
  refine ⟨e+k, lambda M p ^ k * g, ?_⟩
  rw [show w * lambda M p ^ (e+k) - lambda M p ^ k * g * f =
    lambda M p ^ k * (w * lambda M p ^ e - g * f) by rw [pow_add]; ring]
  exact hk


/-- A multiple of the chosen monic generator has zero remainder. -/
lemma remUKill [Fact p.Prime] (i : Fin 4) (w : Poly M p) :
    remU M p i (w * (U M p i ^ p - Y M p i)) = 0 := by
  obtain ⟨F,hF,_⟩ := projectLinear M p i
  rw [mul_sub, map_sub, ← hF, remUCoeff, hF, sub_eq_zero, w.as_sum,
    Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  let u : Variable M := .inl (i,0)
  have hq : (m + Finsupp.single u p) u / p = m u / p + 1 := by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_div_right _ (Fact.out : p.Prime).pos]
  have he : trimU p i (m + Finsupp.single u p) = trimU p i m := by
    unfold trimU
    rw [hq, mul_add, mul_one, Finsupp.single_add, add_tsub_add_eq_tsub_right]
  rw [U, X_pow_eq_monomial, monomial_mul_monomial, mul_one, remUMonomial,
    remUMonomial, he, hq, pow_succ, mul_assoc]

/-- Division respects the full cone relations with arbitrary polynomial
multipliers. This uses only linearity over Y. -/
lemma remUCone (i : Fin 4) {w : Poly M p} (hw : w ∈ cone M p) :
    remU M p i w ∈ cone M p := by
  suffices h : ∀ z, remU M p i (z*w) ∈ cone M p by simpa using h 1
  rw [chartIdeal] at hw
  unfold Ideal.map Ideal.span at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F,hF,rfl⟩ := hx
    intro z
    change remU M p i (z * placeY M p F) ∈ _
    rw [remUCoeff, chartIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hF)
  | zero => simp
  | add x y _ _ hx hy =>
    intro z
    rw [mul_add,map_add]
    exact (cone M p).add_mem (hx z) (hy z)
  | smul a x _ hx =>
    intro z
    rw [smul_eq_mul, ← mul_assoc]
    exact hx _

/-- A localized multiple has remainder zero in the same localization.
No degree estimate on the initial multiplier enters this argument. -/
lemma remULoc [Fact p.Prime] (hm : M.Valid d a) (i : Fin 4)
    {w : Poly M p} {q : LocalRing M p}
    (hw : loc M p w = loc M p (U M p i ^ p - Y M p i) * q) :
    loc M p (remU M p i w) = 0 := by
  obtain ⟨e,g,hg⟩ := clearProduct hw
  obtain ⟨F,hF,_⟩ := lambdaDegree (p := p) hm
  have h := remUCone i hg
  rw [map_sub, remUKill, sub_zero, ← hF, ← map_pow, remUCoeff, map_pow, hF, mul_comm] at h
  exact locZero.mpr ⟨e,h⟩


/-- The polynomial lift for each graph generator is w minus its remainder.
The support estimate is on this product, as required in §6. -/
lemma monicProduct [Fact p.Prime] (hm : M.Valid d a) (i : Fin 4)
    {w : Poly M p} {q : LocalRing M p} {N L : ℕ}
    (hw : loc M p w = loc M p (U M p i ^ p - Y M p i) * q)
    (hd : ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧ ydeg M m ≤ L) :
    ∃ g : Poly M p, loc M p ((U M p i ^ p - Y M p i)*g) = loc M p w ∧
      ∀ m ∈ ((U M p i ^ p - Y M p i)*g).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧
        ydeg M m ≤ L+N := by
  obtain ⟨g,hg⟩ := remUDvd i w
  refine ⟨g,?_⟩
  rw [← hg, map_sub, remULoc hm i hw, sub_zero]
  refine ⟨rfl, fun m h => ?_⟩
  by_cases hx : m ∈ w.support
  · obtain ⟨hv,hu,hy⟩ := hd m hx
    exact ⟨hv,hu,by omega⟩
  apply remUBound i hd m
  rw [mem_support_iff, coeff_sub, notMem_support_iff.mp hx, zero_sub, neg_ne_zero] at h
  exact mem_support_iff.mpr h

end MonicLift

section ScalarLift
open ConeBasis
variable {T : M.Table} {P : ℝ} {h : M.tables T P} [Fact p.Prime]

/-- Regard the U,V monomials as a basis over the polynomial ring in Y. -/
abbrev chartSplit (M : Model) (p : ℕ) :=
  sumRingEquiv (ZMod p) (Fin 4 × Fin 2) M.Index

/-- The coefficient read in two stages agrees with the declared chart
coefficient at the combined exponent, in both directions. -/
lemma splitCoeff (w : Poly M p) (m : Fin 4 × Fin 2 →₀ ℕ) (n : M.Index →₀ ℕ) :
    ((chartSplit M p w).coeff m).coeff n = w.coeff (m.sumElim n) := by
  induction w using MvPolynomial.induction_on generalizing m n with
  | C c =>
    have he : 0 = m.sumElim n ↔ 0 = m ∧ 0 = n := by
      constructor
      · intro h
        constructor
        · ext i
          simpa using DFunLike.congr_fun h (.inl i)
        · ext i
          simpa using DFunLike.congr_fun h (.inr i)
      · rintro ⟨rfl,rfl⟩
        ext i
        cases i <;> simp
    simp only [chartSplit, sumRingEquiv_C, coeff_C, he]
    split <;> simp_all
  | add f g hf hg => simp [hf, hg]
  | mul_X f j hf =>
    cases j with
    | inl i =>
      have he : m.sumElim n - Finsupp.single (.inl i) 1 =
          (m - Finsupp.single i 1).sumElim n := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      rw [map_mul, chartSplit, sumRingEquiv_X_inl, coeff_mul_X', coeff_mul_X', he]
      simp only [Finsupp.mem_support_iff, Finsupp.sumElim_inl]
      split
      · exact hf _ _
      · simp
    | inr i =>
      have he : m.sumElim n - Finsupp.single (.inr i) 1 =
          m.sumElim (n - Finsupp.single i 1) := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      rw [map_mul, chartSplit, sumRingEquiv_X_inr, mul_comm, coeff_C_mul,
        mul_comm, coeff_mul_X', coeff_mul_X', he]
      simp only [Finsupp.mem_support_iff, Finsupp.sumElim_inr]
      split
      · exact hf _ _
      · rfl

/-- A linear choice of homogeneous polynomial lifts on the cone basis. -/
def basisLift (hg : Good h p) : RingP M p →ₗ[ZMod p] MvPolynomial M.Index (ZMod p) :=
  (basisP hg).constr (ZMod p) (standardPolyP T p)

/-- This linear lift is a right inverse on the entire cone. -/
lemma basisLiftClass (hg : Good h p) (x : RingP M p) :
    classP M p (basisLift hg x) = x := by
  have hb (v) : classP M p (standardPolyP T p v) = basisP hg v :=
    (basisP_apply hg v).symm
  simp only [basisLift, Module.Basis.constr_apply, Finsupp.sum, map_sum, map_smul, hb]
  exact (basisP hg).linearCombination_repr _

/-- The lift cannot increase the maximum Y degree of a representative. -/
lemma basisLiftDegree (hg : Good h p) (hl : M.liftBounds P)
    (F : MvPolynomial M.Index (ZMod p)) (m) (hm : m ∈ (basisLift hg (classP M p F)).support) :
    ∃ n ∈ F.support, m.degree = n.degree := by
  rw [mem_support_iff, F.as_sum, map_sum, map_sum, coeff_sum] at hm
  obtain ⟨n,hn,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨n,hn,?_⟩
  rw [basisLift, Module.Basis.constr_apply, Finsupp.sum, coeff_sum] at hm
  obtain ⟨v,hv,hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [coeff_smul] at hm
  have hq : (standardPoly T v).coeff m ≠ 0 :=
    Finsupp.mem_support_iff.mp ((RedVec.eq (standardRed hg.1 v)).2
      (Finsupp.mem_support_iff.mpr (right_ne_zero_of_smul hm)))
  have hd : m.degree = degree T v := by
    rw [Finsupp.degree_eq_weight_one]
    exact standardHomogeneous h v hq
  have hn' : (monomial n (F.coeff n)).IsHomogeneous n.degree :=
    isWeightedHomogeneous_monomial 1 _ _ (by rw [Finsupp.degree_eq_weight_one]; rfl)
  exact hd.trans (degreeP hg hl hn' (Finsupp.mem_support_iff.mp hv))

/-- Lift a polynomial in U,V coefficient by coefficient through an
arbitrary prime-field linear map. -/
lemma liftCoeffs (L : RingP M p →ₗ[ZMod p] MvPolynomial M.Index (ZMod p))
    (G : MvPolynomial (Fin 4 × Fin 2) (RingP M p)) :
    ∃ z : Poly M p, ∀ m, (chartSplit M p z).coeff m = L (G.coeff m) := by
  refine ⟨(chartSplit M p).symm (∑ m ∈ G.support, monomial m (L (G.coeff m))), fun m => ?_⟩
  rw [RingEquiv.apply_symm_apply, coeff_sum, Finset.sum_eq_single m, coeff_monomial, ite_eq_left rfl]
  · intro n _ hn
    rw [coeff_monomial, ite_eq_right hn]
  · intro hm
    simp [notMem_support_iff.mp hm]

/-- A prime-field polynomial in U,V commutes with every coefficient lift.
This preserves divisibility even if the multiplier has high degree. -/
lemma liftCoeffsMul (L : RingP M p →ₗ[ZMod p] MvPolynomial M.Index (ZMod p))
    {G : MvPolynomial (Fin 4 × Fin 2) (RingP M p)} {z : Poly M p}
    (hz : ∀ m, (chartSplit M p z).coeff m = L (G.coeff m))
    (f : MvPolynomial (Fin 4 × Fin 2) (ZMod p)) (m : Fin 4 × Fin 2 →₀ ℕ) :
    (chartSplit M p (rename Sum.inl f * z)).coeff m =
      L ((MvPolynomial.map (classP M p).toRingHom
        (chartSplit M p (rename Sum.inl f)) * G).coeff m) := by
  have he : chartSplit M p (rename Sum.inl f) = MvPolynomial.map C f := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [chartSplit]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, rename_X, map_X, chartSplit,
        sumRingEquiv_X_inl]
  rw [map_mul, he, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hz, coeff_map, coeff_map, coeff_map]
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (G.coeff n.2)
  change classP M p x = _ at hx
  rw [← hx]
  change C _ * _ = L (classP M p (C _) * classP M p x)
  rw [← map_mul, C_mul', C_mul', map_smul, map_smul]

/-- The Y inclusion becomes the ordinary coefficient map. -/
lemma splitY (M : Model) (p : ℕ) (F : MvPolynomial M.Index (ZMod p)) :
    chartSplit M p (placeY M p F) = C F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [chartSplit, placeY]
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
  | mul_X F i hF => rw [map_mul, map_mul, map_mul, hF, placeY, rename_X, chartSplit,
      sumRingEquiv_X_inr]

/-- A localized multiple of a scalar polynomial has a polynomial multiple
whose Y coefficients are exactly the standard lifts of the given ones.
Split multiplication by the cleared denominator as a linear injection. -/
lemma scalarDivides (hg : Good h p) {F : MvPolynomial M.Index (ZMod p)}
    (hF : placeY M p F = lambda M p)
    (hr : ∀ (e : ℕ) (x : RingP M p), classP M p F ^ e * x = 0 → x = 0)
    (f : MvPolynomial (Fin 4 × Fin 2) (ZMod p)) {w : Poly M p} {q : LocalRing M p}
    (hw : loc M p w = loc M p (rename Sum.inl f) * q) :
    ∃ z : Poly M p, ∀ m, (chartSplit M p (rename Sum.inl f * z)).coeff m =
      basisLift hg (classP M p ((chartSplit M p w).coeff m)) := by
  obtain ⟨e,g,hg'⟩ := clearProduct hw
  let u := (classP M p F)^e
  let μ : RingP M p →ₗ[ZMod p] RingP M p := LinearMap.mulRight (ZMod p) u
  have hi : Function.Injective μ := by
    intro x y he
    apply sub_eq_zero.mp
    apply hr e
    rw [mul_comm,sub_mul]
    exact sub_eq_zero.mpr he
  obtain ⟨l,hl⟩ := μ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := (basisLift hg).comp l
  let π := MvPolynomial.map (σ := Fin 4 × Fin 2) (classP M p).toRingHom
  obtain ⟨z,hz⟩ := liftCoeffs L (π (chartSplit M p g))
  refine ⟨z, fun m => ?_⟩
  rw [liftCoeffsMul L hz]
  rw [← chartKernel, RingHom.mem_ker, map_sub, sub_eq_zero] at hg'
  change π (chartSplit M p (w * lambda M p ^ e)) =
    π (chartSplit M p (g * rename Sum.inl f)) at hg'
  rw [mul_comm g, map_mul, map_mul, map_mul, map_mul, ← hF, map_pow, splitY,
    map_pow, show π (C F) = C (classP M p F) from map_C _ _] at hg'
  rw [← hg', mul_comm, ← map_pow, coeff_C_mul, mul_comm, coeff_map]
  change basisLift hg ((l.comp μ) _) = _
  rw [hl]
  rfl

/-- Lifting a prime-field generator preserves all three separate bounds.
The polynomial kernel and the two-stage coefficient formula are exact. -/
lemma scalarProduct (hg : Good h p) (hl : M.liftBounds P) {F : MvPolynomial M.Index (ZMod p)}
    (hF : placeY M p F = lambda M p)
    (hr : ∀ (e : ℕ) (x : RingP M p), classP M p F ^ e * x = 0 → x = 0)
    (f : MvPolynomial (Fin 4 × Fin 2) (ZMod p)) {w : Poly M p} {q : LocalRing M p} {N L : ℕ}
    (hw : loc M p w = loc M p (rename Sum.inl f) * q)
    (hd : ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧ ydeg M m ≤ L) :
    ∃ z : Poly M p, loc M p (rename Sum.inl f * z) = loc M p w ∧
      ∀ m ∈ (rename Sum.inl f * z).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧
        ydeg M m ≤ L+N := by
  obtain ⟨z,hz⟩ := scalarDivides hg hF hr f hw
  refine ⟨z,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [← map_sub,locZero]
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul,← chartKernel,RingHom.mem_ker,map_sub,sub_eq_zero]
    change MvPolynomial.map (classP M p).toRingHom (chartSplit M p _) =
      MvPolynomial.map (classP M p).toRingHom (chartSplit M p _)
    ext m
    rw [coeff_map,coeff_map,hz]
    exact basisLiftClass hg _
  intro r hr
  let m : Fin 4 × Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => r (.inl i)
  let n : M.Index →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => r (.inr j)
  have he : r = m.sumElim n := by
    ext i
    cases i <;> simp [m,n]
  rw [he, mem_support_iff, ← splitCoeff, hz, ← mem_support_iff] at hr
  obtain ⟨s,hs,hd'⟩ := basisLiftDegree hg hl _ _ hr
  rw [mem_support_iff, splitCoeff, ← mem_support_iff] at hs
  have hds := hd _ hs
  rw [he]
  simp only [vdeg, udeg, ydeg, Finsupp.sumElim_inl, Finsupp.sumElim_inr,
    ← Finsupp.degree_eq_sum, hd'] at hds ⊢
  exact ⟨hds.1,hds.2.1, hds.2.2.trans (Nat.le_add_right _ _)⟩

/-- The second equations and ordinary mixed powers lie in the subring
generated by U,V alone. -/
lemma scalarGenerators {f : Poly M p}
    (hf : f ∈ Set.range (fun i => second M p (M.eqn i)) ∪
      {r | ∃ a : ℕ, a ≤ p / 200 ∧
        r = liftFour M p (M.eqn 0) (U M p) ^ a *
          liftFour M p (M.eqn 1) (U M p) ^ (p / 200 - a)}) :
    ∃ F : MvPolynomial (Fin 4 × Fin 2) (ZMod p), rename Sum.inl F = f := by
  let u : Fin 4 → MvPolynomial (Fin 4 × Fin 2) (ZMod p) := fun i => X (i,0)
  have he (g : IntegralForm) : rename (Sum.inl : Fin 4 × Fin 2 → Variable M)
      (SixStep.ev u g) = liftFour M p g (U M p) := by
    change (rename _).toRingHom (SixStep.ev u g) = _
    rw [SixStep.evMap]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,u,rename_X]
    rfl
  rcases hf with ⟨i,rfl⟩ | ⟨a,_,rfl⟩
  · refine ⟨SixStep.ev u (carry p (M.eqn i)) +
      ∑ j, SixStep.ev u (pderiv j (M.eqn i)) ^ p * X (j,1), ?_⟩
    simp only [map_add,map_sum,map_mul,map_pow,he,rename_X,second,V]
  · refine ⟨SixStep.ev u (M.eqn 0) ^ a * SixStep.ev u (M.eqn 1) ^ (p/200-a),?_⟩
    rw [map_mul,map_pow,map_pow,he,he]

/-- Regularity on the full cone extends coefficientwise to the chart
polynomials, hence Λ can be cancelled before localization. -/
lemma cancelLambda {F : MvPolynomial M.Index (ZMod p)} (hF : placeY M p F = lambda M p)
    (hr : ∀ (e : ℕ) (x : RingP M p), classP M p F ^ e * x = 0 → x = 0)
    (w : Poly M p) (e : ℕ) (he : lambda M p ^ e * w ∈ cone M p) : w ∈ cone M p := by
  let π := MvPolynomial.map (σ := Fin 4 × Fin 2) (classP M p).toRingHom
  rw [← chartKernel, RingHom.mem_ker] at he ⊢
  change π (chartSplit M p (lambda M p ^ e * w)) = 0 at he
  rw [← hF, map_mul, map_pow, splitY, ← map_pow, map_mul, show π (C (F ^ e)) = C
    (classP M p (F ^ e)) from map_C _ _,map_pow] at he
  change π (chartSplit M p w) = 0
  ext m
  have he' := congrArg (fun x : MvPolynomial (Fin 4 × Fin 2) (RingP M p) => x.coeff m) he
  simp only [coeff_C_mul] at he'
  simp at he' ⊢
  exact hr e _ he'

end ScalarLift

/-- Select the common pole exponent N. The desired lift of an individual
cleared product is allowed N further Y degrees for the monic replacements. -/
def boundedLifts (M : Model) (p N : ℕ) : Prop :=
  ∀ f ∈ generators M p, ∀ (q : LocalRing M p) (w : Poly M p),
    loc M p w = loc M p f * q →
    (∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧
      ydeg M m ≤ N * (2*M.D+1) + N) →
    ∃ g : Poly M p, loc M p (f*g) = loc M p w ∧
      ∀ m ∈ (f*g).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N*p ∧
        ydeg M m ≤ N * (2*M.D+1) + N + N

/-- Uniform numerical budget for the common denominator, monic reductions,
and full-cone lifts. The increase by 15 is independent of the model and p. -/
lemma clearingBudget (hm : M.Valid d a) (b : ℕ) :
    let N := (d.size + 2) ^ b
    N * (2*M.D+1) + N + N ≤ (d.size + 2) ^ (b+15) := by
  have h := SixStep.costBound hm b
  have hs : 4 ≤ (d.size+2)^2 := by
    exact Nat.pow_le_pow_left (by omega : 2 ≤ d.size+2) 2
  rw [show b + 15 = b + 13 + 2 by omega, pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hs)
  dsimp only at h ⊢
  omega

/-- Clear every summand to the same pole order and add the resulting
polynomial products in the required scalar span. Saturation removes the
extra power in the exact kernel test for the total remainder. -/
lemma controlledOfLifts [Fact p.Prime] (hm : M.Valid d a) (b : ℕ)
    (sat : ∀ w : Poly M p, ∀ e : ℕ, lambda M p ^ e * w ∈ cone M p → w ∈ cone M p)
    (hl : boundedLifts M p ((d.size+2)^b))
    {A : Fin 2 → Poly M p} (he : Effective M p ((d.size+2)^b) A) :
    Controlled M p ((d.size+2)^(b+15)) A := by
  let N := (d.size+2)^b
  let B := (d.size+2)^(b+15)
  have hb : N * (2*M.D+1) + N + N ≤ B := clearingBudget hm b
  have hN : N ≤ B := by omega
  obtain ⟨n,f,q,hq,hf⟩ := he
  have hprod (i : Fin n) : ∃ g : Poly M p,
      loc M p (f i * g) = loc M p (lambda M p) ^ N * (loc M p (f i) * q i) ∧
      ∀ m ∈ (f i * g).support, vdeg M m ≤ 1 ∧ udeg M m ≤ B*p ∧ ydeg M m ≤ B := by
    obtain ⟨w,hw,hd⟩ := costNumerator hm (hf i).2
    have hw' : loc M p w = loc M p (f i) * (loc M p (lambda M p) ^ N * q i) :=
      hw.trans (mul_left_comm _ _ _)
    obtain ⟨g,hg,hg'⟩ := hl _ (hf i).1 _ w hw' hd
    refine ⟨g,hg.trans hw, fun m hm' => ?_⟩
    obtain ⟨hv,hu,hy⟩ := hg' m hm'
    exact ⟨hv, hu.trans (Nat.mul_le_mul_right _ hN), hy.trans hb⟩
  choose g hg hdeg using hprod
  let S := ∑ i, f i * g i
  let w := lambda M p ^ N * difference M p A - S
  have hw : loc M p w = 0 := by
    unfold w
    rw [map_sub, map_mul, map_pow, hq, Finset.mul_sum]
    simp only [S, map_sum, hg, sub_self]
  obtain ⟨e,he⟩ := locZero.mp hw
  refine ⟨N, hN, w, sat w e he, ?_⟩
  rw [show lambda M p ^ N * difference M p A - w = S from sub_sub_cancel _ _]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨⟨_, (hf i).1, g i, rfl⟩, hdeg i⟩

/-- Bridge to the polynomial presentation used in §6. Clear the maximum
denominator, then lift each generator multiple from the cone quotient to
a polynomial multiple with controlled support. Bounding the support of
the lifted multiples is a separate obligation from (5.1). -/
theorem clearAndLift (a b : ℕ) :
    ∃ c : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (σ : Section M p (p / 200)) (A : Fin 2 → Poly M p),
        Represents σ A → Member M p A → Effective M p ((d.size + 2) ^ b) A →
        Controlled M p ((d.size + 2) ^ c) A := by
  refine ⟨b+15, fun d M hm => ?_⟩
  obtain ⟨T,hT⟩ := hm.freeBasis
  filter_upwards [eventuallyLambda hm hT, ConeBasis.eventuallyGood hT] with p hp good
  intro hprime σ A _ _ he
  let : Fact p.Prime := ⟨hprime⟩
  obtain ⟨F,hF,hr⟩ := hp good
  refine controlledOfLifts hm b (cancelLambda hF hr) ?_ he
  intro f hf q w hw hd
  rw [generators, Set.union_assoc] at hf
  rcases hf with ⟨i,rfl⟩ | hf
  · exact monicProduct hm i hw hd
  · obtain ⟨g,rfl⟩ := scalarGenerators hf
    exact scalarProduct good hm.bounds hF hr g hw hd

/-- Forgetting the bounds is enough to recover the legacy data. -/
theorem toRepresentatives {N : ℕ} {σ : Section M p (p / 200)} {A : Fin 2 → Poly M p}
    (ha : Represents σ A) (hc : Controlled M p N A) :
    Representatives M p A := by
  obtain ⟨e, _, r, hr, h⟩ := hc
  refine ⟨fun i => ?_, ha.atTarget, e, ?_⟩
  · obtain ⟨w, _, hw⟩ := ha.two i
    exact hw.1
  · have hle : lambda M p ^ e * difference M p A - r ∈
        (Ideal.span (generators M p)).restrictScalars (ZMod p) := by
      refine Submodule.span_le.mpr ?_ h
      rintro _ ⟨⟨f, hf, q, rfl⟩, _⟩
      exact Ideal.mul_mem_right q _ (Ideal.subset_span hf)
    have hdiff : lambda M p ^ e * difference M p A - r ∈
        cone M p ⊔ Ideal.span (generators M p) :=
      (show Ideal.span (generators M p) ≤ cone M p ⊔ Ideal.span (generators M p)
        from le_sup_right) hle
    simpa using (cone M p ⊔ Ideal.span (generators M p)).add_mem hdiff
      ((show cone M p ≤ cone M p ⊔ Ideal.span (generators M p) from le_sup_left) hr)

end Witt

/-- §§4–5 → §6. Choose representatives only once, from one section.
All three polynomial cost exponents precede the choice of model and prime. -/
theorem sections (a : ℕ) :
    ∃ b : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      LocalChart.HasIdentity M ((d.size + 2) ^ b) := by
  obtain ⟨b, h₅⟩ := Witt.lemma51 a
  obtain ⟨c, hc⟩ := Witt.clearAndLift a b
  refine ⟨c, fun d M hm => ?_⟩
  filter_upwards [Witt.proposition43 hm, h₅ d M hm, hc d M hm] with p sec mem clear
  intro hp
  obtain ⟨σ, A, ha⟩ := sec hp
  obtain ⟨hl, he⟩ := mem hp σ A ha
  have h := clear hp σ A ha hl he
  exact ⟨A, Witt.toRepresentatives ha h, h⟩

end SmaleB.Paper
