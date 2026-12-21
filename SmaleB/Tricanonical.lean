import SmaleB.Definitions

/-!
# The two descriptions of the tricanonical model in §3

The full cone uses 5(g−1) variables. Only its four projected coordinates
occur in the Witt construction. The Bézout data specialize (3.4) to
m = 100 as fixed at the start of §4.
-/

set_option autoImplicit false

noncomputable section

namespace SmaleB

structure Model where
  g : ℕ
  Y : Fin (5 * (g - 1)) → ℤ
  proj : Fin 4 → Fin (5 * (g - 1)) → ℤ
  X : Fin 4 → ℤ
  eqn : Fin 2 → MvPolynomial (Fin 4) ℤ
  relations : Finset (MvPolynomial (Fin (5 * (g - 1))) ℤ)
  b : Fin 2 → ℤ
  c : ℕ

namespace Model

variable (M : Model)

abbrev Index := Fin (5 * (M.g - 1))

def D : ℕ := 6 * (M.g - 1)

def height : ℝ := Real.log ((Finset.univ.sup (fun i => (M.Y i).natAbs) : ℕ) : ℝ)

def project {A : Type} [CommRing A] (z : M.Index → A) (i : Fin 4) : A :=
  ∑ j, (M.proj i j : A) * z j

def minor : MvPolynomial (Fin 4) ℤ :=
  let df (i : Fin 2) (j : Fin 4) := MvPolynomial.pderiv j (M.eqn i)
  df 0 2 * df 1 3 - df 0 3 * df 1 2

/-- Rational polynomials in the tricanonical generators. -/
abbrev Poly := MvPolynomial M.Index ℚ

def ideal : Ideal M.Poly :=
  Ideal.span ((MvPolynomial.map (Int.castRingHom ℚ)) '' (M.relations : Set _))

abbrev R := M.Poly ⧸ M.ideal

def classOf : M.Poly →ₐ[ℚ] M.R := Ideal.Quotient.mkₐ ℚ M.ideal

/-- A generator of the canonical sheaf at q, written relative to a fixed
rational differential. Regular differentials there are precisely its
multiples by elements of the local ring. -/
def localGenerator (C : CurveModel) (q : C.X) (ω : Ω[C.K⁄Qbar]) (f : C.K) : Prop :=
  f ≠ 0 ∧ ∀ η : Ω[C.K⁄Qbar], η ∈ C.regularAt q ↔
    ∃ a : C.X.presheaf.stalk q, η = (algebraMap _ C.K a * f) • ω

/-- The coefficient of a regular cubic differential with respect to ω³. -/
def regularCube (C : CurveModel) (ω : Ω[C.K⁄Qbar]) (z : C.K) : Prop :=
  ∀ q : C.X, ∃ f : C.K, localGenerator C q ω f ∧
    ∃ a : C.X.presheaf.stalk q, z = algebraMap _ C.K a * f ^ 3

/-- A rational function has the specified value in the residue field at q. -/
def hasValue (C : CurveModel) (q : C.X) (u v : C.K) : Prop :=
  ∃ a : C.X.presheaf.stalk q, ¬ IsUnit a ∧ algebraMap _ C.K a = u - v

/-- The normalization and the full tricanonical system. Coordinates are
rational functions over ℚ relative to (dx)³. The basis condition is
checked after scalar extension. The last clause identifies the ideal of
the entire cone by allowing every scalar multiple of the generic point. -/
def completeSeries (d : PointOnCurve) : Prop :=
  ∃ (C : CurveModel) (x y : C.K) (q : C.X) (s : M.Index → C.K),
    letI : Algebra ℚ C.K := ((algebraMap Qbar C.K).comp (algebraMap ℚ Qbar)).toAlgebra
    C.genus = M.g ∧ Transcendental Qbar x ∧
    IntermediateField.adjoin Qbar {x, y} = ⊤ ∧
    MvPolynomial.eval₂ (Int.castRingHom C.K) ![x, y] d.F = 0 ∧
    hasValue C q x (algebraMap ℚ C.K (d.P 0)) ∧ hasValue C q y (algebraMap ℚ C.K (d.P 1)) ∧
    (∀ i, s i ∈ IntermediateField.adjoin ℚ {x, y}) ∧
    LinearIndependent Qbar s ∧
    (∀ u, u ∈ Submodule.span Qbar (Set.range s) ↔
      regularCube C (KaehlerDifferential.D Qbar C.K x) u) ∧
    (∃ f lam : C.K, localGenerator C q (KaehlerDifferential.D Qbar C.K x) f ∧
      lam ≠ 0 ∧ (∀ i, hasValue C q (s i / f ^ 3) (lam * M.Y i)) ∧
      ∃ j, M.Y j ≠ 0 ∧ ∃ v : C.X.presheaf.stalk q,
        IsUnit v ∧ algebraMap _ C.K v = lam) ∧
    ∀ r : M.Poly, r ∈ M.ideal ↔ ∀ t : C.K,
      MvPolynomial.aeval (fun i => t * s i) r = 0

/-- Base-point freeness and a closed immersion on the two pencil charts.
Each coordinate ratio on the source is a polynomial in those on the
target. Together with the base-point-free pencil this gives the usual
affine chart criterion on the projective image. -/
def embedding : Prop :=
  let U := {z : M.Index → Qbar |
    ∀ r ∈ M.relations, MvPolynomial.eval₂ (Int.castRingHom Qbar) z r = 0}
  (∀ z ∈ U, z ≠ 0 → M.project z 0 ≠ 0 ∨ M.project z 1 ≠ 0) ∧
  ∀ i : Fin 2, ∀ j : M.Index, ∃ r : MvPolynomial (Fin 4) Qbar,
    ∀ z ∈ U, let t := M.project z (i.castLE (by decide))
             t ≠ 0 → z j / t = MvPolynomial.eval (fun k => M.project z k / t) r

/-- Equations on the image. The last clause is local generation of the
projected homogeneous ideal away from the vanishing of the chosen minor. -/
def equations (P : ℝ) : Prop :=
  let U := {z : M.Index → Qbar |
    ∀ r ∈ M.relations, MvPolynomial.eval₂ (Int.castRingHom Qbar) z r = 0}
  let evalZ (z : M.Index → Qbar) :=
    MvPolynomial.eval₂ (Int.castRingHom Qbar) (M.project z)
  (∀ i, (M.eqn i).IsHomogeneous M.D ∧
    ((M.eqn i).support.gcd fun e => ((M.eqn i).coeff e).natAbs) = 1 ∧
    (∀ e, Real.log |((M.eqn i).coeff e : ℝ)| ≤ P) ∧
    (∀ z ∈ U, evalZ z (M.eqn i) = 0)) ∧
  MvPolynomial.eval M.X M.minor ≠ 0 ∧
  ∀ r : MvPolynomial (Fin 4) Qbar, (∀ z ∈ U, MvPolynomial.eval (M.project z) r = 0) →
    ∀ z ∈ U, evalZ z M.minor ≠ 0 → ∃ t : MvPolynomial (Fin 4) Qbar,
      MvPolynomial.eval (M.project z) t ≠ 0 ∧
      t * r ∈ Ideal.span (Set.range fun i => MvPolynomial.map (Int.castRingHom Qbar) (M.eqn i))

/-- The pencil variables as elements of the section ring. -/
def pencil (i : Fin 2) : M.R :=
  M.project (fun j => M.classOf (MvPolynomial.X j)) (i.castLE (by decide))

/-- The data for the free module and the two cone derivations. -/
structure Table where
  u : Fin M.D → M.Poly
  degree : Fin M.D → ℕ
  W : M.Poly
  diff : Fin 2 → Derivation ℚ M.R M.R
  den : ℕ

abbrev StdIndex := ℕ × ℕ × Fin M.D

def standard (T : M.Table) (v : M.StdIndex) : M.R :=
  M.pencil 0 ^ v.1 * M.pencil 1 ^ v.2.1 * M.classOf (T.u v.2.2)

/-- A common denominator and the logarithmic height cost of one entry in the
multiplication, coordinate and differentiation tables. -/
def controlled (T : M.Table) (P : ℝ) (r : M.R) : Prop :=
  ∃ w : M.StdIndex →₀ ℤ,
    (T.den : M.R) * r = w.sum (fun j n => (n : M.R) * M.standard T j) ∧
    ∀ j, Real.log |(w j : ℝ)| ≤ P

/-- Proposition 3.1(3). Freeness over ℚ[x₀,x₁] is expressed by requiring
all x₀ⁱ x₁ʲ uν to form a basis over ℚ. Degree shifts describe Rₑ → Rₑ₊₆. -/
def tables (T : M.Table) (P : ℝ) : Prop :=
  (∃ j, T.u j = 1) ∧
  (∀ j, T.degree j ≤ 2 ∧ (T.u j).IsHomogeneous (T.degree j) ∧
    ∃ v : ℤ, MvPolynomial.eval (fun i => (M.Y i : ℚ)) (T.u j) = (v : ℚ)) ∧
  LinearIndependent ℚ (M.standard T) ∧
  Submodule.span ℚ (Set.range (M.standard T)) = ⊤ ∧
  T.W.IsHomogeneous 7 ∧ MvPolynomial.eval (fun i => (M.Y i : ℚ)) T.W ≠ 0 ∧
  (∀ i j, T.diff i (M.pencil j) = if i = j then M.classOf T.W else 0) ∧
  (∀ i e (f : M.Poly), f.IsHomogeneous e → ∃ g : M.Poly, g.IsHomogeneous (e + 6) ∧
    T.diff i (M.classOf f) = M.classOf g) ∧
  0 < T.den ∧ Real.log T.den ≤ P ∧
  M.controlled T P (M.classOf T.W) ∧
  (∀ i, M.controlled T P (M.classOf (MvPolynomial.X i))) ∧
  (∀ i j, M.controlled T P (M.classOf (T.u i) * M.classOf (T.u j))) ∧
  (∀ i j, M.controlled T P (T.diff i (M.classOf (T.u j))))

/-- Bounds (3.1) on the integral lift and its four projections. -/
def liftBounds (P : ℝ) : Prop :=
  (Finset.univ.gcd fun i => (M.Y i).natAbs) = 1 ∧
  (∀ r ∈ M.relations, (∃ e, r.IsHomogeneous e) ∧ MvPolynomial.eval M.Y r = 0) ∧
  (∀ i j, |(M.proj i j : ℝ)| ≤ P) ∧
  M.X = M.project M.Y ∧ Real.exp M.height ≤ |(M.X 0 : ℝ)| ∧
  ∀ i, |(M.X i : ℝ)| ≤ Real.exp (M.height + P)

/-- The integral consequence (3.4) for the fixed value of m in §4. -/
def bezout (P : ℝ) : Prop :=
  0 < M.c ∧ M.b 0 * (M.X 0) ^ 100 + M.b 1 * (M.X 1) ^ 100 = (M.c : ℤ) ∧
  Real.log M.c ≤ P ∧ ∀ i, Real.log (max 1 |(M.b i : ℝ)|) ≤ 100 * M.height + P

/-- Interface to §§4–9. The exponent a is fixed uniformly in the input and
the point. The nonsingular Jacobian minor makes the pencil unramified at
the chosen lift. The field `comparison` transfers the height bound back to the plane. -/
structure Valid (d : PointOnCurve) (a : ℕ) : Prop where
  genus : 2 ≤ M.g
  degree : M.D ≤ 3 * (d.F.totalDegree - 1) * (d.F.totalDegree - 2)
  series : M.completeSeries d
  immersion : M.embedding
  bounds : M.liftBounds (((d.size : ℝ) + 2) ^ a)
  comparison : d.height ≤ ((d.size : ℝ) + 2) ^ a * (1 + M.height)
  localEquations : M.equations (((d.size : ℝ) + 2) ^ a)
  freeBasis : ∃ T : M.Table, M.tables T (((d.size : ℝ) + 2) ^ a)
  integral : M.bezout (((d.size : ℝ) + 2) ^ a)

end Model

end SmaleB
