import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The finite data of Zhang–Xuan, §§2.1–2.2

Specialize to (6.1): C* = 10, ρ = 10⁻¹², ζ = 10⁻⁶.  All matrices and
auxiliary labels live in characteristic zero. The parameter `p` occurs only
when we ask for a separately chosen polynomial certificate.
-/

noncomputable section

namespace SmaleB

/-- Constants fixed before choosing a term of the counterexample sequence.
The obstruction includes its threshold for multiples of Q². -/
structure Profile where
  B : ℕ
  k : ℕ
  Q : ℕ
  n₀ : ℕ
  Bpos : 0 < B
  klarge : 10 ^ 8 < k
  Qlarge : 4 * (k + 1) + 4 ≤ Q
  Qpow : ∃ a : ℕ, Q = 2 ^ a
  n₀pos : 0 < n₀

/-- Parameters that may vary with the term of the sequence. -/
structure Scale where
  n : ℕ
  H : ℝ
  T : ℕ

/-- The row and column index sets in the paper have sizes r and d₀. -/
structure Target where
  f : ℕ
  r : ℕ
  d : ℕ
  z : Fin f → ℤ
  S₁ : Matrix (Fin r) (Fin d) ℤ
  S₂ : Matrix (Fin r) (Fin d) ℤ

/-- The target index is separate from the auxiliary indices. Different
indices may have equal labels. Dimensions are inherited from the target. -/
structure Helpers (A : Target) where
  count : ℕ
  z : Fin count → Fin A.f → ℤ
  D : Fin count → Matrix (Fin A.r) (Fin A.d) ℤ

/-- Numerical hypotheses of Proposition 2.2, including (2.2). -/
structure Admissible (P : Profile) (t : Scale) (A : Target) : Prop where
  nlarge : P.n₀ ≤ t.n
  ndvd : P.Q ^ 2 ∣ t.n
  threshold : Real.exp (100000 * ((t.n : ℝ) * P.B)) ≤ t.H
  lower : t.H ≤ (t.T : ℝ)
  upper : (t.T : ℝ) ≤ 2 * t.H
  fpos : 0 < A.f
  rpos : 0 < A.r
  dpos : 0 < A.d
  fle : A.f ≤ P.Q
  dle : A.d ≤ A.r
  logRows : Real.log A.r ≤ t.H
  logRatio : Real.log ((A.r : ℝ) / A.d) ≤ t.n

namespace Probe

variable {f r d : ℕ}

/-- Supremum of the ordinary absolute values of the entries. -/
def size (M : Matrix (Fin r) (Fin d) ℤ) : ℝ :=
  ((Finset.univ.sup fun ij : Fin r × Fin d => (M ij.1 ij.2).natAbs : ℕ) : ℝ)

def labelSize (z : Fin f → ℤ) : ℝ :=
  ((Finset.univ.sup fun i => (z i).natAbs : ℕ) : ℝ)

/-- Positive for any nonzero matrix. -/
def content (M : Matrix (Fin r) (Fin d) ℤ) : ℕ :=
  Finset.univ.gcd fun ij : Fin r × Fin d => (M ij.1 ij.2).natAbs

def fullRank (M : Matrix (Fin r) (Fin d) ℤ) : Prop :=
  LinearIndependent ℚ (fun j : Fin d => fun i : Fin r => (M i j : ℚ))

/-- Formula (2.1) encodes all places at once. For nonzero matrices the
denominator is the lcm of their two positive contents. -/
def saving (M N : Matrix (Fin r) (Fin d) ℤ) : ℝ :=
  Real.log (min (size M) (size N) / (Nat.lcm (content M) (content N) : ℝ))

def precision (P : Profile) (t : Scale) : ℕ :=
  ⌊Real.exp (-10 * ((t.n : ℝ) * P.B)) * t.T⌋₊

end Probe

open Probe

/-- (i), using (2.1). The number n does not occur in this condition. -/
def TargetBound (P : Profile) (t : Scale) (A : Target) : Prop :=
  labelSize A.z ≤ Real.exp (2 * t.H / P.k) ∧
  fullRank A.S₁ ∧ fullRank A.S₂ ∧
  (∀ i, (∀ j, A.S₁ i j = 0) ∨ (∀ j, A.S₂ i j = 0)) ∧
  Real.log (max (size A.S₁) (size A.S₂)) ≤ 3 * t.T * t.H ∧
  saving A.S₁ A.S₂ ≤ -(1 / (10 : ℝ) ^ 6) * t.T * t.H

/-- (ii), with no rank hypothesis on D. -/
def HelperBound (P : Profile) (t : Scale) (A : Target) (I : Helpers A) : Prop :=
  let X : ℝ := (t.n : ℝ) * P.B
  (I.count : ℝ) ≤ Real.exp (999 * X) ∧
  ∀ i, Real.log (max 1 (labelSize (I.z i))) ≤ Real.exp (-390 * X) * t.H ∧
    Real.log (max 1 (size (I.D i))) ≤ Real.exp (-150 * X) * t.T * t.H

/-- (iii). The finite set L enforces distinctness of the simulation primes.
The congruence of matrices is imposed entry by entry. -/
def Simulates (P : Profile) (t : Scale) (A : Target) (I : Helpers A) : Prop :=
  let X : ℝ := (t.n : ℝ) * P.B
  ∃ (L : Finset ℕ) (J : ℕ → Finset (Fin I.count)),
    Real.exp (900 * X) ≤ (L.card : ℝ) ∧
    (∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m → Disjoint (J ℓ) (J m)) ∧
    ∀ ℓ ∈ L, ℓ.Prime ∧
      Real.exp (-400 * X) * t.H ≤ Real.log ℓ ∧
      Real.log ℓ ≤ Real.exp (-399 * X) * t.H ∧
      (∀ i ∈ J ℓ, ∀ j, I.z i j ≡ A.z j [ZMOD (ℓ : ℤ) ^ 2]) ∧
      ∀ a b, (A.S₁ a b - A.S₂ a b) ≡ (∑ i ∈ J ℓ, I.D i a b)
        [ZMOD (ℓ : ℤ) ^ precision P t]

namespace WittJet

open MvPolynomial

/-- One pair of slots per label coordinate. -/
abbrev Scalar (f p : ℕ) := MvPolynomial (Fin f × Fin 2) (ZMod p)

variable {f p : ℕ}

def weight (p : ℕ) (e : (Fin f × Fin 2) →₀ ℕ) : ℕ :=
  e.sum fun i a => a * p ^ i.2.val

def degreeLE (g : Scalar f p) (u : ℕ) : Prop :=
  ∀ e ∈ g.support, weight p e ≤ u

/-- Each slot of ιₚ(z) +ᵂ ξ, using the explicit length-two formulas in §2.1.
Both divisions are performed before reducing the coefficients mod p. -/
def translateVar (p : ℕ) (z : Fin f → ℤ) (v : Fin f × Fin 2) : Scalar f p :=
  let a := z v.1
  let u : Scalar f p := C (a : ZMod p)
  let x : Scalar f p := X (v.1, 0)
  if v.2 = 0 then u + x else
    C (((a - a ^ p) / (p : ℤ) : ℤ) : ZMod p) + X (v.1, 1) -
      ∑ j ∈ Finset.Ico 1 p, C ((p.choose j / p : ℕ) : ZMod p) * u ^ (p - j) * x ^ j

/-- Definition 2.1. In the monomial quotient the surviving coefficients
are precisely those with weight at most u, including equality. -/
def congruent (z : Fin f → ℤ) (u : ℝ) (g h : Scalar f p) : Prop :=
  ∀ e, (weight p e : ℝ) ≤ u →
    (bind₁ (translateVar p z) (g - h)).coeff e = 0

/-- The integer matrix is reduced coefficientwise in the product. -/
def tests {r d : ℕ} (G : Matrix (Fin d) (Fin r) (Scalar f p))
    (M : Matrix (Fin r) (Fin d) ℤ) (z : Fin f → ℤ) (u : ℝ)
    (N : Matrix (Fin d) (Fin d) (Scalar f p)) : Prop :=
  ∀ a b, congruent z u (∑ j, G a j * C (M j b : ZMod p)) (N a b)

end WittJet

/-- The polynomial witness at a particular prime, as in (2.4). -/
def Certificate (t : Scale) (A : Target) (I : Helpers A) (p : ℕ) : Prop :=
  let u : ℝ := (1 / (10 : ℝ) ^ 12) * t.T * p
  ∃ G : Matrix (Fin A.d) (Fin A.r) (WittJet.Scalar A.f p),
    (∀ a b, WittJet.degreeLE (G a b) (10 * t.T * p)) ∧
    WittJet.tests G A.S₁ A.z u 1 ∧
    ∀ i, WittJet.tests G (I.D i) (I.z i) u 0

/-- (iv). The whole input is fixed before p and G are chosen. -/
def ArbitraryCertificates (t : Scale) (A : Target) (I : Helpers A) : Prop :=
  ∀ M : ℕ, ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 4 = 1 ∧ Certificate t A I p

/-- The incompatibility of (i)–(iv) for a fixed choice of constants. -/
def Obstructs (P : Profile) : Prop :=
  ∀ (t : Scale) (A : Target) (I : Helpers A),
    Admissible P t A → TargetBound P t A → HelperBound P t A I →
    Simulates P t A I → ArbitraryCertificates t A I → False

end SmaleB
