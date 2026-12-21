import SmaleB.Tricanonical
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# §4. Output of the nonvanishing section construction
We record the two representatives in coordinates, modulo the ideal of the cone.
The local equality is expressed by clearing a power of Λ. No bound on that power
is assumed here. Lemma 5.1 must supply the uniform bound.
-/

noncomputable section
namespace SmaleB
open Filter MvPolynomial

namespace LocalChart

abbrev Coord (M : Model) := Fin (5 * (M.g - 1))
abbrev Variable (M : Model) := (Fin 4 × Fin 2) ⊕ Coord M
abbrev Poly (M : Model) (p : ℕ) := MvPolynomial (Variable M) (ZMod p)

variable (M : Model) (p : ℕ)

def U (i : Fin 4) : Poly M p := X (.inl (i, 0))
def V (i : Fin 4) : Poly M p := X (.inl (i, 1))
def Y (i : Fin 4) : Poly M p :=
  ∑ j, C ((M.proj i j : ℤ) : ZMod p) * X (.inr j)

def liftFour (f : MvPolynomial (Fin 4) ℤ) (z : Fin 4 → Poly M p) : Poly M p :=
  eval₂ (Int.castRingHom _) z f

def lambda : Poly M p := Y M p 0 * liftFour M p M.minor (Y M p)

def cone : Ideal (Poly M p) :=
  Ideal.span {r | ∃ f ∈ M.relations, r = eval₂ (Int.castRingHom _)
    (fun j : Coord M => (X (.inr j) : Poly M p)) f}

/-- Divide the integral coefficients before reduction to characteristic p. -/
def carry (f : MvPolynomial (Fin 4) ℤ) : MvPolynomial (Fin 4) ℤ :=
  let a := bind₁ (fun i => X i ^ p) f - f ^ p
  ∑ d ∈ a.support, monomial d (a.coeff d / (p : ℤ))

def second (f : MvPolynomial (Fin 4) ℤ) : Poly M p :=
  liftFour M p (carry p f) (U M p) +
    ∑ i, (liftFour M p (pderiv i f) (U M p)) ^ p * V M p i

/-- The generators in (5.1) over the coordinate ring of the cone. -/
def generators : Set (Poly M p) :=
  Set.range (fun i => U M p i ^ p - Y M p i) ∪
    Set.range (fun i => second M p (M.eqn i)) ∪
    {r | ∃ a : ℕ, a ≤ p / 200 ∧
      r = liftFour M p (M.eqn 0) (U M p) ^ a *
        liftFour M p (M.eqn 1) (U M p) ^ (p / 200 - a)}

def point : Variable M → ZMod p
  | .inl (i, j) => if j = 0 then M.X i else
      (((M.X i - M.X i ^ p) / (p : ℤ) : ℤ) : ZMod p)
  | .inr j => M.Y j

def udeg (e : Variable M →₀ ℕ) := ∑ i : Fin 4, e (.inl (i, 0))
def vdeg (e : Variable M →₀ ℕ) := ∑ i : Fin 4, e (.inl (i, 1))
def ydeg (e : Variable M →₀ ℕ) := ∑ j : Coord M, e (.inr j)

/-- Shape (4.5), with m = 100 and q = ⌊p/20⌋. -/
def Shape (A : Poly M p) : Prop :=
  ∀ e ∈ A.support, vdeg M e ≤ 1 ∧ (∀ i, e (.inl (i, 0)) < p) ∧
    udeg M e + p * vdeg M e + p * ydeg M e = 100 * p - p / 20

def difference (A : Fin 2 → Poly M p) : Poly M p :=
  Y M p 1 ^ 100 * A 0 - Y M p 0 ^ 100 * A 1

def Representatives (A : Fin 2 → Poly M p) : Prop :=
  (∀ i, Shape M p (A i)) ∧ eval (point M p) (A 0) ≠ 0 ∧
    ∃ e : ℕ, lambda M p ^ e * difference M p A ∈
      cone M p ⊔ Ideal.span (generators M p)

end LocalChart

/-- Numerical consequence of the slope estimate in Lemma 4.2. Equation (4.6)
keeps a strict margin above the canonical degree even with the point twist. -/
theorem slopeMargin (g p j : ℕ) (hg : 2 ≤ g) (hp : 200 ≤ p) (hj : j < p / 200) :
    2 * (g - 1) + 1 + (6 * (p / 20) + 26 * j) * (g - 1) < (p - 1) * (g - 1) := by
  have hx : 4 + (6 * (p / 20) + 26 * j) ≤ p - 1 := by omega
  have hy := Nat.mul_le_mul_right (g - 1) hx
  rw [Nat.add_mul] at hy
  omega

end SmaleB
