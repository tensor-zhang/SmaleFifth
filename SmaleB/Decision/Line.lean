import SmaleB.Definitions
import Mathlib.Data.Int.GCD

/-! # Zhang–Xuan v3, §10, p. 32. The gcd test for lines -/

set_option autoImplicit false

namespace SmaleB.Paper.Decision
open MvPolynomial

/-- Test whether the gcd of the two linear coefficients divides the constant term. -/
def lineGcd (a b c : ℤ) : Bool := decide ((Int.gcd a b : ℤ) ∣ c)

/-- Read the three coefficients from the abstract equation. -/
noncomputable def lineSearch (f : Equation) : Bool :=
  lineGcd (f.coeff (exponent 1 0)) (f.coeff (exponent 0 1)) (f.coeff 0)

private theorem eval_line (f : Equation) (hd : f.totalDegree ≤ 1) (P : Fin 2 → ℤ) :
    eval P f =
      f.coeff (exponent 1 0) * P 0 + f.coeff (exponent 0 1) * P 1 + f.coeff 0 := by
  have hs : f.support ⊆ {exponent 1 0, exponent 0 1, 0} := by
    intro a ha
    have h : a 0 + a 1 ≤ 1 := by
      simpa [Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
        using (le_totalDegree ha).trans hd
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have cases : a 0 = 1 ∧ a 1 = 0 ∨ a 0 = 0 ∧ a 1 = 1 ∨ a 0 = 0 ∧ a 1 = 0 := by omega
    rcases cases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left
      ext i
      fin_cases i <;> simp [exponent, hx, hy]
    · refine Or.inr (Or.inl ?_)
      ext i
      fin_cases i <;> simp [exponent, hx, hy]
    · refine Or.inr (Or.inr ?_)
      ext i
      fin_cases i <;> simp [hx, hy]
  rw [eval_eq', Finset.sum_subset hs (by
    intro a _ ha
    rw [notMem_support_iff.mp ha, zero_mul])]
  simp [Finset.sum_insert, Fin.prod_univ_two, exponent, Finsupp.single_eq_single_iff, add_assoc]

/-- Bézout's identity supplies integral coordinates whenever the test succeeds.
The same criterion covers the zero polynomial and nonzero constants. -/
theorem lineSearch_iff (f : Equation) (hd : f.totalDegree ≤ 1) :
    lineSearch f = true ↔ ∃ P : Fin 2 → ℤ, eval P f = 0 := by
  simp only [lineSearch, lineGcd, decide_eq_true_eq, eval_line f hd]
  let a := f.coeff (exponent 1 0)
  let b := f.coeff (exponent 0 1)
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨![-(a.gcdA b * t), -(a.gcdB b * t)], ?_⟩
    change a * -(a.gcdA b * t) + b * -(a.gcdB b * t) + f.coeff 0 = 0
    rw [ht, Int.gcd_eq_gcd_ab]
    dsimp [a, b]
    ring
  · rintro ⟨P, hP⟩
    apply dvd_neg.mp
    rw [← eq_neg_of_add_eq_zero_left hP]
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) _)

end SmaleB.Paper.Decision
