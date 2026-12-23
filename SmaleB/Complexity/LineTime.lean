import SmaleB.Complexity.Gcd
import SmaleB.Complexity.Decode

/-!
# The linear-equation branch of §10 on the original input encoding

The time bound holds on every equation. Only the separate correctness
theorem for this branch needs the hypothesis that the degree is at most one.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open Groundwork

/-- A polynomial-time test on words suffices when its answer agrees with
the specification on the dense encoding. There is one step at the high
level, and the compiler accounts for its actual TM2 cost. -/
theorem singleExponential_of_poly (test : List Bool → Bool) (answer : Equation → Bool)
    (ht : PolyT test) (he : ∀ F, test (encodeEquation F) = answer F) :
    SingleExponential answer := by
  let : IsPolyT (Stepped.ofFun test) := IsPolyT.ofFun ht
  apply singleExponential_of_stepped (Stepped.ofFun test) answer 3
  intro F
  rw [← he F]
  refine ⟨_, _, ?_, ?_, Stepped.ofFun_runs test (encodeEquation F)⟩
  · exact Nat.one_le_pow _ _ (by decide)
  · have hw (w : List Bool) : size w = 2 * w.length + 1 := by
      induction w with
      | nil => simp
      | cons b bs ih =>
        simp only [size_list, size_bool, List.map_cons, List.sum_cons, List.length_cons] at *
        omega
    rw [size_bool, hw]
    have hl := (encodeEquation_length_bounds F).2
    refine le_trans ?_ Nat.lt_two_pow_self.le
    rw [max_eq_left (by omega)]
    nlinarith [Nat.zero_le (denseSize F ^ 3), Nat.zero_le (denseSize F ^ 2)]

namespace Box

/-- Outside the degree triangle, no coefficient is stored. This guard
also covers the linear coefficients on constant input. -/
def coeffOrZero (w : List Bool) (i j : ℕ) : ℤ :=
  if i+j ≤ degree w then coeff w i j else 0

@[fun_prop] theorem coeffOrZero_poly {α : Type} [Enc α] {w : α → List Bool} {i j : α → ℕ}
    (hw : PolyT w) (hi : PolyT i) (hj : PolyT j) :
    PolyT (fun x => coeffOrZero (w x) (i x) (j x)) := by
  unfold coeffOrZero
  apply PolyT.ite'
  · exact PolyT.decide_le (hi.add hj) (degree_poly.comp hw)
  · exact PolyT.comp (g := fun x => (w x, i x, j x)) coeff_poly (hw.prodMk (hi.prodMk hj))
  · exact PolyT.const _

theorem coeffOrZero_eq (F : Equation) (i j : ℕ) :
    coeffOrZero (encodeEquation F) i j = F.coeff (exponent i j) := by
  rw [coeffOrZero, degree_eq]
  split
  · exact coeff_eq F i j ‹_›
  · next h =>
      symm
      apply MvPolynomial.notMem_support_iff.mp
      intro ha
      apply h
      have hd := MvPolynomial.le_totalDegree ha
      rw [Finsupp.sum_fintype (exponent i j) (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hd
      simpa [exponent] using hd

/-- The gcd of the two linear coefficients must divide the constant term. -/
def lineTestWord (w : List Bool) : Bool :=
  lineGcd (coeffOrZero w 1 0) (coeffOrZero w 0 1) (coeffOrZero w 0 0)

theorem lineTestWord_poly : PolyT lineTestWord := by
  unfold lineTestWord
  fun_prop

theorem lineTestWord_eq (F : Equation) : lineTestWord (encodeEquation F) = lineSearch F := by
  simp only [lineTestWord, coeffOrZero_eq, lineSearch, exponent,
    Finsupp.single_zero, add_zero]

end Box

/-- Uniform one-bit machine for the gcd test on the dense encoding. -/
theorem lineSearchTime : SingleExponential lineSearch :=
  singleExponential_of_poly Box.lineTestWord _ Box.lineTestWord_poly Box.lineTestWord_eq

end SmaleB.Paper.Decision
