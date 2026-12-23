import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Int.Interval

/-!
# Zhang–Xuan v3, §10.1, (10.1). Restricting denominator values

Evaluate the Sylvester matrix on the row of all binary monomials of
degree `2n - 1`. Multiplication by its adjugate gives the two extreme
monomials times the resultant. Coprimality removes those powers.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open Polynomial Matrix

/-- Primitive parameters remove the two powers in (10.1). -/
theorem dvd_of_dvd_parameter_powers {u v R c : ℤ} {m : ℕ} (h : IsCoprime u v)
    (hu : c ∣ R * u ^ m) (hv : c ∣ R * v ^ m) : c ∣ R := by
  obtain ⟨x, y, hxy⟩ := h.pow (m := m) (n := m)
  have hR : R = x * (R * u ^ m) + y * (R * v ^ m) := by
    calc
      R = R * (x * u ^ m + y * v ^ m) := by rw [hxy, mul_one]
      _ = _ := by ring
  exact hR.symm ▸ dvd_add (hu.mul_left x) (hv.mul_left y)

/-- The signed, nonzero values tried for the denominator at a given resultant. -/
def denominatorCandidates (R : ℤ) : Finset ℤ :=
  (Finset.Icc (-(R.natAbs : ℤ)) (R.natAbs : ℤ)).erase 0

theorem card_denominatorCandidates (R : ℤ) :
    (denominatorCandidates R).card = 2 * R.natAbs := by
  unfold denominatorCandidates
  rw [Finset.card_erase_of_mem (by rw [Finset.mem_Icc]; omega), Int.card_Icc]
  omega

theorem mem_denominatorCandidates {R c : ℤ} (hR : R ≠ 0) (h : c ∣ R) :
    c ∈ denominatorCandidates R := by
  have hle := Int.natAbs_le_of_dvd_ne_zero h hR
  rw [denominatorCandidates, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨ne_zero_of_dvd_ne_zero hR h, by omega⟩

/-- Evaluate a binary form of degree `n` at `(u,v)` using coefficients
`0,…,n` of its chart `v = 1`. This retains possible zeros at infinity. -/
def binaryValue (p : ℤ[X]) (n : ℕ) (u v : ℤ) : ℤ :=
  ∑ i : Fin (n + 1), p.coeff i * u ^ (i : ℕ) * v ^ (n - i.val)

private lemma shiftedColumn {n : ℕ} (p : ℤ[X]) (u v : ℤ) (j : Fin n) :
    (∑ i : Fin (n + n), (u ^ i.val * v ^ (n + n - 1 - i.val)) *
      (if i.val ∈ Set.Icc j.val (j.val + n) then p.coeff (i.val - j.val) else 0)) =
      binaryValue p n u v * (u ^ j.val * v ^ (n - 1 - j.val)) := by
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, binaryValue, Finset.sum_mul]
  symm
  refine Finset.sum_bij (fun t _ => (⟨t.val + j.val, by omega⟩ : Fin (n+n))) ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
    omega
  · intro a _ b _ h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  · intro i hi
    simp only [Finset.mem_filter, Set.mem_Icc] at hi
    exact ⟨⟨i.val - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro t _
    dsimp
    rw [Nat.add_sub_cancel, show n + n - 1 - (t.val + j.val) =
      (n - t.val) + (n - 1 - j.val) by omega, pow_add, pow_add]
    ring

/-- The adjugate gives divisibility of every degree-`2n-1` monomial times
the homogeneous resultant by any common divisor of the two values. -/
theorem dvd_resultant_monomial {n : ℕ} {p q : ℤ[X]} {u v c : ℤ}
    (hp : c ∣ binaryValue p n u v) (hq : c ∣ binaryValue q n u v)
    (i : Fin (n + n)) :
    c ∣ resultant p q n n * (u ^ i.val * v ^ (n + n - 1 - i.val)) := by
  let W (j : Fin (n + n)) := u ^ j.val * v ^ (n + n - 1 - j.val)
  let M := sylvester p q n n
  have hd (j : Fin (n + n)) : c ∣ (W ᵥ* M) j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [vecMul, dotProduct, W, M, sylvester, of_apply, Fin.addCases_left, shiftedColumn]
      exact hq.mul_right _
    | right j =>
      simp only [vecMul, dotProduct, W, M, sylvester, of_apply, Fin.addCases_right, shiftedColumn]
      exact hp.mul_right _
  have h : c ∣ ((W ᵥ* M) ᵥ* M.adjugate) i := by
    change c ∣ ∑ j, (W ᵥ* M) j * M.adjugate j i
    exact Finset.dvd_sum fun j _ => (hd j).mul_right _
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one] at h
  exact h

/-- Equation (10.1) for the two forms `A + kB` and `C`. At any primitive
parameter giving integral coordinates, the denominator divides their resultant. -/
theorem denominator_dvd_resultant {n : ℕ} (hn : 0 < n) {u v : ℤ} (huv : IsCoprime u v)
    {a b c : ℤ[X]} (ha : binaryValue c n u v ∣ binaryValue a n u v)
    (hb : binaryValue c n u v ∣ binaryValue b n u v) (k : ℤ) :
    binaryValue c n u v ∣ resultant (a + C k * b) c n n := by
  have he : binaryValue (a + C k * b) n u v =
      binaryValue a n u v + k * binaryValue b n u v := by
    simp only [binaryValue, coeff_add, coeff_C_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hd := dvd_resultant_monomial (p := a + C k * b) (q := c) (n := n) (u := u) (v := v)
    (by rw [he]; exact dvd_add ha (hb.mul_left k)) (dvd_refl (binaryValue c n u v))
  apply dvd_of_dvd_parameter_powers (m := n + n - 1) huv
  · simpa using hd ⟨n + n - 1, by omega⟩
  · simpa using hd ⟨0, by omega⟩

/-- The enumeration of at most `2|R|` values contains the true denominator
whenever the chosen `k` gives a nonzero resultant. -/
theorem denominator_mem_of_resultant_ne_zero {n : ℕ} (hn : 0 < n)
    {u v : ℤ} (huv : IsCoprime u v) {a b c : ℤ[X]}
    (ha : binaryValue c n u v ∣ binaryValue a n u v)
    (hb : binaryValue c n u v ∣ binaryValue b n u v) {k : ℤ}
    (hR : resultant (a + C k * b) c n n ≠ 0) :
    binaryValue c n u v ∈ denominatorCandidates (resultant (a + C k * b) c n n) :=
  mem_denominatorCandidates hR (denominator_dvd_resultant hn huv ha hb k)

end SmaleB.Paper.Decision
