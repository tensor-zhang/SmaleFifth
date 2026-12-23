import SmaleB.Decision.Statement
import SmaleB.Complexity.Vendor.PaddedDescent.Host
import SmaleB.Complexity.Vendor.ToTuring.Poly.IsPoly

/-! Compile stepped algorithms to the exact one-bit TM2 specification. -/
set_option autoImplicit false
open Groundwork
namespace SmaleB.Paper.Decision

private theorem stepped_bound (s len T S k q : ℕ) (hl : len ≤ 3*s)
    (ht : T ≤ 2^((s+2)^k)) (hs : S ≤ 2^((s+2)^k)) :
    q * (T+1) * (len+S+1)^q ≤ 2^((s+2)^(k+1+(5*q+2))) := by
  let b := (s+2)^(k+1)
  have hb : s+2 ≤ b := Nat.le_self_pow (by omega) _
  have hk : (s+2)^k ≤ b := Nat.pow_le_pow_right (by omega) (by omega)
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hv : b < 2^b := Nat.lt_two_pow_self
  have ht' : T+1 ≤ 2^(1+b) := by rw [pow_add, pow_one]; omega
  have hs' : len+S+1 ≤ 2^(3+b) := by rw [pow_add]; norm_num; omega
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.lt_two_pow_self (n := q)).le ht')
    (Nat.pow_le_pow_left hs' q))
  rw [← pow_add, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [pow_add (s+2) (k+1)]
  have hc : 5*q+2 ≤ (s+2)^(5*q+2) :=
    (Nat.lt_two_pow_self (n := 5*q+2)).le.trans (Nat.pow_le_pow_left (by omega) _)
  apply le_trans _ (Nat.mul_le_mul_left b hc)
  nlinarith [Nat.mul_le_mul_right q (show 1 ≤ b by omega)]

/-- One fixed algorithm on the paper encoding. Only its high-level step count and
state size need exponential bounds. The compiler charges for each step. -/
theorem singleExponential_of_stepped (M : Stepped (List Bool) Bool) [IsPolyT M]
    (answer : Equation → Bool) (k : ℕ)
    (h : ∀ F, ∃ T S : ℕ, T ≤ 2 ^ ((denseSize F + 2) ^ k) ∧
      S ≤ 2 ^ ((denseSize F + 2) ^ k) ∧ M.Runs (encodeEquation F) T S (answer F)) :
    SingleExponential answer := by
  obtain ⟨N,q,hf,hN⟩ := PaddedDescent.exists_tm' M
  refine ⟨k+1+(5*q+2),N,hf,?_⟩
  intro F
  obtain ⟨T,S,hT,hS,hM⟩ := h F
  obtain ⟨run⟩ := hN _ _ _ _ hM
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans
    (stepped_bound _ _ _ _ _ q (encodeEquation_length_bounds F).2 hT hS)⟩⟩

end SmaleB.Paper.Decision
