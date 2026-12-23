import SmaleB.Decision.Encoding
import SmaleB.Decision.Search
import Mathlib.Computability.TuringMachine.Computable

/-!
# Zhang–Xuan v3, Theorem 10.1 (p. 32) and Theorem A (p. 3)

Fix the dense bit string *before* quantifying over machines. A step is
one transition of mathlib's deterministic finite-control stack machine.
Every stack alphabet is finite. The program is fixed, so every transition
executes a bounded number of elementary operations on finite alphabets.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision

/-- One machine for all equations. The time bound uses the exact s(F) of (1.1).
The output is a single bit in a halting configuration, even off the promise. -/
def RunsIn (answer : Equation → Bool) (time : ℕ → ℕ) : Prop :=
  ∃ M : Turing.TM2ComputableAux Bool Bool, (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ F : Equation, Nonempty (Turing.TM2OutputsInTime M.tm
      ((encodeEquation F).map M.inputAlphabet.symm)
      (some [M.outputAlphabet.symm (answer F)]) (time (denseSize F)))

def SingleExponential (answer : Equation → Bool) : Prop :=
  ∃ k : ℕ, RunsIn answer (fun s => 2 ^ ((s + 2) ^ k))

/-- Theorem 10.1. All inputs must halt in time and every Yes must be sound.
Only completeness is restricted to absolutely irreducible genus zero and one. -/
def PaperTheorem10_1 : Prop :=
  ∃ test : Equation → Bool, SingleExponential test ∧ LowGenusCorrect test

/-- Theorem A. The constants and machine are fixed before the polynomial.
A natural exponent suffices since the exponent is existential and s ≥ 1. -/
def PaperTheoremA : Prop :=
  ∃ answer : Equation → Bool, (∀ F, answer F = true ↔ HasIntegralZero F) ∧
    ∃ c K : ℕ, 0 < c ∧ 0 < K ∧ RunsIn answer (fun s => K * 2 ^ (s ^ c))

theorem RunsIn.mono {answer : Equation → Bool} {t u : ℕ → ℕ}
    (h : RunsIn answer t) (hle : ∀ s, t s ≤ u s) : RunsIn answer u := by
  obtain ⟨M, hfin, hr⟩ := h
  refine ⟨M, hfin, fun F => ?_⟩
  obtain ⟨run⟩ := hr F
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans (hle _)⟩⟩

/-- Convert the single exponential convention of §10 to the literal bound
in Theorem A. The constant factor handles both small input sizes. -/
theorem SingleExponential.decisionTime {answer : Equation → Bool}
    (h : SingleExponential answer) :
    ∃ c K : ℕ, 0 < c ∧ 0 < K ∧ RunsIn answer (fun s => K * 2 ^ (s ^ c)) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨2 * k + 1, 2 ^ (3 ^ k), by omega, by positivity, hk.mono ?_⟩
  intro s
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases hs : s ≤ 1
  · exact (Nat.pow_le_pow_left (by omega : s + 2 ≤ 3) k).trans (Nat.le_add_right ..)
  · have hs' : s + 2 ≤ s ^ 2 := by nlinarith
    apply le_trans (Nat.pow_le_pow_left hs' k)
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.le_succ (2 * k))).trans (Nat.le_add_left ..)

end SmaleB.Paper.Decision
