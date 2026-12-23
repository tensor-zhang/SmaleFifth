import SmaleB.Decision.Statement

/-!
# Quantifiers and time bounds for Zhang–Xuan, §§10–11

The machine, its two bit alphabets and the constants are fixed before
quantifying over inputs. The equivalent direct formulations below do
not quantify over an answer function. They also make explicit what must
hold when the input is outside the promise of Theorem 10.1.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open Turing

/-- The machine has to reach a halting configuration with precisely one bit. -/
def OutputsBit (M : TM2ComputableAux Bool Bool) (F : Equation) (b : Bool) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm ((encodeEquation F).map M.inputAlphabet.symm)
    (some [M.outputAlphabet.symm b]) t)

theorem OutputsBit.mono {M : TM2ComputableAux Bool Bool} {F : Equation} {b : Bool}
    {t u : ℕ} (h : OutputsBit M F b t) (htu : t ≤ u) : OutputsBit M F b u := by
  obtain ⟨run⟩ := h
  exact ⟨⟨run.toEvalsTo, run.steps_le_m.trans htu⟩⟩

private theorem final_eq_of_le {α : Type} {f : α → Option α} {a b b' : α}
    {s t : ℕ} (hs : (fun x : Option α => x.bind f)^[s] (some a) = some b)
    (ht : (fun x : Option α => x.bind f)^[t] (some a) = some b')
    (hsb : f b = none) (h : s ≤ t) : b = b' := by
  let step := fun x : Option α => x.bind f
  change step^[s] (some a) = some b at hs
  change step^[t] (some a) = some b' at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, hs] at ht
  cases k with
  | zero => exact Option.some.inj ht
  | succ k =>
    rw [Function.iterate_succ_apply, show step (some b) = none from hsb,
      Function.iterate_fixed (show step none = none from rfl)] at ht
    contradiction

/-- The bit in a successful run is uniquely determined by the input and
machine, irrespective of the time bound furnished for that run. -/
theorem OutputsBit.unique {M : TM2ComputableAux Bool Bool} {F : Equation}
    {b b' : Bool} {t u : ℕ} (h : OutputsBit M F b t) (h' : OutputsBit M F b' u) :
    b = b' := by
  obtain ⟨r⟩ := h
  obtain ⟨r'⟩ := h'
  have heq : haltList M.tm [M.outputAlphabet.symm b] = haltList M.tm [M.outputAlphabet.symm b'] := by
    rcases le_total r.steps r'.steps with hr | hr
    · exact final_eq_of_le (f := M.tm.step) r.evals_in_steps r'.evals_in_steps rfl hr
    · exact (final_eq_of_le (f := M.tm.step) r'.evals_in_steps r.evals_in_steps rfl hr).symm
  have hstk := congrArg (fun x : M.tm.Cfg => x.stk M.tm.k₁) heq
  simpa [haltList] using hstk

/-- An explicit single-machine formulation of Theorem 10.1. -/
def MachineTheorem10_1 : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (k : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    ∀ F : Equation, ∃ b : Bool,
      OutputsBit M F b (2 ^ ((denseSize F + 2) ^ k)) ∧
      (b = true → HasIntegralZero F) ∧
      (AbsolutelyIrreducible F → GenusZeroOrOne F → HasIntegralZero F → b = true)

/-- An explicit single-machine formulation of Theorem A. -/
def MachineTheoremA : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c K : ℕ), (∀ i, Finite (M.tm.Γ i)) ∧
    0 < c ∧ 0 < K ∧ ∀ F : Equation, ∃ b : Bool,
      OutputsBit M F b (K * 2 ^ (denseSize F ^ c)) ∧ (b = true ↔ HasIntegralZero F)

theorem paperTheorem10_1_iff_machine : PaperTheorem10_1 ↔ MachineTheorem10_1 := by
  constructor
  · rintro ⟨a, ⟨k, M, hfin, run⟩, correct⟩
    exact ⟨M, k, hfin, fun F => ⟨a F, run F, correct.sound F, correct.complete F⟩⟩
  · rintro ⟨M, k, hfin, run⟩
    choose a ha using run
    exact ⟨a, ⟨k, M, hfin, fun F => (ha F).1⟩, fun F => (ha F).2.1, fun F => (ha F).2.2⟩

theorem paperTheoremA_iff_machine : PaperTheoremA ↔ MachineTheoremA := by
  constructor
  · rintro ⟨a, correct, c, K, hc, hK, M, hfin, run⟩
    exact ⟨M, c, K, hfin, hc, hK, fun F => ⟨a F, run F, correct F⟩⟩
  · rintro ⟨M, c, K, hfin, hc, hK, run⟩
    choose a ha using run
    exact ⟨a, fun F => (ha F).2, c, K, hc, hK, M, hfin, fun F => (ha F).1⟩

/-- The O-constant in Theorem A is absorbed by a larger uniform exponent.
This arithmetic inequality works even at s = 0 and s = 1. -/
theorem absorbDecisionTime (s c K : ℕ) :
    K * 2 ^ (s ^ c) ≤ 2 ^ ((s + 2) ^ (c + K)) := by
  calc
    _ ≤ 2 ^ K * 2 ^ (s ^ c) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (K + s ^ c) := (pow_add ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [pow_add]
      have h : K + 1 ≤ (s + 2) ^ K :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega : 2 ≤ s + 2) K)
      have hs : s ^ c ≤ (s + 2) ^ c := Nat.pow_le_pow_left (by omega) c
      have hp : 0 < (s + 2) ^ c := by positivity
      apply le_trans _ (Nat.mul_le_mul_left _ h)
      nlinarith

theorem singleExponential_iff_decisionTime (a : Equation → Bool) :
    SingleExponential a ↔ ∃ c K : ℕ, 0 < c ∧ 0 < K ∧
      RunsIn a (fun s => K * 2 ^ (s ^ c)) := by
  refine ⟨SingleExponential.decisionTime, ?_⟩
  rintro ⟨c, K, _, _, run⟩
  exact ⟨c + K, run.mono fun s => absorbDecisionTime s c K⟩

/-- Changing only the size parameter to the bit string length leaves the
class unchanged. Both directions keep the exact same machine and input. -/
theorem singleExponential_iff_wordLength (a : Equation → Bool) :
    SingleExponential a ↔ ∃ (M : TM2ComputableAux Bool Bool) (k : ℕ),
      (∀ i, Finite (M.tm.Γ i)) ∧
      ∀ F : Equation, OutputsBit M F (a F) (2 ^ (((encodeEquation F).length + 2) ^ k)) := by
  constructor
  · rintro ⟨k, M, hfin, run⟩
    refine ⟨M, k, hfin, fun F => OutputsBit.mono (t := 2 ^ ((denseSize F + 2) ^ k)) (run F) ?_⟩
    exact Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (encodeEquation_length_bounds F).1 2) k)
  · rintro ⟨M, k, hfin, run⟩
    refine ⟨2 * k, M, hfin, fun F => (run F).mono ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [(encodeEquation_length_bounds F).2]) _

/-- Allow arbitrary positive real constants as in the paper, rounding
the resulting real bound down to a number of machine transitions. -/
def RealBoundTheoremA : Prop :=
  ∃ (M : TM2ComputableAux Bool Bool) (c K : ℝ), (∀ i, Finite (M.tm.Γ i)) ∧
    0 < c ∧ 0 < K ∧ ∀ F : Equation, ∃ b : Bool,
      OutputsBit M F b ⌊K * (2 : ℝ) ^ ((denseSize F : ℝ) ^ c)⌋₊ ∧ (b = true ↔ HasIntegralZero F)

theorem paperTheoremA_iff_realBound : PaperTheoremA ↔ RealBoundTheoremA := by
  rw [paperTheoremA_iff_machine]
  constructor
  · rintro ⟨M, c, K, hfin, hc, hK, run⟩
    refine ⟨M, c, K, hfin, by positivity, by positivity, fun F => ?_⟩
    obtain ⟨b, hb, he⟩ := run F
    refine ⟨b, hb.mono (Nat.le_floor ?_), he⟩
    rw [Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast]
    exact_mod_cast le_rfl
  · rintro ⟨M, c, K, hfin, hc, hK, run⟩
    refine ⟨M, ⌈c⌉₊, ⌈K⌉₊, hfin, Nat.ceil_pos.mpr hc, Nat.ceil_pos.mpr hK, fun F => ?_⟩
    obtain ⟨b, hb, he⟩ := run F
    refine ⟨b, hb.mono ?_, he⟩
    have hs : 1 ≤ (denseSize F : ℝ) := by
      have h : 1 ≤ denseSize F := by have := (Elimination.denseBounds F).1; omega
      exact_mod_cast h
    have h₁ := Real.rpow_le_rpow_of_exponent_le hs (Nat.le_ceil c)
    rw [Real.rpow_natCast, ← Nat.cast_pow] at h₁
    have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h₁
    rw [Real.rpow_natCast] at h₂
    have h₃ := mul_le_mul (Nat.le_ceil K) h₂ (by positivity) (by positivity)
    have h₄ := (Nat.floor_le (by positivity)).trans h₃
    exact_mod_cast h₄

end SmaleB.Paper.Decision
