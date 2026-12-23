import SmaleB.Decision.TimeModel

/-!
# Reading one dense input with a finite-state transducer

A machine consuming one bit per transition suffices for any finite-state
fold with a one-bit answer. Specializations below concern the elementary
initial checks. They do not decide existence of an integral point.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open Turing

namespace BitReader

variable {S : Type} [Fintype S] (start : S) (feed : S → Bool → S) (out : S → Bool)

/-- A single stack is used first as the input and then as the output.
A successful pop updates the accumulator and loops. An empty pop emits
one bit, restores the initial state and halts. -/
def machine : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Bool
  Λ := Unit
  main := ()
  σ := S × Bool
  initialState := (start, false)
  m _ := .pop () (fun q b => match b with
      | none => (q.1, false)
      | some bit => (feed q.1 bit, true)) <|
    .branch Prod.snd
      (.load (fun q => (q.1, false)) (.goto (fun _ => ())))
      (.push () (fun q => out q.1) (.load (fun _ => (start, false)) .halt))

private def running (s : S) (w : List Bool) : (machine start feed out).Cfg :=
  ⟨some (), (s, false), fun _ => w⟩

/-- Exactly one step per bit and a final step to detect the empty stack. -/
theorem run (w : List Bool) (s : S) :
    let M := machine start feed out
    (fun x : Option M.Cfg => x.bind M.step)^[w.length + 1] (some (running start feed out s w)) =
      some (haltList M [out (w.foldl feed s)]) := by
  induction w generalizing s with
  | nil => rfl
  | cons b bs ih =>
    dsimp only
    rw [List.length_cons, List.foldl_cons, Function.iterate_succ_apply]
    exact ih (feed s b)

def bitMachine : TM2ComputableAux Bool Bool where
  tm := machine start feed out
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

theorem runsIn :
    RunsIn (fun F => out ((encodeEquation F).foldl feed start)) (fun s => 3 * s + 1) := by
  refine ⟨bitMachine start feed out, fun _ => inferInstanceAs (Finite Bool), fun F => ?_⟩
  refine ⟨⟨⟨(encodeEquation F).length + 1, ?_⟩,
    Nat.add_le_add_right (encodeEquation_length_bounds F).2 1⟩⟩
  have hi : (encodeEquation F).map (bitMachine start feed out).inputAlphabet.symm =
      encodeEquation F := by
    change (encodeEquation F).map id = _
    exact List.map_id _
  rw [hi]
  exact run start feed out (encodeEquation F) start

end BitReader

section Degree

/-- A unary degree prefix of 0, 10, or 11… distinguishes the three
cases. The accumulated decision is preserved while the tail is consumed. -/
private def degreeFeed (a b c : Bool) : Option (Option Bool) → Bool → Option (Option Bool)
  | none, false => some (some a)
  | none, true => some none
  | some none, bit => some (some (if bit then c else b))
  | some (some x), _ => some (some x)

private theorem degreeTail (a b c x : Bool) (w : List Bool) :
    w.foldl (degreeFeed a b c) (some (some x)) = some (some x) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- One scan can implement any bit-valued test of the three degree classes. -/
theorem degreeTest_runsIn (a b c : Bool) :
    RunsIn (fun F => if F.totalDegree = 0 then a else if F.totalDegree = 1 then b else c)
      (fun s => 3 * s + 1) := by
  let read := fun x : Option (Option Bool) => (x.join).getD false
  have he : (fun F => if F.totalDegree = 0 then a else if F.totalDegree = 1 then b else c) =
      (fun F => read ((encodeEquation F).foldl (degreeFeed a b c) none)) := by
    funext F
    rw [encodeEquation_eq, encodeDense]
    generalize (List.range _).flatMap _ = tail
    change _ = read (((List.replicate F.totalDegree true ++ [false]) ++ tail).foldl _ _)
    cases F.totalDegree with
    | zero => exact congrArg read (degreeTail a b c a tail).symm
    | succ d =>
      cases d with
      | zero => exact congrArg read (degreeTail a b c b tail).symm
      | succ d => exact congrArg read (degreeTail a b c c ((List.replicate d true ++ [false]) ++ tail)).symm
  rw [he]
  exact BitReader.runsIn _ _ _

/-- Algorithm 1, line 2, after excluding the zero polynomial. -/
theorem constantTest_runsIn :
    RunsIn (fun F => decide (F.totalDegree = 0)) (fun s => 3 * s + 1) := by
  simpa using degreeTest_runsIn true false false

/-- The branch condition for the gcd test in §10. -/
theorem lineTest_runsIn :
    RunsIn (fun F => decide (F.totalDegree ≤ 1)) (fun s => 3 * s + 1) := by
  have he : (fun F : Equation => decide (F.totalDegree ≤ 1)) =
      (fun F => if F.totalDegree = 0 then true else if F.totalDegree = 1 then true else false) := by
    funext F
    split_ifs <;> simp_all
    omega
  rw [he]
  exact degreeTest_runsIn true true false

end Degree

section Zero

/-- Zero has degree zero with one zero coefficient. -/
theorem encodeEquation_zero : encodeEquation 0 = [false, false, false] := by
  rw [encodeEquation_eq, encodeDense, MvPolynomial.totalDegree_zero]
  simp only [AddMonoidAlgebra.coeff_zero]
  rfl

private def zeroFeed (x : Fin 5) (b : Bool) : Fin 5 :=
  if b || x == 4 then 4 else x - 1

private theorem failTail (w : List Bool) : w.foldl zeroFeed 4 = 4 := by
  induction w with
  | nil => rfl
  | cons b _ ih => cases b <;> exact ih

private theorem zeroFeed_iff (w : List Bool) :
    w.foldl zeroFeed 3 = 0 ↔ w = [false, false, false] := by
  rcases w with _ | ⟨b, w⟩
  · decide
  cases b
  case true =>
    change w.foldl zeroFeed 4 = 0 ↔ _
    rw [failTail]
    simp
  rcases w with _ | ⟨b, w⟩
  · decide
  cases b
  case true =>
    change w.foldl zeroFeed 4 = 0 ↔ _
    rw [failTail]
    simp
  rcases w with _ | ⟨b, w⟩
  · decide
  cases b
  case true =>
    change w.foldl zeroFeed 4 = 0 ↔ _
    rw [failTail]
    simp
  rcases w with _ | ⟨b, w⟩
  · decide
  cases b <;> change w.foldl zeroFeed 4 = 0 ↔ _ <;> rw [failTail] <;> simp

/-- Algorithm 1, line 1. The TM2 test uses a five-state accumulator and
terminates within 3s+1 transitions for every equation. -/
theorem zeroTest_runsIn :
    RunsIn (fun F => decide (F = 0)) (fun s => 3 * s + 1) := by
  have he : (fun F : Equation => decide (F = 0)) =
      (fun F => decide ((encodeEquation F).foldl zeroFeed 3 = 0)) := by
    funext F
    simp only [zeroFeed_iff, ← encodeEquation_zero, encodeEquation_injective.eq_iff]
  rw [he]
  exact BitReader.runsIn 3 zeroFeed (fun x => decide (x = 0))

end Zero

end SmaleB.Paper.Decision
