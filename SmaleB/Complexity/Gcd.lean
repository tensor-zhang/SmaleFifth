import SmaleB.Complexity.Bridge
import SmaleB.Decision.Line

/-!
# Binary Euclidean algorithm and the linear Diophantine test

A pair of Euclidean reductions halves the first operand. Folding over its
bits therefore suffices even if the other operand starts much larger.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision
open Groundwork

private def euclidPair (p : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  let r := p.2 % p.1
  if r = 0 then (0, p.1) else (p.1 % r, r)

private theorem euclidPair_gcd (a b : ℕ) (bit : Bool) :
    Nat.gcd (euclidPair (a,b) bit).1 (euclidPair (a,b) bit).2 = Nat.gcd a b := by
  rw [Nat.gcd_rec a b]
  simp only [euclidPair]
  split
  · next h => rw [h]
  · exact (Nat.gcd_rec (b % a) a).symm

private theorem euclidPair_halves (a b : ℕ) (bit : Bool) :
    2 * (euclidPair (a,b) bit).1 ≤ a := by
  simp only [euclidPair]
  split
  · simp
  · next h =>
    let r := b % a
    change 2 * (a % r) ≤ a
    have hr : 0 < r := Nat.pos_of_ne_zero h
    by_cases ha : a < r
    · by_cases hz : a = 0
      · simp [hz]
      · exact False.elim (Nat.not_lt_of_ge (Nat.mod_lt b (Nat.pos_of_ne_zero hz)).le ha)
    · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt ha)]
      have := Nat.mod_le (a - r) r
      have := Nat.mod_lt (a - r) hr
      omega

private theorem euclidPair_len (s : ℕ × ℕ) (bit : Bool) :
    len (euclidPair s bit) ≤ len s := by
  rcases s with ⟨a,b⟩
  simp only [euclidPair]
  split
  · rw [len_pair, len_pair]
    have := len_nat_mono (Nat.zero_le b)
    omega
  · rw [len_pair, len_pair]
    have := len_nat_mono (Nat.mod_le a (b % a))
    have := len_nat_mono (Nat.mod_le b a)
    omega

private theorem euclidFold (xs : List Bool) (a b : ℕ) (h : a < 2 ^ xs.length) :
    (xs.foldl euclidPair (a,b)).2 = Nat.gcd a b := by
  induction xs generalizing a b with
  | nil =>
    have ha : a = 0 := by simpa using h
    simp [ha]
  | cons bit xs ih =>
    rw [List.length_cons, pow_succ] at h
    rw [List.foldl_cons, ← euclidPair_gcd a b bit]
    exact ih (euclidPair (a,b) bit).1 (euclidPair (a,b) bit).2 (by
      have := euclidPair_halves a b bit
      omega)

variable {α : Type} [Enc α]

/-- Polynomial time in the binary input sizes, including zero operands. -/
@[fun_prop] theorem gcd_poly {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => Nat.gcd (f x) (g x)) := by
  have h := PolyT.foldl_add (l := fun x => (f x).bits) (a := fun x => (f x, g x))
    (g := fun _ => euclidPair) (by fun_prop) (by fun_prop)
    (by unfold euclidPair; fun_prop)
    ⟨fun _ => 0, PB.const 0, fun _ s bit _ => euclidPair_len s bit⟩
  exact h.snd.congr fun x => euclidFold _ _ _ (by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self _)

/-- Signed linear solvability via divisibility by the gcd of absolute values.
The convention n % 0 = n gives the correct result for two zero coefficients. -/
@[fun_prop] theorem lineGcd_poly {a b c : α → ℤ} (ha : PolyT a) (hb : PolyT b)
    (hc : PolyT c) : PolyT (fun x => lineGcd (a x) (b x) (c x)) := by
  have h : PolyT (fun x => decide ((c x).natAbs % Nat.gcd (a x).natAbs (b x).natAbs = 0)) := by
    fun_prop
  refine h.congr fun x => ?_
  simp only [lineGcd, Int.natCast_dvd, Nat.dvd_iff_mod_eq_zero, Int.gcd]

end SmaleB.Paper.Decision
