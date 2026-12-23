import SmaleB.Complexity.Eval
import SmaleB.Complexity.Loop

/-!
# The timed bounded search of §11
Recover the paper size from the encoded word. For each axis, a binary
index in [0, 2 * 2^L - 1) represents the signed integer i + 1 - 2^L.
The two loops share the word and retain only a bit for the answer.
-/
set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open Groundwork
namespace Box

/-- After the unary degree header, each unit of the dense size costs two bits. -/
def inputSize (w : List Bool) : ℕ := (w.length - (degree w + 1)) / 2

theorem inputSize_eq (F : Equation) : inputSize (encodeEquation F) = denseSize F := by
  rw [inputSize, encodeEquation_length, degree_eq]
  omega

theorem inputSize_unary : Unary inputSize := by
  refine Unary.of_le (Unary.of_length (PolyT.id' (α := List Bool))) ?_ ?_
  · have := degree_poly
    unfold inputSize
    fun_prop
  · intro w
    unfold inputSize
    omega

theorem unary_pow {α : Type} [Enc α] {f : α → ℕ} (h : Unary f) (k : ℕ) :
    Unary (fun x => f x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Unary.const (α := α) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul h

def radius (k : ℕ) (w : List Bool) : ℕ := 2 ^ ((inputSize w + 2) ^ k)

theorem radius_poly (k : ℕ) : PolyT (radius k) :=
  PolyT.two_pow (unary_pow (inputSize_unary.add (Unary.const 2)) k)

def width (k : ℕ) (w : List Bool) : ℕ := 2 * radius k w - 1

theorem width_poly (k : ℕ) : PolyT (width k) := by
  have := radius_poly k
  unfold width
  fun_prop

theorem width_bound (k : ℕ) (F : Equation) :
    width k (encodeEquation F) ≤ 2 ^ ((denseSize F + 2) ^ (k+1)) := by
  rw [width, radius, inputSize_eq, ← pow_succ', pow_succ (denseSize F + 2)]
  apply le_trans (Nat.sub_le _ _)
  apply Nat.pow_le_pow_right (by decide)
  have h : 1 ≤ (denseSize F + 2)^k := Nat.one_le_pow _ _ (by omega)
  nlinarith

def cell (k : ℕ) (w : List Bool) (i j : ℕ) : Bool :=
  hit w (↑i + 1 - ↑(radius k w)) (↑j + 1 - ↑(radius k w))

private theorem adjust_poly (test : List Bool → ℤ → ℤ → Bool) (rad : List Bool → ℕ)
    (ht : PolyT (fun p : List Bool × ℤ × ℤ => test p.1 p.2.1 p.2.2))
    (hr : PolyT rad) :
    PolyT (fun p : List Bool × ℕ × ℕ =>
      test p.1 (↑p.2.1 + 1 - ↑(rad p.1)) (↑p.2.2 + 1 - ↑(rad p.1))) := by
  have h := PolyT.id' (α := List Bool × ℕ × ℕ)
  have one := PolyT.const (α := List Bool × ℕ × ℕ) (1 : ℤ)
  have hx := (h.snd.fst.natCast.addZ one).subZ (hr.comp h.fst).natCast
  have hy := (h.snd.snd.natCast.addZ one).subZ (hr.comp h.fst).natCast
  exact ht.comp (h.fst.prodMk (hx.prodMk hy))

theorem cell_poly (k : ℕ) :
    PolyT (fun p : List Bool × ℕ × ℕ => cell k p.1 p.2.1 p.2.2) := by
  exact adjust_poly hit (radius k) hit_poly (radius_poly k)

/-- Exact equality, including negative coordinates, both endpoints and zero. -/
theorem scan_eq (k : ℕ) (F : Equation) :
    ((List.range (width k (encodeEquation F))).any fun i =>
      (List.range (width k (encodeEquation F))).any fun j => cell k (encodeEquation F) i j) =
    boxSearch ((denseSize F + 2)^k) F := by
  simp only [boxSearch, coordinateList, List.any_map, Function.comp_def,
    width, cell, hit_eq, radius, inputSize_eq]

end Box

/-- A single finite-alphabet TM2 implements the entire signed box search
for each fixed exponent. The bound uses the original dense input length. -/
theorem boxSearchTime (k : ℕ) :
    SingleExponential (fun F => boxSearch ((denseSize F + 2)^k) F) := by
  simpa only [Box.scan_eq] using
    Box.squareTime (Box.width k) (Box.cell k) (Box.width_poly k)
      (Box.cell_poly k) (k+1) (Box.width_bound k)

end SmaleB.Paper.Decision
