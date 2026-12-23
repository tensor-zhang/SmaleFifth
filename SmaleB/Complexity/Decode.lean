import SmaleB.Decision.Statement
import SmaleB.Complexity.Vendor.ToTuring.Poly.IsPoly

/-!
# Polynomial-time reading of the dense signed triangular input

The degree is a unary prefix. In a coefficient frame each pair is a data bit
and a continuation flag. The first data bit is the sign. A false flag ends
the field, so the reader never needs to guess a coefficient width.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision.Box

open Groundwork

def degree (w : List Bool) : ℕ :=
  (w.foldr (fun b l => bif b then () :: l else []) ([] : List Unit)).length

theorem degree_poly : PolyT degree := by
  unfold degree
  apply PolyT.length
  refine PolyT.foldr_add (g := fun _ (b : Bool) (l : List Unit) => bif b then () :: l else [])
    PolyT.id' (PolyT.const []) (by fun_prop) ⟨fun _ => 4, PB.const 4, ?_⟩
  rintro x l (_|_) _
  · simp only [Bool.cond_false, len_nil]; omega
  · simp only [Bool.cond_true, len_cons, len_unit]; omega

theorem degree_le (w : List Bool) : degree w ≤ w.length := by
  unfold degree
  induction w with
  | nil => exact le_rfl
  | cons b w ih => cases b <;> simp only [List.foldr_cons, Bool.cond_true, Bool.cond_false, List.length_cons, List.length_nil] <;> omega

private theorem degree_dense (d : ℕ) (a : ℕ → ℕ → ℤ) : degree (encodeDense d a) = d := by
  unfold encodeDense
  change degree ((List.replicate d true ++ [false]) ++ _) = d
  rw [List.append_assoc, List.singleton_append]
  generalize List.flatMap _ _ = r
  unfold degree
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, List.cons_append, List.foldr_cons, Bool.cond_true, List.length_cons, ih]

theorem degree_eq (F : Equation) : degree (encodeEquation F) = F.totalDegree := by
  rw [encodeEquation_eq, degree_dense]

/-- Completed fields are kept last-first, the current field in stream order.
The pending bit awaits its continuation flag. -/
private abbrev Reader := List (List Bool) × List Bool × Option Bool

private def readBit (s : Reader) (b : Bool) : Reader :=
  s.2.2.elim (s.1, s.2.1, some b) fun u =>
    bif b then (s.1, s.2.1 ++ [u], none)
    else ((s.2.1 ++ [u]) :: s.1, [], none)

private def fields (w : List Bool) := (w.foldl readBit ([], [], none)).1.reverse

private theorem fields_poly : PolyT fields := by
  unfold fields
  apply PolyT.reverse
  apply PolyT.fst
  refine PolyT.foldl_add (g := fun _ => readBit) PolyT.id' (PolyT.const _)
    (by unfold readBit; fun_prop) ⟨fun _ => 5, PB.const _, ?_⟩
  rintro x ⟨v,r, (_|u)⟩ b _
  · simp only [readBit, Option.elim_none, len_pair, len_some, len_bool, len_none]; omega
  · cases b <;> simp only [readBit, Option.elim_some, Bool.cond_false, Bool.cond_true, len_pair,
      len_cons, len_some, len_bool, len_none, len_nil, len_bools, List.length_append,
      List.length_cons, List.length_nil] <;> omega

private def readInt (l : List Bool) : ℤ :=
  PolyT.mkZ (l.head?.getD false) (l.tail.foldr Nat.bit 0)

private theorem readInt_poly : PolyT readInt := by
  unfold readInt
  exact PolyT.mkZ' (by fun_prop) (PolyT.ofBits (by fun_prop))

private def word (z : ℤ) : List Bool :=
  decide (z < 0) :: List.ofFn fun i : Fin (Nat.clog 2 (1 + z.natAbs)) =>
    z.natAbs.testBit i.val

private theorem digits_eq (w i : ℕ) (hi : i < 2^w) :
    (List.ofFn fun j : Fin w => i.testBit j.val).foldr Nat.bit 0 = i := by
  induction w generalizing i with
  | zero => simp at hi; simp [hi]
  | succ w ih =>
    have h : i.div2 < 2^w := by rw [Nat.div2_val]; rw [pow_succ] at hi; omega
    conv_lhs => rw [← Nat.bit_bodd_div2 i]
    simp only [List.ofFn_succ, Fin.val_zero, Nat.testBit_bit_zero, Fin.val_succ,
      Nat.testBit_bit_succ, List.foldr_cons, ih _ h]
    exact Nat.bit_bodd_div2 i

private theorem readInt_word (z : ℤ) : readInt (word z) = z := by
  have hz : z.natAbs < 2 ^ Nat.clog 2 (1 + z.natAbs) := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (1 + z.natAbs)
    omega
  simp only [word, readInt, List.tail_cons, digits_eq _ _ hz, List.head?_cons,
    Option.getD_some, PolyT.mkZ]
  by_cases h : z < 0 <;> simp only [h, decide_true, decide_false, Bool.cond_true,
    Bool.cond_false] <;> omega

private theorem frame_step (bs : List Bool) (b : Bool) (r : List Bool) (v : List (List Bool)) :
    (bs.flatMap (fun x => [true,x]) ++ [false]).foldl readBit (v,r,some b)
      = ((r ++ b :: bs) :: v, [], none) := by
  induction bs generalizing b r with
  | nil => rfl
  | cons x xs ih =>
    change (xs.flatMap (fun z => [true,z]) ++ [false]).foldl readBit
      (v, r ++ [b], some x) = _
    rw [ih, List.append_assoc, List.singleton_append]

private theorem field_step (a : ℤ) (v : List (List Bool)) :
    (encodeCoefficient a).foldl readBit (v,[],none) = (word a :: v,[],none) := by
  let x := List.ofFn fun i : Fin (Nat.clog 2 (1 + a.natAbs)) => a.natAbs.testBit i.val
  have he : encodeCoefficient a =
      decide (a < 0) :: (x.flatMap (fun b => [true,b]) ++ [false]) := by
    unfold encodeCoefficient
    congr 1
    conv_lhs => arg 1; change x
    generalize x = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      change true :: i :: _ = true :: i :: (l.flatMap (fun b => [true,b]) ++ [false])
      exact congrArg (fun t => true :: i :: t) ih
  rw [he, List.foldl_cons]
  exact frame_step x (decide (a < 0)) [] v

private theorem field_steps (xs : List ℤ) (v : List (List Bool)) :
    (xs.flatMap encodeCoefficient).foldl readBit (v,[],none) =
      ((xs.map word).reverse ++ v, [], none) := by
  induction xs generalizing v with
  | nil => rfl
  | cons z xs ih =>
    rw [List.flatMap_cons, List.foldl_append, field_step, ih, List.map_cons,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private def readFields (w : List Bool) := (fields w).map readInt

private theorem readFields_poly : PolyT readFields :=
  PolyT.map (f := fun _ => readInt) (readInt_poly.comp PolyT.id'.snd) fields_poly

private theorem fields_eq (xs : List ℤ) : readFields (xs.flatMap encodeCoefficient) = xs := by
  simp [readFields, fields, field_steps, List.map_map, Function.comp_def, readInt_word]

private def row (d : ℕ) (a : ℕ → ℕ → ℤ) (i : ℕ) : List ℤ :=
  (List.range (d + 1 - i)).map (a i)

private theorem body_dense (d : ℕ) (a : ℕ → ℕ → ℤ) :
    readFields ((encodeDense d a).drop (degree (encodeDense d a) + 1)) =
      (List.range (d + 1)).flatMap (row d a) := by
  rw [degree_dense]
  unfold encodeDense
  rw [List.drop_left' (by change (List.replicate d true ++ [false]).length = d + 1; simp)]
  conv_rhs => rw [← fields_eq ((List.range (d + 1)).flatMap (row d a))]
  simp only [List.flatMap_assoc, row, List.flatMap_map]

/-- Number of fields strictly before row i in the dense triangle. -/
private def offset (d i : ℕ) : ℕ := i * (2 * d + 3 - i) / 2

private theorem offset_eq (d i : ℕ) (a : ℕ → ℕ → ℤ) (hi : i ≤ d) :
    offset d i = ((List.range i).flatMap (row d a)).length := by
  have h : 2 * ((List.range i).flatMap (row d a)).length = i * (2*d + 3 - i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append]
      have hw : (row d a i).length = d + 1 - i := by simp [row]
      rw [hw, Nat.mul_add, prev, Nat.succ_mul i, show 2*d + 3 - i = 2*d + 3 - (i+1) + 1 by omega,
        Nat.mul_add, Nat.mul_one]
      omega
  unfold offset
  rw [← h]
  omega

private theorem entry (d : ℕ) (a : ℕ → ℕ → ℤ) (i j : ℕ) (h : i+j ≤ d) :
    ((List.range (d+1)).flatMap (row d a)).getD (offset d i + j) 0 = a i j := by
  have hrow : j < (row d a i).length := by simp only [row, List.length_map, List.length_range]; omega
  have hsplit : List.range (d+1) =
      (List.range i ++ [i]) ++ (List.range (d-i)).map (fun k => i+1+k) := by
    rw [←List.range_succ, ←List.range_add, show i.succ + (d-i) = d+1 by omega]
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc, List.getD_eq_getElem?_getD, offset_eq d i a (by omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hrow]
  rw [row, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- Read an integer at a binary pair of indices. For malformed input the
parser is total, and an index past the end gives zero. -/
def coeff (w : List Bool) (i j : ℕ) : ℤ :=
  (readFields (w.drop (degree w + 1))).getD (offset (degree w) i + j) 0

theorem coeff_poly : PolyT (fun p : List Bool × ℕ × ℕ => coeff p.1 p.2.1 p.2.2) := by
  have hd : PolyT (fun p : List Bool × ℕ × ℕ => degree p.1) :=
    degree_poly.comp PolyT.id'.fst
  unfold coeff offset
  apply PolyT.getD
  · apply readFields_poly.comp
    exact PolyT.drop (PolyT.add hd (PolyT.const _)) PolyT.id'.fst
  · fun_prop
  · exact PolyT.const _

theorem coeff_eq (F : Equation) (i j : ℕ) (h : i+j ≤ F.totalDegree) :
    coeff (encodeEquation F) i j = F.coeff (exponent i j) := by
  rw [encodeEquation_eq, coeff, body_dense, degree_dense]
  exact entry _ _ _ _ h

end SmaleB.Paper.Decision.Box
