import SmaleB.Complexity.Bridge

/-!
# Streaming a rectangular grid through a verified step machine

Each loop keeps a binary counter and a Boolean accumulator. Both axes use
the same bound; no list of all candidates is materialized by the machine.
-/

set_option autoImplicit false

namespace SmaleB.Paper.Decision.Box
open Groundwork Groundwork.Stepped

/-- A full scan returning the disjunction of the body answers. -/
def rangeOr {α : Type} [HasSize α] (N : α → ℕ) (M : Stepped (α × ℕ) Bool) :
    Stepped α Bool :=
  foldRange N M (fun c _ b => c || b) (fun _ => false)

/-- Finite-control implementation of the loop, including both counter tests. -/
@[instance_reducible] def rangeOrPoly {α : Type} [Enc α] [HasSize α] [Carried α] {N : α → ℕ}
    (M : Stepped (α × ℕ) Bool) [IsPolyT M] (hN : PolyT N) : IsPolyT (rangeOr N M) := by
  unfold rangeOr foldRange
  apply IsPolyT.foldWhile
  · unfold rangeStart
    fun_prop
  · unfold rangeNext
    fun_prop
  · unfold rangeG
    fun_prop
  · fun_prop

private theorem fold_or (v : ℕ → Bool) (xs : List ℕ) (c : Bool) :
    xs.foldl (fun a i => a || v i) c = (c || xs.any v) := by
  induction xs generalizing c with
  | nil => simp
  | cons i xs ih => simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- A body time of t and state size at most S suffice uniformly over all indices. -/
theorem rangeOr_runs {α : Type} [HasSize α] {N : α → ℕ}
    {M : Stepped (α × ℕ) Bool} {a : α} (t S : ℕ) (v : ℕ → Bool)
    (h : ∀ i < N a, M.Runs (a, i) t S (v i)) :
    (rangeOr N M).Runs a (N a * (t + 1))
      (size a + size (N a) + (1 + S) + 1) ((List.range (N a)).any v) := by
  have hr := foldRange_runs (N := N) (a := a) (M := M)
    (g := fun c _ b => c || b) (c₀ := fun _ => false)
    (fun _ => t) v 1 S h (fun _ _ => le_rfl)
  simpa only [rangeOr, fold_or, Bool.false_or, Finset.sum_const, Finset.card_range,
    smul_eq_mul] using hr

private theorem size_bits (w : List Bool) : size w = 2 * w.length + 1 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [size_list, size_bool, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem size_number (i : ℕ) : size i ≤ i+1 := by
  rw [size_nat]
  exact Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) _

/-- Absorb two nested scans and all intermediate states into one time class. -/
private theorem square_bounds {s k n : ℕ} {w : List Bool}
    (h : n ≤ 2^((s+2)^k)) (hw : w.length ≤ 3*s) :
    n * (n * (1+1) + 1) ≤ 2 ^ ((s+2)^(k+4)) ∧
    size w + size n + (1 + (2*size w + 4*size n + 4)) + 1 ≤ 2 ^ ((s+2)^(k+4)) := by
  let b := (s+2)^(k+1)
  let d := 2^b
  have hb : s+2 ≤ b := Nat.le_self_pow (by omega) _
  have hs : s+2 ≤ d := hb.trans Nat.lt_two_pow_self.le
  have hn : n ≤ d := h.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by omega) (by omega)))
  have hd : d ≤ d*d := by nlinarith
  have hbudget : 64 * (d*d) ≤ 2^((s+2)^(k+4)) := by
    have h8 : 8 ≤ (s+2)^3 := Nat.pow_le_pow_left (by omega : 2 ≤ s+2) 3
    change 2^6 * (2^b * 2^b) ≤ 2^((s+2)^((k+1)+3))
    rw [← pow_add, ← pow_add, pow_add (s+2) (k+1)]
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (Nat.mul_le_mul_left b h8)
    omega
  constructor
  · refine le_trans ?_ hbudget
    have hnn := Nat.mul_le_mul hn hn
    nlinarith
  · refine le_trans ?_ hbudget
    rw [size_bits]
    have := size_number n
    omega

/-- Search a square of single-exponentially many indices per axis, using a
polynomial-time test on the input word and a pair of binary counters. -/
theorem squareTime (N : List Bool → ℕ) (test : List Bool → ℕ → ℕ → Bool)
    (hN : PolyT N)
    (ht : PolyT (fun p : List Bool × ℕ × ℕ => test p.1 p.2.1 p.2.2))
    (k : ℕ) (hb : ∀ F : Equation, N (encodeEquation F) ≤ 2 ^ ((denseSize F + 2)^k)) :
    SingleExponential (fun F => (List.range (N (encodeEquation F))).any fun i =>
      (List.range (N (encodeEquation F))).any fun j => test (encodeEquation F) i j) := by
  let cell := fun p : (List Bool × ℕ) × ℕ => test p.1.1 p.1.2 p.2
  have hc : PolyT cell := PolyT.comp (g := fun p : (List Bool × ℕ) × ℕ =>
    (p.1.1, p.1.2, p.2)) ht (by fun_prop)
  let span := fun p : List Bool × ℕ => N p.1
  have hspan : PolyT span := PolyT.comp hN PolyT.id'.fst
  let : IsPolyT (ofFun cell) := IsPolyT.ofFun hc
  let : IsPolyT (rangeOr span (ofFun cell)) := rangeOrPoly _ hspan
  let : IsPolyT (rangeOr N (rangeOr span (ofFun cell))) := rangeOrPoly _ hN
  refine singleExponential_of_stepped (rangeOr N (rangeOr span (ofFun cell))) _ (k+4) ?_
  intro F
  let w := encodeEquation F
  let n := N w
  obtain ⟨hT,hS⟩ := square_bounds (hb F) (encodeEquation_length_bounds F).2
  refine ⟨_, _, hT, hS, ?_⟩
  apply rangeOr_runs (v := fun i => (List.range n).any fun j => test w i j)
  intro i hi
  have hi' : size i ≤ size n := Nat.add_le_add_right (Nat.size_le_size hi.le) 1
  have row := rangeOr_runs (N := span) (M := ofFun cell) (a := (w,i)) 1
    (size w + 2 * size n + 2) (test w i) (by
      intro j hj
      have hj' : size j ≤ size n := Nat.add_le_add_right (Nat.size_le_size hj.le) 1
      refine (ofFun_runs cell ((w,i),j)).mono le_rfl ?_
      simp only [size_prod, size_bool]
      omega)
  refine row.mono le_rfl ?_
  change size (w,i) + size n + (1 + (size w + 2*size n + 2)) + 1 ≤ 2*size w + 4*size n + 4
  simp only [size_prod]
  omega

end SmaleB.Paper.Decision.Box
