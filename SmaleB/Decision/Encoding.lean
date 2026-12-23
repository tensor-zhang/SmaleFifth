import SmaleB.SingularResultant
import Mathlib.Data.Nat.Bitwise

/-!
# Binary input for the algorithms of §§10–11

The degree is written in unary followed by a zero. In the order of (1.1),
each coefficient has a sign bit, a sequence of pairs `(true, bit)` from
least to most significant, and a terminating zero. A zero coefficient
occupies exactly two bits. Each code can be read from left to right.
-/

set_option autoImplicit false
namespace SmaleB.Paper.Decision

private def degreeCode (d : ℕ) : List Bool := List.replicate d true ++ [false]

private def magnitude (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin (Nat.clog 2 (1 + n)) => n.testBit i.val)

private def frame : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frame bs

/-- Signed, self-delimiting binary encoding of an integer coefficient. -/
def encodeCoefficient (a : ℤ) : List Bool :=
  decide (a < 0) :: frame (magnitude a.natAbs)

/-- Computable presentation of the exponent vector of X^i Y^j. -/
private def inputExponent (i j : ℕ) : Fin 2 →₀ ℕ where
  support := Finset.univ.filter (fun k => ![i, j] k ≠ 0)
  toFun := ![i, j]
  mem_support_toFun := by simp

private theorem inputExponent_eq (i j : ℕ) : inputExponent i j = exponent i j := by
  ext k
  change ![i, j] k = _
  fin_cases k <;> simp [exponent]

/-- The complete degree triangle, including coefficients equal to zero. -/
def encodeDense (d : ℕ) (a : ℕ → ℕ → ℤ) : List Bool :=
  degreeCode d ++ (List.range (d + 1)).flatMap fun i =>
    (List.range (d + 1 - i)).flatMap fun j => encodeCoefficient (a i j)

/-- Fixed binary input for the low-genus algorithm and the full decision algorithm. -/
def encodeEquation (F : Equation) : List Bool :=
  encodeDense F.totalDegree (fun i j => F.coeff (inputExponent i j))

/-- Read the entries from precisely the same exponents as formula (1.1). -/
theorem encodeEquation_eq (F : Equation) :
    encodeEquation F = encodeDense F.totalDegree (fun i j => F.coeff (exponent i j)) := by
  simp only [encodeEquation, inputExponent_eq]

private theorem frame_length (xs : List Bool) : (frame xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [frame, List.length_cons, ih]; omega

theorem encodeCoefficient_length (a : ℤ) :
    (encodeCoefficient a).length = 2 * (1 + Nat.clog 2 (1 + a.natAbs)) := by
  simp only [encodeCoefficient, List.length_cons, frame_length, magnitude, List.length_ofFn]
  omega

private theorem flatMap_length (n : ℕ) (f : ℕ → List Bool) :
    ((List.range n).flatMap f).length = ∑ i ∈ Finset.range n, (f i).length := by
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The header costs d+1 bits and each summand of (1.1) costs twice its value. -/
theorem encodeEquation_length (F : Equation) :
    (encodeEquation F).length = F.totalDegree + 1 + 2 * denseSize F := by
  simp only [encodeEquation, encodeDense, degreeCode, List.length_append,
    List.length_replicate, List.length_singleton, flatMap_length, encodeCoefficient_length,
    inputExponent_eq, denseSize, Finset.mul_sum]

/-- One constant factor suffices even for the zero polynomial and nonzero constants. -/
theorem encodeEquation_length_bounds (F : Equation) :
    denseSize F ≤ (encodeEquation F).length ∧ (encodeEquation F).length ≤ 3 * denseSize F := by
  rw [encodeEquation_length]
  have := (Elimination.denseBounds F).1
  omega

private theorem degreeCode_cancel {d e : ℕ} {xs ys : List Bool}
    (h : degreeCode d ++ xs = degreeCode e ++ ys) : d = e ∧ xs = ys := by
  induction d generalizing e with
  | zero => cases e <;> simp_all [degreeCode, List.replicate_succ]
  | succ d ih =>
    cases e with
    | zero => simp [degreeCode, List.replicate_succ] at h
    | succ e =>
      simp only [degreeCode, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1, (ih h).2⟩

private theorem frame_cancel {bs cs xs ys : List Bool}
    (h : frame bs ++ xs = frame cs ++ ys) : bs = cs ∧ xs = ys := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp_all [frame]
  | cons b bs ih =>
    cases cs with
    | nil => simp [frame] at h
    | cons c cs =>
      simp only [frame, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg₂ List.cons h.1 (ih h.2).1, (ih h.2).2⟩

private theorem magnitude_injective : Function.Injective magnitude := by
  intro m n h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < (magnitude m).length
  · simpa only [magnitude, List.getElem_ofFn] using getElem_congr h (rfl : i = i) hi
  · have hj : ¬ i < (magnitude n).length := h ▸ hi
    simp only [magnitude, List.length_ofFn, not_lt] at hi hj
    have aux (a : ℕ) (ha : Nat.clog 2 (1 + a) ≤ i) : a.testBit i = false := by
      apply Nat.testBit_eq_false_of_lt
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp ha
      omega
    rw [aux m hi, aux n hj]

/-- Even with an arbitrary suffix the integer and the suffix are both determined. -/
theorem encodeCoefficient_cancel {a b : ℤ} {xs ys : List Bool}
    (h : encodeCoefficient a ++ xs = encodeCoefficient b ++ ys) : a = b ∧ xs = ys := by
  simp only [encodeCoefficient, List.cons_append, List.cons.injEq, decide_eq_decide] at h
  obtain ⟨hs, he⟩ := h
  obtain ⟨hm, ht⟩ := frame_cancel he
  have := magnitude_injective hm
  exact ⟨by omega, ht⟩

private theorem flatMap_cancel (l : List ℕ) (f g : ℕ → List Bool) (P : ℕ → Prop)
    (hf : ∀ i, ∀ {x y : List Bool}, f i ++ x = g i ++ y → P i ∧ x = y)
    {xs ys : List Bool} (h : l.flatMap f ++ xs = l.flatMap g ++ ys) :
    (∀ i ∈ l, P i) ∧ xs = ys := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨hi, ht⟩ := hf i h
    obtain ⟨hl, he⟩ := ih ht
    exact ⟨fun k hk => (List.mem_cons.mp hk).elim (fun e => e.symm ▸ hi) (hl k), he⟩

theorem encodeDense_cancel {d e : ℕ} {a b : ℕ → ℕ → ℤ} {xs ys : List Bool}
    (h : encodeDense d a ++ xs = encodeDense e b ++ ys) :
    d = e ∧ (∀ i j, i + j ≤ d → a i j = b i j) ∧ xs = ys := by
  simp only [encodeDense, List.append_assoc] at h
  obtain ⟨rfl, ht⟩ := degreeCode_cancel h
  have hall := flatMap_cancel _ _ _ (fun i => ∀ j ∈ List.range (d + 1 - i), a i j = b i j)
    (fun i _ _ h' => flatMap_cancel _ _ _ (fun j => a i j = b i j)
      (fun _ _ _ => encodeCoefficient_cancel) h') ht
  exact ⟨rfl, fun i j hij => hall.1 i (List.mem_range.mpr (by omega)) j
    (List.mem_range.mpr (by omega)), hall.2⟩

open MvPolynomial in
private theorem coeff_outside {F : Equation} {a : Fin 2 →₀ ℕ}
    (h : F.totalDegree < a 0 + a 1) : F.coeff a = 0 := by
  by_contra hn
  apply h.not_ge
  simpa [Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] using
    le_totalDegree (mem_support_iff.mpr hn)

/-- Concatenated inputs can be separated uniquely at the end of the degree triangle. -/
theorem encodeEquation_cancel {F G : Equation} {xs ys : List Bool}
    (h : encodeEquation F ++ xs = encodeEquation G ++ ys) : F = G ∧ xs = ys := by
  rw [encodeEquation_eq, encodeEquation_eq] at h
  obtain ⟨hd, hc, ht⟩ := encodeDense_cancel h
  refine ⟨?_, ht⟩
  apply MvPolynomial.ext
  intro a
  by_cases ha : a 0 + a 1 ≤ F.totalDegree
  · have he : exponent (a 0) (a 1) = a := by
      ext i
      fin_cases i <;> simp [exponent]
    simpa only [he] using hc (a 0) (a 1) ha
  · rw [coeff_outside (by omega), coeff_outside (F := G) (by omega)]

/-- No two input polynomials share a binary representation. -/
theorem encodeEquation_injective : Function.Injective encodeEquation := by
  intro F G h
  exact (encodeEquation_cancel (congrArg (· ++ ([] : List Bool)) h)).1

end SmaleB.Paper.Decision
