import SmaleB.Complexity.Decode

/-! Evaluating a dense bivariate polynomial on a pair of binary integers.
The number of multiplications in each power is bounded by the length of
the input word, even when the word does not encode a polynomial. -/

set_option autoImplicit false
namespace SmaleB.Paper.Decision.Box
open Groundwork

variable {α : Type} [Enc α]

private theorem len_mul (x y : ℤ) : len (x * y) ≤ len x + len y := by
  have h := PolyT.len_mul_le x.natAbs y.natAbs
  simp only [len_int, Int.natAbs_mul]
  simp only [len_nat] at h
  omega

private theorem len_add (x y : ℤ) : len (x + y) ≤ len x + len y := by
  have h := PolyT.len_le_of_le_dbl (a := (x + y).natAbs)
    (c := max x.natAbs y.natAbs) (by omega)
  rcases le_total x.natAbs y.natAbs with hxy | hyx
  · rw [max_eq_right hxy] at h
    simp only [len_nat] at h
    simp only [len_int]
    omega
  · rw [max_eq_left hyx] at h
    simp only [len_nat] at h
    simp only [len_int]
    omega

private theorem pow_fold (n : ℕ) (a b : ℤ) :
    (List.replicate n ()).foldl (fun acc _ => acc * b) a = a * b ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]

/-- Integer powers run in polynomial time for unary exponents. -/
theorem powInt_poly {b : α → ℤ} {e : α → ℕ} (hb : PolyT b) (he : Unary e) :
    PolyT (fun x => b x ^ e x) := by
  obtain ⟨t, ht, _, hb'⟩ := PolyT.len_bound hb
  have h : PolyT (fun x => (List.replicate (e x) ()).foldl (fun acc _ => acc * b x) (1 : ℤ)) := by
    refine PolyT.foldl_add (l := fun x => List.replicate (e x) ()) (a := fun _ => 1)
      (g := fun x acc _ => acc * b x) he (by fun_prop) (by fun_prop)
      ⟨t, ht, fun x c _ _ => ?_⟩
    exact (len_mul c _).trans (Nat.add_le_add_left (hb' x) _)
  exact h.congr fun x => by rw [pow_fold, one_mul]

private theorem sum_fold (f : ℕ → ℤ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Stepped.foldl_range_succ, ih, Finset.sum_range_succ]

/-- A sum with a polynomial number of polynomial-time integer terms. -/
theorem sumInt_poly {n : α → ℕ} {f : α → ℕ → ℤ}
    (hn : Unary n) (hf : PolyT (fun p : α × ℕ => f p.1 p.2)) :
    PolyT (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  have hr := PolyT.range hn
  obtain ⟨t, ht, hft⟩ := PolyT.len_bound_mem (f := f) hf hr
  have h : PolyT (fun x => (List.range (n x)).foldl (fun c i => c + f x i) (0 : ℤ)) := by
    refine PolyT.foldl_add (g := fun x c i => c + f x i) hr (PolyT.const 0)
      (PolyT.addZ (by fun_prop) (PolyT.comp₂ hf (by fun_prop) (by fun_prop)))
      ⟨t, ht, fun x c i hi => ?_⟩
    exact (len_add c _).trans (Nat.add_le_add_left (hft x i hi) _)
  exact h.congr fun x => sum_fold (f x) _

private def term (w : List Bool) (x y : ℤ) (i j : ℕ) : ℤ :=
  coeff w i j * x ^ min i w.length * y ^ min j w.length

private theorem term_poly {w : α → List Bool} {x y : α → ℤ} {i j : α → ℕ}
    (hw : PolyT w) (hx : PolyT x) (hy : PolyT y) (hi : PolyT i) (hj : PolyT j) :
    PolyT (fun p => term (w p) (x p) (y p) (i p) (j p)) := by
  have hu := Unary.of_length hw
  have hxi := powInt_poly hx
    (Unary.of_le hu (PolyT.min' hi hu.poly) (fun _ => min_le_right _ _))
  have hyj := powInt_poly hy
    (Unary.of_le hu (PolyT.min' hj hu.poly) (fun _ => min_le_right _ _))
  have hc := coeff_poly.comp (hw.prodMk (hi.prodMk hj))
  have hm := hc.mulZ hxi
  have hn := hm.mulZ hyj
  exact hn

/-- The exact integer result. The input loops run over the degree triangle. -/
def value (w : List Bool) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (degree w + 1),
    ∑ j ∈ Finset.range (degree w + 1 - i), term w x y i j

theorem value_poly :
    PolyT (fun p : List Bool × ℤ × ℤ => value p.1 p.2.1 p.2.2) := by
  have hd : Unary (fun w : List Bool => degree w + 1) :=
    (Unary.of_le (Unary.of_length PolyT.id') degree_poly degree_le).add (Unary.const 1)
  have h1 : Unary (fun p : List Bool × ℤ × ℤ => degree p.1 + 1) :=
    hd.comp (by fun_prop)
  have h2 : Unary (fun p : (List Bool × ℤ × ℤ) × ℕ => degree p.1.1 + 1 - p.2) :=
    Unary.of_le (h1.comp (by fun_prop : PolyT (fun p : (List Bool × ℤ × ℤ) × ℕ => p.1)))
      (PolyT.sub (h1.poly.comp (by fun_prop)) (by fun_prop)) (fun _ => Nat.sub_le ..)
  unfold value
  apply sumInt_poly h1
  apply sumInt_poly h2
  exact term_poly (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- Check one signed pair without any promise on the degree or genus. -/
def hit (w : List Bool) (x y : ℤ) : Bool := decide (value w x y = 0)

theorem hit_poly :
    PolyT (fun p : List Bool × ℤ × ℤ => hit p.1 p.2.1 p.2.2) := by
  have h := value_poly
  unfold hit
  fun_prop

/-- Expand evaluation on the full degree triangle used in the cleared identity. -/
private lemma eval_triangle (f : Equation) (P : Fin 2 → ℤ) :
    MvPolynomial.eval P f =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        ∑ j ∈ Finset.range (f.totalDegree + 1 - i),
          f.coeff (exponent i j) * P 0 ^ i * P 1 ^ j := by
  have restore (a : Fin 2 →₀ ℕ) : exponent (a 0) (a 1) = a := by
    ext k
    fin_cases k <;> simp [exponent]
  rw [MvPolynomial.eval_eq', Finset.sum_sigma']
  refine Finset.sum_of_injOn (fun a => ⟨a 0, a 1⟩) ?_ ?_ ?_ ?_
  · intro a _ b _ h
    simpa only [restore] using congrArg (fun p : Σ _ : ℕ, ℕ => exponent p.1 p.2) h
  · intro a ha
    have h : a 0 + a 1 ≤ f.totalDegree := by
      simpa [Finsupp.sum_fintype a (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]
        using MvPolynomial.le_totalDegree ha
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨i, j⟩ _ h
    have hz : f.coeff (exponent i j) = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      exact fun ha => h ⟨exponent i j, ha, by simp [exponent]⟩
    simp [hz]
  · intro a _
    simp only [restore, Fin.prod_univ_two, mul_assoc]

theorem value_eq (F : Equation) (x y : ℤ) :
    value (encodeEquation F) x y = MvPolynomial.eval ![x,y] F := by
  rw [value, degree_eq, eval_triangle]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have h := degree_le (encodeEquation F)
  rw [degree_eq] at h
  simp only [Finset.mem_range] at hi hj
  rw [term, coeff_eq _ _ _ (by omega), min_eq_left (by omega), min_eq_left (by omega)]
  rfl

theorem hit_eq (F : Equation) (x y : ℤ) :
    hit (encodeEquation F) x y = decide (MvPolynomial.eval ![x,y] F = 0) := by
  simp only [hit, value_eq]

end SmaleB.Paper.Decision.Box
