import SmaleB.SixErrors
import SmaleB.ResponseTranslation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Integer digit labels for the three row lists

Zhang–Xuan v3, §6.1, p. 22 and §8.1, p. 28. Both ordinary and Witt
substitutions use the same seven integral polynomials. At each index
the target is fixed before choosing any auxiliary prime.
-/

noncomputable section
namespace SmaleB.DigitLabel

open Filter MvPolynomial

/-- §6.1, p. 22, (6.2). Place the four blocks first, in lexicographic order. -/
def index (k : ℕ) :
    (Fin 4 × Fin (k + 1)) ⊕ Fin 4 ≃ Fin (4 * (k + 1) + 4) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

variable {k : ℕ}

/-- §6.1, p. 22, (6.2)–(6.3). The last four positions store θ, u, w₀, w₁. -/
def pack (θ : ℤ) (d : Fin 4 → Fin (k + 1) → ℤ) (u : ℤ) (w : Fin 2 → ℤ) :
    Fin (4 * (k + 1) + 4) → ℤ :=
  fun i => Sum.elim (fun ir => d ir.1 ir.2) ![θ, u, w 0, w 1] ((index k).symm i)

/-- §6.1, p. 22, (6.2). Expand the four digit blocks, then pass u and w through. -/
def input (k : ℕ) : Fin 7 → MvPolynomial (Fin (4 * (k + 1) + 4)) ℤ :=
  let extra (j : Fin 4) := X (index k (.inr j)) (R := ℤ)
  let V (i : Fin 4) := ∑ r : Fin (k + 1), X (index k (.inl (i, r))) * extra 0 ^ r.val
  ![V 0, V 1, V 2, V 3, extra 1, extra 2, extra 3]

/-- §6.1, p. 22, (6.3). Pull the equations back along (6.2) and subtract u¹⁰⁰⁰w. -/
def equation (M : Model) (k : ℕ) (j : Fin 2) : MvPolynomial (Fin (4 * (k + 1) + 4)) ℤ :=
  bind₁ (fun i : Fin 4 => input k (i.castLE (by decide))) (M.eqn j) -
    input k 4 ^ 1000 * input k ⟨5 + j.val, by omega⟩

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2). The inverse indexing recovers every
entry, so evaluation of a block gives the sum even at base zero. -/
theorem evalPack (θ : ℤ) (d : Fin 4 → Fin (k + 1) → ℤ) (u : ℤ) (w : Fin 2 → ℤ) :
    let V (i : Fin 4) := ∑ r : Fin (k + 1), d i r * θ ^ r.val
    (fun i => eval (pack θ d u w) (input k i)) =
      ![V 0, V 1, V 2, V 3, u, w 0, w 1] := by
  funext i
  fin_cases i <;> simp [input, pack, map_sum]

/-- Zhang–Xuan v3, §6.1, p. 22, (6.3). Evaluation commutes with the four
substitutions at every integral center, without any digit restriction. -/
theorem allowedIff (M : Model) (z : Fin (4 * (k + 1) + 4) → ℤ) :
    (∀ j, eval z (equation M k j) = 0) ↔
      Errors.allowed M (fun i => eval z (input k i)) := by
  apply forall_congr'
  intro j
  rw [equation, map_sub, map_mul, map_pow, sub_eq_zero]
  exact congrArg (fun x => x = eval z (input k 4) ^ 1000 *
    eval z (input k ⟨5 + j.val, by omega⟩))
    (eval₂Hom_bind₁ (RingHom.id ℤ) z (fun i : Fin 4 => input k (i.castLE (by decide))) (M.eqn j))
    |>.to_iff

/-- Zhang–Xuan v3, §6.1, p. 22, after (6.3). Bound the finite supremum
using the floor of the common real majorant. -/
theorem packBound {θ u : ℤ} {d : Fin 4 → Fin (k + 1) → ℤ} {w : Fin 2 → ℤ}
    {B : ℝ} (hB : 0 ≤ B) (hθ : |(θ : ℝ)| ≤ B) (hd : ∀ i r, |(d i r : ℝ)| ≤ B)
    (hu : |(u : ℝ)| ≤ B) (hw : ∀ j, |(w j : ℝ)| ≤ B) :
    Probe.labelSize (pack θ d u w) ≤ B := by
  unfold Probe.labelSize
  apply (Nat.le_floor_iff hB).mp
  refine Finset.sup_le fun i _ => (Nat.le_floor_iff hB).mpr ?_
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  obtain ⟨ir | j, rfl⟩ := (index k).surjective i
  · simpa [pack] using hd ir.1 ir.2
  · fin_cases j <;> simp [pack, hθ, hu, hw]

/-- Zhang–Xuan v3, §8.1, p. 28, (8.4). Congruences of the entries give
the label congruence in precisely the same order. -/
theorem packModEq {θ θ' u u' q : ℤ} {d d' : Fin 4 → Fin (k + 1) → ℤ}
    {w w' : Fin 2 → ℤ} (hθ : θ' ≡ θ [ZMOD q]) (hd : ∀ i r, d' i r ≡ d i r [ZMOD q])
    (hu : u' ≡ u [ZMOD q]) (hw : ∀ j, w' j ≡ w j [ZMOD q]) :
    ∀ i, pack θ' d' u' w' i ≡ pack θ d u w i [ZMOD q] := by
  intro i
  obtain ⟨ir | j, rfl⟩ := (index k).surjective i
  · simpa [pack] using hd ir.1 ir.2
  · fin_cases j <;> simp [pack, hθ, hu, hw]

variable {M : Model} {c : PointOnCurve} {a : ℕ}

/-- Zhang–Xuan v3, §3, (3.1) and §6.1, p. 22, (6.3). Map the integral
lift to the cone over the algebraic closure, then reflect vanishing. -/
theorem atProjection (hv : M.Valid c a) (j : Fin 2) : eval M.X (M.eqn j) = 0 := by
  let φ := Int.castRingHom Qbar
  have hc : ∀ r ∈ M.relations, eval₂ φ (φ ∘ M.Y) r = 0 := by
    intro r hr
    rw [← eval₂_comp, (hv.bounds.2.1 r hr).2, map_zero]
  have hp : φ ∘ M.X = M.project (φ ∘ M.Y) := by
    rw [hv.bounds.2.2.2.1]
    funext i
    simp [Model.project, φ]
  have hi : Function.Injective φ := Int.cast_injective
  apply hi
  rw [map_zero, eval₂_comp, hp]
  exact (hv.localEquations.1 j).2.2.2 _ hc

/-- Zhang–Xuan v3, §6.1, p. 22, after (6.3). Invert the fixed-length
radix bijection on the absolute value, then restore the sign. -/
theorem signedDigits {θ : ℕ} (_hθ : 2 ≤ θ) (n : ℤ) (hn : |n| < (θ : ℤ) ^ (k + 1)) :
    ∃ d : Fin (k + 1) → ℤ, (∀ r, |d r| < θ) ∧
      ∑ r, d r * (θ : ℤ) ^ r.val = n := by
  have h : n.natAbs < θ ^ (k + 1) := by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Nat.cast_pow]
    exact hn
  let x : Fin (θ ^ (k + 1)) := ⟨n.natAbs, h⟩
  let b : Fin (k + 1) → Fin θ := finFunctionFinEquiv.symm x
  have hb : (∑ r, (b r).val * θ ^ r.val) = n.natAbs := by
    rw [← finFunctionFinEquiv_apply, show finFunctionFinEquiv b = x from
      finFunctionFinEquiv.apply_symm_apply x]
  have he : (∑ r, ((b r).val : ℤ) * (θ : ℤ) ^ r.val) = |n| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hb
  by_cases hn' : 0 ≤ n
  · refine ⟨fun r => (b r).val, fun r => ?_, he.trans (abs_of_nonneg hn')⟩
    simp
  · refine ⟨fun r => -((b r).val : ℤ), fun r => ?_, ?_⟩
    · simp
    · simp only [neg_mul, Finset.sum_neg_distrib, he, abs_of_neg (lt_of_not_ge hn'), neg_neg]

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2)–(6.3). Use (3.1) to fit the four
coordinates into the extra digit and bound the ceiling by exp(h/k + 1). -/
theorem target (hv : M.Valid c a) (hk : 0 < k)
    (hh : (k : ℝ) * ((c.size : ℝ) + 2) ^ a < M.height) :
    let θ := ⌈Real.exp (M.height / k)⌉₊
    ∃ d : Fin 4 → Fin (k + 1) → ℤ, (∀ i r, |d i r| < θ) ∧
      (∀ i, ∑ r, d i r * (θ : ℤ) ^ r.val = M.X i) ∧
      let z := pack θ d 0 0
      (fun i => eval z (input k i)) = ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0] ∧
      (∀ j, eval z (equation M k j) = 0) ∧
      Real.log (max 1 (Probe.labelSize z)) ≤ M.height / k + 1 ∧
      Probe.labelSize z ≤ Real.exp (2 * H M / k) := by
  intro θ
  let y := M.height / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hy : ((c.size : ℝ) + 2) ^ a < y := by
    rw [lt_div_iff₀ hk', mul_comm]
    exact hh
  have hy1 : 1 < y :=
    lt_of_le_of_lt (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) c.size])) hy
  have hθ : Real.exp y ≤ θ := Nat.le_ceil _
  have hθ2 : 2 ≤ θ := by
    have : (1 : ℝ) < θ :=
      ((Real.one_lt_exp_iff.mpr (by linarith : 0 < y))).trans_le hθ
    exact_mod_cast (show (1 : ℝ) < θ from this)
  have hX (i : Fin 4) : |M.X i| < (θ : ℤ) ^ (k + 1) := by
    have hky : (k : ℝ) * y = M.height := mul_div_cancel₀ _ hk'.ne'
    have hx : |(M.X i : ℝ)| < (θ : ℝ) ^ (k + 1) := calc
      _ ≤ Real.exp (M.height + ((c.size : ℝ) + 2) ^ a) := hv.bounds.2.2.2.2.2 i
      _ < Real.exp (((k + 1 : ℕ) : ℝ) * y) := by
        rw [Real.exp_lt_exp, Nat.cast_add, Nat.cast_one, add_mul, hky, one_mul]
        exact add_lt_add_right hy _
      _ = Real.exp y ^ (k + 1) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hθ _
    exact_mod_cast hx
  choose d hd he using fun i => signedDigits hθ2 (M.X i) (hX i)
  refine ⟨d, hd, he, ?_⟩
  intro z
  have hvz : (fun i => eval z (input k i)) = ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0] := by
    simpa only [he, Pi.zero_apply] using evalPack (θ : ℤ) d 0 0
  have hz : Probe.labelSize z ≤ θ := by
    refine packBound (by positivity) (by simp) (fun i r => ?_) (by simp) (by simp)
    exact_mod_cast (hd i r).le
  have hsize : max 1 (Probe.labelSize z) ≤ Real.exp (y + 1) := by
    have h1 : 1 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    refine (max_le (h1.trans hθ) hz).trans ?_
    calc
      (θ : ℝ) ≤ Real.exp y + 1 := (Nat.ceil_lt_add_one (Real.exp_pos y).le).le
      _ ≤ Real.exp y * (1 + 1) := by linarith
      _ ≤ Real.exp (y + 1) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos _).le
  refine ⟨hvz, (allowedIff M z).mpr ?_, (Real.log_le_iff_le_exp (by positivity)).mpr hsize,
    ((le_max_right _ _).trans hsize).trans (Real.exp_le_exp.mpr ?_)⟩
  · rw [hvz]
    intro j
    have hfirst : (fun i : Fin 4 =>
        ![M.X 0, M.X 1, M.X 2, M.X 3, (0 : ℤ), 0, 0] (i.castLE (by decide))) = M.X := by
      funext i
      fin_cases i <;> rfl
    rw [hfirst, atProjection hv]
    simp
  · rw [H, ← mul_assoc, mul_div_assoc]
    change y + 1 ≤ 2 * 1000 * y
    linarith

variable {ℓ : ℕ}

/-- Zhang–Xuan v3, §8.1, p. 28, before (8.4). Reduce the high digits and
subtract their contribution from the prescribed residue. The constant
digit has no sign restriction and the reduced base can be zero. -/
theorem correctBlock (hℓ : ℓ.Prime) (t n : ℤ) (d : Fin (k + 1) → ℤ)
    (he : ∑ r, d r * t ^ r.val = n) :
    let q := (ℓ : ℤ) ^ 2
    let m := (ℓ : ℤ) ^ 2002
    ∃ d' : Fin (k + 1) → ℤ, (∑ r, d' r * (t % q) ^ r.val) = n % m ∧
      (∀ r, d' r ≡ d r [ZMOD q]) ∧ ∀ r, |d' r| ≤ m + k * q ^ (k + 1) := by
  intro q m
  have hl : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.pos
  have hq : 1 ≤ q := one_le_pow₀ hl
  have hqm : q ≤ m := pow_le_pow_right₀ hl (by decide : 2 ≤ 2002)
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hmpos : 0 < m := hqpos.trans_le hqm
  have hmod (x : ℤ) {b : ℤ} (hb : 0 < b) : |x % b| ≤ b := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hb.ne')]
    exact (Int.emod_lt_of_pos _ hb).le
  let high (r : Fin k) := d r.succ % q
  let S := ∑ r : Fin k, high r * (t % q) ^ r.succ.val
  let d' : Fin (k + 1) → ℤ := Fin.cons (n % m - S) high
  refine ⟨d', ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [d', Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ]
    exact sub_add_cancel _ _
  · intro r
    refine Fin.cases ?_ (fun i => ?_) r
    · have hc : S ≡ ∑ i : Fin k, d i.succ * t ^ i.succ.val [ZMOD q] :=
        Int.ModEq.sum fun i _ =>
          (Int.mod_modEq _ q).mul ((Int.mod_modEq t q).pow _)
      have hn : n % m ≡ n [ZMOD q] :=
        Int.ModEq.of_dvd (pow_dvd_pow (ℓ : ℤ) (by decide : 2 ≤ 2002)) (Int.mod_modEq _ _)
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one] at he
      have hsub := hn.sub hc
      rw [← he, add_sub_cancel_right, he] at hsub
      exact hsub
    · exact Int.mod_modEq _ _
  · have hs : |S| ≤ (k : ℤ) * q ^ (k + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin k, q ^ (k + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow, pow_succ']
          exact mul_le_mul (hmod _ hqpos)
            ((pow_le_pow_left₀ (abs_nonneg _) (hmod t hqpos) _).trans
              (pow_le_pow_right₀ hq (Nat.le_of_lt_succ i.succ.isLt)))
            (by positivity) hqpos.le
        _ = _ := by simp
    intro r
    refine Fin.cases ?_ (fun i => ?_) r
    · exact (abs_sub (n % m) S).trans (add_le_add (hmod _ hmpos) hs)
    · exact (hmod (d i.succ) hqpos).trans (hqm.trans (le_add_of_nonneg_right (by positivity)))

/-- Zhang–Xuan v3, §8.1, p. 28, before (8.4). Reduction of the polynomial
gives divisibility by ℓ²⁰⁰², leaving a factor ℓ² in the quotient. -/
theorem residual (hℓ : ℓ.Prime) (g : MvPolynomial (Fin 4) ℤ) (v : Fin 4 → ℤ)
    (hv : eval v g = 0) :
    let q := (ℓ : ℤ) ^ 2
    let v' := fun i => v i % (ℓ : ℤ) ^ 2002
    ∃ w : ℤ, eval v' g = q ^ 1000 * w ∧ w ≡ 0 [ZMOD q] ∧ |w| ≤ |eval v' g| := by
  intro q v'
  let m := ℓ ^ 2002
  let φ := Int.castRingHom (ZMod m)
  have hp : φ ∘ v' = φ ∘ v := by
    funext i
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mpr
    dsimp only [m, v']
    rw [Nat.cast_pow]
    exact Int.mod_modEq _ _
  have hzero : φ (eval v' g) = 0 := by
    rw [eval₂_comp, hp, ← eval₂_comp, hv, map_zero]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hzero
  obtain ⟨b, hb⟩ := hd
  have hm : (m : ℤ) = q ^ 1000 * q := by
    rw [← pow_succ, show q = (ℓ : ℤ) ^ 2 from rfl, ← pow_mul]
    exact Nat.cast_pow _ _
  have hw : eval v' g = q ^ 1000 * (q * b) := by rw [hb, hm, mul_assoc]
  refine ⟨q * b, hw, Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _), ?_⟩
  rw [hw, abs_mul (q ^ 1000), abs_pow q]
  have hq : 1 ≤ q := one_le_pow₀ (by exact_mod_cast hℓ.pos : (1 : ℤ) ≤ ℓ)
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (hq.trans (le_abs_self _)))

/-- Zhang–Xuan v3, §8.1, p. 28, (8.4). Count the four-variable support
and bound each monomial before taking the log of a positive majorant. -/
theorem evalBound (hℓ : ℓ.Prime) {A : ℝ} {D : ℕ} (hA : 0 ≤ A)
    (g : MvPolynomial (Fin 4) ℤ) (hg : g.totalDegree ≤ D)
    (hc : ∀ e ∈ g.support, Real.log |(g.coeff e : ℝ)| ≤ A)
    (v : Fin 4 → ℤ) (hv : ∀ i, |(v i : ℝ)| ≤ (ℓ : ℝ) ^ 2002) :
    |(eval v g : ℝ)| ≤ Real.exp ((A + 2006 * D) * (1 + Real.log ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.pos
  have hlpos : (0 : ℝ) < ℓ := lt_of_lt_of_le zero_lt_one hl
  let m := (ℓ : ℝ) ^ 2002
  have hm : 1 ≤ m := one_le_pow₀ hl
  have hd (e) (he : e ∈ g.support) : e.degree ≤ D := (le_totalDegree he).trans hg
  have hs : g.support ⊆ ResponseLift.orders 4 D :=
    fun e he => ResponseLift.memOrders.mpr (hd e he)
  have hcard : (g.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 4 := by
    exact_mod_cast (Finset.card_le_card hs).trans (ResponseLift.cardOrders 4 D)
  have hterm (e) (he : e ∈ g.support) :
      |(g.coeff e : ℝ) * ∏ i ∈ e.support, (v i : ℝ) ^ e i| ≤ Real.exp A * m ^ D := by
    have hn : (g.coeff e : ℝ) ≠ 0 := by exact_mod_cast mem_support_iff.mp he
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul ((Real.log_le_iff_le_exp (abs_pos.mpr hn)).mp (hc e he)) ?_
      (by positivity) (Real.exp_pos _).le
    calc
      _ ≤ ∏ i ∈ e.support, m ^ e i := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
      _ = m ^ e.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
      _ ≤ _ := pow_le_pow_right₀ hm (hd e he)
  rw [eval_eq, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ g.support, Real.exp A * m ^ D := Finset.sum_le_sum hterm
    _ = g.support.card * (Real.exp A * m ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D : ℝ) + 1) ^ 4 * (Real.exp A * m ^ D) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      unfold m
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
        Real.log_pow, Real.log_pow]
      push_cast
      have hlog := Real.log_nonneg hl
      have hD := Real.log_le_sub_one_of_pos (show 0 < (D : ℝ) + 1 by positivity)
      nlinarith [mul_nonneg hA hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hlog]

/-- Zhang–Xuan v3, §8.1, p. 28, (8.4). Dominate the corrected digit
bound by (k+1)m q^(k+1) and take logarithms. -/
theorem digitBound (hℓ : ℓ.Prime) (k : ℕ) :
    let q := (ℓ : ℝ) ^ 2
    let m := (ℓ : ℝ) ^ 2002
    q ≤ m ∧ m ≤ m + k * q ^ (k + 1) ∧
      m + k * q ^ (k + 1) ≤ Real.exp ((3 * (k : ℝ) + 2004) * (1 + Real.log ℓ)) := by
  intro q m
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.pos
  have hlpos : (0 : ℝ) < ℓ := lt_of_lt_of_le zero_lt_one hl
  have hm : 1 ≤ m := one_le_pow₀ hl
  have hq : 1 ≤ q ^ (k + 1) := one_le_pow₀ (one_le_pow₀ hl)
  refine ⟨pow_le_pow_right₀ hl (by decide : 2 ≤ 2002), le_add_of_nonneg_right (by positivity), ?_⟩
  calc
    _ ≤ m * q ^ (k + 1) + (k : ℝ) * (m * q ^ (k + 1)) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hq)
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hm) (by positivity))
    _ = ((k : ℝ) + 1) * (m * q ^ (k + 1)) := by rw [add_mul, one_mul, add_comm]
    _ ≤ _ := by
      unfold m q
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      have hlog := Real.log_nonneg hl
      have hk := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) + 1 by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hlog]

/-- Zhang–Xuan v3, §8.1, p. 28, (8.4). Keep the four given blocks fixed
across all primes. At each prime correct the blocks, use u = ℓ², and
combine the coefficient and digit estimates for the same label. -/
theorem auxiliary (hv : M.Valid c a) (θ : ℤ) (d : Fin 4 → Fin (k + 1) → ℤ)
    (he : ∀ i, ∑ r, d i r * θ ^ r.val = M.X i) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ z : Fin (4 * (k + 1) + 4) → ℤ,
      (∀ j, eval z (equation M k j) = 0) ∧
      (∀ i, z i ≡ pack θ d 0 0 i [ZMOD (ℓ : ℤ) ^ 2]) ∧
      Real.log (max 1 (Probe.labelSize z)) ≤
        (3 * (k : ℝ) + 2004 + ((c.size : ℝ) + 2) ^ a + 2006 * M.D) * (1 + Real.log ℓ) := by
  intro ℓ hℓ
  let q := (ℓ : ℤ) ^ 2
  let m := (ℓ : ℤ) ^ 2002
  let v : Fin 4 → ℤ := fun i => M.X i % m
  choose d' hd' hcong hdsize using fun i => correctBlock hℓ θ (M.X i) (d i) (he i)
  choose w hw hwcong hwsize using fun j => residual hℓ (M.eqn j) M.X (atProjection hv j)
  let z := pack (θ % q) d' q w
  refine ⟨z, (allowedIff M z).mpr ?_, packModEq (Int.mod_modEq θ q) hcong
    (Int.modEq_zero_iff_dvd.mpr (dvd_refl q)) hwcong, ?_⟩
  · have hz : (fun i => eval z (input k i)) =
        ![v 0, v 1, v 2, v 3, q, w 0, w 1] := by
      simpa only [q, hd'] using evalPack (θ % q) d' q w
    rw [hz]
    intro j
    have hfirst : (fun i : Fin 4 =>
        ![v 0, v 1, v 2, v 3, q, w 0, w 1] (i.castLE (by decide))) = v := by
      funext i
      fin_cases i <;> rfl
    rw [hfirst]
    fin_cases j
    · exact hw 0
    · exact hw 1
  · let A := ((c.size : ℝ) + 2) ^ a
    let B := 3 * (k : ℝ) + 2004 + A + 2006 * M.D
    let L := 1 + Real.log ℓ
    have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.pos
    have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg hl)
    have hp : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
    have hmod (x : ℤ) {b : ℤ} (hb : 0 < b) : |((x % b : ℤ) : ℝ)| ≤ (b : ℝ) := by
      rw [← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg _ hb.ne')]
      exact_mod_cast (Int.emod_lt_of_pos x hb).le
    have hvsize (i : Fin 4) : |(v i : ℝ)| ≤ (ℓ : ℝ) ^ 2002 := by
      simpa only [m, Int.cast_pow, Int.cast_natCast] using hmod (M.X i) (b := m) (by positivity)
    have hwle (j : Fin 2) : |(w j : ℝ)| ≤ Real.exp (B * L) := by
      have hf := hv.localEquations.1 j
      calc
        _ ≤ |(eval v (M.eqn j) : ℝ)| := by exact_mod_cast hwsize j
        _ ≤ Real.exp ((A + 2006 * M.D) * L) :=
          evalBound hℓ (by positivity) _ hf.1.totalDegree_le (fun e _ => hf.2.2.1 e) v hvsize
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by unfold B; linarith [Nat.cast_nonneg (α := ℝ) k]) hL)
    obtain ⟨hqm, hm, hd⟩ := digitBound hℓ k
    have hb : (m : ℝ) + k * (q : ℝ) ^ (k + 1) ≤ Real.exp (B * L) := by
      simp only [m, q, Int.cast_pow, Int.cast_natCast]
      refine hd.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hL))
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ A)).trans
        (le_add_of_nonneg_right (by positivity))
    have hq : (q : ℝ) ≤ Real.exp (B * L) := by
      refine le_trans ?_ hb
      simpa only [m, q, Int.cast_pow, Int.cast_natCast] using hqm.trans hm
    refine (Real.log_le_iff_le_exp (by positivity)).mpr
      (max_le (Real.one_le_exp_iff.mpr (by change 0 ≤ B * L; positivity))
        (packBound (Real.exp_pos _).le ((hmod θ (by positivity : 0 < q)).trans hq)
          (fun i r => ?_) ?_ hwle))
    · exact le_trans (by exact_mod_cast hdsize i r) hb
    · rwa [abs_of_nonneg (by positivity : 0 ≤ (q : ℝ))]

/-- Zhang–Xuan v3, §6.1, p. 22, (6.3) and §8.1, p. 28, (8.4).
The dense input bound gives D ≤ 3s². Absorb both costs using the same
binary logarithm, independently of the input and point. -/
theorem labelCost (hv : M.Valid c a) (k : ℕ) :
    let x := (c.size : ℝ) + 2
    let e := a + 2 + Nat.clog 2 (3 * k + 10000)
    (k : ℝ) * x ^ a ≤ x ^ e ∧
      3 * (k : ℝ) + 2004 + x ^ a + 2006 * M.D ≤ x ^ e := by
  intro x e
  have hs : c.F.totalDegree + 1 ≤ c.size := (Elimination.denseBounds c.F).1
  have hd : M.D ≤ 3 * c.size ^ 2 := by
    rw [sq, ← mul_assoc]
    exact hv.degree.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega))
  have hx : 2 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx1 : 1 ≤ x := by linarith
  let b := Nat.clog 2 (3 * k + 10000)
  have hb : 3 * (k : ℝ) + 10000 ≤ x ^ b := calc
    _ ≤ (2 : ℝ) ^ b := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (3 * k + 10000)
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  let U := x ^ (a + 2)
  have hu : 1 ≤ U := one_le_pow₀ hx1
  have ha : x ^ a ≤ U := pow_le_pow_right₀ hx1 (by omega : a ≤ a + 2)
  have hD : (M.D : ℝ) ≤ 3 * U := calc
    _ ≤ 3 * (c.size : ℝ) ^ 2 := by exact_mod_cast hd
    _ ≤ 3 * x ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right (by norm_num)) _) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega : 2 ≤ a + 2)) (by norm_num)
  have hbudget : (3 * (k : ℝ) + 10000) * U ≤ x ^ e := by
    rw [show e = a + 2 + b from rfl, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  constructor
  · refine le_trans ?_ hbudget
    have hkn := Nat.cast_nonneg (α := ℝ) k
    have hk : (k : ℝ) ≤ 3 * k + 10000 := by linarith only [hkn]
    exact mul_le_mul hk ha (by positivity) (hkn.trans hk)
  · have hc := le_mul_of_one_le_right
      (show 0 ≤ 3 * (k : ℝ) + 2004 by linarith only [Nat.cast_nonneg (α := ℝ) k]) hu
    exact le_trans (by linarith only [ha, hD, hc, hu]) hbudget

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2)–(6.3) and §8.1, p. 28, (8.4).
Intersect the two tails at one fixed exponent. Each term uses one
target, with every auxiliary label congruent to that target. -/
theorem eventuallyLabels (P : Profile) (c : ℕ → PointOnCurve) (M : ℕ → Model) (a : ℕ)
    (hv : ∀ᶠ i in atTop, (M i).Valid (c i) a) (hg : Outgrows c M) :
    let e := a + 2 + Nat.clog 2 (3 * P.k + 10000)
    ∀ᶠ i in atTop,
      let m := M i
      let θ := ⌈Real.exp (m.height / P.k)⌉₊
      ∃ d : Fin 4 → Fin (P.k + 1) → ℤ, (∀ j r, |d j r| < θ) ∧
        (∀ j, ∑ r, d j r * (θ : ℤ) ^ r.val = m.X j) ∧
        let z := pack θ d 0 0
        (fun j => eval z (input P.k j)) = ![m.X 0, m.X 1, m.X 2, m.X 3, 0, 0, 0] ∧
        (∀ j, eval z (equation m P.k j) = 0) ∧
        Real.log (max 1 (Probe.labelSize z)) ≤ m.height / P.k + 1 ∧
        Probe.labelSize z ≤ Real.exp (2 * H m / P.k) ∧
        ∀ ℓ : ℕ, ℓ.Prime → ∃ z' : Fin (4 * (P.k + 1) + 4) → ℤ,
          (∀ j, eval z' (equation m P.k j) = 0) ∧
          (∀ j, z' j ≡ z j [ZMOD (ℓ : ℤ) ^ 2]) ∧
          Real.log (max 1 (Probe.labelSize z')) ≤
            ((((c i).size + 2) ^ e : ℕ) : ℝ) * (1 + Real.log ℓ) := by
  intro e
  refine (hv.and (hg e)).mono ?_
  rintro i ⟨hi, hh⟩
  intro m θ
  have hk : 0 < P.k := lt_trans (by decide : 0 < 10 ^ 8) P.klarge
  obtain ⟨hkA, hC⟩ := labelCost hi P.k
  obtain ⟨d, hd, he, hB, hQ, hlog, hz⟩ := target hi hk (hkA.trans_lt hh)
  refine ⟨d, hd, he, hB, hQ, hlog, hz, fun ℓ hℓ => ?_⟩
  obtain ⟨z', hQ', hmod, hsize⟩ := auxiliary hi θ d he ℓ hℓ
  refine ⟨z', hQ', hmod, hsize.trans ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_right hC
    (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hℓ.pos : (1 : ℝ) ≤ ℓ)))

end SmaleB.DigitLabel
