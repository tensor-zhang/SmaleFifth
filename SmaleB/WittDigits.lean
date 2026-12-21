import SmaleB.DigitLabels
import SmaleB.TargetInverse

/-!
# Witt substitution for digit labels

Zhang–Xuan v3, §2.1 and §§6.1–6.2. Work integrally until division by
the prime is complete. Only the coefficients of the ordinary variables
are changed in the six-error identity.
-/

noncomputable section
namespace SmaleB.WittDigits

open MvPolynomial WittJet TargetJet
open SixStep (ev evMap evFrob cross crossIdentity)
open DigitLabel (input index)

variable {f p k n m d d' b b' : ℕ}

local notation "D" => MvPolynomial (Fin f × Fin 2) ℤ

/-- §2.1, p. 5. Evaluate on the first coordinates. -/
def first : MvPolynomial (Fin f) ℤ →+* D := ev (fun i => X (i, 0))

/-- §2.1, p. 5. Divide the ghost difference coefficientwise over ℤ. -/
def second (p : ℕ) (F : MvPolynomial (Fin f) ℤ) : D :=
  let L := ev (fun i => X (i, 0) ^ p + (p : D) * X (i, 1)) F - first F ^ p
  ∑ e ∈ L.support, monomial e (L.coeff e / (p : ℤ))

/-- Zhang–Xuan v3, §2.1, p. 5. Frobenius kills the ghost difference
modulo p, so every integral division in the second coordinate is exact. -/
theorem ghost [Fact p.Prime] (F : MvPolynomial (Fin f) ℤ) :
    first F ^ p + (p : D) * second p F =
      ev (fun i => X (i, 0) ^ p + (p : D) * X (i, 1)) F := by
  let ρ := MvPolynomial.map (σ := Fin f × Fin 2) (Int.castRingHom (ZMod p))
  let L := ev (fun i => X (i, 0) ^ p + (p : D) * X (i, 1)) F - first F ^ p
  have hz : ρ L = 0 := by
    unfold L first
    rw [map_sub, map_pow, evMap, evMap]
    simp only [map_add, map_mul, map_pow, map_natCast, CharP.cast_eq_zero _ p,
      zero_mul, add_zero, evFrob, sub_self]
  have hd (e) : (p : ℤ) ∣ L.coeff e := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change Int.castRingHom (ZMod p) (L.coeff e) = 0
    rw [← coeff_map]
    change (ρ L).coeff e = 0
    simp [hz]
  rw [add_comm, ← eq_sub_iff_add_eq]
  change (p : D) * (∑ e ∈ L.support, monomial e (L.coeff e / (p : ℤ))) = L
  conv_rhs => rw [L.as_sum]
  rw [Finset.mul_sum, ← map_natCast (C : ℤ →+* D)]
  apply Finset.sum_congr rfl
  intro e _
  rw [C_mul_monomial, Int.mul_ediv_cancel' (hd e)]

/-- Zhang–Xuan v3, §2.1, p. 5. Cancel p over ℤ in the ghost formulas.
The product of the two second coordinates still has a factor of p. -/
theorem secondLaws (p : ℕ) [Fact p.Prime] (F G : MvPolynomial (Fin f) ℤ) :
    second p (0 : MvPolynomial (Fin f) ℤ) = 0 ∧
    (∀ i : Fin f, second p (X i) = X (i, 1)) ∧
    second p (F + G) = second p F + second p G - cross p (first F) (first G) ∧
    second p (F * G) = first F ^ p * second p G + first G ^ p * second p F +
      (p : D) * second p F * second p G := by
  have hp := (Fact.out : p.Prime).ne_zero
  have unique (H : MvPolynomial (Fin f) ℤ) (v : D)
      (h : first H ^ p + (p : D) * v =
        ev (fun i => X (i, 0) ^ p + (p : D) * X (i, 1)) H) : second p H = v :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp : (p : D) ≠ 0)
      (add_left_cancel ((ghost H).trans h.symm))
  refine ⟨unique _ _ (by simp [hp]), fun i => unique _ _ ?_, unique _ _ ?_, unique _ _ ?_⟩
  · simp [first, ev]
  · rw [map_add, map_add, crossIdentity, ← ghost, ← ghost]
    ring
  · rw [map_mul, map_mul, ← ghost, ← ghost]
    ring

/-- §6.1, p. 22. Simultaneous bounds on weight and total second-slot degree. -/
def Bound (d b : ℕ) (P : Scalar f p) : Prop :=
  ∀ e ∈ P.support, weight p e ≤ d ∧ (∑ i : Fin f, e (i, 1)) ≤ b

section Bounds
variable {P Q : Scalar f p}

/-- Enlarge the two bounds independently. -/
theorem Bound.mono (h : Bound d b P) (hd : d ≤ d') (hb : b ≤ b') : Bound d' b' P :=
  fun e he => ⟨(h e he).1.trans hd, (h e he).2.trans hb⟩

/-- A scalar contributes to neither degree. -/
theorem boundConst (c : ZMod p) : Bound 0 0 (C c : Scalar f p) := by
  intro e he
  refine ⟨degreeConst c e he, ?_⟩
  rw [mem_support_iff, coeff_C] at he
  split at he
  · subst e
    simp
  · contradiction

/-- The second-slot degree of a variable is its slot index. -/
theorem boundVar (p : ℕ) (v : Fin f × Fin 2) : Bound (p ^ v.2.val) v.2.val (X v : Scalar f p) := by
  intro e he
  have h : Finsupp.single v 1 = e := by
    by_contra hn
    exact mem_support_iff.mp he (by simp [coeff_X, hn])
  subst e
  refine ⟨by simp [weight], ?_⟩
  obtain ⟨i, j⟩ := v
  fin_cases j <;> simp [Finsupp.single_apply]

/-- Each supported exponent occurs in a summand. -/
theorem Bound.add (h : Bound d b P) (g : Bound d b Q) : Bound d b (P + Q) :=
  fun e he => (Finset.mem_union.mp (support_add he)).elim (h e) (g e)

/-- Subtraction can only shrink the union of the supports. -/
theorem Bound.sub (h : Bound d b P) (g : Bound d b Q) : Bound d b (P - Q) :=
  fun e he => (Finset.mem_union.mp (support_sub _ _ _ he)).elim (h e) (g e)

/-- Add both gradings on the two exponents of a convolution. -/
theorem Bound.mul (h : Bound d b P) (g : Bound d' b' Q) :
    Bound (d + d') (b + b') (P * Q) := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  simp only [weightAdd, Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨Nat.add_le_add (h x hx).1 (g y hy).1, Nat.add_le_add (h x hx).2 (g y hy).2⟩

/-- Powers repeat the costs with multiplicity. -/
theorem Bound.pow (h : Bound d b P) (r : ℕ) : Bound (r * d) (r * b) (P ^ r) := by
  induction r with
  | zero => simpa using boundConst (f := f) (1 : ZMod p)
  | succ r ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- §2.1, p. 5. The two exponents in each term of the carry sum to p. -/
theorem boundCross (h : Bound d 0 P) (g : Bound d 0 Q) :
    Bound (p * d) 0 (cross p P Q) := by
  intro e he
  obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp (support_sum he)
  have ht := ((boundConst (f := f) ((p.choose i / p : ℕ) : ZMod p)).mul
    (h.pow (p - i))).mul (g.pow i)
  rw [zero_add, ← Nat.add_mul, Nat.sub_add_cancel (Finset.mem_Ico.mp hi).2.le] at ht
  simpa using ht e hei

end Bounds

/-- §6.1, p. 22, after (6.3). The first slot uses only first variables,
and the second is affine-linear in the entire family of second variables. -/
def PairBound (p d : ℕ) (F : MvPolynomial (Fin f) ℤ) : Prop :=
  Bound d 0 (MvPolynomial.map (Int.castRingHom (ZMod p)) (first F)) ∧
  Bound (p * d) 1 (MvPolynomial.map (Int.castRingHom (ZMod p)) (second p F))

section Pairs
variable [Fact p.Prime] {F G : MvPolynomial (Fin f) ℤ}

/-- §2.1, p. 5. The carry in addition has no second variables. -/
theorem PairBound.add (h : PairBound p d F) (g : PairBound p d G) :
    PairBound p d (F + G) := by
  unfold PairBound
  rw [map_add, map_add, (secondLaws p F G).2.2.1, map_sub, map_add]
  refine ⟨h.1.add g.1, (h.2.add g.2).sub ?_⟩
  simpa [cross] using (boundCross h.1 g.1).mono le_rfl (Nat.zero_le 1)

/-- §2.1, p. 5. Reduction removes the product of the two second slots. -/
theorem PairBound.mul (h : PairBound p d F) (g : PairBound p d' G) :
    PairBound p (d + d') (F * G) := by
  unfold PairBound
  rw [map_mul, map_mul, (secondLaws p F G).2.2.2]
  refine ⟨h.1.mul g.1, ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast, CharP.cast_eq_zero _ p, zero_mul,
    add_zero, Nat.mul_add]
  exact (by simpa using (h.1.pow p).mul g.2 :
    Bound (p * d + p * d') 1 _).add (by simpa [Nat.add_comm] using (g.1.pow p).mul h.2)

end Pairs

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2)–(6.3). Start each monomial
with its digit and multiply by θ one step at a time before adding. -/
theorem inputBound (p k : ℕ) [Fact p.Prime] (i : Fin 7) : PairBound p (k + 1) (input k i) := by
  let l := 4 * (k + 1) + 4
  have laws := secondLaws p (0 : MvPolynomial (Fin l) ℤ) 0
  have var (j : Fin l) : PairBound p 1 (X j) := by
    unfold PairBound
    rw [laws.2.1]
    simpa [first, ev] using And.intro (boundVar p (j, 0)) (boundVar p (j, 1))
  have mono {r : ℕ} {H : MvPolynomial (Fin l) ℤ} (h : PairBound p r H) (hr : r ≤ k + 1) :
      PairBound p (k + 1) H :=
    ⟨h.1.mono hr le_rfl, h.2.mono (Nat.mul_le_mul_left p hr) le_rfl⟩
  have digit (j : Fin l) (r : ℕ) : PairBound p (1 + r)
      (X j * X (index k (.inr 0)) ^ r) := by
    induction r with
    | zero => simpa using var j
    | succ r ih =>
      rw [pow_succ, ← mul_assoc]
      exact ih.mul (var _)
  have block (a : Fin 4) (s : Finset (Fin (k + 1))) : PairBound p (k + 1)
      (∑ r ∈ s, X (index k (.inl (a, r))) * X (index k (.inr 0)) ^ r.val) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      unfold PairBound
      rw [laws.1]
      simp [Bound]
    | @insert r s hr ih =>
      rw [Finset.sum_insert hr]
      exact (mono (digit _ _) (by omega)).add ih
  have extra (j : Fin 4) := mono (var (index k (.inr j))) (by omega)
  fin_cases i <;> simp [input, block, extra]

/-- §6.1, p. 22, (6.2). The fourteen slot images are independent of the label. -/
def slot (p k : ℕ) (v : Fin 7 × Fin 2) : Scalar (4 * (k + 1) + 4) p :=
  MvPolynomial.map (Int.castRingHom (ZMod p))
    (if v.2 = 0 then first (input k v.1) else second p (input k v.1))

/-- Zhang–Xuan v3, §6.1, p. 22, after (6.3). Bound both slots, commute
Frobenius with the first, and keep both coordinates of u, w₀ and w₁. -/
theorem slotSpec (p k : ℕ) [Fact p.Prime] :
    (∀ v, Bound ((k + 1) * p ^ v.2.val) v.2.val (slot p k v)) ∧
    (∀ i, slot p k (i, 0) ^ p =
      ev (fun t => (X (t, 0) : Scalar (4 * (k + 1) + 4) p) ^ p) (input k i)) ∧
    ∀ (a : Fin 3) (j : Fin 2), slot p k (⟨4 + a.val, by omega⟩, j) =
      X (index k (.inr ⟨1 + a.val, by omega⟩), j) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j⟩
    have h := inputBound p k i
    fin_cases j
    · simpa [slot] using h.1
    · simpa [slot, Nat.mul_comm] using h.2
  · intro i
    simp only [slot, ↓reduceIte, first, evMap, map_X, evFrob]
  · intro a j
    have he : input k ⟨4 + a.val, by omega⟩ = X (index k (.inr ⟨1 + a.val, by omega⟩)) := by
      fin_cases a <;> rfl
    have hx := (secondLaws p (input k 0) 0).2.1
    fin_cases j <;> simp [slot, he, first, ev, hx]

/-- §2.1, p. 5, Definition 2.1. Integral filtration before reduction. -/
def High (p n : ℕ) (P : D) : Prop := ∀ e ∈ P.support, n ≤ weight p e

section Filtration
variable {P Q : MvPolynomial (Fin f × Fin 2) ℤ}

/-- Addition preserves the common minimum. -/
theorem High.add (h : High p n P) (g : High p n Q) : High p n (P + Q) :=
  fun e he => (Finset.mem_union.mp (support_add he)).elim (h e) (g e)

/-- Subtraction preserves the common minimum. -/
theorem High.sub (h : High p n P) (g : High p n Q) : High p n (P - Q) :=
  fun e he => (Finset.mem_union.mp (support_sub _ _ _ he)).elim (h e) (g e)

/-- The two minimum weights add in a product. -/
theorem High.mul (h : High p n P) (g : High p m Q) : High p (n + m) (P * Q) := by
  intro e he
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  rw [weightAdd]
  exact Nat.add_le_add (h x hx) (g y hy)

/-- Repeated multiplication gives the minimum for a power. -/
theorem High.pow (h : High p n P) (r : ℕ) : High p (r * n) (P ^ r) := by
  induction r with
  | zero => simp [High]
  | succ r ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- §2.1, p. 5. Expand the difference of products to propagate the
minimum from the variables to the evaluation of any polynomial. -/
theorem highEval {σ : Type} {x : σ → D} {z : σ → ℤ}
    (h : ∀ i, High p n (x i - C (z i))) (F : MvPolynomial σ ℤ) :
    High p n (ev x F - C (eval z F)) := by
  have times {A : D} (ha : High p n A) (B : D) : High p n (A * B) :=
    ha.mul (m := 0) (fun _ _ => Nat.zero_le _)
  induction F using MvPolynomial.induction_on with
  | C c => simp [ev, High]
  | add F G hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X F i hf =>
    rw [map_mul, map_mul, map_mul, eval_X, ev, eval₂Hom_X']
    convert (times hf (x i)).add (times (h i) (C (eval z F))) using 1
    unfold ev
    ring

/-- §2.1, p. 5. Cancel p on integral coefficients before shrinking
the support by reduction to the residue field. -/
theorem cancelReduce [Fact p.Prime] (h : High p n ((p : D) * P)) :
    OrderAtLeast n (MvPolynomial.map (Int.castRingHom (ZMod p)) P) := by
  intro e he
  apply h
  rw [mem_support_iff, ← map_natCast (C : ℤ →+* D), coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (mem_support_iff.mp (support_map_subset _ _ he))

end Filtration

/-- §2.1, p. 5, Definition 2.1. Lift both slots of Witt translation
using the integer Fermat quotient and the integral carry. -/
def integralTranslate (p : ℕ) (z : Fin f → ℤ) : D →+* D :=
  (bind₁ (fun v : Fin f × Fin 2 =>
    let a := z v.1
    if v.2 = 0 then C a + X (v.1, 0) else
      C ((a - a ^ p) / (p : ℤ)) + X (v.1, 1) - cross p (C a) (X (v.1, 0)))).toRingHom

/-- Zhang–Xuan v3, §2.1, p. 5, Definition 2.1. The integral lift
reduces to translation. Its mixed terms cancel in the second ghost. -/
theorem translateGhost (p : ℕ) [Fact p.Prime] (z : Fin f → ℤ) :
    let T := integralTranslate p z
    let ρ := MvPolynomial.map (σ := Fin f × Fin 2) (Int.castRingHom (ZMod p))
    (∀ P, ρ (T P) = bind₁ (translateVar p z) (ρ P)) ∧
    ∀ i : Fin f, let g := X (i, 0) ^ p + (p : D) * X (i, 1)
      T g = C (z i) + g ∧ High p 1 (T (X (i, 0)) - C (z i)) ∧ High p p (T g - C (z i)) := by
  intro T ρ
  constructor
  · intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [T, ρ, integralTranslate]
    | add P Q h g => rw [map_add, map_add, h, g, map_add, map_add]
    | mul_X P v h =>
      rw [map_mul, map_mul, h, map_mul, map_mul]
      congr 1
      obtain ⟨i, j⟩ := v
      fin_cases j <;> simp [T, ρ, integralTranslate, translateVar, cross]
  intro i g
  have hd := Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self (Fact.out : p.Prime) (z i))
  have hc : (p : D) * C ((z i - z i ^ p) / (p : ℤ)) = C (z i) - C (z i) ^ p := by
    rw [← map_natCast (C : ℤ →+* D), ← map_mul, Int.mul_ediv_cancel' hd, map_sub, map_pow]
  have hg : T g = C (z i) + g := by
    simp at hc
    simp [g, T, integralTranslate]
    rw [crossIdentity, mul_sub, mul_add, hc]
    ring
  have hx (j : Fin 2) : High p (p ^ j.val) (X (i, j) : D) := by
    intro e he
    rw [support_X, Finset.mem_singleton] at he
    subst e
    simp [weight]
  refine ⟨hg, ?_, ?_⟩
  · simpa [T, integralTranslate] using hx 0
  · rw [hg, add_sub_cancel_left]
    have h₀ : High p p ((X (i, 0) : D) ^ p) := by simpa using (hx 0).pow p
    have h₁ : High p p (X (i, 1) : D) := by simpa using hx 1
    unfold g
    rw [mul_comm (p : D)]
    exact h₀.add (h₁.mul (m := 0) (fun _ _ => Nat.zero_le _))

/-- Zhang–Xuan v3, §2.1, p. 5, Definition 2.1. Subtract the integer
center in Witt coordinates. The positive carry restores the first
increment's pth power in the ghost difference. -/
theorem centeredOrder (p : ℕ) [Fact p.Prime] (z : Fin f → ℤ) (F : MvPolynomial (Fin f) ℤ) :
    let T := integralTranslate p z
    let a := eval z F
    let A := T (first F) - C a
    let B := T (second p F) - C ((a - a ^ p) / (p : ℤ)) + cross p (C a) A
    let ρ := MvPolynomial.map (σ := Fin f × Fin 2) (Int.castRingHom (ZMod p))
    OrderAtLeast 1 (ρ A) ∧ OrderAtLeast p (ρ B) := by
  intro T a A B ρ
  let g (i : Fin f) := X (i, 0) ^ p + (p : D) * X (i, 1)
  have tr := (translateGhost p z).2
  have ha : High p 1 A := by
    unfold A first
    rw [evMap]
    exact highEval (fun i => (tr i).2.1) F
  refine ⟨fun e he => ha e (support_map_subset _ _ he), cancelReduce ?_⟩
  have hg : High p p (T (ev g F) - C a) := by
    rw [evMap]
    exact highEval (fun i => (tr i).2.2) F
  have hd := Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self (Fact.out : p.Prime) a)
  have hc : (p : D) * C ((a - a ^ p) / (p : ℤ)) = C a - C a ^ p := by
    rw [← map_natCast (C : ℤ →+* D), ← map_mul, Int.mul_ediv_cancel' hd, map_sub, map_pow]
  have hid : (p : D) * B = T (ev g F) - C a - A ^ p := by
    have hU : T (first F) = C a + A := by unfold A; abel
    unfold B g
    rw [← ghost, map_add, map_pow, map_mul, map_natCast, hU, crossIdentity, mul_add,
      mul_sub, hc]
    ring
  rw [hid]
  exact hg.sub (by simpa using ha.pow p)

/-- §6.1, p. 22, (6.2). Recover the seven increments, substitute the
digit slots, then translate at the label. -/
def increment (p : ℕ) (z : Fin (4 * (k + 1) + 4) → ℤ) (v : Fin 7 × Fin 2) :
    Scalar (4 * (k + 1) + 4) p :=
  bind₁ (translateVar p z) (bind₁ (slot p k)
    (inverseVar p (fun i => eval z (input k i)) v))

/-- Zhang–Xuan v3, §2.1, p. 5 and §6.1, p. 22, (6.2). The two
substituted inverse slots reduce the two centered integral polynomials. -/
theorem incrementOrder (p : ℕ) [Fact p.Prime] (z : Fin (4 * (k + 1) + 4) → ℤ)
    (v : Fin 7 × Fin 2) : OrderAtLeast (p ^ v.2.val) (increment p z v) := by
  obtain ⟨i, j⟩ := v
  obtain ⟨h₀, h₁⟩ := centeredOrder p z (input k i)
  have ht := (translateGhost p z).1
  fin_cases j
  · simpa [increment, inverseVar, slot, ht] using h₀
  · simpa [increment, inverseVar, slot, cross, ht] using h₁

/-- §2.1, p. 5, Definition 2.1. Order is preserved when every slot
is replaced by a polynomial of order at least the slot's weight. -/
theorem orderBind {l : ℕ} {s : Fin l × Fin 2 → Scalar f p} {P : Scalar l p}
    (hs : ∀ v, OrderAtLeast (p ^ v.2.val) (s v)) (hP : OrderAtLeast n P) :
    OrderAtLeast n (bind₁ s P) := by
  rw [P.as_sum, map_sum]
  apply orderSum
  intro e he
  rw [bind₁_monomial]
  have power (v : Fin l × Fin 2) (r : ℕ) :
      OrderAtLeast (r * p ^ v.2.val) (s v ^ r) := by
    induction r with
    | zero => simp [OrderAtLeast]
    | succ r ih => simpa only [pow_succ, Nat.succ_mul] using orderMul ih (hs v)
  have prod (t : Finset (Fin l × Fin 2)) :
      OrderAtLeast (∑ v ∈ t, e v * p ^ v.2.val) (∏ v ∈ t, s v ^ e v) := by
    induction t using Finset.induction_on with
    | empty => simp [OrderAtLeast]
    | @insert v t hv ih =>
      rw [Finset.sum_insert hv, Finset.prod_insert hv]
      exact orderMul (power v _) ih
  have hm := orderMul (a := 0) (Q := (C (P.coeff e) : Scalar f p))
    (fun _ _ => Nat.zero_le _) (prod e.support)
  rw [Nat.zero_add] at hm
  exact fun x hx => (hP e he).trans (hm x hx)

/-- Zhang–Xuan v3, §2.1, p. 5, Definition 2.1 and §6.2, p. 23, (6.7).
Undo translation on the input before substitution. The floor plus one
in the order criterion retains equality at the real cutoff. -/
theorem pullJet [Fact p.Prime] {u : ℝ} (hu : 0 ≤ u) (z : Fin (4 * (k + 1) + 4) → ℤ)
    {P Q : Scalar 7 p} (h : congruent (fun i => eval z (input k i)) u P Q) :
    congruent z u (bind₁ (slot p k) P) (bind₁ (slot p k) Q) := by
  let a := fun i => eval z (input k i)
  have undo (R : Scalar 7 p) : bind₁ (inverseVar p a) (bind₁ (translateVar p a) R) = R := by
    have H : (fun v => bind₁ (inverseVar p a) (translateVar p a v)) = X := by
      funext ⟨i, j⟩
      fin_cases j
      · simp [translateVar, inverseVar]
      · simp [translateVar, inverseVar]
        abel
    rw [bind₁_bind₁, H, bind₁_X_left]
    rfl
  rw [jetCriterion hu, ← map_sub]
  have H := orderBind (incrementOrder p z) ((jetCriterion hu a P Q).mp h)
  have comp (R : Scalar 7 p) : bind₁ (increment p z) R =
      bind₁ (translateVar p z) (bind₁ (slot p k) (bind₁ (inverseVar p a) R)) := by
    conv_rhs => arg 2; rw [bind₁_bind₁]
    rw [bind₁_bind₁]
    rfl
  rwa [comp, undo] at H

/-- Zhang–Xuan v3, §2.1, p. 5, Definition 2.1. Both increments have
zero constant term, so every mixed term in the inverse carry vanishes. -/
theorem slotCenter (p : ℕ) [Fact p.Prime] (z : Fin (4 * (k + 1) + 4) → ℤ) (i : Fin 7) :
    let a := eval z (input k i)
    constantCoeff (bind₁ (translateVar p z) (slot p k (i, 0))) = (a : ZMod p) ∧
    constantCoeff (bind₁ (translateVar p z) (slot p k (i, 1))) =
      (((a - a ^ p) / (p : ℤ) : ℤ) : ZMod p) := by
  intro a
  have hz (j : Fin 2) : constantCoeff (increment p z (i, j)) = 0 := by
    rw [constantCoeff_eq]
    by_contra h
    have hw := incrementOrder p z (i, j) 0 (mem_support_iff.mpr h)
    exact (not_le.mpr (pow_pos (Fact.out : p.Prime).pos j.val)) (by simpa [weight] using hw)
  have h₀ := hz 0
  simp [increment, inverseVar, sub_eq_zero] at h₀
  refine ⟨h₀, ?_⟩
  have h₁ := hz 1
  simp [increment, inverseVar, h₀] at h₁
  rw [Finset.sum_eq_zero, add_zero, sub_eq_zero] at h₁
  · exact h₁
  · intro j hj
    rw [zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1), mul_zero]

/-- Zhang–Xuan v3, §6.1, p. 22, (6.2). Add the costs of the substituted
powers. Only the first bound acquires the digit-length factor. -/
theorem monomialBound (k : ℕ) [Fact p.Prime] (e : Fin 7 × Fin 2 →₀ ℕ) (c : ZMod p) :
    Bound ((k + 1) * weight p e) (∑ i : Fin 7, e (i, 1))
      (bind₁ (slot p k) (monomial e c)) := by
  rw [bind₁_monomial]
  have prod (s : Finset (Fin 7 × Fin 2)) :
      Bound ((k + 1) * ∑ v ∈ s, e v * p ^ v.2.val) (∑ v ∈ s, e v * v.2.val)
        (∏ v ∈ s, slot p k v ^ e v) := by
    induction s using Finset.induction_on with
    | empty => simpa using boundConst (f := 4 * (k + 1) + 4) (1 : ZMod p)
    | @insert v s hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv, Finset.sum_insert hv,
        Nat.mul_add (k + 1), mul_left_comm (k + 1) (e v)]
      exact (((slotSpec p k).1 v).pow _).mul ih
  have hv : (∑ v ∈ e.support, e v * v.2.val) = ∑ i : Fin 7, e (i, 1) := by
    change (e.sum fun v r => r * v.2.val) = _
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h := (boundConst c).mul (prod e.support)
  rw [zero_add, zero_add, hv] at h
  exact h

/-- §6.2, p. 23, (6.4). Keep the full cone and pencil variables outside. -/
abbrev Poly (M : Model) (p k : ℕ) :=
  MvPolynomial (Errors.Ordinary M) (Scalar (4 * (k + 1) + 4) p)

/-- §6.2, p. 23, (6.7). Apply the same slot substitution to each coefficient. -/
def pull (M : Model) (p k : ℕ) : Errors.Poly M p →+* Poly M p k :=
  MvPolynomial.map (bind₁ (slot p k)).toRingHom

variable {M : Model} {N : ℕ}

/-- §6.2, pp. 23–24, Lemma 6.1. The cost is imposed on each product. -/
def Cost (N : ℕ) (P : Poly M p k) : Prop :=
  P.totalDegree ≤ N ∧ ∀ m ∈ P.support, Bound ((k + 1) * (N + 1) * p) 1 (P.coeff m)

/-- Zhang–Xuan v3, §6.2, pp. 23–24, (6.7). The ordinary support shrinks.
Inside each coefficient, count the second variables with weight p. -/
theorem pullCost (k : ℕ) [Fact p.Prime] {P : Errors.Poly M p} (h : Errors.Cost M p N P) :
    Cost N (pull M p k P) := by
  have sub : (pull M p k P).support ⊆ P.support := support_map_subset _ _
  refine ⟨(Finset.sup_mono sub).trans h.1, ?_⟩
  intro m hm
  rw [pull, coeff_map]
  change Bound _ _ (bind₁ (slot p k) (P.coeff m))
  rw [(P.coeff m).as_sum, map_sum]
  intro x hx
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp (support_sum hx)
  obtain ⟨h₀, h₁⟩ := h.2 m (sub hm) e he
  have hw : weight p e ≤ (N + 1) * p := by
    unfold weight
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, mul_one, Finset.sum_add_distrib, ← Finset.sum_mul, Nat.succ_mul]
    exact Nat.add_le_add h₀ (by simpa using Nat.mul_le_mul_right p h₁)
  rw [Nat.mul_assoc]
  exact (monomialBound k e ((P.coeff m).coeff e)).mono (Nat.mul_le_mul_left _ hw) h₁ x hxe

/-- Zhang–Xuan v3, §6.2, p. 23, (6.6). The projected cone coordinates
are unchanged. Apply Frobenius to the four inputs and pass u through. -/
theorem pullTerm (M : Model) (p k : ℕ) [Fact p.Prime] (i : Fin 6) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    pull M p k (Errors.term M p i) =
      if hi : i.val < 4 then
        C (ev (fun t => (X (t, 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
          (input k (i.castLE (by decide)))) - Y ⟨i.val, hi⟩
      else if i = 4 then C ((X (index k (.inr 1), 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
      else (M.c : Poly M p k) - X (.inr 0) * Y 0 ^ 100 - X (.inr 1) * Y 1 ^ 100 := by
  intro Y
  have hy (j) : pull M p k (Errors.coneCoord M p j) = Y j := by
    simp [pull, Errors.coneCoord, Y, Model.project]
  have hs (j) : pull M p k (Errors.slot M p j 0) = C (slot p k (j, 0)) := by
    simp [pull, Errors.slot]
  unfold Errors.term
  split
  · rw [map_sub, map_pow, hy, hs, ← map_pow, (slotSpec p k).2.1]
  · split
    · have hu : slot p k (4, 0) = X (index k (.inr 1), 0) := (slotSpec p k).2.2 0 0
      rw [map_pow, hs, hu, map_pow]
    · rw [map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, hy, hy]
      simp [pull]

/-- Zhang–Xuan v3, §6.2, pp. 23–24, Lemma 6.1, (6.4)–(6.7).
Map the given identity modulo the extended cone ideal. Choose all six
multipliers and the remainder before testing any integral label. -/
theorem pullDecomposition (k : ℕ) [Fact p.Prime] {A : Fin 2 → LocalChart.Poly M p}
    (h : Errors.Decomposition M p N A) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A 0)
    let Pᵦ := Y 0 ^ 100 * (X (.inr 0) * chart (A 0) + X (.inr 1) * chart (A 1))
    let e := fun i : Fin 6 =>
      if hi : i.val < 4 then
        C (ev (fun t => (X (t, 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
          (input k (i.castLE (by decide)))) - Y ⟨i.val, hi⟩
      else if i = 4 then C ((X (index k (.inr 1), 0) : Scalar (4 * (k + 1) + 4) p) ^ p)
      else (M.c : Poly M p k) - X (.inr 0) * Y 0 ^ 100 - X (.inr 1) * Y 1 ^ 100
    ∃ r ≤ N, ∃ (L : Fin 6 → Poly M p k) (E : Poly M p k),
      Λ ^ r * (Pᵦ - Pₐ) - ((∑ i, L i * e i) + E) ∈
        Ideal.map (pull M p k) (Errors.coneIdeal M p) ∧
      (∀ i, Cost N (L i * e i)) ∧ Cost N E ∧
      ∀ z, (∀ j, eval z (DigitLabel.equation M k j) = 0) → ∀ m,
        congruent z ((p : ℝ) / 1000) (E.coeff m) 0 := by
  intro Y chart Λ Pₐ Pᵦ e
  obtain ⟨r, hr, L, E, hid, hl, he, hz⟩ := h
  have ht (i) : pull M p k (Errors.term M p i) = e i := pullTerm M p k i
  have hd : pull M p k (Errors.rhsDifference M p A) = Pᵦ - Pₐ := by
    simp [Errors.rhsDifference, Pᵦ, Pₐ, chart, pull, Errors.coneCoord, Y, Model.project]
  refine ⟨r, hr, fun i => pull M p k (L i), pull M p k E, ?_, ?_, pullCost k he, ?_⟩
  · have hi := Ideal.mem_map_of_mem (pull M p k) hid
    simp only [map_sub, map_mul, map_pow, hd, map_add, map_sum, ht] at hi
    exact hi
  · intro i
    rw [← ht, ← map_mul]
    exact pullCost k (hl i)
  · intro z hzm m
    have hj := pullJet (by positivity : (0 : ℝ) ≤ (p : ℝ) / 1000) z
      (hz _ ((DigitLabel.allowedIff M z).mp hzm) m)
    rw [map_zero] at hj
    rw [pull, coeff_map]
    exact hj

/-- §6.2, p. 23, (6.4). Evaluate the translated coefficients at zero
and the full ordinary coordinates at the prescribed integral lift. -/
def value (M : Model) (p : ℕ) (z : Fin (4 * (k + 1) + 4) → ℤ) : Poly M p k →+* ZMod p :=
  eval₂Hom (constantCoeff.comp (bind₁ (translateVar p z)).toRingHom)
    (Sum.elim (fun i => (M.Y i : ZMod p)) (fun j => (M.b j : ZMod p)))

/-- Zhang–Xuan v3, §6.2, p. 23, (6.4). On chart variables the two
constant terms give the integer Witt point. Full cone variables use M.Y. -/
theorem valueChart (M : Model) (p : ℕ) [Fact p.Prime] {z : Fin (4 * (k + 1) + 4) → ℤ}
    (hz : (fun i => eval z (input k i)) = ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (F : LocalChart.Poly M p) :
    value M p z (pull M p k (Errors.substChart M p F)) = eval (LocalChart.point M p) F := by
  rw [SixStep.substEq]
  suffices (value M p z).comp ((pull M p k).comp (SixStep.φ M p)) = eval (LocalChart.point M p)
    from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [SixStep.φ, pull, value]
  · rintro (⟨i, j⟩ | i)
    · have he : eval z (input k (i.castLE (by decide))) = M.X i := by
        have h := congrFun hz (i.castLE (by decide))
        fin_cases i <;> exact h
      have h := slotCenter p z (i.castLE (by decide))
      dsimp only at h
      rw [he] at h
      fin_cases j
      · simpa [SixStep.φ, Errors.slot, pull, value, LocalChart.point] using h.1
      · simpa [SixStep.φ, Errors.slot, pull, value, LocalChart.point] using h.2
    · simp [SixStep.φ, pull, value, LocalChart.point]

variable {c : PointOnCurve} {a : ℕ}

/-- Zhang–Xuan v3, §3, (3.1) and §6.2, p. 23, (6.7). Each generator
vanishes at the integral lift, hence its image vanishes at every label. -/
theorem valueCone (hv : M.Valid c a) (p : ℕ) (z : Fin (4 * (k + 1) + 4) → ℤ) :
    Ideal.map (pull M p k) (Errors.coneIdeal M p) ≤ RingHom.ker (value M p z) := by
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro _ ⟨F, hF, rfl⟩
  change value M p z (pull M p k (ev (fun j => X (.inl j)) F)) = 0
  rw [evMap, evMap]
  have hY (j : M.Index) : value M p z (pull M p k (X (.inl j))) = (M.Y j : ZMod p) := by
    simp [pull, value]
  simp only [hY]
  change eval₂ (Int.castRingHom (ZMod p)) (Int.castRingHom (ZMod p) ∘ M.Y) F = 0
  rw [← eval₂_comp, (hv.bounds.2.1 F hF).2, map_zero]

/-- Zhang–Xuan v3, §6.2, p. 23, (6.4)–(6.7). At the fixed target,
the minor, X₀ and c survive reduction. Evaluate the pulled identity,
kill all six products and the remainder, then cancel the same Λ power. -/
theorem targetValue [Fact p.Prime] (hv : M.Valid c a)
    {z : Fin (4 * (k + 1) + 4) → ℤ}
    (hz : (fun i => eval z (input k i)) = ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ j, eval z (DigitLabel.equation M k j) = 0)
    {A : Fin 2 → LocalChart.Poly M p}
    (ha : LocalChart.Representatives M p A) (hd : Errors.Decomposition M p N A)
    (hp : max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs) < p) :
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A 0)
    let Pᵦ := Y 0 ^ 100 * (X (.inr 0) * chart (A 0) + X (.inr 1) * chart (A 1))
    let ε := value M p z
    ε Λ ≠ 0 ∧ ε Pᵦ = ε Pₐ ∧ ε Pₐ ≠ 0 := by
  intro Y chart Λ Pₐ Pᵦ ε
  obtain ⟨hc, hx, hm⟩ := (show M.c < p ∧ (M.X 0).natAbs < p ∧
      (eval M.X M.minor).natAbs < p from by simpa only [max_lt_iff] using hp)
  have nonzero (x : ℤ) (h : x ≠ 0) (h' : x.natAbs < p) : (x : ZMod p) ≠ 0 := by
    intro he
    have hle := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp he) h
    exact h'.not_ge (by simpa using hle)
  have hx₀ : M.X 0 ≠ 0 := by
    intro h
    have hb := hv.bounds.2.2.2.2.1
    rw [h, Int.cast_zero, abs_zero] at hb
    exact (Real.exp_pos _).not_ge hb
  have hY (i) : eval (LocalChart.point M p) (LocalChart.Y M p i) = (M.X i : ZMod p) := by
    rw [hv.bounds.2.2.2.1]
    simp [LocalChart.Y, LocalChart.point, Model.project]
  have hminor : eval (LocalChart.point M p)
      (LocalChart.liftFour M p M.minor (LocalChart.Y M p)) = (eval M.X M.minor : ZMod p) := by
    change eval (LocalChart.point M p) (ev (LocalChart.Y M p) M.minor) = _
    rw [evMap]
    simp only [hY]
    exact (eval₂_comp (Int.castRingHom (ZMod p)) M.X M.minor).symm
  have hΛ : ε Λ ≠ 0 := by
    unfold ε Λ chart
    rw [valueChart M p hz, LocalChart.lambda, map_mul, hY, hminor]
    exact mul_ne_zero (nonzero _ hx₀ hx) (nonzero _ hv.localEquations.2.1 hm)
  have hA : ε Pₐ ≠ 0 := by
    unfold ε Pₐ chart
    rw [map_mul, map_natCast, valueChart M p hz]
    refine mul_ne_zero ?_ ha.2.1
    exact fun h => hc.not_ge (Nat.le_of_dvd hv.integral.1 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine ⟨hΛ, ?_, hA⟩
  have hs (i : Fin 7) : ε (pull M p k (Errors.slot M p i 0)) =
      (eval z (input k i) : ZMod p) := by
    simpa [ε, value, pull, Errors.slot] using (slotCenter p z i).1
  have hy (i) : ε (pull M p k (Errors.coneCoord M p i)) = (M.X i : ZMod p) := by
    rw [← SixStep.substY, ← SixStep.substEq]
    exact (valueChart M p hz _).trans (hY i)
  have hb (i : Fin 2) : ε (pull M p k (X (.inr i))) = (M.b i : ZMod p) := by
    simp [ε, pull, value]
  have herr (i : Fin 6) : ε (pull M p k (Errors.term M p i)) = 0 := by
    unfold Errors.term
    split
    · next hi =>
      have h : eval z (input k (i.castLE (by decide))) = M.X ⟨i.val, hi⟩ := by
        have hi' := congrFun hz (i.castLE (by decide))
        fin_cases i <;> first | exact hi' | contradiction
      rw [map_sub, map_pow, map_sub, map_pow, hs, hy, ZMod.pow_card, h, sub_self]
    · split
      · have hu : eval z (input k 4) = 0 := congrFun hz 4
        rw [map_pow, map_pow, hs, ZMod.pow_card, hu, Int.cast_zero]
      · have hbez := congrArg (Int.castRingHom (ZMod p)) hv.integral.2.1
        simp only [map_add, map_mul, map_pow, map_natCast, Int.coe_castRingHom] at hbez
        simp only [map_sub, map_natCast, map_mul, map_pow, hy, hb]
        rw [sub_sub, hbez, sub_self]
  obtain ⟨r, _, L, E, hid, _, _, hE⟩ := pullDecomposition k hd
  have hzero : ε E = 0 := by
    rw [E.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have h := hE z heq m 0 (by simp [weight]; positivity)
    rw [sub_zero] at h
    unfold ε value
    rw [eval₂Hom_monomial, RingHom.comp_apply, constantCoeff_eq]
    change (bind₁ (translateVar p z) (E.coeff m)).coeff 0 * _ = 0
    rw [h, zero_mul]
  have hid' := RingHom.mem_ker.mp (valueCone hv p z hid)
  change ε (Λ ^ r * (Pᵦ - Pₐ) - _) = 0 at hid'
  rw [map_sub, map_mul, map_pow, map_sub, map_add, map_sum, hzero, add_zero,
    Finset.sum_eq_zero, sub_zero] at hid'
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hid').resolve_left (pow_ne_zero r hΛ))
  · intro i _
    dsimp only
    rw [map_mul, ← pullTerm M p k i, herr, mul_zero]

end SmaleB.WittDigits
