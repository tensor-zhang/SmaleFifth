import SmaleB.Paper.Grid

/-! §8.2. Reduce an exact linear combination modulo a prime power. -/
noncomputable section
namespace SmaleB.Paper

def residue (q : ℕ) (a : ℚ) : ZMod q := a.num * (a.den : ZMod q)⁻¹

namespace IntegralAt

variable {q : ℕ}

/-- A fraction whose denominator is a unit modulo q, together with its residue.
The witness need not be a reduced fraction. -/
private def Red (x : ℚ) (z : ZMod q) : Prop :=
  ∃ d : ℕ, IsUnit (d : ZMod q) ∧ ∃ a : ℤ,
    x * d = a ∧ z * d = a

private theorem Red.add {x y : ℚ} {z w : ZMod q} (hx : Red x z) (hy : Red y w) :
    Red (x + y) (z + w) := by
  obtain ⟨d, hd, a, h₁, h₂⟩ := hx
  obtain ⟨e, he, b, h₃, h₄⟩ := hy
  refine ⟨d * e, by rw [Nat.cast_mul]; exact hd.mul he, a * e + b * d, ?_, ?_⟩
  · push_cast
    rw [← h₁, ← h₃]
    ring
  · push_cast
    rw [← h₂, ← h₄]
    ring

private theorem linearTerm (x : ℚ) (h : IsUnit (x.den : ZMod q)) (v : ℤ) :
    Red (x * v) (residue q x * (v : ZMod q)) := by
  refine ⟨x.den, h, x.num * v, ?_, ?_⟩
  · have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have he := (div_eq_iff hd).mp (Rat.num_div_den x)
    rw [Int.cast_mul, he]
    ring
  · rw [residue, Int.cast_mul, mul_right_comm, mul_assoc _ _ (x.den : ZMod q),
      ZMod.inv_mul_of_unit _ h, mul_one]

private theorem Red.sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod q)
    (h : ∀ i, Red (f i) (g i)) : Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨1, by simp, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

private theorem Red.ofInt {y : ℤ} {z : ZMod q} (h : Red (y : ℚ) z) :
    (y : ZMod q) = z := by
  obtain ⟨d, hd, a, h₁, h₂⟩ := h
  have he : y * d = a := by exact_mod_cast h₁
  apply hd.mul_left_inj.mp
  rw [h₂, ← he, Int.cast_mul, Int.cast_natCast]

end IntegralAt

open IntegralAt

/-- Reduction of one exact rational linear relation at a prime where all
denominators are units. This statement does not bound their absolute size. -/
theorem reduceExact {ι : Type} [Fintype ι] (ℓ r m : ℕ) (hp : ℓ.Prime) (hm : ¬ℓ ∣ m)
    (f : ι → ℚ) (h : ∀ i, ¬ℓ ∣ (f i).den) (v : ι → ℤ) (y : ℤ)
    (he : (m : ℚ) * y = ∑ i, f i * v i) :
    (y : ZMod (ℓ^r)) = ∑ i, (m : ZMod (ℓ^r))⁻¹ * residue (ℓ^r) (f i) * v i := by
  have unit (d : ℕ) (hd : ¬ℓ ∣ d) : IsUnit (d : ZMod (ℓ ^ r)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hp.coprime_pow_of_not_dvd hd)
  have hs := Red.sum Finset.univ (fun i => f i * v i) (fun i => residue (ℓ^r) (f i) * (v i : ZMod (ℓ^r)))
    (fun i => linearTerm (f i) (unit _ (h i)) (v i))
  rw [← he, ← Int.cast_natCast, ← Int.cast_mul] at hs
  have heq := hs.ofInt
  rw [Int.cast_mul, Int.cast_natCast] at heq
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← heq, ← mul_assoc, ZMod.inv_mul_of_unit _ (unit _ hm), one_mul]

end SmaleB.Paper
