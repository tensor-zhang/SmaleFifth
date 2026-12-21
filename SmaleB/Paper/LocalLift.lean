import SmaleB.Paper.Residue
import SmaleB.Paper.Extraction

/-! §§8.1–8.2, pp. 28–30. Local extraction followed by a single
linear lift per column. The lift array has no row parameter. -/
noncomputable section
namespace SmaleB.Paper

open ResponseLift
open RowReduction (coordIndex)


namespace Term
variable {π : Profile} {a b : ℕ} (x : Term π a b)
variable {D : x.Coords} {C e ℓ : ℕ}

abbrev prec (C : ℕ) := Probe.precision π (x.level C)
abbrev MatrixZ := Matrix (Fin x.A.r) (Fin x.A.d) ℤ


def weightAt (q : ℕ) (j : Fin x.A.d) (u : x.Index) : ZMod q :=
  (x.M₀ : ZMod q)⁻¹ * residue q (x.extract j u)

/-- Least nonnegative representatives of M₀⁻¹ λ(u). The kernel is the
coefficient of a shifted monomial, hence zero unless I ≥ α. -/
def liftCoeff (q : ℕ) (z : Labels π.k → ℤ) (j : Fin x.A.d)
    (I : Labels π.k →₀ ℕ) (u : x.Index) : ℤ :=
  ((x.weightAt q j u * (kernel (x.z - z) I (x.col j).1 : ZMod q)).val : ℤ)

/-- Equation (8.8). The three signs are part of Rows.response. -/
def Daux (D : x.Coords) (q : ℕ) (z : Labels π.k → ℤ) : x.MatrixZ :=
  Matrix.of fun i j => combine (x.system D) x.t z (x.liftCoeff q z j) i

theorem shared (D : x.Coords) (q : ℕ) (z : Labels π.k → ℤ) (j : Fin x.A.d) :
    (fun i => x.Daux D q z i j) ∈ Submodule.span ℤ ((x.system D).responses x.t z) :=
  combineMem _ _ _ _

/-- (8.7) in residue coordinates, simultaneously for all signed rows. -/
theorem translate (hc : x.Common D) (hg : x.Grid e C)
    (hp : ℓ.Prime) (htℓ : x.t < ℓ) (hbad : ¬ℓ ∣ x.bad)
    {z : Labels π.k → ℤ} (hz : ∀ i, z i ≡ x.z i [ZMOD (ℓ : ℤ)^2])
    (i : Fin x.A.r) (j : Fin x.A.d) :
    let q := ℓ ^ x.prec C
    ((x.A.S₁ i j - x.A.S₂ i j : ℤ) : ZMod q) =
      ∑ u : x.Index, x.weightAt q j u *
        ((∑ I ∈ orders x.A.f (x.t / 10^12),
          kernel (x.z - z) I (x.col j).1 * (x.system D).response z I u i : ℤ) : ZMod q) := by
  intro q
  have hm : ¬ℓ ∣ x.M₀ := hc.expansion.2.2.1 ℓ hp fun h =>
    hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hden := x.localIntegral (lemma33 x.hv x.U x.hu) hp htℓ hbad
  have hr := reduceExact ℓ (x.prec C) x.M₀ hp hm (x.extract j) (hden j)
    (fun u => (x.system D).response x.z (x.col j).1 u i) (x.A.S₁ i j - x.A.S₂ i j)
    (by rw [Int.cast_sub]; exact hc.identity i j)
  refine hr.trans (Finset.sum_congr rfl fun u _ => congrArg (x.weightAt q j u * ·) ?_)
  have hd := RowExpansion.memColumns.mp (IntegralTargets.columnIndex π.k x.t j).property
  have hα : 2 * (x.col j).1.degree ≤ x.t / 10^12 := by
    change (x.col j).1.degree + (x.col j).2.1.degree + (x.col j).2.2.degree ≤ x.t / 10^12 / 2 at hd
    omega
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  rw [Nat.cast_pow]
  exact responseCongr (x.system D) (SimEstimate.precisionBound hg.admissible) hz hα u i

theorem congruence (hc : x.Common D) (hg : x.Grid e C)
    (hp : ℓ.Prime) (htℓ : x.t < ℓ) (hbad : ¬ℓ ∣ x.bad)
    {z : Labels π.k → ℤ} (hz : ∀ i, z i ≡ x.z i [ZMOD (ℓ : ℤ)^2])
    (i : Fin x.A.r) (j : Fin x.A.d) :
    x.A.S₁ i j - x.A.S₂ i j ≡ x.Daux D (ℓ ^ x.prec C) z i j [ZMOD (ℓ : ℤ)^x.prec C] := by
  let q := ℓ ^ x.prec C
  let : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  refine (x.translate hc hg hp htℓ hbad hz i j).trans ?_
  unfold Daux
  erw [Matrix.of_apply, combineApply (x.system D) x.t z (x.liftCoeff _ z j) i, Finset.sum_comm]
  simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum, liftCoeff, Int.cast_natCast,
    ZMod.natCast_zmod_val, mul_assoc]
  rfl

/-- The size estimate only uses the canonical residues and (8.6). -/
theorem matrixBound (hb : x.Budget e) (hc : x.Common D) (hp : ℓ.Prime)
    (C : ℕ) (z : Labels π.k → ℤ) :
    max 1 (Probe.size (x.Daux D (ℓ ^ x.prec C) z)) ≤
      (((x.t / 10 ^ 12 : ℕ) : ℝ) + 1) ^ x.A.f * (((x.system D).dim : ℝ) + 1) *
        (ℓ : ℝ) ^ x.prec C * (((x.bound e * x.t : ℕ) : ℝ) + 1) ^ x.A.f *
        Real.exp (x.cost e) * (1 + Probe.labelSize z) ^ (x.bound e * x.t) := by
  let R := x.system D
  let h := x.bound e * x.t
  let bsim := x.prec C
  let B₀ := Real.exp (x.cost e)
  have hlog : 0 ≤ Real.log ((x.t : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) x.t; linarith)
  have hC : 1 ≤ B₀ := Real.one_le_exp (by unfold cost; positivity)
  have hdeg : ∀ i u, (R.coeff i u).totalDegree ≤ h := by
    intro i u
    exact ((hc.expansion.2.2.2 i).2.1 (coordIndex x.U x.nBasis u).val).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hb.2.1))
  have hcoef : ∀ i u I, |((R.coeff i u).coeff I : ℝ)| ≤ B₀ := by
    intro i u I
    have hi := hc.expansion.coefficientHeight i _ (coordIndex x.U x.nBasis u).property I
    refine (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (hi.trans ?_))
    unfold cost bound
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [mul_add, mul_one]
    have hx : 1 ≤ (x.s : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) x.s; linarith
    exact add_le_add (pow_le_pow_right₀ hx hb.2.2.2.1)
      (le_mul_of_one_le_left hlog (one_le_pow₀ hx))
  have ht (j : Fin x.A.d) (I : Labels π.k →₀ ℕ) (u : x.Index) :
      0 ≤ x.liftCoeff (ℓ ^ bsim) z j I u ∧ x.liftCoeff (ℓ ^ bsim) z j I u < (ℓ : ℤ)^bsim := by
    let : NeZero (ℓ ^ bsim) := ⟨pow_ne_zero _ hp.ne_zero⟩
    rw [← Nat.cast_pow]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
  have hZ : 0 ≤ Probe.labelSize z := Nat.cast_nonneg _
  have hcoord (i : Fin R.A.f) : |(z i : ℝ)| ≤ Probe.labelSize z := by
    rw [Probe.labelSize, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le]
    exact Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ i)
  let B := (((x.t / 10 ^ 12 : ℕ) : ℝ) + 1) ^ R.A.f * ((R.dim : ℝ) + 1) * (ℓ : ℝ) ^ bsim *
    ((h : ℝ) + 1) ^ R.A.f * B₀ * (1 + Probe.labelSize z) ^ h
  have hℓ' : 1 ≤ (ℓ : ℝ) := by exact_mod_cast hp.one_le
  have hB : 1 ≤ B := by
    unfold B
    iterate 5 apply one_le_mul_of_one_le_of_one_le
    · exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · exact one_le_pow₀ hℓ'
    · exact one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact hC
    · exact one_le_pow₀ (le_add_of_nonneg_right hZ)
  refine max_le hB ?_
  have hB₀ := zero_le_one.trans hB
  change Probe.size (x.Daux D (ℓ ^ x.prec C) z) ≤ B
  rw [Probe.size, ← Nat.le_floor_iff hB₀]
  refine Finset.sup_le ?_
  rintro ⟨ν, j⟩ _
  rw [Nat.le_floor_iff hB₀, Nat.cast_natAbs, Int.cast_abs]
  have he := combineBound R hdeg (zero_le_one.trans hC) hcoef hZ hcoord
    (show 0 ≤ (ℓ : ℤ) ^ bsim by positivity) (ht j) x.t ν
  rw [Int.cast_pow, Int.cast_natCast] at he
  apply he.trans
  unfold B
  gcongr
  exact le_add_of_nonneg_right zero_le_one

/-- One fixed index for each prime, and a single matrix simultaneously
witnessing (ii), (iii) and the linear lifting condition needed in §9. -/
theorem simulation8 (hb : x.Budget e) (hg : x.Grid e C)
    {S : Finset ℕ} (hs : x.Primes C S) (hl : x.SmallLabels) (hc : x.Common D) :
    ∃ I : Helpers x.A, HelperBound π (x.level C) x.A I ∧
      Simulates π (x.level C) x.A I ∧ (x.system D).SharedLift x.t I := by
  have good (q : S) := hs.good q q.property
  choose z ha hz hsize using fun q : S => hl q (good q).1
  let mat := fun q : S => x.Daux D (q.val ^ x.prec C) (z q)
  let F := S.equivFin
  let I : Helpers x.A := ⟨S.card, fun i => z (F.symm i), fun i => mat (F.symm i)⟩
  refine ⟨I, ⟨hs.upper, ?_⟩, ?_, fun i => ⟨ha (F.symm i), fun j => x.shared D _ _ j⟩⟩
  · intro i
    let q := F.symm i
    obtain ⟨hp, _, _, _, hu⟩ := good q
    have hZ : 0 ≤ Probe.labelSize (z q) := Nat.cast_nonneg _
    have hW : 0 ≤ Probe.size (mat q) := Nat.cast_nonneg _
    have hdim : (x.system D).dim ≤ x.bound e * x.t ^ 4 :=
      (RowReduction.dimensionBound x.hv.bounds x.ready.1 x.z D).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hb.1))
    have haux : Real.log (max 1 (Probe.labelSize (z q))) ≤ x.bound e * (1 + Real.log q.val) := by
      refine (hsize q).trans (mul_le_mul_of_nonneg_right ?_
        (add_nonneg zero_le_one (Real.log_natCast_nonneg _)))
      unfold bound
      push_cast
      exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α := ℝ) x.s; linarith) hb.2.2.1
    exact SimEstimate.helperBounds hg.admissible hg.cost hdim hp hu hZ hW haux
      (x.matrixBound hb hc hp C (z q))
  · let sets (ℓ : ℕ) : Finset (Fin S.card) := if h : ℓ ∈ S then {F ⟨ℓ, h⟩} else ∅
    refine ⟨S, sets, hs.lower, ?_, ?_⟩
    · intro ℓ hℓ m hm hn
      simp only [sets, dite_eq_left hℓ, dite_eq_left hm, Finset.disjoint_singleton]
      exact fun he => hn (congrArg Subtype.val (F.injective he))
    · intro ℓ hℓ
      obtain ⟨hp, ht, hbad, hl, hu⟩ := hs.good ℓ hℓ
      refine ⟨hp, hl, hu, ?_, ?_⟩
      · intro i hi
        simp only [sets, dite_eq_left hℓ, Finset.mem_singleton] at hi
        subst i
        simpa only [I, Equiv.symm_apply_apply] using! hz ⟨ℓ, hℓ⟩
      · intro i j
        simpa only [sets, dite_eq_left hℓ, Finset.sum_singleton, I, Equiv.symm_apply_apply, mat]
          using x.congruence hc hg hp ht hbad (hz ⟨ℓ, hℓ⟩) i j

end Term
end SmaleB.Paper
