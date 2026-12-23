import SmaleB.Decision.HeightTools.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Unit heights and regulator bounds for number fields

Extracted from the number-field estimates used in the genus-zero Thue argument.
The arguments here are independent of the curve and of the search procedure.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools
open Polynomial

/-- A number field has at most degree minus one independent units. -/
lemma g0ThueUnitRank (M : Type) [Field M] [NumberField M] :
    NumberField.Units.rank M + 1 ≤ Module.finrank ℚ M := by
  have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank M
  have hpos := Module.finrank_pos (R := ℚ) (M := M)
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- Drop the class number in (6.27) and square the resulting positive inequality. -/
lemma g0ThueClassNumber (M : Type) [Field M] [NumberField M] {r : ℕ} (hr : 3 ≤ r) :
    let Δ := ((NumberField.discr M).natAbs : ℝ)
    let ρ := NumberField.Units.regulator M
    ρ * NumberField.classNumber M < ((r-1).factorial : ℝ)⁻¹ * Real.sqrt Δ *
      Real.log Δ ^ (r-1) →
    ((r-1).factorial : ℝ)^2 * ρ^2 ≤ Δ * (Real.log Δ)^(2*r-2) := by
  intro Δ ρ h
  have hρ : 0 < ρ := NumberField.Units.regulator_pos M
  have hc : (1 : ℝ) ≤ NumberField.classNumber M := by
    exact_mod_cast NumberField.classNumber_pos M
  have hf : 0 < ((r-1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_assoc, ← div_eq_inv_mul] at h
  have h' := (lt_div_iff₀ hf).mp (lt_of_le_of_lt (le_mul_of_one_le_right hρ.le hc) h)
  have hh := pow_le_pow_left₀ (by positivity) h'.le 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold Δ; positivity), ← pow_mul,
    show (r-1)*2 = 2*r-2 by omega, mul_comm (ρ^2)] at hh
  exact hh

/-- The discriminant lower bound controls Lenstra's parameter d and absorbs
the degree term in his Theorem 6.5. -/
lemma g0ThueLenstraParameter (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hr : 3 ≤ r) (hm : Module.finrank ℚ M = r) :
    let Δ := ((NumberField.discr M).natAbs : ℝ)
    let s := NumberField.InfinitePlace.nrComplexPlaces M
    let d := (2 / Real.pi)^s * Real.sqrt Δ
    0 ≤ Real.log d ∧ Real.log d ≤ Real.log Δ / 2 ∧
      ((r-1 : ℕ) : ℝ) ≤ 3 / 2 * Real.log Δ := by
  intro Δ s d
  have hs : 2*s ≤ r := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank M
    unfold s
    omega
  have hΔ : 0 < Δ := by
    unfold Δ
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero M)
  have hmin : 4/9 * (3 * Real.pi / 4)^r ≤ Δ := by
    have h := NumberField.abs_discr_ge (K := M) (by omega)
    rw [hm] at h
    unfold Δ
    rwa [Nat.cast_natAbs]
  have hπ : 1 ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h1 : 1 ≤ d := by
    unfold d
    rw [← inv_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul,
      Real.le_sqrt (by positivity) hΔ.le, ← pow_mul, mul_comm s]
    calc
      _ ≤ (Real.pi / 2)^r := pow_le_pow_right₀ hπ hs
      _ ≤ 4/9 * (3 * Real.pi / 4)^r := by
        rw [show 3 * Real.pi / 4 = 3/2 * (Real.pi/2) by ring, mul_pow, ← mul_assoc]
        apply le_mul_of_one_le_left (by positivity)
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3/2) (show 2 ≤ r by omega)
        linarith
      _ ≤ Δ := hmin
  have hu : d ≤ Real.sqrt Δ :=
    mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])))
  refine ⟨Real.log_nonneg h1, (Real.log_le_log (by linarith) hu).trans_eq
    (Real.log_sqrt hΔ.le), ?_⟩
  have hlo : (2 : ℝ)^(r-1) ≤ Δ := by
    calc
      _ ≤ (9/4 : ℝ)^(r-1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 4/9 * (9/4 : ℝ)^r := by
        conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ]
        ring
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.pi_gt_three]) _) (by norm_num)) hmin
  have hlog := Real.log_le_log (by positivity) hlo
  rw [Real.log_pow] at hlog
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (r-1)]

/-- The archimedean factor for complex places fits the saving from the
remaining logarithmic powers, including the totally complex case. -/
lemma g0ThuePlaces {s q : ℕ} (hq : 1 ≤ q) (hs : s ≤ q+1) :
    (4/3 : ℝ)^s < 2^q := by
  apply lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4/3) hs)
  clear hs
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ _ (n+1), pow_succ (2 : ℝ)]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ih (by norm_num) (by norm_num) (by positivity)

/-- Convert the class number times regulator bound of Lenstra, Theorem 6.5,
to the strict inequality (6.27) in Bugeaud–Győry. -/
lemma g0ThueLenstraCompare (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hr : 3 ≤ r) (hm : Module.finrank ℚ M = r) :
    let Δ := ((NumberField.discr M).natAbs : ℝ)
    let s := NumberField.InfinitePlace.nrComplexPlaces M
    let q := NumberField.Units.rank M
    let d := (2 / Real.pi)^s * Real.sqrt Δ
    d * (Real.log d)^q * (↑(r-1 : ℕ) + Real.log d)^s / ((r-1).factorial : ℝ) <
      ((r-1).factorial : ℝ)⁻¹ * Real.sqrt Δ * Real.log Δ ^ (r-1) := by
  intro Δ s q d
  have hplaces := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank M
  have hq' : q + s = r-1 ∧ 1 ≤ q ∧ s ≤ q+1 := by
    unfold q s NumberField.Units.rank
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  obtain ⟨he, hq, hs⟩ := hq'
  obtain ⟨hl, hu, hr'⟩ := g0ThueLenstraParameter M hr hm
  let L := Real.log Δ
  have hL : 0 < L := by
    have h1 : (1 : ℝ) ≤ ↑(r-1 : ℕ) := by exact_mod_cast (show 1 ≤ r-1 by omega)
    change _ ≤ 3 / 2 * L at hr'
    linarith
  have hΔ : 0 < Δ := by
    unfold Δ
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero M)
  have hu' : ↑(r-1 : ℕ) + Real.log d ≤ 2*L := by
    change Real.log d ≤ L/2 at hu
    change _ ≤ 3 / 2 * L at hr'
    linarith
  have hπ : 2 / Real.pi ≤ 2/3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  have hf : 0 < ((r-1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [mul_assoc (((r-1).factorial : ℝ)⁻¹), ← div_eq_inv_mul]
  apply div_lt_div_of_pos_right _ hf
  calc
    _ ≤ (2/3)^s * Real.sqrt Δ * (L/2)^q * (2*L)^s := by
      change 0 ≤ Real.log d at hl
      change Real.log d ≤ L/2 at hu
      unfold d at *
      gcongr
    _ = ((4/3 : ℝ)^s / 2^q) * (Real.sqrt Δ * L^(r-1)) := by
      rw [← he, pow_add, div_pow L, mul_pow, show (4/3 : ℝ) = 2/3*2 by norm_num,
        mul_pow (2/3 : ℝ)]
      ring
    _ < _ := mul_lt_of_lt_one_left (by positivity)
      ((div_lt_one (by positivity)).mpr (g0ThuePlaces hq hs))

/-- Last binomial estimate in Lenstra's volume computation (p. 30).
Here x is log d and q+s is one less than the degree. -/
lemma g0ThueLenstraSum (q s : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * x^(q+i) / (q+i).factorial) ≤
      x^q * (↑(q+s : ℕ) + x)^s / (q+s).factorial := by
  rw [add_comm (↑(q+s : ℕ) : ℝ), add_pow, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have he : q+i+(s-i) = q+s := by omega
  have hnat : (q+s).factorial ≤ (q+i).factorial * (q+s)^(s-i) := by
    have h := Nat.mul_le_mul_left (q+i).factorial (Nat.ascFactorial_le_pow_add (q+i) (s-i))
    rwa [Nat.factorial_mul_ascFactorial, he] at h
  have hreal : ((q+s).factorial : ℝ) ≤ (q+i).factorial * (↑(q+s : ℕ) : ℝ)^(s-i) := by
    exact_mod_cast hnat
  have hf (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ (hf _) (hf _), pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left hreal (by positivity))
  exact le_of_eq (by ring)

/-- Insert the logarithmic volume sum from Lenstra, p. 30, into (6.27). -/
lemma g0ThueVolumeCompare (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hr : 3 ≤ r) (hm : Module.finrank ℚ M = r) :
    let Δ := ((NumberField.discr M).natAbs : ℝ)
    let s := NumberField.InfinitePlace.nrComplexPlaces M
    let q := NumberField.Units.rank M
    let d := (2 / Real.pi)^s * Real.sqrt Δ
    d * (∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * Real.log d^(q+i) / (q+i).factorial) <
      ((r-1).factorial : ℝ)⁻¹ * Real.sqrt Δ * Real.log Δ ^ (r-1) := by
  intro Δ s q d
  have he : q + s = r-1 := by
    have h := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank M
    unfold q s NumberField.Units.rank
    rw [NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have hlog : 0 ≤ Real.log d := (g0ThueLenstraParameter M hr hm).1
  have h := g0ThueLenstraSum q s hlog
  rw [he] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by unfold d; positivity))
  rw [← mul_div_assoc, ← mul_assoc]
  exact g0ThueLenstraCompare M hr hm

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory in
/-- The Minkowski box underlying Lenstra's cover. The log bounds t are
weighted by the local degrees, so the box volume depends on their sum. -/
lemma g0ThueLenstraBox (M : Type) [Field M] [NumberField M]
    (I : (FractionalIdeal (nonZeroDivisors (RingOfIntegers M)) M)ˣ)
    (t : InfinitePlace M → ℝ)
    (h : (FractionalIdeal.absNorm I.val : ℝ) * ((2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ)) < Real.exp (∑ w, t w)) :
    ∃ a ∈ I.val, a ≠ 0 ∧ ∀ w : InfinitePlace M, w.mult * Real.log (w a) < t w := by
  classical
  let f (w : InfinitePlace M) : NNReal :=
    ⟨Real.exp (t w / w.mult), (Real.exp_pos _).le⟩
  have hf : (↑(∏ w, f w ^ w.mult) : ℝ) = Real.exp (∑ w, t w) := by
    rw [NNReal.coe_prod, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro w _
    have hw : (w.mult : ℝ) ≠ 0 := by exact_mod_cast (mult_pos (w := w)).ne'
    rw [NNReal.coe_pow]
    change Real.exp (t w / w.mult) ^ w.mult = _
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hw]
  have hvol : minkowskiBound M I < volume (convexBodyLT M f) := by
    rw [convexBodyLT_volume, ← ENNReal.toReal_lt_toReal (minkowskiBound_lt_top M I).ne
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
    have hc := covolume_idealLattice M I
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (fundamentalDomain_idealLattice M I),
      measureReal_def] at hc
    rw [minkowskiBound, ENNReal.toReal_mul, hc, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      mixedEmbedding.finrank, ← card_add_two_mul_card_eq_rank, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, hf]
    have hfac : (convexBodyLTFactor M : ℝ) =
        2^nrRealPlaces M * Real.pi^nrComplexPlaces M := by
      simp only [convexBodyLTFactor, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
      rfl
    rw [hfac]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left h (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs, pow_add, pow_mul, div_pow, inv_pow]
    have hp := pow_ne_zero (nrComplexPlaces M) Real.pi_pos.ne'
    rw [show ((2 : ℝ)^2)^nrComplexPlaces M = ((2 : ℝ)^nrComplexPlaces M)^2 by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    field_simp
  obtain ⟨a,ha,hne,hbox⟩ := exists_ne_zero_mem_ideal_lt M I hvol
  refine ⟨a, ha, hne, fun w => ?_⟩
  have hw : (0 : ℝ) < w.mult := Nat.cast_pos.mpr mult_pos
  have hl : Real.log (w a) < Real.log (Real.exp (t w / w.mult)) :=
    Real.log_lt_log (InfinitePlace.pos_iff.mpr hne) (hbox w)
  rw [Real.log_exp, lt_div_iff₀ hw, mul_comm] at hl
  exact hl

open NumberField NumberField.InfinitePlace in
/-- The logarithmic deficits of the Minkowski point lie in the simplex
of size log(D / |Norm a|) used to measure each piece of the cover. -/
lemma g0ThueLenstraSimplex (M : Type) [Field M] [NumberField M]
    (I : (FractionalIdeal (nonZeroDivisors (RingOfIntegers M)) M)ˣ)
    {D : ℝ} (hD : 0 < D) (t : InfinitePlace M → ℝ) (ht : ∑ w, t w = Real.log D)
    (h : (FractionalIdeal.absNorm I.val : ℝ) * ((2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ)) < D) :
    ∃ a ∈ I.val, a ≠ 0 ∧ (∀ w : InfinitePlace M, 0 < t w - w.mult * Real.log (w a)) ∧
      ∑ w : InfinitePlace M, (t w - w.mult * Real.log (w a)) =
        Real.log (D / (↑|Algebra.norm ℚ a| : ℝ)) := by
  obtain ⟨a,ha,hne,hu⟩ := g0ThueLenstraBox M I t (by rwa [ht, Real.exp_log hD])
  have hn : (0 : ℝ) < ↑|Algebra.norm ℚ a| :=
    Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne))
  refine ⟨a,ha,hne, fun w => sub_pos.mpr (hu w), ?_⟩
  rw [Finset.sum_sub_distrib, ht, Real.log_div hD.ne' hn.ne',
    ← prod_eq_abs_norm, Real.log_prod (fun w _ =>
      pow_ne_zero _ (InfinitePlace.pos_iff.mpr hne).ne')]
  simp only [Real.log_pow]

open scoped Classical in
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem in
/-- Lenstra's simplex cover in unit log space, for each fractional ideal.
The indexing integral ideal J satisfies IJ = (a), and its norm determines
the radius of its simplex. The bound D can decrease to d from above. -/
lemma g0ThueLenstraCover (M : Type) [Field M] [NumberField M]
    (I : (FractionalIdeal (nonZeroDivisors (RingOfIntegers M)) M)ˣ)
    {D : ℝ} (hD : (2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ) < D) (x : logSpace M) :
    ∃ (a : M) (J : Ideal (RingOfIntegers M)), a ≠ 0 ∧
      I.val * (J : FractionalIdeal (nonZeroDivisors (RingOfIntegers M)) M) =
        FractionalIdeal.spanSingleton _ a ∧
      0 < Ideal.absNorm J ∧ (Ideal.absNorm J : ℝ) < D ∧
      (∀ w, 0 < x w - (w.val.mult : ℝ) * Real.log (w.val a)) ∧
      (∑ w, (x w - (w.val.mult : ℝ) * Real.log (w.val a))) < Real.log (D / Ideal.absNorm J) := by
  let R := RingOfIntegers M
  let A := (FractionalIdeal.absNorm I.val : ℝ)
  have hA : 0 < A := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero)))
  have hd : 0 < D := lt_of_le_of_lt (by positivity) hD
  let t (w : InfinitePlace M) := if hw : w ≠ w₀ then x ⟨w,hw⟩ else Real.log (A*D) - ∑ j, x j
  have split (f : InfinitePlace M → ℝ) :
      (∑ w, f w) = (∑ w : {w : InfinitePlace M // w ≠ w₀}, f w.val) + f w₀ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w₀),
      Finset.sum_subtype _ (p := fun w => w ≠ w₀) (by simp)]
  have ht' (w : {w : InfinitePlace M // w ≠ w₀}) : t w.val = x w := by
    simp [t, w.property]
  have ht : ∑ w, t w = Real.log (A*D) := by
    rw [split]
    simp only [ht']
    simp [t]
  obtain ⟨a,ha,hne,hpos,hsum⟩ := g0ThueLenstraSimplex M I (mul_pos hA hd) t ht
    (mul_lt_mul_of_pos_left hD hA)
  let P := FractionalIdeal.spanSingleton (nonZeroDivisors R) a
  have hle : P ≤ I.val := FractionalIdeal.spanSingleton_le_iff_mem.mpr ha
  have hJ : (↑I⁻¹ : FractionalIdeal (nonZeroDivisors R) M) * P ≤ 1 := by
    apply le_trans (mul_le_mul_right hle _)
    exact le_of_eq I.inv_mul
  obtain ⟨J,hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ
  have he : I.val * (J : FractionalIdeal (nonZeroDivisors R) M) = P := by
    rw [hJ, ← mul_assoc, I.mul_inv, one_mul]
  have hnorm : A * (Ideal.absNorm J : ℝ) = ↑|Algebra.norm ℚ a| := by
    have h := congrArg FractionalIdeal.absNorm he
    unfold P at h
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.absNorm_span_singleton] at h
    unfold A
    exact_mod_cast h
  have hJpos : (0 : ℝ) < Ideal.absNorm J := by
    have hh : 0 < A * (Ideal.absNorm J : ℝ) := by
      rw [hnorm]
      exact Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne))
    exact pos_of_mul_pos_right hh hA.le
  have hlt : (Ideal.absNorm J : ℝ) < D := by
    have hgt : 0 < Real.log (A * D / (↑|Algebra.norm ℚ a| : ℝ)) := by
      rw [← hsum]
      exact Finset.sum_pos (fun w _ => hpos w) Finset.univ_nonempty
    rw [← hnorm, mul_div_mul_left _ _ hA.ne', Real.log_pos_iff (by positivity),
      one_lt_div hJpos] at hgt
    exact hgt
  refine ⟨a,J,hne,he,Nat.cast_pos.mp hJpos,hlt, ?_, ?_⟩
  · intro w
    simpa [t, w.property] using hpos w.val
  · rw [split, ← hnorm, mul_div_mul_left _ _ hA.ne'] at hsum
    have h := lt_of_lt_of_eq (lt_add_of_pos_right _ (hpos w₀)) hsum
    simpa only [ht'] using h

open scoped Classical Pointwise in
open NumberField NumberField.Units.dirichletUnitTheorem MeasureTheory in
/-- A set whose unit translates cover log space has volume at least the
regulator. Intersect the translates with a single fundamental domain. -/
lemma g0ThueRegulatorCover (M : Type) [Field M] [NumberField M]
    (T : Set (logSpace M)) (h : ∀ x : logSpace M, ∃ u : Units.unitLattice M, x ∈ u +ᵥ T) :
    ENNReal.ofReal (Units.regulator M) ≤ volume T := by
  let L := Units.unitLattice M
  let B := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ L B)
  have hd : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain B volume
  have : VAddInvariantMeasure L (logSpace M) volume :=
    ⟨fun g s _ => measure_preimage_add volume g.val s⟩
  have hs : F ⊆ ⋃ u : L, (u +ᵥ T) ∩ F := by
    intro x hx
    obtain ⟨u,hu⟩ := h x
    exact Set.mem_iUnion.mpr ⟨u,hu,hx⟩
  rw [Units.regulator, ZLattice.covolume_eq_measure_fundamentalDomain _ _ hd, measureReal_def]
  apply ENNReal.ofReal_toReal_le.trans
  apply (measure_mono hs).trans
  exact (measure_iUnion_le _).trans_eq (hd.measure_eq_tsum T).symm

open scoped Classical Pointwise in
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  MeasureTheory in
/-- For each ideal class, one simplex per small integral ideal suffices.
Changing a generator of the principal product only translates by a unit. -/
lemma g0ThueClassCover (M : Type) [Field M] [NumberField M]
    {D : ℝ} (hD : (2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ) < D)
    (c : ClassGroup (RingOfIntegers M))
    (S : Finset (nonZeroDivisors (Ideal (RingOfIntegers M))))
    (hs : ∀ J, (Ideal.absNorm J.val : ℝ) < D → ClassGroup.mk0 J = c → J ∈ S) :
    ENNReal.ofReal (Units.regulator M) ≤ ∑ J ∈ S,
      volume {v : logSpace M | (∀ w, 0 < v w) ∧
        (∑ w, v w) < Real.log (D / Ideal.absNorm J.val)} := by
  obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective c⁻¹
  let P := FractionalIdeal.mk0 M I
  let A (J : nonZeroDivisors (Ideal (RingOfIntegers M))) :=
    P.val * (J.val : FractionalIdeal (nonZeroDivisors (RingOfIntegers M)) M)
  have hgen (J) : ∃ b : M, (∃ a : M, A J = FractionalIdeal.spanSingleton _ a) →
      A J = FractionalIdeal.spanSingleton _ b := by
    by_cases h : ∃ a : M, A J = FractionalIdeal.spanSingleton _ a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ => ha⟩
    exact ⟨0, fun he => (h he).elim⟩
  choose b hb using hgen
  let l (a : M) : logSpace M := fun w => w.val.mult * Real.log (w.val a)
  let T (J : nonZeroDivisors (Ideal (RingOfIntegers M))) :=
    {v : logSpace M | (∀ w, 0 < v w) ∧ (∑ w, v w) < Real.log (D / Ideal.absNorm J.val)}
  let U := ⋃ J ∈ S, l (b J) +ᵥ T J
  apply le_trans (g0ThueRegulatorCover M U ?_)
  · apply (measure_biUnion_finset_le S (fun J => l (b J) +ᵥ T J)).trans
    exact Finset.sum_le_sum fun J _ => (measure_vadd volume (l (b J)) (T J)).le
  intro x
  obtain ⟨a,J,ha,hp,hpos,hlt,hx,hx'⟩ := g0ThueLenstraCover M P hD x
  let j : nonZeroDivisors (Ideal (RingOfIntegers M)) :=
    ⟨J,mem_nonZeroDivisors_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mpr hpos.ne')⟩
  have hp' : A j = FractionalIdeal.spanSingleton _ a := hp
  have hj : ClassGroup.mk0 j = c := by
    have he : ClassGroup.mk M (P * FractionalIdeal.mk0 M j) = 1 := by
      rw [ClassGroup.mk_eq_one_iff, FractionalIdeal.isPrincipal_iff]
      exact ⟨a, by rw [_root_.Units.val_mul, FractionalIdeal.coe_mk0]; exact hp'⟩
    unfold P at he
    rw [map_mul, ClassGroup.mk_mk0, ClassGroup.mk_mk0, hI, inv_mul_eq_one] at he
    exact he.symm
  have hjs := hs j hlt hj
  obtain ⟨u,hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp
    ((hb j ⟨a,hp'⟩).symm.trans hp')
  let v : Units.unitLattice M :=
    ⟨Units.logEmbedding M (Additive.ofMul u), Additive.ofMul u, Submodule.mem_top, rfl⟩
  have hl : l a = v.val + l (b j) := by
    have hmul : (algebraMap (RingOfIntegers M) M (↑u)) * b j = a := by
      rw [← Algebra.smul_def]
      exact hu
    have hn : b j ≠ 0 := right_ne_zero_of_mul
      (show (algebraMap (RingOfIntegers M) M ↑u) * b j ≠ 0 by rw [hmul]; exact ha)
    funext w
    change (w.val.mult : ℝ) * Real.log (w.val a) =
      (w.val.mult : ℝ) * Real.log (w.val (algebraMap (RingOfIntegers M) M ↑u)) +
        (w.val.mult : ℝ) * Real.log (w.val (b j))
    rw [← hmul, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (Units.coe_ne_zero u)).ne'
      (InfinitePlace.pos_iff.mpr hn).ne', mul_add]
  have ht : x - l a ∈ T j := ⟨hx,hx'⟩
  refine ⟨v,Set.mem_vadd_set.mpr ⟨l (b j) + (x - l a),
    Set.mem_iUnion₂.mpr ⟨j,hjs,Set.mem_vadd_set.mpr ⟨_,ht,rfl⟩⟩,?_⟩⟩
  change v.val + (l (b j) + (x - l a)) = x
  rw [← add_assoc, ← hl, add_sub_cancel]

open scoped Classical in
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  MeasureTheory in
/-- Summing the log-space cover over classes counts each nonzero small
integral ideal once, giving the volume bound on p. 30 of Lenstra. -/
lemma g0ThueClassVolume (M : Type) [Field M] [NumberField M]
    {D : ℝ} (hD : (2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ) < D) :
    ∃ S : Finset (nonZeroDivisors (Ideal (RingOfIntegers M))),
      (∀ J, J ∈ S ↔ (Ideal.absNorm J.val : ℝ) < D) ∧
      ENNReal.ofReal (Units.regulator M * classNumber M) ≤ ∑ J ∈ S,
        volume {v : logSpace M | (∀ w, 0 < v w) ∧
          (∑ w, v w) < Real.log (D / Ideal.absNorm J.val)} := by
  let ι := nonZeroDivisors (Ideal (RingOfIntegers M))
  have hf : {J : ι | (Ideal.absNorm J.val : ℝ) < D}.Finite := by
    have h := (Ideal.finite_setOfPred_absNorm_le (S := RingOfIntegers M) ⌊D⌋₊).preimage
      (f := fun J : ι => J.val) Subtype.val_injective.injOn
    exact h.subset fun _ hj => Nat.le_floor (le_of_lt hj)
  let S := hf.toFinset
  have hs (J : ι) : J ∈ S ↔ (Ideal.absNorm J.val : ℝ) < D := Set.Finite.mem_toFinset hf
  refine ⟨S, hs, ?_⟩
  rw [← Finset.sum_fiberwise S ClassGroup.mk0, mul_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, classNumber, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro c _
  exact g0ThueClassCover M hD c _ fun J hj he => Finset.mem_filter.mpr ⟨(hs J).mpr hj,he⟩

open MeasureTheory in
/-- Reflecting the open positive simplex into all orthants gives disjoint
sets inside the ℓ¹ ball. Its volume therefore costs one factorial. -/
lemma g0ThueSimplexVolume (ι : Type) [Fintype ι] [Nonempty ι]
    {t : ℝ} (ht : 0 ≤ t) :
    volume {v : ι → ℝ | (∀ w, 0 < v w) ∧ (∑ w, v w) < t} ≤
      ENNReal.ofReal (t ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  classical
  let T := {v : ι → ℝ | (∀ w, 0 < v w) ∧ (∑ w, v w) < t}
  have hT : MeasurableSet T := by
    rw [show T = {v : ι → ℝ | ∀ w, 0 < v w} ∩ {v | (∑ w, v w) < t} from rfl,
      Set.ofPred_forall]
    exact (MeasurableSet.iInter fun _ => measurableSet_lt measurable_const
      (measurable_pi_apply _)).inter (measurableSet_lt (by fun_prop) measurable_const)
  let g (s : ι → Bool) (i : ι) (y : ℝ) := if s i then y else -y
  let U (s : ι → Bool) := (fun (v : ι → ℝ) i => g s i (v i)) ⁻¹' T
  have hg (s : ι → Bool) :
      MeasurePreserving (fun (v : ι → ℝ) i => g s i (v i)) volume volume := by
    rw [volume_pi]
    refine measurePreserving_pi (f := g s) (fun _ => (volume : Measure ℝ))
      (fun _ => (volume : Measure ℝ)) ?_
    intro i
    cases h : s i
    · simpa only [g,h,Bool.false_eq_true,↓reduceIte] using
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    · simp only [g,h,↓reduceIte]
      exact MeasurePreserving.id (volume : Measure ℝ)
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro s s' hne
    apply Set.disjoint_left.mpr
    intro v hv hv'
    apply hne
    funext i
    have h : 0 < g s i (v i) := hv.1 i
    have h' : 0 < g s' i (v i) := hv'.1 i
    unfold g at h h'
    cases hs : s i <;> cases hs' : s' i <;> simp [hs, hs'] at h h' ⊢ <;> linarith
  have hsub : (⋃ s, U s) ⊆ {v : ι → ℝ | ∑ i, |v i| < t} := by
    intro v hv
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hv
    have he (i : ι) : |v i| = g s i (v i) := by
      have h : 0 < g s i (v i) := hs.1 i
      unfold g at h ⊢
      split at h
      · rw [ite_eq_left (by assumption), abs_of_pos h]
      · rw [ite_eq_right (by assumption), abs_of_neg (neg_pos.mp h)]
    change ∑ i, |v i| < t
    simp_rw [he]
    exact hs.2
  have h := measure_mono (μ := volume) hsub
  rw [measure_iUnion hd (fun s => hT.preimage (hg s).measurable), tsum_fintype,
    show (∑ s, volume (U s)) = ∑ _s : ι → Bool, volume T from
      Finset.sum_congr rfl fun s _ => (hg s).measure_preimage hT.nullMeasurableSet,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h
  have hball := volume_sum_rpow_lt ι (le_refl (1 : ℝ)) t
  simp only [Real.rpow_one, div_one, one_add_one_eq_two, Real.Gamma_two, mul_one,
    Real.Gamma_nat_eq_factorial] at hball
  rw [hball, ← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul (by positivity)] at h
  apply (ENNReal.mul_le_mul_iff_right (a := (2 : ENNReal) ^ Fintype.card ι)
    (by positivity) (by finiteness)).mp
  apply h.trans_eq
  rw [show (2 : ENNReal) ^ Fintype.card ι =
    ENNReal.ofReal ((2 : ℝ)^Fintype.card ι) by rw [ENNReal.ofReal_pow (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

open scoped Classical in
open NumberField NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
  MeasureTheory in
/-- The weighted ideal sum for the regulator times the class number.
The class-by-class Minkowski cover is valid for every D strictly above d. -/
lemma g0ThueWeightedIdeals (M : Type) [Field M] [NumberField M]
    (hr : 3 ≤ Module.finrank ℚ M) {D : ℝ} (hD : (2 / Real.pi)^nrComplexPlaces M *
      Real.sqrt ((discr M).natAbs : ℝ) < D) :
    let q := Units.rank M
    ∃ S : Finset (nonZeroDivisors (Ideal (RingOfIntegers M))),
      (∀ J, J ∈ S ↔ (Ideal.absNorm J.val : ℝ) < D) ∧
      Units.regulator M * classNumber M ≤ ∑ J ∈ S,
        Real.log (D / Ideal.absNorm J.val)^q / q.factorial := by
  intro q
  let ι := {w : InfinitePlace M // w ≠ w₀}
  have hcard : Fintype.card ι = q := (Fintype.card_congr (Units.equivFinRank M)).symm.trans
    (Fintype.card_fin _)
  have hq : 0 < q := by
    have h := card_add_two_mul_card_eq_rank M
    unfold q Units.rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ hq)
  obtain ⟨S,hS,h⟩ := g0ThueClassVolume M hD
  refine ⟨S,hS,?_⟩
  have hl (J) (hJ : J ∈ S) : 0 ≤ Real.log (D / Ideal.absNorm J.val) := by
    have hpos : 0 < (Ideal.absNorm J.val : ℝ) :=
      Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
    exact Real.log_nonneg ((one_le_div hpos).mpr ((hS J).mp hJ).le)
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun J hJ =>
    div_nonneg (pow_nonneg (hl J hJ) _) (Nat.cast_nonneg _))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun J hJ =>
    div_nonneg (pow_nonneg (hl J hJ) _) (Nat.cast_nonneg _))]
  apply h.trans
  apply Finset.sum_le_sum
  intro J hJ
  have hb := g0ThueSimplexVolume ι (hl J hJ)
  rw [hcard] at hb
  exact hb

open scoped Classical Topology in
open NumberField NumberField.InfinitePlace Filter in
/-- Take the right limit in the weighted ideal sum. Below the next
integer its index set is constant, including ideals of norm exactly d. -/
lemma g0ThueLenstraIdeals (M : Type) [Field M] [NumberField M]
    (hr : 3 ≤ Module.finrank ℚ M) :
    let q := Units.rank M
    let d := (2 / Real.pi)^nrComplexPlaces M * Real.sqrt ((discr M).natAbs : ℝ)
    ∃ S : Finset (nonZeroDivisors (Ideal (RingOfIntegers M))),
      (∀ J, J ∈ S ↔ (Ideal.absNorm J.val : ℝ) ≤ d) ∧
      Units.regulator M * classNumber M ≤ ∑ J ∈ S,
        Real.log (d / Ideal.absNorm J.val)^q / q.factorial := by
  intro q d
  have hΔ : 0 < ((discr M).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero M))
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨S,hS,_⟩ := g0ThueWeightedIdeals M hr (Nat.lt_floor_add_one d)
  have hS' (J) : J ∈ S ↔ (Ideal.absNorm J.val : ℝ) ≤ d := by
    rw [hS]
    constructor
    · intro h
      have h' : Ideal.absNorm J.val < ⌊d⌋₊ + 1 := by exact_mod_cast h
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ h')).trans (Nat.floor_le hd.le)
    · exact fun h => h.trans_lt (Nat.lt_floor_add_one d)
  refine ⟨S,hS',?_⟩
  let F (D : ℝ) := ∑ J ∈ S, Real.log (D / Ideal.absNorm J.val)^q / q.factorial
  have hcont : ContinuousAt F d := by
    unfold F
    have hj (J : nonZeroDivisors (Ideal (RingOfIntegers M))) :
        (0 : ℝ) < Ideal.absNorm J.val := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
    fun_prop (disch := first | positivity | exact (hj _).ne' | exact div_ne_zero hd.ne' (hj _).ne')
  apply ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi d)))
  filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one d)] with D hD
  obtain ⟨T,hT,ht⟩ := g0ThueWeightedIdeals M hr hD.1
  have he : T = S := by
    ext J
    rw [hT, hS']
    exact ⟨fun h => (hS' J).mp ((hS J).mpr (h.trans hD.2)), fun h => h.trans_lt hD.1⟩
  subst T
  exact ht

open NumberField UniqueFactorizationMonoid in
/-- Number the distinct prime ideals above each rational prime by at most
r labels. Their product divides (p), whose norm is p to the degree. -/
lemma g0ThuePrimeLabels (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hm : Module.finrank ℚ M = r) (hr : 3 ≤ r) :
    ∃ l : Ideal (RingOfIntegers M) → Fin r, ∀ P, Prime P →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ Ideal.absNorm P ∧
        ∀ Q, Prime Q → p ∣ Ideal.absNorm Q → l Q = l P → Q = P := by
  classical
  let R := RingOfIntegers M
  have hbase (P : Ideal R) : ∃ p : ℕ, Prime P →
      Nat.Prime p ∧ (p : R) ∈ P ∧ ∃ n : ℕ, 0 < n ∧ Ideal.absNorm P = p^n := by
    by_cases h : Prime P
    · have := (Ideal.isPrime_of_prime h).isMaximal h.ne_zero
      obtain ⟨p,n,hn,hmem,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
      exact ⟨p, fun _ => ⟨hp,hmem,n,hn,he⟩⟩
    exact ⟨2,fun h' => (h h').elim⟩
  choose p hp using hbase
  let A (k : ℕ) := Ideal.span ({(k : R)} : Set R)
  let S (k : ℕ) := (normalizedFactors (A k)).toFinset.filter (fun P => p P = k)
  have hmem (P : Ideal R) (h : Prime P) : P ∈ S (p P) := by
    have hne : A (p P) ≠ 0 := mt Ideal.span_singleton_eq_bot.mp
      (Nat.cast_ne_zero.mpr (hp P h).1.ne_zero)
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff hne).mpr
      ⟨h, Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr (hp P h).2.1)⟩),rfl⟩
  have hcard (k : ℕ) : (S k).card ≤ r := by
    by_cases hk : (S k).Nonempty
    · have hfac (P) (hP : P ∈ S k) : Prime P ∧ p P = k :=
        ⟨prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hP).1),
          (Finset.mem_filter.mp hP).2⟩
      obtain ⟨P,hP⟩ := hk
      have hprime : k.Prime := (hfac P hP).2 ▸ (hp P (hfac P hP).1).1
      have hdiv : ∏ Q ∈ S k, Q ∣ A k := by
        apply Finset.prod_primes_dvd _ (fun Q h => (hfac Q h).1)
        intro Q h
        apply Ideal.dvd_iff_le.mpr
        apply (Ideal.span_singleton_le_iff_mem Q).mpr
        rw [← (hfac Q h).2]
        exact (hp Q (hfac Q h).1).2.1
      have hd := map_dvd Ideal.absNorm hdiv
      rw [map_prod, show Ideal.absNorm (A k) = k^r by
        rw [Ideal.absNorm_span_singleton, show (k : R) = algebraMap ℤ R (k : ℤ) by simp,
          Algebra.norm_algebraMap, RingOfIntegers.rank, hm, Int.natAbs_pow, Int.natAbs_natCast]] at hd
      have hpow : k^(S k).card ∣ k^r := by
        apply dvd_trans _ hd
        rw [← Finset.prod_const]
        apply Finset.prod_dvd_prod_of_dvd
        intro Q h
        obtain ⟨n,hn,he⟩ := (hp Q (hfac Q h).1).2.2
        rw [he,(hfac Q h).2]
        exact dvd_pow_self _ hn.ne'
      exact (Nat.pow_le_pow_iff_right hprime.one_lt).mp
        (Nat.le_of_dvd (pow_pos hprime.pos _) hpow)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hk]
  let f (k : ℕ) (P : Ideal R) : Fin r :=
    if h : P ∈ S k then Fin.castLE (hcard k) ((S k).equivFin ⟨P,h⟩) else ⟨0, by omega⟩
  refine ⟨fun P => f (p P) P, fun P h => ?_⟩
  obtain ⟨hprime,_,n,hn,he⟩ := hp P h
  refine ⟨p P, hprime, by rw [he]; exact dvd_pow_self _ hn.ne', ?_⟩
  intro Q hQ hd hl
  obtain ⟨hprime',_,m,_,he'⟩ := hp Q hQ
  rw [he'] at hd
  have heq := (Nat.prime_dvd_prime_iff_eq hprime hprime').mp (hprime.dvd_of_dvd_pow hd)
  have hQ' : Q ∈ S (p P) := heq.symm ▸ hmem Q hQ
  change f (p Q) Q = f (p P) P at hl
  rw [← heq] at hl
  simp only [f, hQ', hmem P h, ↓reduceDIte] at hl
  exact congrArg Subtype.val ((S (p P)).equivFin.injective
    (Fin.castLE_injective (hcard _) hl))

open NumberField UniqueFactorizationMonoid in
/-- Inject nonzero ideals into r-tuples of positive integers, preserving
the absolute norm as the product. Within a coordinate, each rational
prime identifies at most one prime ideal. -/
lemma g0ThueIdealTuples (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hm : Module.finrank ℚ M = r) (hr : 3 ≤ r) :
    ∃ f : nonZeroDivisors (Ideal (RingOfIntegers M)) → Fin r → ℕ, Function.Injective f ∧
      (∀ J i, 0 < f J i) ∧ ∀ J, ∏ i, f J i = Ideal.absNorm J.val := by
  classical
  obtain ⟨l,hl⟩ := g0ThuePrimeLabels M hm hr
  let R := RingOfIntegers M
  let f (I : Ideal R) (i : Fin r) := ((normalizedFactors I).map
    (fun P => if i = l P then Ideal.absNorm P else 1)).prod
  have h1 : f 1 = 1 := by
    funext i
    unfold f
    rw [normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
    rfl
  have hmul {I J : Ideal R} (hi : I ≠ 0) (hj : J ≠ 0) : f (I*J) = f I * f J := by
    ext
    simp [f, normalizedFactors_mul hi hj]
  have hprime {P : Ideal R} (hP : Prime P) (i) :
      f P i = if i = l P then Ideal.absNorm P else 1 := by
    simp [f,normalizedFactors_irreducible hP.irreducible, normalize_eq]
  have hprod (I : Ideal R) (hi : I ≠ 0) : ∏ i, f I i = Ideal.absNorm I := by
    induction I using induction_on_prime with
    | h₁ => contradiction
    | h₂ I hu => rw [isUnit_iff_eq_one.mp hu, h1, map_one]; simp
    | h₃ I P hI hP ih =>
      rw [hmul hP.ne_zero hI, map_mul]
      simp only [Pi.mul_apply, Finset.prod_mul_distrib, ih hI, hprime hP]
      simp
  have hpos (I : Ideal R) (hi : I ≠ 0) (i) : 0 < f I i := by
    have hne : ∏ j, f I j ≠ 0 := by
      rw [hprod _ hi]
      exact mt Ideal.absNorm_eq_zero_iff.mp hi
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp hne _ (Finset.mem_univ i))
  have hdiv (P : Ideal R) (hP : Prime P) (J : Ideal R) (hj : J ≠ 0)
      (hd : f P (l P) ∣ f J (l P)) : P ∣ J := by
    obtain ⟨p,hp,hpn,huniq⟩ := hl P hP
    rw [hprime hP, ite_eq_left rfl] at hd
    have hpd := hpn.trans hd
    clear hd
    induction J using induction_on_prime with
    | h₁ => contradiction
    | h₂ I hu =>
      rw [isUnit_iff_eq_one.mp hu, h1, Pi.one_apply] at hpd
      exact (hp.not_dvd_one hpd).elim
    | h₃ I Q hI hQ ih =>
      rw [hmul hQ.ne_zero hI, Pi.mul_apply, hp.dvd_mul, hprime hQ] at hpd
      rcases hpd with h | h
      · split at h
        next he => rw [huniq Q hQ h he.symm]; exact dvd_mul_right _ _
        next => exact (hp.not_dvd_one h).elim
      · exact (ih hI h).mul_left _
  have hinj (I : Ideal R) (hi : I ≠ 0) (J : Ideal R) (hj : J ≠ 0)
      (he : f I = f J) : I = J := by
    induction I using induction_on_prime generalizing J with
    | h₁ => contradiction
    | h₂ I hu =>
      have hn : Ideal.absNorm I = Ideal.absNorm J := by rw [← hprod _ hi, he, hprod _ hj]
      rw [isUnit_iff_eq_one.mp hu, map_one] at hn
      rw [isUnit_iff_eq_one.mp hu, Ideal.absNorm_eq_one_iff.mp hn.symm]
      simp
    | h₃ I P hI hP ih =>
      rw [hmul hP.ne_zero hI] at he
      have hd : P ∣ J := hdiv P hP J hj (by rw [← he]; exact dvd_mul_right _ _)
      obtain ⟨K,rfl⟩ := hd
      have hK := right_ne_zero_of_mul hj
      rw [hmul hP.ne_zero hK] at he
      exact congrArg (P * ·) (ih hI K hK (funext fun i =>
        Nat.eq_of_mul_eq_mul_left (hpos P hP.ne_zero i) (congrFun he i)))
  refine ⟨fun J => f J.val, ?_, fun J => hpos J.val (nonZeroDivisors.ne_zero J.property),
    fun J => hprod J.val (nonZeroDivisors.ne_zero J.property)⟩
  exact fun I J he => Subtype.ext (hinj I.val (nonZeroDivisors.ne_zero I.property) J.val
    (nonZeroDivisors.ne_zero J.property) he)

/-- If fixing the tail leaves the first coordinate as the only degree
of freedom, its log bound controls the number of choices. -/
lemma g0ThueHeadCount {n : ℕ} {S : Finset (Fin (n+1) → ℕ)} {t : ℝ}
    (h : ∀ v ∈ S, 0 < v 0 ∧ Real.log (v 0) ≤ t)
    (ht : ∀ v ∈ S, ∀ w ∈ S, Fin.tail v = Fin.tail w) :
    (S.card : ℝ) ≤ Real.exp t := by
  have he : S.card ≤ (Finset.Icc 1 ⌊Real.exp t⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun v => v 0)
    · intro v hv
      obtain ⟨h0,hu⟩ := h v hv
      exact Finset.mem_Icc.mpr ⟨h0,Nat.le_floor ((Real.log_le_iff_le_exp
        (Nat.cast_pos.mpr h0)).mp hu)⟩
    · intro v hv w hw he
      simpa only [Fin.cons_self_tail] using
        congrArg₂ (fun a b => Fin.cons (α := fun _ => ℕ) a b) he (ht v hv w hw)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at he
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (Real.exp_pos _).le)

/-- Integrating a logarithmic weight raises its order and supplies the next
factor of the factorial. -/
lemma g0ThueWeightIntegral (q : ℕ) (a b : ℝ) :
    (∫ t in a..b, (b-t)^q / (q.factorial : ℝ)) = (b-a)^(q+1) / (q+1).factorial := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun t => t^q),
    sub_self, integral_pow, zero_pow (by omega : q+1 ≠ 0), sub_zero, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

open MeasureTheory in
/-- The weighted tuple sum in dimension q+1. Slice the simplex at t, count
the first coordinates up to exp t, and integrate the bound in dimension q. -/
lemma g0ThueTupleBase (q : ℕ) (S : Finset (Fin (q+1) → ℕ)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ v ∈ S, ∀ i, 0 < v i) (hb : ∀ v ∈ S, (∑ i, Real.log (v i)) ≤ L) :
    ∑ v ∈ S, (L - ∑ i, Real.log (v i))^q / (q.factorial : ℝ) ≤
      Real.exp L * (L^q / q.factorial) := by
  classical
  induction q generalizing L with
  | zero =>
    simpa using g0ThueHeadCount (S := S) (t := L)
      (fun v hv => ⟨hp v hv 0, by simpa using hb v hv⟩)
      (fun _ _ _ _ => funext fun i => Fin.elim0 i)
  | succ q ih =>
    let a (v : Fin (q+1+1) → ℕ) := Real.log (v 0)
    let b (w : Fin (q+1) → ℕ) := L - ∑ i, Real.log (w i)
    let c (v : Fin (q+1+1) → ℕ) := b (Fin.tail v)
    let f (v : Fin (q+1+1) → ℕ) :=
      (Set.Ioc (a v) (c v)).indicator (fun t => (c v-t)^q / (q.factorial : ℝ))
    have hac (v) (hv : v ∈ S) : a v ≤ c v := by
      have h := hb v hv
      rw [Fin.sum_univ_succ] at h
      exact le_sub_iff_add_le.mpr h
    have hfi (v) (_ : v ∈ S) : IntervalIntegrable (f v) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL]
      exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
        |>.indicator measurableSet_Ioc
    have hs : (∑ v ∈ S, (L - ∑ i, Real.log (v i))^(q+1) / ((q+1).factorial : ℝ)) =
        ∫ t in (0:ℝ)..L, ∑ v ∈ S, f v t := by
      rw [intervalIntegral.integral_finsetSum hfi]
      apply Finset.sum_congr rfl
      intro v hv
      have hsub : Set.Ioc (a v) (c v) ⊆ Set.Ioc 0 L :=
        Set.Ioc_subset_Ioc (Real.log_natCast_nonneg _)
          (sub_le_self _ (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      unfold f
      rw [intervalIntegral.integral_of_le hL, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right hsub, ← intervalIntegral.integral_of_le (hac v hv),
        g0ThueWeightIntegral, Fin.sum_univ_succ]
      have he : L - (Real.log (v 0) + ∑ i : Fin (q+1), Real.log (v i.succ)) = c v - a v := by
        unfold a c b
        simp only [Fin.tail]
        ring
      rw [he]
    have hint := g0ThueWeightIntegral q 0 L
    rw [sub_zero] at hint
    rw [hs, ← hint, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL ?_ ?_ ?_
    · simpa only [← Finset.sum_apply] using (IntervalIntegrable.sum S hfi)
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    intro t ht
    let T := S.filter fun v => t ∈ Set.Ioc (a v) (c v)
    let U := T.image (fun v => Fin.tail v)
    have hp' (w) (hw : w ∈ U) (i) : 0 < w i := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact hp v (Finset.mem_filter.mp hv).1 i.succ
    have hb' (w) (hw : w ∈ U) : ∑ i, Real.log (w i) ≤ L-t := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
      exact le_sub_comm.mp (Finset.mem_filter.mp hv).2.2
    have hrest := ih U (sub_nonneg.mpr ht.2) hp' hb'
    have hpre : (∑ v ∈ S, f v t) =
        ∑ v ∈ T, (L-t - ∑ i, Real.log (Fin.tail v i))^q / (q.factorial : ℝ) := by
      unfold T
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      simp only [f, Set.indicator, c, b, sub_right_comm L t]
      split_ifs <;> rfl
    rw [hpre, ← Finset.sum_fiberwise_of_maps_to (t := U) (g := fun v => Fin.tail v)
      (fun v hv => Finset.mem_image_of_mem _ hv)]
    calc
      _ ≤ Real.exp t * ∑ w ∈ U, (L-t - ∑ i, Real.log (w i))^q / (q.factorial : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro w hw
        let V := T.filter fun v => Fin.tail v = w
        have hV (v) (hv : v ∈ V) : Fin.tail v = w := (Finset.mem_filter.mp hv).2
        have hcount : (V.card : ℝ) ≤ Real.exp t := by
          apply g0ThueHeadCount
          · intro v hv
            obtain ⟨hv',hv''⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hv).1
            exact ⟨hp v hv' 0,hv''.1.le⟩
          · exact fun v hv z hz => (hV v hv).trans (hV z hz).symm
        apply le_trans _ (mul_le_mul_of_nonneg_right hcount
          (div_nonneg (pow_nonneg (sub_nonneg.mpr (hb' w hw)) _) (Nat.cast_nonneg _)))
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact le_of_eq (Finset.sum_congr rfl fun v hv => by rw [hV v hv])
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left hrest (Real.exp_pos t).le).trans
        rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]

/-- On each logarithmic interval the weight is decreasing, and the
interval length dominates the reciprocal of the right endpoint's index. -/
lemma g0ThueHarmonicStep (m : ℕ) {n : ℕ} (hn : 0 < n) {L : ℝ}
    (h : Real.log (↑(n+1 : ℕ)) ≤ L) :
    ((L - Real.log (↑(n+1 : ℕ)))^m / m.factorial) / (↑(n+1 : ℕ)) +
      (L - Real.log (↑(n+1 : ℕ)))^(m+1) / (m+1).factorial ≤
      (L - Real.log n)^(m+1) / (m+1).factorial := by
  have h0 : (0 : ℝ) < n := by positivity
  have h1 : (0 : ℝ) < (n+1 : ℕ) := by positivity
  let a := Real.log n
  let b := Real.log (↑(n+1 : ℕ))
  have hab : a ≤ b := Real.log_le_log h0 (by exact_mod_cast Nat.le_succ n)
  have hlen : 1 / (↑(n+1 : ℕ) : ℝ) ≤ b-a := by
    unfold b a
    rw [← Real.log_div h1.ne' h0.ne']
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos h1 h0))
    rw [inv_div]
    push_cast
    field_simp
    linarith
  let f := fun t : ℝ => (L-t)^m / (m.factorial : ℝ)
  have hi (x y : ℝ) : IntervalIntegrable f MeasureTheory.volume x y :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have hle : f b / (↑(n+1 : ℕ)) ≤ ∫ t in a..b, f t := by
    calc
      _ = 1 / (↑(n+1 : ℕ) : ℝ) * f b := by ring
      _ ≤ (b-a) * f b := mul_le_mul_of_nonneg_right hlen
        (div_nonneg (pow_nonneg (sub_nonneg.mpr h) _) (Nat.cast_nonneg _))
      _ = ∫ _t in a..b, f b := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hi _ _) ?_
        intro t ht
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left ht.2 _) _) (Nat.cast_nonneg _)
  rw [← g0ThueWeightIntegral m _ L, ← g0ThueWeightIntegral m _ L]
  exact (add_le_add_left hle _).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b L))

/-- A harmonic sum of logarithmic weights is bounded by its first term
and the integral beginning at one. -/
lemma g0ThueHarmonic (m n : ℕ) {L : ℝ} (hL : 0 ≤ L) (h : Real.log n ≤ L) :
    (∑ k ∈ Finset.range n,
      ((L - Real.log (↑(k+1 : ℕ)))^m / m.factorial) / (↑(k+1 : ℕ))) ≤
      L^m / m.factorial + L^(m+1) / (m+1).factorial := by
  suffices h' : (∑ k ∈ Finset.range n,
      ((L - Real.log (↑(k+1 : ℕ)))^m / m.factorial) / (↑(k+1 : ℕ))) +
      (L - Real.log n)^(m+1) / (m+1).factorial ≤
      L^m / m.factorial + L^(m+1) / (m+1).factorial by
    exact (le_add_of_nonneg_right
      (div_nonneg (pow_nonneg (sub_nonneg.mpr h) _) (Nat.cast_nonneg _))).trans h'
  induction n with
  | zero => simp [div_nonneg, pow_nonneg hL]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ, add_assoc]
      apply le_trans (add_le_add_right (g0ThueHarmonicStep m (Nat.succ_pos n) h) _)
      apply ih
      exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ _))).trans h

/-- Pascal's identity in the form used to sum the two harmonic bounds. -/
lemma g0ThuePascal (f : ℕ → ℝ) (s : ℕ) :
    ∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * (f i + f (i+1)) =
      ∑ i ∈ Finset.range (s+2), ((s+1).choose i : ℝ) * f i := by
  have he : (∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * f i) =
      ∑ i ∈ Finset.range (s+2), (s.choose i : ℝ) * f i := by
    rw [Finset.sum_range_succ (n := s+1)]
    simp
  simp only [mul_add, Finset.sum_add_distrib, he]
  rw [Finset.sum_range_succ' (n := s+1), Finset.sum_range_succ' (n := s+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right]
  ring

/-- Group by the first coordinate. Each dimension beyond q+1 replaces
each weight by the sum of two consecutive weights. -/
lemma g0ThueTupleSum (q s : ℕ) (S : Finset (Fin (q+s+1) → ℕ)) {L : ℝ} (hL : 0 ≤ L)
    (hp : ∀ v ∈ S, ∀ i, 0 < v i) (hb : ∀ v ∈ S, (∑ i, Real.log (v i)) ≤ L) :
    ∑ v ∈ S, (L - ∑ i, Real.log (v i))^q / (q.factorial : ℝ) ≤
      Real.exp L * ∑ i ∈ Finset.range (s+1),
        (s.choose i : ℝ) * (L^(q+i) / (q+i).factorial) := by
  classical
  induction s generalizing L with
  | zero => simpa using g0ThueTupleBase q S hL hp hb
  | succ s ih =>
    let n := ⌊Real.exp L⌋₊
    have hn : (n : ℝ) ≤ Real.exp L := Nat.floor_le (Real.exp_pos _).le
    have hn1 : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hL)
    have hlog : Real.log n ≤ L := (Real.log_le_iff_le_exp (by positivity)).mpr hn
    let a (k : ℕ) := Real.log (↑(k+1 : ℕ))
    let F (i : ℕ) (x : ℝ) := x^(q+i) / (↑(q+i).factorial : ℝ)
    let g (v : Fin (q+(s+1)+1) → ℕ) := v 0 - 1
    have hg (v) (hv : v ∈ S) : g v ∈ Finset.range n := by
      have h := hb v hv
      rw [Fin.sum_univ_succ] at h
      have h0 := hp v hv 0
      have hle : v 0 ≤ n := Nat.le_floor ((Real.log_le_iff_le_exp
        (Nat.cast_pos.mpr h0)).mp ((le_add_of_nonneg_right
          (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)).trans h))
      exact Finset.mem_range.mpr (by unfold g; omega)
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) hg]
    calc
      _ ≤ ∑ k ∈ Finset.range n, Real.exp (L-a k) *
            ∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) * F i (L-a k) := by
        apply Finset.sum_le_sum
        intro k hk
        let T := S.filter fun v => g v = k
        have hT (v) (hv : v ∈ T) : v 0 = k+1 := by
          obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hv
          have h₀ := hp v h₁ 0
          unfold g at h₂
          omega
        let U := T.image fun v => Fin.tail v
        have hinj : Set.InjOn (fun v => Fin.tail v) (↑T : Set (Fin (q+(s+1)+1) → ℕ)) := by
          intro v hv w hw he
          simpa only [Fin.cons_self_tail] using
            congrArg₂ (fun a b => Fin.cons (α := fun _ => ℕ) a b)
              ((hT v hv).trans (hT w hw).symm) he
        have hak : a k ≤ L := (Real.log_le_log (by positivity)
          (Nat.cast_le.mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).trans hlog
        have hp' (w) (hw : w ∈ U) (i) : 0 < w i := by
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
          exact hp v (Finset.mem_filter.mp hv).1 i.succ
        have hb' (w) (hw : w ∈ U) : ∑ i, Real.log (w i) ≤ L-a k := by
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
          have h := hb v (Finset.mem_filter.mp hv).1
          rw [Fin.sum_univ_succ, hT v hv, add_comm] at h
          exact le_sub_iff_add_le.mpr h
        apply le_trans _ (ih U (sub_nonneg.mpr hak) hp' hb')
        unfold U
        erw [Finset.sum_image hinj]
        apply le_of_eq
        apply Finset.sum_congr rfl
        intro v hv
        rw [Fin.sum_univ_succ, hT v hv, ← sub_sub]
        rfl
      _ = Real.exp L * ∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) *
            ∑ k ∈ Finset.range n, F i (L-a k) / (↑(k+1 : ℕ)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        rw [Real.exp_sub, show Real.exp (a k) = (↑(k+1 : ℕ)) from Real.exp_log (by positivity)]
        ring
      _ ≤ Real.exp L * ∑ i ∈ Finset.range (s+1), (s.choose i : ℝ) *
            (F i L + F (i+1) L) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Finset.sum_le_sum
        exact fun i _ => mul_le_mul_of_nonneg_left (g0ThueHarmonic (q+i) n hL hlog)
          (Nat.cast_nonneg _)
      _ = _ := congrArg (Real.exp L * ·) (g0ThuePascal (fun i => F i L) s)

open NumberField NumberField.InfinitePlace in
/-- Lenstra's volume bound. The norm-preserving injection transfers the
weighted sum over integral ideals to the estimate for positive tuples. -/
lemma g0ThueLenstraVolume (M : Type) [Field M] [NumberField M] {r : ℕ}
    (hr : 3 ≤ r) (hm : Module.finrank ℚ M = r) :
    let s := nrComplexPlaces M
    let q := Units.rank M
    let d := (2 / Real.pi)^s * Real.sqrt ((discr M).natAbs : ℝ)
    Units.regulator M * classNumber M ≤ d * ∑ i ∈ Finset.range (s+1),
      (s.choose i : ℝ) * Real.log d^(q+i) / (q+i).factorial := by
  classical
  intro s q d
  have he : q+s+1 = r := by
    have h := card_add_two_mul_card_eq_rank M
    unfold q s Units.rank
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces]
    omega
  obtain ⟨S,hS,hvol⟩ := g0ThueLenstraIdeals M (by omega)
  obtain ⟨f,hinj,hp,hprod⟩ := g0ThueIdealTuples M (hm.trans he.symm) (by omega)
  have hΔ : 0 < ((discr M).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero M))
  have hd : 0 < d := by unfold d; positivity
  have hlog : 0 ≤ Real.log d := (g0ThueLenstraParameter M hr hm).1
  have hj (J : nonZeroDivisors (Ideal (RingOfIntegers M))) :
      (0 : ℝ) < Ideal.absNorm J.val := Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have heq (J) : Real.log (Ideal.absNorm J.val) = ∑ i, Real.log (f J i) := by
    rw [← hprod, Nat.cast_prod, Real.log_prod]
    exact fun i _ => (Nat.cast_pos.mpr (hp J i)).ne'
  have hp' (v) (hv : v ∈ S.image f) : ∀ i, 0 < v i := by
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hv
    exact hp J
  have hb (v) (hv : v ∈ S.image f) : ∑ i, Real.log (v i) ≤ Real.log d := by
    obtain ⟨J,hJ,rfl⟩ := Finset.mem_image.mp hv
    rw [← heq]
    exact Real.log_le_log (hj J) ((hS J).mp hJ)
  have h := g0ThueTupleSum q s (S.image f) hlog hp' hb
  rw [Finset.sum_image hinj.injOn, Real.exp_log hd] at h
  simp only [← mul_div_assoc] at h
  refine hvol.trans (le_trans (le_of_eq ?_) h)
  apply Finset.sum_congr rfl
  intro J _
  rw [Real.log_div hd.ne' (hj J).ne', heq]

/-- A nonzero discriminant of a tuple of algebraic integers is an integer
square times the field discriminant, by integral change of coordinates. -/
lemma g0ThueFieldDiscr {M : Type} [Field M] [NumberField M] {r : ℕ}
    (hdim : Module.finrank ℚ M = r) (b : Fin r → M)
    (hint : ∀ i, IsIntegral ℤ (b i)) (hne : Algebra.discr ℚ b ≠ 0) :
    ((NumberField.discr M).natAbs : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ := by
  classical
  let B := NumberField.integralBasis M
  let ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers M)
  let e : ι ≃ Fin r := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans (hdim.trans (Fintype.card_fin _).symm))
  have hc (i : Fin r) : ∃ c : ι → ℤ, ∑ j, c j • B j = b i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    exact (NumberField.mem_span_integralBasis M).mpr ⟨⟨b i, hint i⟩, rfl⟩
  choose c hc using hc
  let P : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => c i (e.symm j)
  let Q := P.map (algebraMap ℤ ℚ)
  have he : b = (Q.map (algebraMap ℚ M)).mulVec (B ∘ e.symm) := by
    funext i
    rw [← hc i, ← Equiv.sum_comp e.symm]
    simp [Matrix.mulVec, dotProduct, Q, P, zsmul_eq_mul]
  have hd : Algebra.discr ℚ b = (P.det : ℚ)^2 * (NumberField.discr M : ℚ) := by
    rw [he, Algebra.discr_of_matrix_mulVec, Algebra.discr_reindex, NumberField.coe_discr]
    have heq : Q.det = (P.det : ℚ) := (RingHom.map_det (algebraMap ℤ ℚ) P).symm
    rw [heq]
  have hp : P.det ≠ 0 := by
    intro h
    exact hne (by simp [hd, h])
  have hp1 : 1 ≤ (P.det.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hp
  rw [hd, map_mul, map_pow, map_intCast, map_intCast, norm_mul, norm_pow,
    Complex.norm_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.cast_natAbs, Int.cast_abs] at hp1
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hp1)

section ThueMinima

open scoped Classical Pointwise
open NumberField NumberField.Units.dirichletUnitTheorem MeasureTheory Module

/-- Twice the relative unit height is the sum of the absolute logarithms,
with the omitted logarithm determined by the product formula. -/
lemma g0ThueUnitLog {M : Type} [Field M] [NumberField M] (u : (𝓞 M)ˣ) :
    let x := Units.logEmbedding M (Additive.ofMul u)
    2 * Height.logHeight₁ (u : M) = (∑ w, |x w|) + |∑ w, x w| := by
  intro x
  let f (w : InfinitePlace M) := (w.mult : ℝ) * Real.log (w (u : M))
  have hfin (v : FinitePlace M) : Real.posLog (v (u : M)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _), ← v.norm_embedding_eq]
    exact FinitePlace.norm_le_one M v.maximalIdeal u.val
  have hs : ∑ w, f w = 0 := Units.sum_mult_mul_log u
  have he : 2 * Height.logHeight₁ (u : M) = ∑ w, (|f w| + f w) := by
    rw [NumberField.logHeight₁_eq]
    simp only [hfin, finsum_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.posLog_apply, mul_max_of_nonneg _ _ (Nat.cast_nonneg _), mul_zero]
    change 2 * max 0 (f w) = _
    rcases le_total 0 (f w) with h|h
    · rw [max_eq_right h, abs_of_nonneg h, two_mul]
    · rw [max_eq_left h, abs_of_nonpos h, neg_add_cancel, mul_zero]
  have split (g : InfinitePlace M → ℝ) :
      ∑ w, g w = (∑ w : {w : InfinitePlace M // w ≠ w₀}, g w.val) + g w₀ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w₀)]
    congr 1
    symm
    apply Finset.sum_bij' (fun w _ => w.val) (fun w hw => ⟨w,(Finset.mem_erase.mp hw).1⟩)
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun w _ => Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
    · exact fun _ _ => Finset.mem_univ _
  rw [he, Finset.sum_add_distrib, hs, add_zero, split]
  rw [split] at hs
  rw [eq_neg_of_add_eq_zero_right hs, abs_neg]
  rfl

/-- The open cross-polytope of diameter s has volume s^q / q!. -/
lemma g0ThueCrossVolume (ι : Type) [Fintype ι] [Nonempty ι] {s : ℝ} (hs : 0 < s) :
    volume {x : ι → ℝ | (∑ i, |x i|) < s / 2} =
      ENNReal.ofReal (s ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  have h := volume_sum_rpow_lt ι (p := 1) le_rfl (s / 2)
  simp only [div_one, Real.rpow_one, Real.Gamma_nat_eq_factorial,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) ≠ 0), Real.Gamma_one, mul_one] at h
  rw [h, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← mul_div_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Differences in the open half-ball have length strictly less than the diameter. -/
lemma g0ThueCrossDiff {ι : Type} [Fintype ι] {x y : ι → ℝ} {s : ℝ}
    (hx : (∑ i, |x i|) < s / 2) (hy : (∑ i, |y i|) < s / 2) :
    (∑ i, |(x-y) i|) < s := by
  apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ => abs_sub (x i) (y i))
  rw [Finset.sum_add_distrib]
  linarith

/-- Stretch a complementary subspace by a positive factor. The determinant
counts only the dimensions transverse to V. -/
lemma g0ThueStretchMap {ι : Type} [Fintype ι]
    (V : Submodule ℝ (ι → ℝ)) {a : ℝ} (ha : 0 < a) :
    ∃ (π : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
      (∀ x, x - π x ∈ V) ∧ (∀ x ∈ V, π x = 0) ∧
      (∀ x, A x = x + (a-1) • π x) ∧
      LinearMap.det A.toLinearMap = a ^ (Fintype.card ι - finrank ℝ V) := by
  obtain ⟨W,hW⟩ := V.exists_isCompl
  let e := V.prodEquivOfIsCompl W hW
  let π := W.subtype.comp ((LinearMap.snd ℝ V W).comp e.symm.toLinearMap)
  let D := (LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.smulOfNeZero ℝ W a ha.ne')
  let A := (e.symm.trans D).trans e
  have proj (v : V) (w : W) : π (e (v,w)) = w := by
    change ((e.symm (e (v,w))).2 : ι → ℝ) = _
    rw [e.symm_apply_apply]
  refine ⟨π, A, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨⟨v,w⟩, rfl⟩ := e.surjective x
    rw [proj]
    change (v : ι → ℝ) + w.val - w.val ∈ V
    rw [add_sub_cancel_right]
    exact v.property
  · intro x hx
    simpa [show e (⟨x,hx⟩,0) = x by change x + 0 = x; rw [add_zero]]
      using proj ⟨x,hx⟩ 0
  · intro x
    obtain ⟨⟨v,w⟩, rfl⟩ := e.surjective x
    rw [proj]
    change e (D (e.symm (e (v,w)))) = _
    rw [e.symm_apply_apply, sub_smul, one_smul]
    change (v : ι → ℝ) + a • (w : ι → ℝ) = (v : ι → ℝ) + w.val + _
    abel
  · have hd := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_pi] at hd
    change LinearMap.det (e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)) = _
    rw [LinearMap.det_conj]
    change LinearMap.det (LinearMap.prodMap (LinearMap.id : V →ₗ[ℝ] V)
      (a • (LinearMap.id : W →ₗ[ℝ] W))) = _
    rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
      one_mul, mul_one, show Fintype.card ι - finrank ℝ V = finrank ℝ W by omega]

/-- Enlarge a packing from one minimum to the next. On each projected
slice the enlargement is a translation, so lattice differences are preserved. -/
lemma g0ThueStretch {ι : Type} [Fintype ι] (L : Submodule ℤ (ι → ℝ))
    (V : Submodule ℝ (ι → ℝ)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : ∀ x ∈ L, x ∉ V → t ≤ ∑ i, |x i|)
    {P : Set (ι → ℝ)} (hm : MeasurableSet P) (hb : ∀ x ∈ P, (∑ i, |x i|) < s / 2)
    (hp : ∀ x ∈ P, ∀ y ∈ P, x-y ∈ L → x = y) :
    ∃ Q : Set (ι → ℝ), MeasurableSet Q ∧ (∀ x ∈ Q, (∑ i, |x i|) < t / 2) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, x-y ∈ L → x = y) ∧
      ENNReal.ofReal ((t/s) ^ (Fintype.card ι - finrank ℝ V)) * volume P ≤ volume Q := by
  let a := t/s
  have ha : 1 ≤ a := (one_le_div hs).mpr hst
  have ha' : 0 ≤ a-1 := sub_nonneg.mpr ha
  obtain ⟨π,A,hπ,hker,hA,hd⟩ := g0ThueStretchMap V (zero_lt_one.trans_le ha)
  let v (n : ℕ) := (TopologicalSpace.denseSeq V n).val
  let T (n : ℕ) := {z : ι → ℝ | (∑ i, |(z + v n) i|) < s / 2}
  let D (n : ℕ) := P ∩ π ⁻¹' disjointed T n
  let b (n : ℕ) := (a-1) • v n
  let Q (n : ℕ) := b n +ᵥ (A '' D n)
  have hmD (n) : MeasurableSet (D n) := by
    have hT (j) : MeasurableSet (T j) :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    exact hm.inter (((MeasurableSet.disjointed hT) n).preimage
      π.continuous_of_finiteDimensional.measurable)
  have hmQ (n) : MeasurableSet (Q n) := by
    apply MeasurableSet.const_vadd
    exact A.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr (hmD n)
  have hcover : P ⊆ ⋃ n, D n := by
    intro x hx
    have ho : IsOpen {w : V | (∑ i, |(π x + w.val) i|) < s / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have hne : {w : V | (∑ i, |(π x + w.val) i|) < s / 2}.Nonempty := by
      refine ⟨⟨x - π x,hπ x⟩, ?_⟩
      change (∑ i, |(π x + (x - π x)) i|) < _
      rw [add_sub_cancel]
      exact hb x hx
    obtain ⟨n,hn⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_mem_open ho hne
    have hx' : π x ∈ ⋃ n, disjointed T n := by
      rw [iUnion_disjointed]
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx'
    exact Set.mem_iUnion.mpr ⟨j,hx,hj⟩
  have hball (n) (x) (hx : x ∈ D n) : (∑ i, |(b n + A x) i|) < t/2 := by
    have ht' : (∑ i, |(π x + v n) i|) < s/2 := disjointed_subset T n hx.2
    rw [hA, show b n + (x + (a-1) • π x) = x + (a-1) • (π x + v n) by
      rw [smul_add]; unfold b; abel]
    apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ =>
      abs_add_le (x i) (((a-1) • (π x + v n)) i))
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha', Finset.sum_add_distrib,
      ← Finset.mul_sum]
    apply (add_lt_add_of_lt_of_le (hb _ hx.1) (mul_le_mul_of_nonneg_left ht'.le ha')).trans_eq
    unfold a
    field_simp
    ring
  have hproj (n) (x) : π (b n + A x) = a • π x := by
    have hh := hker _ (hπ x)
    rw [map_sub, sub_eq_zero] at hh
    have hb' : π (b n) = 0 := by
      unfold b v
      rw [map_smul, hker _ (TopologicalSpace.denseSeq V n).property, smul_zero]
    rw [map_add, hb', zero_add, hA, map_add, map_smul, ← hh, sub_smul, one_smul, add_sub_cancel]
  have same {n m : ℕ} {x y} (hx : x ∈ D n) (hy : y ∈ D m)
      (hxy : b n + A x - (b m + A y) ∈ L) : n = m ∧ x = y := by
    have hv : b n + A x - (b m + A y) ∈ V := by
      by_contra h
      exact (ht _ hxy h).not_gt (g0ThueCrossDiff (hball _ _ hx) (hball _ _ hy))
    have he := hker _ hv
    rw [map_sub, hproj, hproj, sub_eq_zero] at he
    have he' := smul_right_injective _ (zero_lt_one.trans_le ha).ne' he
    have hnm : n = m := by
      by_contra h
      exact Set.disjoint_left.mp (disjoint_disjointed T h) hx.2 (he'.symm ▸
        (show π y ∈ disjointed T m from hy.2))
    subst m
    rw [hA, hA, he', add_sub_add_left_eq_sub, add_sub_add_right_eq_sub] at hxy
    exact ⟨rfl,hp _ hx.1 _ hy.1 hxy⟩
  have hdQ : Pairwise (Function.onFun Disjoint Q) := by
    intro n m hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
    exact hne (same hx hy (by change b m + A y = b n + A x at he; rw [he, sub_self]; exact L.zero_mem)).1
  refine ⟨⋃ n, Q n, MeasurableSet.iUnion hmQ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n,_,⟨y,hy,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
    exact hball n y hy
  · intro x hx y hy hxy
    obtain ⟨n,_,⟨u,hu,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,_,⟨w,hw,rfl⟩,rfl⟩ := Set.mem_iUnion.mp hy
    obtain ⟨rfl,rfl⟩ := same hu hw hxy
    rfl
  · rw [measure_iUnion hdQ hmQ]
    apply (mul_le_mul_right ((measure_mono hcover).trans (measure_iUnion_le D)) _).trans
    rw [← ENNReal.tsum_mul_left]
    apply le_of_eq
    apply tsum_congr
    intro n
    unfold Q
    rw [measure_vadd]
    change _ = volume (A.toLinearMap '' D n)
    rw [Measure.addHaar_image_linearMap, hd, abs_of_nonneg (pow_nonneg (zero_le_one.trans ha) _)]

/-- A spanning discrete subgroup has a shortest vector outside any
proper subspace, for the sum of absolute coordinates. -/
lemma g0ThueNextMinimum {ι : Type} [Fintype ι] (L : Submodule ℤ (ι → ℝ))
    (hL : Submodule.span ℝ (L : Set (ι → ℝ)) = ⊤)
    (hf : ∀ r, ((L : Set (ι → ℝ)) ∩ Metric.closedBall 0 r).Finite)
    (V : Submodule ℝ (ι → ℝ)) (hV : finrank ℝ V < Fintype.card ι) :
    ∃ x ∈ L, x ∉ V ∧ 0 < (∑ i, |x i|) ∧
      ∀ y ∈ L, y ∉ V → (∑ i, |x i|) ≤ ∑ i, |y i| := by
  let F (x : ι → ℝ) := ∑ i, |x i|
  have hnorm (x) : ‖x‖ ≤ F x := by
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hex : ∃ x ∈ L, x ∉ V := by
    by_contra! h
    have ht : V = ⊤ := top_unique (hL ▸ (Submodule.span_le.mpr (show (L : Set _) ⊆ V from
      fun x hx => h x hx)))
    subst V
    simp at hV
  obtain ⟨x,hx,hvx⟩ := hex
  let S := {y | y ∈ L ∧ y ∉ V ∧ F y ≤ F x}
  have hS : S.Finite := (hf (F x)).subset (by
    intro y hy
    exact ⟨hy.1, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hnorm y).trans hy.2.2)⟩)
  obtain ⟨y,hy,hmin⟩ := Set.exists_min_image S F hS ⟨x,hx,hvx,le_rfl⟩
  have hy0 : y ≠ 0 := fun h => hy.2.1 (h ▸ V.zero_mem)
  refine ⟨y,hy.1,hy.2.1,(norm_pos_iff.mpr hy0).trans_le (hnorm y),?_⟩
  intro z hz hvz
  rcases le_total (F z) (F x) with h|h
  · exact hmin z ⟨hz,hvz,h⟩
  · exact hy.2.2.trans h

/-- Induction on the number of chosen vectors. The remaining dimensions
contribute the current minimum to the volume lower bound. -/
lemma g0ThueMinimaPacking {ι : Type} [Fintype ι] [Nonempty ι]
    (L : Submodule ℤ (ι → ℝ)) (hL : Submodule.span ℝ (L : Set (ι → ℝ)) = ⊤)
    (hf : ∀ r, ((L : Set (ι → ℝ)) ∩ Metric.closedBall 0 r).Finite)
    (n : ℕ) (hn : n ≤ Fintype.card ι) :
    let F (x : ι → ℝ) := ∑ i, |x i|
    ∃ (v : Fin n → ι → ℝ) (s : ℝ) (P : Set (ι → ℝ)),
      LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧ 0 < s ∧
      (∀ x ∈ L, x ∉ Submodule.span ℝ (Set.range v) → s ≤ F x) ∧
      MeasurableSet P ∧ (∀ x ∈ P, F x < s / 2) ∧
      (∀ x ∈ P, ∀ y ∈ P, x-y ∈ L → x = y) ∧
      ENNReal.ofReal ((∏ i, F (v i)) * s ^ (Fintype.card ι - n) /
        (Fintype.card ι).factorial) ≤ volume P := by
  intro F
  induction n with
  | zero =>
    obtain ⟨x,_,_,hs,hmin⟩ := g0ThueNextMinimum L hL hf ⊥ (by simp [Fintype.card_pos])
    let P := {y | F y < F x / 2}
    refine ⟨Fin.elim0,F x,P,linearIndependent_empty_type,fun i => i.elim0,hs,?_,?_,fun _ h => h,?_,?_⟩
    · intro y hy hv
      apply hmin y hy
      intro h
      change y = 0 at h
      exact hv (h.symm ▸ Submodule.zero_mem _)
    · exact (isOpen_lt (by unfold F; fun_prop) continuous_const).measurableSet
    · intro u hu v hv huv
      by_contra h
      exact (hmin _ huv (by simpa [sub_eq_zero] using h)).not_gt (g0ThueCrossDiff hu hv)
    · unfold P F
      rw [g0ThueCrossVolume ι hs]
      simp
  | succ n ih =>
    obtain ⟨v,s,P,hv,hl,hs,hmin,hm,hb,hp,hvol⟩ := ih (by omega)
    let V := Submodule.span ℝ (Set.range v)
    have hdim : finrank ℝ V = n := (finrank_span_eq_card hv).trans (Fintype.card_fin n)
    obtain ⟨x,hx,hvx,ht,hnext⟩ := g0ThueNextMinimum L hL hf V (by omega)
    let w : Fin (n+1) → ι → ℝ := Fin.snoc v x
    have hst := hmin x hx hvx
    obtain ⟨Q,hQ,hbQ,hpQ,hvolQ⟩ := g0ThueStretch L V hs hst hnext hm hb hp
    refine ⟨w,F x,Q,linearIndependent_finSnoc.mpr ⟨hv,hvx⟩,?_,ht,?_,hQ,hbQ,hpQ,?_⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [w] using hx
      | cast i => simpa [w] using hl i
    · intro y hy hwy
      apply hnext y hy
      have hsub : V ≤ Submodule.span ℝ (Set.range w) := Submodule.span_mono (by
        rintro _ ⟨i,rfl⟩
        exact ⟨i.castSucc,Fin.snoc_castSucc _ _ i⟩)
      exact fun h => hwy (hsub h)
    · rw [hdim] at hvolQ
      apply le_trans _ (le_trans (mul_le_mul_right hvol _) hvolQ)
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 1
      rw [Fin.prod_univ_castSucc]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      rw [div_pow, show Fintype.card ι - n = Fintype.card ι - (n+1) + 1 by omega,
        pow_succ, pow_succ]
      field_simp

/-- A measurable packing for the unit lattice has volume at most the
regulator, by disjointness of its translates in the fundamental domain. -/
lemma g0ThueRegulatorPacking (M : Type) [Field M] [NumberField M]
    {P : Set (logSpace M)} (hm : MeasurableSet P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, x-y ∈ Units.unitLattice M → x = y) :
    volume P ≤ ENNReal.ofReal (Units.regulator M) := by
  let L := Units.unitLattice M
  let B := Module.Free.chooseBasis ℤ L
  let F := ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ L B)
  have hd : IsAddFundamentalDomain L F volume := ZLattice.isAddFundamentalDomain B volume
  have : VAddInvariantMeasure L (logSpace M) volume :=
    ⟨fun g s _ => measure_preimage_add volume g.val s⟩
  have hreg : Units.regulator M = (volume F).toReal :=
    ZLattice.covolume_eq_measure_fundamentalDomain _ _ hd
  have hfin : volume F ≠ ⊤ := by
    intro h
    have := Units.regulator_pos M
    rw [hreg,h,ENNReal.toReal_top] at this
    exact lt_irrefl _ this
  rw [hreg,ENNReal.ofReal_toReal hfin]
  let T (u : L) := (u +ᵥ P) ∩ F
  have hdis : Pairwise (Function.onFun Disjoint T) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩ ⟨⟨y,hy,he⟩,_⟩
    change v.val + y = u.val + x at he
    have he' : x-y = v.val-u.val := by rw [sub_eq_sub_iff_add_eq_add, add_comm x]; exact he.symm
    have hxy := hp _ hx _ hy (by rw [he']; exact L.sub_mem v.property u.property)
    rw [hxy] at he
    exact huv (Subtype.ext (add_right_cancel he).symm)
  have hmT (u : L) : MeasurableSet (T u) :=
    (hm.const_vadd u).inter (ZSpan.fundamentalDomain_measurableSet _)
  rw [hd.measure_eq_tsum P, ← measure_iUnion hdis hmT]
  exact measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)

/-- Lift the successive minima to independent units with the quantitative
product bound. No index-one property is required. -/
lemma g0ThueShortUnits (M : Type) [Field M] [NumberField M] (hq : 0 < Units.rank M) :
    ∃ (u : Fin (Units.rank M) → (𝓞 M)ˣ) (hu : Units.IsMaxRank u),
      (∏ i, ∑ w, |Units.basisOfIsMaxRank hu i w|) ≤
        ((Units.rank M).factorial : ℝ) * Units.regulator M := by
  let ι := {w : InfinitePlace M // w ≠ w₀}
  have hcard : Fintype.card ι = Units.rank M :=
    (Fintype.card_congr (Units.equivFinRank M).symm).trans (Fintype.card_fin _)
  let : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ hq)
  obtain ⟨v,s,P,hv,hl,_,_,hm,_,hp,hvol⟩ := g0ThueMinimaPacking
    (Units.unitLattice M) (unitLattice_span_eq_top M) (unitLattice_inter_ball_finite M)
    (Units.rank M) hcard.ge
  have hu (i) : ∃ u : (𝓞 M)ˣ, Units.logEmbedding M (Additive.ofMul u) = v i := by
    obtain ⟨x,_,hx⟩ := hl i
    exact ⟨x.toMul,hx⟩
  choose u h using hu
  have hu' : Units.IsMaxRank u := by
    unfold Units.IsMaxRank
    simp_rw [h]
    exact hv
  refine ⟨u,hu',?_⟩
  simp_rw [Units.basisOfIsMaxRank_apply, h]
  have H := hvol.trans (g0ThueRegulatorPacking M hm hp)
  rw [hcard, Nat.sub_self, pow_zero, mul_one, ENNReal.ofReal_le_ofReal_iff
    (Units.regulator_pos M).le] at H
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (Units.rank M).factorial)).mp H

/-- Bound the determinant by expanding the product of the row sums over
all functions and retaining only the permutations. -/
lemma g0ThueDetRows {ι : Type} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ) :
    |D.det| ≤ ∏ i, ∑ w, |D i w| := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Fintype.prod_sum (fun i w => |D i w|)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let f (σ : Equiv.Perm ι) : ι → ι := σ
  have hf : Function.Injective f := fun _ _ h => Equiv.ext (congrFun h)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.image f)) (fun i _ _ => Finset.prod_nonneg fun _ _ =>
      abs_nonneg (D _ (i _))))
  rw [Finset.sum_image hf.injOn]
  apply Finset.sum_le_sum
  intro σ _
  rw [abs_mul, Finset.abs_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,f]

/-- Replacing one row by a coordinate vector controls the corresponding
inverse entry, with the replaced row's length removed from the product. -/
lemma g0ThueCramer {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (B : Basis κ ℝ (ι → ℝ)) (e : ι ≃ κ) (i : κ) (w : ι) :
    let D : Matrix ι ι ℝ := Matrix.of fun j => B (e j)
    (∑ j, |B i j|) * |B.repr (Pi.single w 1) i| * |D.det| ≤ ∏ k, ∑ j, |B k j| := by
  intro D
  let y : ι → ℝ := Pi.single w 1
  let c (j) := B.repr y (e j)
  let r := e.symm i
  let T := D.updateRow r y
  have he : (∑ j, c j • D j) = y := (e.sum_comp (fun k => B.repr y k • B k)).trans (B.sum_repr y)
  have ht : T.det = B.repr y i * D.det := by
    have h := D.det_updateRow_sum r c
    rw [he, smul_eq_mul, show c r = B.repr y i by simp [c,r]] at h
    exact h
  let R (j) := ∑ k, |D j k|
  have hrow : (∑ k, |T r k|) = 1 := by
    simp [T, y, Pi.single_apply, apply_ite abs]
  have hprod : (∏ j, ∑ k, |T j k|) = ∏ j ∈ Finset.univ.erase r, R j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), hrow, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    unfold T R
    rw [Matrix.updateRow_ne (Finset.mem_erase.mp hj).1]
  rw [← e.prod_comp (fun k => ∑ j, |B k j|), mul_assoc, ← abs_mul, ← ht]
  change _ ≤ ∏ j, R j
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
    show R r = ∑ j, |B i j| by simp [R,r,D]]
  exact mul_le_mul_of_nonneg_left ((g0ThueDetRows T).trans_eq hprod)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The regulator divides the determinant of the chosen family. Cancel
it against the product bound to control the inverse rows uniformly. -/
lemma g0ThueInverse {M : Type} [Field M] [NumberField M]
    {u : Fin (Units.rank M) → (𝓞 M)ˣ} (hu : Units.IsMaxRank u)
    (hp : (∏ i, ∑ w, |Units.basisOfIsMaxRank hu i w|) ≤
      ((Units.rank M).factorial : ℝ) * Units.regulator M) (i : Fin (Units.rank M)) :
    let B := Units.basisOfIsMaxRank hu
    (∑ w, |B i w|) * ∑ w, |B.repr (Pi.single w 1) i| ≤
      (Units.rank M : ℝ) * (Units.rank M).factorial := by
  intro B
  let ι := {w : InfinitePlace M // w ≠ w₀}
  let e := (Units.equivFinRank M).symm
  let D : Matrix ι ι ℝ := Matrix.of fun j => B (e j)
  have hdet : |D.det| = Units.regOfFamily u := by
    rw [Units.regOfFamily_eq_det']
    simp only [D, B, Units.basisOfIsMaxRank_apply, e]
    rfl
  have hd : Units.regulator M ≤ |D.det| := by
    rw [hdet, ← one_le_div (Units.regulator_pos M), Units.regOfFamily_div_regulator]
    have h := div_pos (Units.regOfFamily_pos hu) (Units.regulator_pos M)
    rw [Units.regOfFamily_div_regulator] at h
    exact_mod_cast (Nat.cast_pos.mp h : 1 ≤ _)
  have hc : Fintype.card ι = Units.rank M := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ _w : ι, ((Units.rank M).factorial : ℝ))
  · apply Finset.sum_le_sum
    intro w _
    apply le_of_mul_le_mul_right _ (Units.regulator_pos M)
    apply le_trans _ ((g0ThueCramer B e i w).trans hp)
    exact mul_le_mul_of_nonneg_left hd
      (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _))
  · simp [hc]

end ThueMinima

section ThueHeightLower

open scoped Classical ComplexOrder
open NumberField Module

/-- Hadamard's bound for a complex matrix whose entries lie in the
closed unit disc, via the eigenvalues of its Gram matrix. -/
lemma g0ThueGram {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (ha : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ^ 2 ≤ (n : ℝ)^n := by
  have h := Matrix.posSemidef_self_mul_conjTranspose A
  let eigen := h.isHermitian.eigenvalues
  have hp (i) : 0 ≤ eigen i := h.eigenvalues_nonneg i
  have htr : ∑ i, eigen i ≤ (n : ℝ) * n := by
    have he : (A * A.conjTranspose).trace = ((∑ i, eigen i : ℝ) : ℂ) := by
      rw [h.isHermitian.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
      rfl
    rw [← Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => hp i), ← he, Matrix.trace]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ _i : Fin n, (n : ℝ))
    · apply Finset.sum_le_sum
      intro i _
      rw [Matrix.diag_apply, Matrix.mul_apply]
      apply (norm_sum_le _ _).trans
      apply le_trans (b := ∑ _j : Fin n, (1 : ℝ))
      · apply Finset.sum_le_sum
        intro j _
        rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha i j)).trans (ha i j)
      · simp
    · simp
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) eigen
    (fun _ _ => zero_le_one) (by simpa using hn) (fun i _ => hp i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul] at ham
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => hp i) _)
    (ham.trans ((div_le_iff₀ (by positivity)).mpr htr)) n
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg fun i _ => hp i) hn.ne'] at hpow
  have he : (A * A.conjTranspose).det = ((∏ i, eigen i : ℝ) : ℂ) := by
    rw [h.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  rw [← Complex.norm_of_nonneg (Finset.prod_nonneg fun i _ => hp i), ← he, Matrix.det_mul,
    Matrix.det_conjTranspose, norm_mul, norm_star, ← sq] at hpow
  exact hpow

/-- Normalize each Vandermonde row before applying the Gram bound. -/
lemma g0ThueVanderUpper {n : ℕ} (hn : 0 < n) (x : Fin n → ℂ) :
    ‖(Matrix.vandermonde x).det‖ ^ 2 ≤
      (n : ℝ)^n * (∏ i, max 1 ‖x i‖) ^ (2*(n-1)) := by
  let r (i) := max 1 ‖x i‖ ^ (n-1)
  have hr (i) : 1 ≤ r i := one_le_pow₀ (le_max_left _ _)
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x i ^ j.val / (r i : ℂ)
  have he : Matrix.vandermonde x = Matrix.diagonal (fun i => (r i : ℂ)) * B := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.vandermonde_apply]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hr i)).ne')).symm
  have hB (i j) : ‖B i j‖ ≤ 1 := by
    change ‖x i ^ j.val / (r i : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_of_nonneg (zero_le_one.trans (hr i)), norm_pow]
    apply (div_le_one (zero_lt_one.trans_le (hr i))).mpr
    unfold r
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hprod : ‖∏ i, (r i : ℂ)‖ = (∏ i, max 1 ‖x i‖) ^ (n-1) := by
    rw [norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    exact Complex.norm_of_nonneg (zero_le_one.trans (hr i))
  rw [he, Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, hprod, mul_comm,
    mul_comm 2, pow_mul]
  exact mul_le_mul_of_nonneg_right (g0ThueGram hn B hB) (by positivity)

/-- Raising a generator to a prime power greater than the degree plus one
preserves separation of the embeddings. -/
lemma g0ThuePowerInjective {E : Type} [Field E] [NumberField E]
    (pb : PowerBasis ℚ E) (hx : pb.gen ≠ 0) {p : ℕ} (hp : p.Prime)
    (hd : finrank ℚ E + 1 < p) :
    Function.Injective (fun σ : E →ₐ[ℚ] ℂ => σ (pb.gen ^ p)) := by
  let x := pb.gen
  let F := IntermediateField.adjoin ℚ ({x ^ p} : Set E)
  let a : F := IntermediateField.AdjoinSimple.gen ℚ (x ^ p)
  have ha : algebraMap F E a = x ^ p := rfl
  have hr : ∃ y : F, y ^ p = a := by
    by_contra! h
    have he := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp h)
      (show aeval x (X ^ p - C a) = 0 by simp [ha]) (monic_X_pow_sub_C a hp.ne_zero)
    have hle := minpoly.natDegree_le (A := F) x
    rw [← he, natDegree_X_pow_sub_C] at hle
    have hdim := finrank_mul_finrank ℚ F E
    have h' := Nat.le_mul_of_pos_left (finrank F E) (finrank_pos (R := ℚ) (M := F))
    omega
  obtain ⟨y,hy⟩ := hr
  let b := algebraMap F E y
  have hb : b ^ p = x ^ p := by unfold b; rw [← map_pow,hy,ha]
  have hζ : b / x = 1 := by
    by_contra h
    have hpow : (b/x)^p = 1 := by rw [div_pow,hb,div_self (pow_ne_zero _ hx)]
    have hord := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (mt orderOf_eq_one_iff.mp h)
    have hpr : IsPrimitiveRoot (b/x) p := hord ▸ IsPrimitiveRoot.orderOf _
    have hle := minpoly.natDegree_le (A := ℚ) (b/x)
    rw [← cyclotomic_eq_minpoly_rat hpr hp.pos, natDegree_cyclotomic, Nat.totient_prime hp] at hle
    omega
  have he := (div_eq_one_iff_eq hx).mp hζ
  intro σ τ h
  have heq : σ.comp F.val = τ.comp F.val := by
    apply IntermediateField.adjoin_algHom_ext
    rintro z (rfl : z = x ^ p)
    exact h
  apply pb.algHom_ext
  rw [← he]
  exact DFunLike.congr_fun heq y

/-- A generator with a nonzero archimedean logarithm cannot be
conjugate to a proper power, by maximizing the absolute logarithm. -/
lemma g0ThueNoPowerRoot {E : Type} [Field E] [NumberField E]
    (pb : PowerBasis ℚ E) {p : ℕ} (hp : 1 < p)
    (hlog : ∃ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ pb.gen‖ ≠ 0) :
    aeval (pb.gen ^ p) (minpoly ℚ pb.gen) ≠ 0 := by
  intro h
  obtain ⟨τ,hτ⟩ := hlog
  let f (σ : E →ₐ[ℚ] ℂ) := |Real.log ‖σ pb.gen‖|
  obtain ⟨σ,_,hs⟩ := Finset.exists_max_image Finset.univ f ⟨τ,Finset.mem_univ _⟩
  have hf : 0 < f σ := (abs_pos.mpr hτ).trans_le (hs τ (Finset.mem_univ _))
  have ht := hs (σ.comp (pb.lift _ h)) (Finset.mem_univ _)
  unfold f at ht
  rw [AlgHom.comp_apply, pb.lift_gen, map_pow, norm_pow, Real.log_pow, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at ht
  exact (lt_mul_of_one_lt_left hf (by exact_mod_cast hp : (1:ℝ) < p)).not_ge ht

/-- Reduction modulo p makes the expanded polynomial a p-th power.
At an integral root the value at the p-th power is divisible by p. -/
lemma g0ThueFrobenius {E : Type} [Field E] [NumberField E] {x : E}
    (hi : IsIntegral ℤ x) (f : ℤ[X]) (hf : aeval x f = 0) {p : ℕ} (hp : p.Prime) :
    ∃ z : E, IsIntegral ℤ z ∧ aeval (x^p) f = (p : E) * z := by
  let : Fact p.Prime := ⟨hp⟩
  let g := expand ℤ p f - f ^ p
  have hg : g.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [show g = expand ℤ p f - f ^ p from rfl, Polynomial.map_sub, map_expand,
      ZMod.expand_card, Polynomial.map_pow, sub_self]
  have hd : C (p : ℤ) ∣ g := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [coeff_map] using congrArg (fun h => coeff h i) hg
  obtain ⟨q,hq⟩ := hd
  have hq' : IsIntegral ℤ (aeval x q) := by
    let y : 𝓞 E := ⟨x,hi⟩
    have he : aeval x q = algebraMap (𝓞 E) E (aeval y q) := by
      exact aeval_algHom_apply (IsScalarTower.toAlgHom ℤ (𝓞 E) E) y q
    rw [he]
    exact (aeval y q).property
  refine ⟨aeval x q,hq',?_⟩
  have he := congrArg (aeval x) hq
  have hex : aeval x (expand ℤ p f) = aeval (x^p) f := by
    rw [← eval_map_algebraMap, map_expand, expand_eval, eval_map_algebraMap]
  unfold g at he
  simpa only [map_sub, map_pow, hex, hf, zero_pow hp.ne_zero, sub_zero, map_mul, aeval_C,
    map_natCast] using he

/-- The second block of monic columns is f, Xf, ... . Evaluation at
the roots in the first block zeros out the top right corner. -/
lemma g0ThueVanderBlocks {d : ℕ} (x y : Fin d → ℂ) (f : ℂ[X])
    (hm : f.Monic) (hd : f.natDegree = d) (hx : ∀ i, f.eval (x i) = 0) :
    (Matrix.vandermonde (Fin.append x y)).det =
      (Matrix.vandermonde x).det * ((∏ i, f.eval (y i)) * (Matrix.vandermonde y).det) := by
  let g : Fin (d+d) → ℂ[X] :=
    Fin.append (fun i : Fin d => X ^ i.val) (fun i : Fin d => f * X ^ i.val)
  have hdeg (i) : (g i).natDegree = i.val := by
    cases i using Fin.addCases with
    | left j => simp [g]
    | right j =>
      simp only [g, Fin.append_right, natDegree_mul hm.ne_zero (monic_X_pow _).ne_zero,
        hd, natDegree_X_pow, Fin.val_natAdd]
  have hmon (i) : (g i).Monic := by
    cases i using Fin.addCases with
    | left j => simpa only [g, Fin.append_left] using (monic_X_pow (R := ℂ) j.val)
    | right j => simpa only [g, Fin.append_right] using hm.mul (monic_X_pow j.val)
  let D := Matrix.of fun i j => (g j).eval (Fin.append x y i)
  let e : Fin d ⊕ Fin d ≃ Fin (d+d) := finSumFinEquiv
  have he : Matrix.reindex e.symm e.symm D =
      Matrix.fromBlocks (Matrix.vandermonde x) 0 (Matrix.vandermonde y)
        (Matrix.diagonal (fun i => f.eval (y i)) * Matrix.vandermonde y) := by
    have happ {α : Type} (u v : Fin d → α) (i : Fin d) : Fin.append u v (i.addNat d) = v i := by
      rw [show i.addNat d = Fin.natAdd d i from Fin.ext (Nat.add_comm _ _), Fin.append_right]
    ext i j
    cases i <;> cases j <;>
      simp [D,e,Matrix.reindex_apply,g,Matrix.vandermonde_apply,hx,Matrix.diagonal_mul,happ]
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _ hdeg hmon,
    ← Matrix.det_reindex_self e.symm D, he, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_mul, Matrix.det_diagonal]

/-- The embedding matrix of integral powers is a transposed Vandermonde,
with determinant of modulus at least one when its nodes are distinct. -/
lemma g0ThueVanderIntegral {E : Type} [Field E] [NumberField E] {d : ℕ}
    (hd : finrank ℚ E = d) (e : Fin d ≃ (E →ₐ[ℚ] ℂ)) {x : E}
    (hi : IsIntegral ℤ x) (hinj : Function.Injective fun σ : E →ₐ[ℚ] ℂ => σ x) :
    1 ≤ ‖(Matrix.vandermonde fun i => e i x).det‖ := by
  let b (i : Fin d) := x ^ i.val
  have he : Algebra.embeddingsMatrixReindex ℚ ℂ b e =
      (Matrix.vandermonde fun i => e i x).transpose := by
    ext i j
    change e j (x ^ i.val) = (e j x) ^ i.val
    rw [map_pow]
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr (hinj.comp e.injective)
  have hne : Algebra.discr ℚ b ≠ 0 := by
    intro h
    have H := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
    rw [h,map_zero, he, Matrix.det_transpose] at H
    exact pow_ne_zero 2 hv H.symm
  have h := g0ThueFieldDiscr hd b (fun i => hi.pow _) hne
  rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e, he, Matrix.det_transpose,
    norm_pow] at h
  have h1 : (1 : ℝ) ≤ (NumberField.discr E).natAbs := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  exact le_of_sq_le_sq (by rw [one_pow]; exact h1.trans h) (norm_nonneg _)

/-- Extract a factor p^d from the product over the second block of nodes. -/
lemma g0ThuePrimeNorm {E : Type} [Field E] [NumberField E] {d p : ℕ}
    (hd : finrank ℚ E = d) {x : E} (hi : IsIntegral ℤ x) (hp : p.Prime)
    (hn : aeval (x ^ p) (minpoly ℚ x) ≠ 0) :
    (p : ℝ) ^ d ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ (aeval (x ^ p) (minpoly ℚ x)))‖ := by
  obtain ⟨z,hz,he⟩ := g0ThueFrobenius hi _ (minpoly.aeval ℤ x) hp
  have hmin : minpoly ℚ x = (minpoly ℤ x).map (algebraMap ℤ ℚ) := by
    simpa using minpoly.isIntegrallyClosed_eq_field_fractions ℚ E hi
  rw [hmin, aeval_map_algebraMap, he] at hn ⊢
  have hnz := Algebra.norm_ne_zero_iff (R := ℚ) |>.mpr (right_ne_zero_of_mul hn)
  let a : ℤ := Algebra.norm ℤ (⟨z,hz⟩ : 𝓞 E)
  have hcast : (a : ℚ) = Algebra.norm ℚ z := Algebra.coe_norm_int _
  have ha : a ≠ 0 := fun h => hnz (by rw [← hcast,h,Int.cast_zero])
  rw [map_mul, ← hcast, show (p : E) = algebraMap ℚ E (p : ℚ) by simp,
    Algebra.norm_algebraMap, hd, map_mul, map_pow, map_natCast, map_intCast, norm_mul,
    norm_pow, Complex.norm_natCast, Complex.norm_intCast]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs ha)

/-- Combine the two integral discriminants and the Frobenius norm
with the normalized determinant bound. -/
lemma g0ThueDoubleVander {E : Type} [Field E] [NumberField E]
    (pb : PowerBasis ℚ E) (hx : pb.gen ≠ 0) (hi : IsIntegral ℤ pb.gen)
    (hlog : ∃ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ pb.gen‖ ≠ 0)
    {d p : ℕ} (hd : finrank ℚ E = d) (hp : p.Prime) (hle : d + 1 < p) :
    let P := ∏ σ : E →ₐ[ℚ] ℂ, max 1 ‖σ pb.gen‖
    ((p : ℝ) ^ d)^2 ≤ (↑(d+d : ℕ) : ℝ)^(d+d) * (P^(p+1)) ^ (2*(d+d-1)) := by
  intro P
  have hd' : 0 < d := hd ▸ finrank_pos (R := ℚ) (M := E)
  let e : Fin d ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card,hd])
  let x (i : Fin d) := e i pb.gen
  let y (i : Fin d) := e i (pb.gen ^ p)
  let f := (minpoly ℚ pb.gen).map (algebraMap ℚ ℂ)
  have hf (i) (z : E) : f.eval (e i z) = e i (aeval z (minpoly ℚ pb.gen)) := by
    rw [show f = _ from rfl, eval_map_algebraMap, aeval_algHom_apply]
  have hdet : (p : ℝ)^d ≤ ‖(Matrix.vandermonde (Fin.append x y)).det‖ := by
    have hm : f.Monic := (minpoly.monic (IsIntegral.of_finite ℚ pb.gen)).map _
    have hdeg : f.natDegree = d := by
      unfold f
      rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, pb.natDegree_minpoly,
        ← pb.finrank, hd]
    have hz (i) : f.eval (x i) = 0 := by rw [show x i = _ from rfl, hf, minpoly.aeval,map_zero]
    rw [g0ThueVanderBlocks x y f hm hdeg hz, norm_mul, norm_mul]
    have h₁ := g0ThueVanderIntegral hd e hi (fun _ _ h => pb.algHom_ext h)
    have h₂ := g0ThueVanderIntegral hd e (hi.pow p)
      (g0ThuePowerInjective pb hx hp (by omega))
    have h₃ := g0ThuePrimeNorm hd hi hp (g0ThueNoPowerRoot pb hp.one_lt hlog)
    rw [Algebra.norm_eq_prod_embeddings, ← e.prod_comp] at h₃
    have he : ∏ i, f.eval (y i) = ∏ i, e i (aeval (pb.gen ^ p) (minpoly ℚ pb.gen)) :=
      Finset.prod_congr rfl fun i _ => hf i _
    rw [he]
    exact h₃.trans ((le_mul_of_one_le_right (norm_nonneg _) h₂).trans
      (le_mul_of_one_le_left (by positivity) h₁))
  apply (pow_le_pow_left₀ (by positivity) hdet 2).trans
  have hprod : (∏ i, max 1 ‖Fin.append x y i‖) = P ^ (p+1) := by
    have hy (i) : max 1 ‖y i‖ = (max 1 ‖x i‖)^p := by
      unfold y x
      rw [map_pow, norm_pow]
      rcases le_total 1 ‖e i pb.gen‖ with h|h
      · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
      · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg _) h)]
    have he : ∏ i, max 1 ‖x i‖ = P := e.prod_comp (fun σ => max 1 ‖σ pb.gen‖)
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left,Fin.append_right,hy, Finset.prod_pow,he,pow_succ']
  exact hprod ▸ g0ThueVanderUpper (by omega : 0 < d+d) (Fin.append x y)

/-- Bertrand's prime and the logarithm of the doubled determinant
give a degree-uniform lower bound for the logarithmic Mahler measure. -/
lemma g0ThueMahlerLower {E : Type} [Field E] [NumberField E]
    (pb : PowerBasis ℚ E) (hx : pb.gen ≠ 0) (hi : IsIntegral ℤ pb.gen)
    (hlog : ∃ σ : E →ₐ[ℚ] ℂ, Real.log ‖σ pb.gen‖ ≠ 0) :
    1 / (32 * (finrank ℚ E : ℝ)) ≤ ∑ σ : E →ₐ[ℚ] ℂ, Real.posLog ‖σ pb.gen‖ := by
  let d := finrank ℚ E
  have hd : 0 < d := finrank_pos
  obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*d) (by omega)
  let P := ∏ σ : E →ₐ[ℚ] ℂ, max 1 ‖σ pb.gen‖
  have hP : 1 ≤ P := Finset.one_le_prod₀ fun _ _ => le_max_left _ _
  have hP' : 0 < P := zero_lt_one.trans_le hP
  have he : Real.log P = ∑ σ : E →ₐ[ℚ] ℂ, Real.posLog ‖σ pb.gen‖ := by
    unfold P
    rw [Real.log_prod (fun i _ => (zero_lt_one.trans_le (le_max_left 1 ‖i pb.gen‖)).ne')]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Real.posLog_apply]
    rcases le_total 1 ‖σ pb.gen‖ with h|h
    · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
    · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos (norm_nonneg _) h)]
  rw [← he]
  have hp' := hp.pos
  have h := Real.log_le_log (by positivity) (g0ThueDoubleVander pb hx hi hlog
    (rfl : finrank ℚ E = d) hp (by omega))
  change Real.log (((p : ℝ) ^ d)^2) ≤ Real.log ((↑(d+d : ℕ) : ℝ)^(d+d) *
    (P^(p+1)) ^ (2*(d+d-1))) at h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow] at h
  have hlo' := Real.log_le_log (by positivity : 0 < (2:ℝ) * ↑(d+d : ℕ))
    (show (2:ℝ) * ↑(d+d : ℕ) ≤ p by exact_mod_cast (show 2*(d+d) ≤ p by omega))
  rw [Real.log_mul (by norm_num) (by positivity)] at hlo'
  have hb : (↑(2*(d+d-1) : ℕ) : ℝ) * ↑(p+1 : ℕ) ≤ 36 * d * d := by
    have h' := Nat.mul_le_mul (show 2*(d+d-1) ≤ 4*d by omega) (show p+1 ≤ 9*d by omega)
    have hh : 2*(d+d-1)*(p+1) ≤ 36*d*d := h'.trans_eq (by ring)
    exact_mod_cast hh
  rw [← mul_assoc (↑(2*(d+d-1) : ℕ) : ℝ)] at h
  have h' := h.trans (add_le_add_right (mul_le_mul_of_nonneg_right hb (Real.log_nonneg hP)) _)
  push_cast at h' hlo'
  have hlog' : (9/8:ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (9/8:ℝ)*d)
  change (9/8:ℝ)*d * 1 ≤ (9/8:ℝ)*d * (Real.log P * (32*d))
  linarith [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_left hlo' (Nat.cast_nonneg d)]

/-- Extend the embeddings of a subfield and group the resulting
nonnegative logarithms into archimedean places of the ambient field. -/
lemma g0ThueSubfieldHeight {E M : Type} [Field E] [NumberField E]
    [Field M] [NumberField M] (j : E →ₐ[ℚ] M) (x : E) :
    (∑ σ : E →ₐ[ℚ] ℂ, Real.posLog ‖σ x‖) ≤ Height.logHeight₁ (j x) := by
  choose τ ht using (fun σ => g0ThueExtend j σ)
  let t (σ) := (τ σ).toRingHom
  have hti : Function.Injective t := by
    intro σ σ' h
    ext y
    rw [← ht, ← ht σ']
    exact DFunLike.congr_fun h (j y)
  let g (φ : M →+* ℂ) := Real.posLog ‖φ (j x)‖
  have he : (∑ σ : E →ₐ[ℚ] ℂ, Real.posLog ‖σ x‖) = ∑ φ ∈ Finset.univ.image t, g φ := by
    rw [Finset.sum_image hti.injOn]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← ht σ]
    rfl
  rw [he, NumberField.logHeight₁_eq]
  apply le_add_of_le_of_nonneg _ (finsum_nonneg fun _ => Real.posLog_nonneg)
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Real.posLog_nonneg))
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro w _
  have hw := InfinitePlace.card_filter_mk_eq w
  rw [← hw, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro φ hφ
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

/-- Apply the prime argument in the field generated by the element
itself. A nonzero logarithmic coordinate excludes torsion. -/
lemma g0ThueHeightFloor {M : Type} [Field M] [NumberField M] {x : M}
    (hi : IsIntegral ℤ x) (hx : x ≠ 0)
    (hlog : ∃ σ : M →ₐ[ℚ] ℂ, Real.log ‖σ x‖ ≠ 0) :
    1 / (32 * (finrank ℚ M : ℝ)) ≤ Height.logHeight₁ x := by
  let E := IntermediateField.adjoin ℚ ({x} : Set M)
  let : NumberField E := NumberField.of_module_finite ℚ E
  let pb : PowerBasis ℚ E := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite ℚ x)
  have hg : E.val pb.gen = x := rfl
  have hgi : IsIntegral ℤ pb.gen :=
    (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp hi
  have hg0 : pb.gen ≠ 0 := fun h => hx (hg.symm.trans (by rw [h,map_zero]))
  obtain ⟨σ,hσ⟩ := hlog
  have h := g0ThueMahlerLower pb hg0 hgi ⟨σ.comp E.val,hσ⟩
  have hle : finrank ℚ E ≤ finrank ℚ M := by
    rw [← finrank_mul_finrank ℚ E M]
    exact Nat.le_mul_of_pos_right _ finrank_pos
  apply le_trans _ (h.trans (g0ThueSubfieldHeight E.val pb.gen))
  have hd : 0 < finrank ℚ E := finrank_pos
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by norm_num))

open NumberField.Units.dirichletUnitTheorem in
/-- Every row in a full-rank unit family has a nonzero log coordinate. -/
lemma g0ThueUnitFloor {M : Type} [Field M] [NumberField M]
    {u : Fin (Units.rank M) → (𝓞 M)ˣ} (hu : Units.IsMaxRank u) (i : Fin (Units.rank M)) :
    1 / (32 * (finrank ℚ M : ℝ)) ≤ Height.logHeight₁ (u i : M) := by
  apply g0ThueHeightFloor (u i).val.property (Units.coe_ne_zero _)
  by_contra! h
  apply (Units.basisOfIsMaxRank hu).ne_zero i
  rw [Units.basisOfIsMaxRank_apply]
  funext w
  change (w.val.mult : ℝ) * Real.log (w.val (u i : M)) = 0
  rw [← InfinitePlace.norm_embedding_eq, show Real.log ‖w.val.embedding (u i : M)‖ = 0 from
    h w.val.embedding.toRatAlgHom, mul_zero]

end ThueHeightLower

/-- Remove one length from the product bound using the height floor
on every other vector. -/
lemma g0ThueLengthCap {q r : ℕ} {ρ : ℝ} (hr : 3 ≤ r)
    (F : Fin q → ℝ) (hl : ∀ i, 1 / (32 * (r : ℝ)) ≤ F i)
    (hp : ∏ i, F i ≤ (q.factorial : ℝ) * ρ) (i : Fin q) :
    F i ≤ q.factorial * (32 * (r : ℝ))^(q-1) * ρ := by
  have hs := Finset.prod_le_prod₀ (s := Finset.univ.erase i)
    (fun j _ => by positivity : ∀ j ∈ Finset.univ.erase i, (0:ℝ) ≤ 1 / (32 * r))
    (fun j _ => hl j)
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, div_pow, one_pow] at hs
  have h := mul_le_mul_of_nonneg_left hs ((by positivity : (0:ℝ) ≤ 1 / (32 * r)).trans (hl i))
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_div_assoc, mul_one] at h
  exact ((div_le_iff₀ (by positivity)).mp (h.trans hp)).trans_eq (by ring)

end SmaleB.Paper.Decision.HeightTools
