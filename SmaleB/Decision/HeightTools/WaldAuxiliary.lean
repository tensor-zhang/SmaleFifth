import SmaleB.Decision.HeightTools.WaldReduction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange

/-!
# Auxiliary polynomials, Feldman estimates and simultaneous interpolation

Extracted from the genus-zero Thue argument, independently of the binary form.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools
open Polynomial

section ThueAuxiliary

open scoped Classical
open MeasureTheory Module Metric

/-- Packing bound for the auxiliary function argument. The relevant
dimension is that of the space containing the truncated functions. -/
lemma g0ThuePacking {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (z : I → E) {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (hz : ∀ i, ‖z i‖ ≤ R) (hcard : (1 + R/r)^(finrank ℝ E) < (Fintype.card I:ℝ)) :
    ∃ i j, i ≠ j ∧ ‖z i - z j‖ ≤ 2*r := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let A (i) := closedBall (z i) r
  by_contra! h
  have hd : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply closedBall_disjoint_closedBall
    rw [dist_eq_norm,← two_mul]
    exact h i j hij
  have hs : (⋃ i ∈ (Finset.univ : Finset I), A i) ⊆ closedBall (0:E) (r+R) := by
    apply Set.iUnion₂_subset
    intro i _
    exact closedBall_subset_closedBall' (add_le_add_right (by rw [dist_zero_right]; exact hz i) _)
  have hle := measureReal_mono (μ := μ) hs measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne)] at hle
  simp only [A,Measure.addHaar_real_closedBall μ _ hr.le,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Measure.addHaar_real_closedBall μ _ (add_nonneg hr.le hR),← mul_assoc] at hle
  have hp : 0 < μ.real (ball (0:E) 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)).ne' measure_ball_lt_top.ne
  have h' := le_of_mul_le_mul_right hle hp
  apply hcard.not_ge
  rw [show 1 + R/r = (r+R)/r by field_simp,div_pow]
  exact (le_div_iff₀ (by positivity)).mpr h'

/-- Siegel's pigeonhole step for a collection of vectors in a
finite-dimensional real normed space. Take differences of two boxes. -/
lemma g0ThueSiegel {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype I] (z : I → E) {P U V : ℝ}
    (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V) (hi : 0 < Fintype.card I)
    (hz : ∑ i, ‖z i‖ ≤ 2 * Real.exp U)
    (hd : (finrank ℝ E:ℝ) * (P + U + V + Real.log 9) ≤ Fintype.card I * P) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ Real.exp P) ∧
      ‖∑ i, c i • z i‖ ≤ Real.exp (-V) / 2 := by
  let N := ⌊Real.exp P⌋₊
  let X (a : I → Fin (N+1)) := ∑ i, (a i).val • z i
  have hN : (N:ℝ) ≤ Real.exp P := Nat.floor_le (Real.exp_pos _).le
  have ha (a : I → Fin (N+1)) (i) : ((a i).val:ℝ) ≤ Real.exp P :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (a i).isLt)).trans hN
  have hX (a) : ‖X a‖ ≤ 2 * Real.exp (P+U) := by
    rw [Real.exp_add,mul_left_comm]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => norm_nsmul_le.trans
      (mul_le_mul_of_nonneg_right (ha a i) (norm_nonneg _))
  have hcard : (1 + 2 * Real.exp (P+U)/(Real.exp (-V)/4))^(finrank ℝ E) <
      (Fintype.card (I → Fin (N+1)):ℝ) := by
    have hb : 1 + 2 * Real.exp (P+U)/(Real.exp (-V)/4) ≤ Real.exp (P+U+V+Real.log 9) := by
      rw [Real.exp_add (P+U+V),Real.exp_log (by norm_num),Real.exp_neg,div_div_eq_mul_div,
        div_inv_eq_mul,mul_right_comm,mul_assoc 2,← Real.exp_add]
      linarith only [Real.one_le_exp_iff.mpr (show 0 ≤ P+U+V by positivity)]
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    apply (pow_le_pow_left₀ (by positivity) hb _).trans_lt
    rw [← Real.exp_nat_mul]
    apply (Real.exp_le_exp.mpr hd).trans_lt
    rw [Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (Real.exp_pos _).le hi.ne'
  obtain ⟨a,b,hab,he⟩ := g0ThuePacking X (by positivity) (by positivity) hX hcard
  let c (i) : ℤ := (a i).val - ((b i).val:ℤ)
  refine ⟨c,?_,?_,?_⟩
  · by_contra! h
    apply hab
    funext i
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp (h i) : ((a i).val:ℤ) = (b i).val)
  · intro i
    unfold c
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
    constructor <;> linarith [ha a i,ha b i,Nat.cast_nonneg (α := ℝ) (a i).val,
      Nat.cast_nonneg (α := ℝ) (b i).val]
  · have he' : (∑ i, c i • z i) = X a - X b := by
      simp [X,c,sub_smul,Finset.sum_sub_distrib]
    rw [he']
    exact he.trans_eq (by ring)

open scoped NNReal in
/-- Taylor truncation along a radial complex line. The values may
lie in a Banach space of functions on the smaller polydisc. -/
lemma g0ThueCauchyTail {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (T : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : DifferentiableOn ℂ f (closedBall 0 (Real.exp 1)))
    (hm : ∀ u ∈ closedBall (0:ℂ) (Real.exp 1), ‖f u‖ ≤ B) :
    let z := ∑ j ∈ Finset.range T, cauchyPowerSeries f 0 (Real.exp 1) j (fun _ => 1)
    ‖z‖ ≤ 2*B ∧ ‖f 1 - z‖ ≤ B * (2 * Real.exp (-(T:ℝ))) := by
  intro z
  let R : ℝ≥0 := ⟨Real.exp 1,(Real.exp_pos _).le⟩
  let u (n) := cauchyPowerSeries f 0 (Real.exp 1) n (fun _ => 1)
  have hR : 0 < R := Real.exp_pos _
  have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := h.hasFPowerSeriesOnBall (R := R) hR
  have hu : HasSum u (f 1) := by
    have h1 : (1:ℂ) ∈ eball (0:ℂ) (R:ENNReal) := by
      rw [eball_coe,mem_ball,dist_zero_right,norm_one]
      exact lt_trans one_lt_two he
    have ht := hp.hasSum h1
    rw [zero_add] at ht
    exact ht
  let q := (Real.exp 1)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q ≤ 1/2 := by
    unfold q
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he.le
  have hu' (n) : ‖u n‖ ≤ B * q^n := by
    have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (Real.exp_pos 1)
      (h.diffContOnCl_ball (Set.Subset.refl _)) (fun x hx => hm x (sphere_subset_closedBall hx))
    have he' : n.factorial • u n = iteratedDeriv n f 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv]
      exact hp.factorial_smul 1 n
    rw [← he',← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast] at hd
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.factorial_pos n) : 0 < (n.factorial:ℝ))
    apply hd.trans_eq
    unfold q
    rw [inv_pow,div_eq_mul_inv,mul_assoc]
  have hgeom := hasSum_geometric_of_lt_one hq.le (show q < 1 by linarith)
  have hq2 : (1-q)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith)]
    linarith
  constructor
  · have hsum := (hgeom.mul_left B).summable.sum_le_tsum (Finset.range T)
      (fun i _ => mul_nonneg hb (pow_nonneg hq.le _))
    rw [(hgeom.mul_left B).tsum_eq] at hsum
    exact (norm_sum_le_of_le _ (fun i _ => hu' i)).trans
      (hsum.trans (by rw [mul_comm (2:ℝ)]; exact mul_le_mul_of_nonneg_left hq2 hb))
  · apply ((hasSum_nat_add_iff' T).mpr hu).norm_le_of_bounded
      (hgeom.mul_left (B * q^T)) (fun i => (hu' (i+T)).trans_eq (by rw [pow_add]; ring)) |>.trans
    have hpow : q^T = Real.exp (-(T:ℝ)) := by
      rw [Real.exp_neg,show (T:ℝ) = T * (1:ℝ) by ring,Real.exp_nat_mul,inv_pow]
    rw [hpow,mul_assoc,mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq2 (Real.exp_pos _).le) hb

/-- A radial version of the auxiliary function construction for
E = e. Only the real dimension of the span of the truncated series
enters the volume comparison. -/
lemma g0ThueAuxiliary {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : I → ℂ → E) (B : I → ℝ) (hi : 0 < Fintype.card I)
    (hb : ∀ i, 0 ≤ B i) (h : ∀ i, DifferentiableOn ℂ (f i) (closedBall 0 (Real.exp 1)))
    (hm : ∀ i, ∀ u ∈ closedBall (0:ℂ) (Real.exp 1), ‖f i u‖ ≤ B i)
    {P U V : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : ∑ i, B i ≤ Real.exp U)
    (T : ℕ) (ht : P + U + V + Real.log 4 ≤ T)
    (hd : let z (i) := ∑ j ∈ Finset.range T, cauchyPowerSeries (f i) 0 (Real.exp 1) j (fun _ => 1)
          (finrank ℝ (Submodule.span ℝ (Set.range z)):ℝ) * (P + U + V + Real.log 9) ≤
            Fintype.card I * P) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ Real.exp P) ∧
      ‖∑ i, c i • f i 1‖ ≤ Real.exp (-V) := by
  let z (i) := ∑ j ∈ Finset.range T, cauchyPowerSeries (f i) 0 (Real.exp 1) j (fun _ => 1)
  let W := Submodule.span ℝ (Set.range z)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  let x (i) : W := ⟨z i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hz (i) : ‖z i‖ ≤ 2*B i ∧ ‖f i 1 - z i‖ ≤ B i*(2*Real.exp (-(T:ℝ))) :=
    g0ThueCauchyTail (f i) T (hb i) (h i) (hm i)
  have hx : ∑ i, ‖x i‖ ≤ 2 * Real.exp U := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hz i).1
  obtain ⟨c,hc,hc',hs⟩ := g0ThueSiegel x hP hU hV hi hx hd
  have hz' : ‖∑ i, c i • z i‖ ≤ Real.exp (-V) / 2 := by
    change ‖((∑ i, c i • x i : W) : E)‖ ≤ _ at hs
    rw [Submodule.coe_sum] at hs
    exact hs
  have herr : ‖∑ i, c i • (f i 1 - z i)‖ ≤ Real.exp (-V) / 2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, Real.exp P * (B i*(2*Real.exp (-(T:ℝ)))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_zsmul ℝ,Real.norm_eq_abs]
        exact mul_le_mul (hc' i) (hz i).2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ Real.exp P * (Real.exp U * (2*Real.exp (-(T:ℝ)))) := by
        rw [← Finset.mul_sum,← Finset.sum_mul]
        gcongr
      _ = 2 * Real.exp (P+U-(T:ℝ)) := by rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]; ring
      _ ≤ _ := by
        have he := Real.exp_le_exp.mpr (show P+U-(T:ℝ) ≤ -V-Real.log 4 by linarith)
        rw [Real.exp_sub (-V),Real.exp_log (by norm_num)] at he
        linarith only [he]
  refine ⟨c,hc,hc',?_⟩
  simp only [smul_sub,Finset.sum_sub_distrib] at herr
  exact (norm_le_norm_sub_add _ (∑ i, c i • z i)).trans (by linarith only [herr,hz'])

end ThueAuxiliary

section ThueRadial

open scoped Classical
open Module Metric

/-- Evaluation of an iterated derivative in a finite product of
copies of ℂ can be performed coordinate by coordinate. -/
lemma g0ThueCoordinateDeriv {X : Type} [Fintype X] (f : ℂ → X → ℂ)
    (h : ∀ n : ℕ, ContDiff ℂ n f) (u : X) (n : ℕ) (t : ℂ) :
    iteratedDeriv n f t u = iteratedDeriv n (fun z => f z u) t := by
  induction n generalizing u t with
  | zero => simp
  | succ n ih =>
    have hd (v : X) : DifferentiableAt ℂ (fun z => iteratedDeriv n f z v) t := by
      have hh : (fun z => iteratedDeriv n f z v) = iteratedDeriv n (fun z => f z v) := by
        funext z
        exact ih v z
      rw [hh]
      exact (contDiff_pi.mp (h (n+1)) v).differentiable_iteratedDeriv' n t
    rw [iteratedDeriv_succ,iteratedDeriv_succ,deriv_pi hd]
    change deriv (fun z => iteratedDeriv n f z u) t = _
    rw [show (fun z => iteratedDeriv n f z u) = iteratedDeriv n (fun z => f z u) from
      funext fun z => ih u z]

/-- Derivatives of a homogeneous monomial times a function of a
single linear form. Only powers below the truncation order occur. -/
lemma g0ThueRadialTerm {X : Type} [Fintype X] (L B : X → ℂ) (d : ℕ)
    (ψ : ℂ → ℂ) (hc : ∀ n : ℕ, ContDiff ℂ n ψ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => fun u => B u * (t ^ d * ψ (L u * t))) 0 =
      ∑ i ∈ Finset.range (n+1), fun u =>
        ((n.choose i * d.descFactorial i * (0:ℝ)^(d-i) : ℝ):ℂ) *
          (iteratedDeriv (n-i) ψ 0 * (B u * L u^(n-i))) := by
  have hcomp (m : ℕ) (u) : ContDiff ℂ m (fun z => ψ (L u * z)) :=
    (hc m).comp (contDiff_const.mul contDiff_id)
  ext u : 1
  have hpow : ContDiff ℂ n (fun t : ℂ => t ^ d) := contDiff_id.pow _
  rw [g0ThueCoordinateDeriv (fun t : ℂ => fun u => B u * (t ^ d * ψ (L u * t)))
    (fun m => contDiff_pi.mpr fun v => contDiff_const.mul ((contDiff_id.pow d).mul
      (hcomp m v))) u,
    iteratedDeriv_const_mul _ ((hpow.mul (hcomp n u)).contDiffAt),
    iteratedDeriv_fun_mul hpow.contDiffAt ((hcomp n u).contDiffAt),
    Finset.mul_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedDeriv_comp_const_mul (hc (n-i)) (L u),mul_zero,iteratedDeriv_pow]
  push_cast
  ring

/-- For a finite sample of points, a homogeneous expansion in the
transverse variables bounds the real rank of all the Taylor truncations
by g times the number of transverse monomials times T. -/
lemma g0ThueTaylorRank {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
    {g : ℕ} (a : Fin g → ℂ) (L : X → ℂ) (B : J → X → ℂ) (d : J → ℕ)
    (ψ : I → J → ℂ → ℂ) (hc : ∀ i j (n : ℕ), ContDiff ℂ n (ψ i j))
    (ha : ∀ i j (n : ℕ), ∃ b : Fin g → ℝ, iteratedDeriv n (ψ i j) 0 =
      ∑ l, (b l:ℂ) * a l) (T : ℕ) :
    let f (i : I) (t : ℂ) := ∑ j, fun u => B j u * (t ^ d j * ψ i j (L u * t))
    let z (i) := ∑ k ∈ Finset.range T, cauchyPowerSeries (f i) 0 (Real.exp 1) k (fun _ => 1)
    finrank ℝ (Submodule.span ℝ (Set.range z)) ≤ g * (Fintype.card J * T) := by
  intro f z
  let v (p : Fin g × J × Fin T) (u) := a p.1 * (B p.2.1 u * L u ^ p.2.2.val)
  let W := Submodule.span ℝ (Set.range v)
  let : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hW : finrank ℝ W ≤ g * (Fintype.card J * T) := by
    have h : finrank ℝ W ≤ Fintype.card (Fin g × J × Fin T) := finrank_range_le_card v
    simpa only [Fintype.card_prod,Fintype.card_fin] using h
  have hterm (i : I) (j : J) (k : ℕ) : ContDiff ℂ k
      (fun t : ℂ => fun u => B j u * (t ^ d j * ψ i j (L u * t))) := by
    apply contDiff_pi.mpr
    intro u
    exact contDiff_const.mul ((contDiff_id.pow (d j)).mul
      ((hc i j k).comp (contDiff_const.mul contDiff_id)))
  have hd (i : I) (k : ℕ) (hk : k < T) : iteratedDeriv k (f i) 0 ∈ W := by
    unfold f
    rw [iteratedDeriv_fun_sum (fun j _ => (hterm i j k).contDiffAt)]
    apply Submodule.sum_mem
    intro j _
    rw [g0ThueRadialTerm L (B j) (d j) (ψ i j) (hc i j) k]
    apply Submodule.sum_mem
    intro l _
    let r : ℝ := k.choose l * (d j).descFactorial l * (0:ℝ)^(d j-l)
    obtain ⟨b,hb⟩ := ha i j (k-l)
    have hm : (∑ p, b p • v (p,j,⟨k-l,by omega⟩)) ∈ W :=
      W.sum_mem fun p _ => W.smul_mem _ (Submodule.subset_span (Set.mem_range_self _))
    convert W.smul_mem r hm using 1
    funext u
    simp only [Pi.smul_apply,Finset.sum_apply,Complex.real_smul,hb,v,Finset.sum_mul,mul_assoc,r]
  apply le_trans _ hW
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply W.sum_mem
  intro k hk
  have hdiff : DifferentiableOn ℂ (f i) (closedBall 0 (Real.exp 1)) := by
    unfold f
    exact DifferentiableOn.fun_sum fun j _ =>
      ((hterm i j 1).differentiable (by simp)).differentiableOn
  let R : NNReal := ⟨Real.exp 1,(Real.exp_pos _).le⟩
  have he := (hdiff.hasFPowerSeriesOnBall (R := R) (Real.exp_pos _)).factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at he
  rw [← W.smul_mem_iff (show (k.factorial:ℝ) ≠ 0 by positivity),Nat.cast_smul_eq_nsmul]
  exact he.symm ▸ hd i k (Finset.mem_range.mp hk)

/-- Auxiliary function on a general domain, for a homogeneous
expansion with a single linear form in the analytic factors. A bad
point for each bounded integer vector would form a finite test set. -/
lemma g0ThueAuxiliaryUniform {I J X : Type} [Fintype I] [Fintype J]
    {g : ℕ} (a : Fin g → ℂ) (L : X → ℂ) (B : J → X → ℂ) (d : J → ℕ)
    (ψ : I → J → ℂ → ℂ) (hc : ∀ i j (n : ℕ), ContDiff ℂ n (ψ i j))
    (ha : ∀ i j (n : ℕ), ∃ b : Fin g → ℝ, iteratedDeriv n (ψ i j) 0 =
      ∑ l, (b l:ℂ) * a l)
    (C : I → ℝ) (hi : 0 < Fintype.card I) (hb : ∀ i, 0 ≤ C i)
    (hm : ∀ i u, ∀ t ∈ closedBall (0:ℂ) (Real.exp 1),
      ‖∑ j, B j u * (t ^ d j * ψ i j (L u * t))‖ ≤ C i)
    {P U V θ : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : ∑ i, C i ≤ Real.exp U)
    (hθ : 2 ≤ θ) (ht : P + 2*Real.log θ + Real.log 9 ≤ θ - (U+V))
    (hd : g * (Fintype.card J:ℝ) * θ^2 ≤ Fintype.card I * P) :
    ∃ c : I → ℤ, (∃ i, c i ≠ 0) ∧ (∀ i, |(c i:ℝ)| ≤ Real.exp P) ∧
      ∀ u, ‖∑ i, (c i:ℂ) * (∑ j, B j u * ψ i j (L u))‖ ≤ Real.exp (-V) := by
  let A := {c : I → ℤ // (∃ i, c i ≠ 0) ∧ ∀ i, |(c i:ℝ)| ≤ Real.exp P}
  let e (c : A) (i) : Set.Icc ⌈-Real.exp P⌉ ⌊Real.exp P⌋ :=
    ⟨c.val i,Int.ceil_le.mpr (abs_le.mp (c.property.2 i)).1,
      Int.le_floor.mpr (abs_le.mp (c.property.2 i)).2⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun h i))
  let : Finite A := Finite.of_injective e he
  let : Fintype A := Fintype.ofFinite A
  by_contra h
  have hbad (c : A) : ∃ u, Real.exp (-V) <
      ‖∑ i, (c.val i:ℂ) * (∑ j, B j u * ψ i j (L u))‖ := by
    by_contra! hn
    exact h ⟨c.val,c.property.1,c.property.2,hn⟩
  choose u hu using hbad
  let f (i : I) (t : ℂ) := ∑ j, fun b : A => B j (u b) * (t ^ d j * ψ i j (L (u b) * t))
  have hdiff (i) : DifferentiableOn ℂ (f i) (closedBall 0 (Real.exp 1)) := by
    unfold f
    apply DifferentiableOn.fun_sum
    intro j _
    apply Differentiable.differentiableOn
    apply ContDiff.differentiable (n := 1) _ one_ne_zero
    apply contDiff_pi.mpr
    intro b
    exact contDiff_const.mul ((contDiff_id.pow (d j)).mul
      ((hc i j 1).comp (contDiff_const.mul contDiff_id)))
  have hbound (i) (t) (ht : t ∈ closedBall (0:ℂ) (Real.exp 1)) : ‖f i t‖ ≤ C i := by
    apply (pi_norm_le_iff_of_nonneg (hb i)).mpr
    intro b
    unfold f
    rw [Finset.sum_apply]
    exact hm i _ _ ht
  let T := ⌊θ⌋₊
  have hlog : 1 ≤ 2*Real.log θ := by
    linarith only [Real.log_two_gt_d9,Real.log_le_log (by norm_num) hθ]
  have hT : P + U + V + Real.log 4 ≤ T := by
    unfold T
    linarith only [ht,hlog,Nat.lt_floor_add_one θ,
      Real.log_le_log (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≤ 9)]
  have hdim := g0ThueTaylorRank a (L ∘ u) (fun j => B j ∘ u) d ψ hc ha T
  let z (i) := ∑ k ∈ Finset.range T, cauchyPowerSeries (f i) 0 (Real.exp 1) k (fun _ => 1)
  let r := finrank ℝ (Submodule.span ℝ (Set.range z))
  have hr : (r:ℝ) ≤ g * ((Fintype.card J:ℝ) * T) := by
    exact_mod_cast (show r ≤ g * (Fintype.card J * T) from hdim)
  have hsize : (r:ℝ) * (P+U+V+Real.log 9) ≤ Fintype.card I * P := by
    calc
      _ ≤ (r:ℝ) * θ := mul_le_mul_of_nonneg_left (by linarith only [ht,hlog]) (Nat.cast_nonneg _)
      _ ≤ g * ((Fintype.card J:ℝ) * T) * θ := mul_le_mul_of_nonneg_right hr (by positivity)
      _ ≤ g * ((Fintype.card J:ℝ) * θ) * θ := by
        have : (T:ℝ) ≤ θ := Nat.floor_le (by positivity)
        gcongr
      _ = g * (Fintype.card J:ℝ) * θ^2 := by ring
      _ ≤ _ := hd
  obtain ⟨c,hc₁,hc₂,hsmall⟩ := g0ThueAuxiliary f C hi hb hdiff hbound hP hU hV hB T hT hsize
  let b : A := ⟨c,hc₁,hc₂⟩
  apply (hu b).not_ge
  have hle := (norm_le_pi_norm (∑ i, c i • f i 1) b).trans hsmall
  simp only [f,Finset.sum_apply,Pi.smul_apply,one_pow,one_mul,mul_one] at hle
  simp only [zsmul_eq_mul] at hle
  exact hle

end ThueRadial

section ThueZeroEstimate
open Module
open scoped Classical

/-- Independent logarithms have at most one integral direction of
periods. One coordinate distinguishes any coincident products. -/
lemma g0ThuePeriodCoordinate {I : Type} [Fintype I] [Nonempty I] (L : I → ℂ)
    (hi : LinearIndependent ℚ L) :
    ∃ j, ∀ a b : I → ℤ, Complex.exp (∑ i, (a i:ℂ)*L i) =
      Complex.exp (∑ i, (b i:ℂ)*L i) → a j = b j → a = b := by
  let π₂ := 2 * (Real.pi:ℂ) * Complex.I
  let F (a : I → ℤ) := ∑ i, (a i:ℂ)*L i
  have hinj : Function.Injective F := by
    intro a b he
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ,Fintype.linearIndependent_iff] at hi
    have hz : (∑ i, (a i-b i) • L i) = 0 := by
      simp only [zsmul_eq_mul,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr he
    exact funext fun i => sub_eq_zero.mp (hi (fun j => a j-b j) hz i)
  by_cases hex : ∃ a b : I → ℤ, a ≠ b ∧ Complex.exp (F a) = Complex.exp (F b)
  · obtain ⟨s,t,hst,h⟩ := hex
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hst
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨j,?_⟩
    intro a b hab haj
    obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
    change F a = F b + (m:ℂ) * π₂ at hm
    have he : (fun i => k*(a i-b i)) = fun i => m*(s i-t i) := by
      apply hinj
      have hmul (l : ℤ) (x y : I → ℤ) :
          F (fun i => l*(x i-y i)) = (l:ℂ)*(F x-F y) := by
        unfold F
        simp only [Int.cast_mul,Int.cast_sub,mul_assoc,sub_mul,Finset.sum_sub_distrib,
          Finset.mul_sum,mul_sub]
      rw [hmul,hmul,hm,hk]
      unfold π₂
      ring
    have hm0 := congrFun he j
    simp only [haj,sub_self,mul_zero,eq_comm (a := (0:ℤ)),mul_eq_zero,sub_eq_zero] at hm0
    have : m = 0 := hm0.resolve_right hj
    rw [this,Int.cast_zero,zero_mul,add_zero] at hm
    exact hinj hm
  · obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨j,fun a b h _ => Classical.byContradiction fun hn => hex ⟨a,b,hn,h⟩⟩

/-- Count distinct products on a finite box by recording the period
coordinate. A radius R costs at most 2R+1 choices. -/
lemma g0ThueProductCount {I : Type} [Fintype I] [Nonempty I] (L : I → ℂ)
    (hi : LinearIndependent ℚ L) (x : I → ℂ) (he : ∀ i, Complex.exp (L i) = x i)
    (s : Finset (I → ℤ)) (R : ℕ) (hR : ∀ a ∈ s, ∀ i, (a i).natAbs ≤ R) :
    s.card ≤ (s.image fun a => ∏ i, x i ^ a i).card * (2*R+1) := by
  let F (a : I → ℤ) := ∏ i, x i ^ a i
  have hF (a : I → ℤ) : Complex.exp (∑ i, (a i:ℂ)*L i) = F a := by
    simp only [Complex.exp_sum,Complex.exp_int_mul,he,F]
  obtain ⟨j,hj⟩ := g0ThuePeriodCoordinate L hi
  let t := Finset.Icc (-(R:ℤ)) R
  have ht : t.card = 2*R+1 := by unfold t; rw [Int.card_Icc]; omega
  rw [← ht,← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun a => (F a,a j))
  · intro a ha
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_Icc.mpr
      (by
        change -(R:ℤ) ≤ a j ∧ a j ≤ (R:ℤ)
        have := hR a ha j
        omega)⟩
  · intro a _ b _ h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    exact hj a b (by rw [hF,hF,ha]) hb

/-- In a box whose difference set excludes the primitive coefficient
vector, the projected additive coordinates separate the lattice points. -/
lemma g0ThueProjectionInjective {I : Type} [Fintype I] (b : I → ℤ)
    (hgcd : Finset.univ.gcd b = 1) (r : I) (hr : b r ≠ 0)
    (s : Finset (I → ℤ)) (hbox : ∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) :
    Set.InjOn (fun x : I → ℤ => fun i => b r * x i - b i * x r) s := by
  obtain ⟨u,hu⟩ := Finset.gcd_eq_sum_mul Finset.univ b
  rw [hgcd] at hu
  intro x hx y hy h
  let z (i) := x i - y i
  have he (i) : b r * z i = b i * z r := by
    have h' : b r * x i - b i * x r = b r * y i - b i * y r := congrFun h i
    unfold z
    linarith only [h']
  let t := ∑ i, z i * u i
  have ht : b r * t = z r := by
    unfold t
    rw [Finset.mul_sum]
    calc
      _ = (∑ i, b i * u i) * z r := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc,he]
        ring
      _ = _ := by rw [← hu,one_mul]
  have hz (i) : z i = b i*t := by
    apply mul_left_cancel₀ hr
    rw [he,← ht]
    ring
  have ht0 : t = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := hbox x hx y hy
    change |z j| < |b j| at hj
    rw [hz,abs_mul] at hj
    exact hj.not_ge (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hn))
  funext i
  exact sub_eq_zero.mp ((hz i).trans (by rw [ht0,mul_zero]))

/-- Case 1 of the zero estimate on p. 197. A positive-dimensional
quotient kernel costs at most one factor S in the count, and for
dimension zero the additive projection is already injective. -/
lemma g0ThueZeroFirst {I M : Type} [Fintype I] [Nonempty I]
    (L : I → ℂ) (hi : LinearIndependent ℚ L) (x : I → ℂ) (he : ∀ i, Complex.exp (L i) = x i)
    (b : I → ℤ) (hgcd : Finset.univ.gcd b = 1) (r : I) (hr : b r ≠ 0)
    (s : Finset (I → ℤ)) (hbox : ∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|)
    {R S T H d ν : ℕ} (hR : ∀ a ∈ s, ∀ i, (a i).natAbs ≤ R) (hS : 2*R+1 ≤ S)
    (hν : ν ≤ d) (hsize : (d+1)^2 * S^d * H < T*s.card)
    (q : (I → ℤ) → M) (hq : ν = 0 → Function.Injective q) :
    let p (a : I → ℤ) := (q (fun i => b r * a i - b i * a r), ∏ i, x i ^ a i)
    (d+1)^2 * S^(d-ν) * H < T * (s.image p).card := by
  intro p
  have hcard : s.card ≤ (s.image p).card * S^ν := by
    by_cases h : ν = 0
    · rw [h,pow_zero,mul_one]
      apply le_of_eq
      symm
      apply Finset.card_image_iff.mpr
      intro a ha c hc hp
      exact g0ThueProjectionInjective b hgcd r hr s hbox ha hc (hq h (congrArg Prod.fst hp))
    · have hm : (s.image fun a => ∏ i, x i ^ a i).card ≤ (s.image p).card := by
        rw [show (fun a => ∏ i, x i ^ a i) = Prod.snd ∘ p from rfl,← Finset.image_image]
        exact Finset.card_image_le
      exact (g0ThueProductCount L hi x he s R hR).trans
        (Nat.mul_le_mul hm (hS.trans (Nat.le_self_pow h _)))
  have h := hsize.trans_le (Nat.mul_le_mul_left T hcard)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (S^ν))
  rw [mul_assoc T]
  apply lt_of_eq_of_lt _ h
  rw [show S^d = S^(d-ν)*S^ν by rw [← pow_add,Nat.sub_add_cancel hν]]
  ring

/-- The second possibility in Corollary 5.3 gives an intermediate dimension
r = ν+1 and the additive count in Corollary 5.4. -/
lemma g0ThueZeroSecond {r d S T H N C : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (hH : 1 ≤ H) (ht : (d+1)^2*S < d*T) (hn : (d+1)^2*S^d*H < T*N)
    (hc : 1 ≤ C) (hi : r = 1 → C = N)
    (hu : r*(T*C) ≤ (d+1)^2*S^(d-r+1)) :
    2 ≤ r ∧ r < d ∧ r*C ≤ d*S^(d-r) := by
  have hr' : 2 ≤ r := by
    by_contra! h
    have he : r = 1 := by omega
    rw [hi he,he,one_mul, Nat.sub_add_cancel (by omega : 1 ≤ d)] at hu
    exact hn.not_ge (hu.trans (Nat.le_mul_of_pos_right _ hH))
  have hT : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at hn
  have hrd' : r < d := by
    by_contra! h
    have he : r = d := by omega
    rw [he,Nat.sub_self,zero_add,pow_one] at hu
    exact ht.not_ge ((Nat.mul_le_mul_left d (Nat.le_mul_of_pos_right T hc)).trans hu)
  refine ⟨hr',hrd',le_of_mul_le_mul_left ?_ hT⟩
  rw [pow_succ] at hu
  calc
    T*(r*C) = r*(T*C) := by ring
    _ ≤ _ := hu
    _ = (d+1)^2*S*S^(d-r) := by ring
    _ ≤ d*T*S^(d-r) := Nat.mul_le_mul_right _ ht.le
    _ = _ := by ring

/-- The third possibility has r = ν. At r = 1 the upper bound on T
contradicts the initial strict cardinality inequality. -/
lemma g0ThueZeroThird {r d S T H N C : ℕ} (hr : 1 ≤ r) (hrd : r < d)
    (ht : T ≤ 2*(d+1)*S*H) (hn : (d+1)^2*S^d*H < T*N)
    (hi : r = 1 → C = N) (hu : (r+1)*C ≤ (d+1)*S^(d-r)) :
    2 ≤ r ∧ r < d ∧ r*C ≤ d*S^(d-r) := by
  have hr' : 2 ≤ r := by
    by_contra! h
    have he : r = 1 := by omega
    rw [hi he,he] at hu
    apply hn.not_ge
    calc
      T*N ≤ 2*(d+1)*S*H*N := Nat.mul_le_mul_right _ ht
      _ = (d+1)*S*H*((1+1)*N) := by ring
      _ ≤ (d+1)*S*H*((d+1)*S^(d-1)) := Nat.mul_le_mul_left _ hu
      _ = (d+1)^2*S^(d-1+1)*H := by rw [pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  refine ⟨hr',hrd,le_of_mul_le_mul_left ?_ (show 0 < r+1 by omega)⟩
  calc
    (r+1)*(r*C) = r*((r+1)*C) := by ring
    _ ≤ r*((d+1)*S^(d-r)) := Nat.mul_le_mul_left _ hu
    _ = (r*(d+1))*S^(d-r) := by ring
    _ ≤ ((r+1)*d)*S^(d-r) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

/-- Pull the additive quotient back to V after adjoining the derivative axis.
The dimension is unchanged by this pullback and the number of images cannot grow. -/
lemma g0ThueZeroPullback {V E I : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (f : V →ₗ[ℂ] E) (A W : Submodule ℂ E) (hd : finrank ℂ V = finrank ℂ E)
    (hA : finrank ℂ A = 1) (hf : Function.Surjective (A.mkQ ∘ f))
    (s : Finset I) (x : I → V) (hi : Set.InjOn (A.mkQ ∘ f ∘ x) s) :
    let B := W ⊔ A
    let U := B.comap f
    f.ker ≤ U ∧ finrank ℂ U = finrank ℂ B ∧
      (A ≤ W → finrank ℂ B = finrank ℂ W) ∧
      (¬ A ≤ W → finrank ℂ B = finrank ℂ W + 1) ∧
      (s.image (U.mkQ ∘ x)).card ≤ (s.image (W.mkQ ∘ f ∘ x)).card ∧
      (finrank ℂ B = 1 → (s.image (W.mkQ ∘ f ∘ x)).card = s.card) := by
  intro B U
  have hAB : A ≤ B := le_sup_right
  have hWB : W ≤ B := le_sup_left
  have hs : Function.Surjective (B.mkQ.comp f) := by
    intro y
    obtain ⟨e,rfl⟩ := B.mkQ_surjective y
    obtain ⟨v,hv⟩ := hf (A.mkQ e)
    exact ⟨v,(Submodule.Quotient.eq B).mpr (hAB ((Submodule.Quotient.eq A).mp hv))⟩
  refine ⟨fun v hv => show f v ∈ B by rw [LinearMap.mem_ker.mp hv]; exact B.zero_mem,
    ?_,fun h => by unfold B; rw [sup_eq_left.mpr h],?_,?_,?_⟩
  · have h := (B.mkQ.comp f).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,LinearMap.ker_comp,B.ker_mkQ,hd] at h
    exact Nat.add_left_cancel (h.trans B.finrank_quotient_add_finrank.symm)
  · intro h
    have hlt : W ⊓ A < A := lt_of_le_of_ne inf_le_right
      (fun he => h (he ▸ (inf_le_left : W ⊓ A ≤ W)))
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    have he := W.finrank_sup_add_finrank_inf_eq A
    unfold B
    omega
  · let g := B.mkQ.comp f
    let j := Function.surjInv (show Function.Surjective g from hs)
    have hj (y) : g (j y) = y := Function.surjInv_eq hs y
    let q := W.mapQ B (LinearMap.id : E →ₗ[ℂ] E) (fun _ hx => hWB hx)
    let p := U.mkQ ∘ j ∘ q
    have he : U.mkQ ∘ x = p ∘ (W.mkQ ∘ f ∘ x) := by
      funext i
      apply (Submodule.Quotient.eq U).mpr
      change f (x i - j (g (x i))) ∈ B
      rw [map_sub]
      exact (Submodule.Quotient.eq B).mp (hj (g (x i))).symm
    rw [he,← Finset.image_image]
    exact Finset.card_image_le
  · intro he
    have hab := Submodule.eq_of_le_of_finrank_le hAB (by omega)
    apply Finset.card_image_iff.mpr
    intro i hi' j hj' hij
    have hwa : W ≤ A := hWB.trans hab.ge
    exact hi hi' hj' ((Submodule.Quotient.eq A).mpr (hwa ((Submodule.Quotient.eq W).mp hij)))

/-- In either additive case of the zero estimate, the pullback gives
the proper subspace and cardinality bound of Corollary 5.4. -/
lemma g0ThueZeroAdditive {V E I : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    (f : V →ₗ[ℂ] E) (A W : Submodule ℂ E) (hd : finrank ℂ V = finrank ℂ E)
    (hA : finrank ℂ A = 1) (hf : Function.Surjective (A.mkQ ∘ f))
    (s : Finset I) (x : I → V) (hi : Set.InjOn (A.mkQ ∘ f ∘ x) s)
    {S T H : ℕ} (hH : 1 ≤ H) :
    let d := finrank ℂ V
    let ν := finrank ℂ W
    let C := (s.image (W.mkQ ∘ f ∘ x)).card
    (d+1)^2*S < d*T → T ≤ 2*(d+1)*S*H → (d+1)^2*S^d*H < T*s.card → ν < d →
      ((¬ A ≤ W ∧ (ν+1)*(T*C) ≤ (d+1)^2*S^(d-ν)) ∨
       (A ≤ W ∧ (ν+1)*C ≤ (d+1)*S^(d-ν))) →
      ∃ U : Submodule ℂ V, f.ker ≤ U ∧ 2 ≤ finrank ℂ U ∧ finrank ℂ U < d ∧
        finrank ℂ U * (s.image (U.mkQ ∘ x)).card ≤ d*S^(d-finrank ℂ U) := by
  intro d ν C ht ht' hn hν hcases
  let B := W ⊔ A
  let U := B.comap f
  obtain ⟨hker,hu,hin,hout,hcard,hone⟩ := g0ThueZeroPullback f A W hd hA hf s x hi
  have hc : 1 ≤ C := by
    have hpos : 0 < s.card := Nat.pos_of_ne_zero fun h => by simp [h] at hn
    exact Finset.card_pos.mpr ((Finset.card_pos.mp hpos).image _)
  have hbound : 2 ≤ finrank ℂ B ∧ finrank ℂ B < d ∧
      finrank ℂ B*C ≤ d*S^(d-finrank ℂ B) := by
    rcases hcases with ⟨h,hc'⟩|⟨h,hc'⟩
    · have he : finrank ℂ B = ν+1 := hout h
      rw [he]
      apply g0ThueZeroSecond (by omega) (by omega) hH ht hn hc (fun h => hone (he.trans h))
      rwa [show d-(ν+1)+1 = d-ν by omega]
    · have he : finrank ℂ B = ν := hin h
      have hν' : 1 ≤ ν := hA ▸ Submodule.finrank_mono h
      rw [he]
      exact g0ThueZeroThird hν' hν ht' hn (fun h => hone (he.trans h)) hc'
  refine ⟨U,hker,?_,?_,?_⟩
  · exact hbound.1.trans hu.ge
  · exact hu.trans_lt hbound.2.1
  · change finrank ℂ U = finrank ℂ B at hu
    rw [hu]
    exact (Nat.mul_le_mul_left _ hcard).trans hbound.2.2

end ThueZeroEstimate

/-- Compare both conventions for the coefficient maximum with the
analytic budget. The first maximum excludes the last index. -/
lemma g0ThueLocalMax {n D g : ℕ} (hn : 2 ≤ n) (hd : 0 < D) (hg : g ≤ 2)
    (l : Fin n → ℝ) (b : Fin n → ℤ) (r : Fin n) (hr : b r ≠ 0)
    (hl : ∀ i, 1 / (D:ℝ) ≤ l i) {H Z : ℝ} (hz : 7 + 3*Real.log n ≤ Z)
    (hz' : 2/(D:ℝ) ≤ Z) (hzd : Real.log D ≤ Z) (hh : 4*(n:ℝ)*Z ≤ H)
    (hm : ∀ i, |(b r:ℝ)| / l i + |(b i:ℝ)| / l r ≤ Real.exp H)
    (hb : ∃ i, i ≠ r ∧ 2^n * (n:ℝ)^(3*n+4) * (D:ℝ)^3 * H * Z <
      |(b r:ℝ)| / l i + |(b i:ℝ)| / l r) :
    let m (i) := |(b r:ℝ)| / l i + |(b i:ℝ)| / l r
    let Z' := max (7+3*Real.log n) (max (g/(D:ℝ)) (Real.log D))
    let Y := (D:ℝ)^(n+2) * ∏ i, l i
    ∃ M M' A : ℝ, (∃ i, i ≠ r ∧ M = m i) ∧ (∀ i, i ≠ r → m i ≤ M) ∧
      (∃ i, M' = m i) ∧ (∀ i, m i ≤ M') ∧ (∃ i, A = l i) ∧ (∀ i, l i ≤ A) ∧
      0 < M ∧ M ≤ M' ∧ M' ≤ Real.exp H ∧ 1 ≤ Z' ∧ Z' ≤ Z ∧
      ∀ x ∈ Set.Icc M M',
        let G := max (4*(n:ℝ)*Z') (Real.log x)
        let U := max ((D:ℝ)^2*A) (Y*G*Z')
        G ≤ H ∧ 2^n * (n:ℝ)^(3*n+4) * (D:ℝ)^3 * G * Z' < x ∧
          U = Y*G*Z' ∧ U ≤ Y*H*Z := by
  intro m Z' Y
  obtain ⟨j,hj,hbig⟩ := hb
  have hj' : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩
  obtain ⟨i,hi,hM⟩ := Finset.exists_max_image _ m ⟨j,hj'⟩
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ m ⟨j,Finset.mem_univ _⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ l ⟨j,Finset.mem_univ _⟩
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  have hZ : 1 ≤ Z' := le_trans (by linarith only [Real.log_nonneg hn']) (le_max_left _ _)
  have hZ' : Z' ≤ Z := max_le hz (max_le
    ((div_le_div_of_nonneg_right (by exact_mod_cast hg : (g:ℝ) ≤ 2)
      (Nat.cast_nonneg D)).trans hz') hzd)
  have hp (i) : 0 < l i := lt_of_lt_of_le (by positivity) (hl i)
  have hm' : 0 < m i := add_pos_of_pos_of_nonneg
    (div_pos (abs_pos.mpr (by exact_mod_cast hr : (b r:ℝ) ≠ 0)) (hp i))
    (div_nonneg (abs_nonneg _) (hp r).le)
  refine ⟨m i,m a,l u,⟨i,(Finset.mem_erase.mp hi).1,rfl⟩,
    fun k h => hM k (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩),⟨a,rfl⟩,
    fun k => ha k (Finset.mem_univ _),⟨u,rfl⟩,fun k => hu k (Finset.mem_univ _),
    hm',ha i (Finset.mem_univ _),hm a,hZ,hZ',?_⟩
  intro x hx G U
  have hG : G ≤ H := max_le ((mul_le_mul_of_nonneg_left hZ' (by positivity)).trans hh)
    ((Real.log_le_iff_le_exp (hm'.trans_le hx.1)).mpr (hx.2.trans (hm a)))
  have hG' : 1 ≤ G := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hn') hZ).trans (le_max_left _ _)
  obtain ⟨hY,hA⟩ := g0ThueWaldProduct hd l hl
  have hu' : U = Y*G*Z' := max_eq_right ((hA u).trans
    ((le_mul_of_one_le_right (zero_le_one.trans hY) hG').trans
      (le_mul_of_one_le_right (by positivity) hZ)))
  have hH : 1 ≤ H := hG'.trans hG
  refine ⟨hG,?_,hu',?_⟩
  · apply lt_of_le_of_lt _ ((hbig.trans_le (hM j hj')).trans_le hx.1)
    gcongr
  · rw [hu']
    have : 1 ≤ Y := hY
    gcongr

section ThueAuxiliaryPolynomial

open scoped Classical
open NumberField Module

/-- Collect integral monomials, allowing repeated exponents and cancellation. -/
lemma g0ThueCollect {I A K : Type} [Fintype I] [Fintype A] [Field K]
    (x : I → K) (c : A → ℤ) (e : A → I → ℕ) (d : I → ℕ)
    (hd : ∀ a i, e a i ≤ d i) :
    ∃ P : MvPolynomial I ℤ, (∀ i, P.degreeOf i ≤ d i) ∧
      (∑ m ∈ P.support, |(P.coeff m:ℝ)|) ≤ ∑ a, |(c a:ℝ)| ∧
      MvPolynomial.aeval x P = ∑ a, (c a:K) * ∏ i, x i ^ e a i := by
  let f (a : A) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (e a)
  let P : MvPolynomial I ℤ := ∑ a, MvPolynomial.monomial (f a) (c a)
  have hc (m) : P.coeff m = ∑ a, if f a = m then c a else 0 := by
    simp only [P,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  refine ⟨P,fun i => MvPolynomial.degreeOf_le_iff.mpr ?_,?_,?_⟩
  · intro m hm
    by_contra h
    apply MvPolynomial.mem_support_iff.mp hm
    rw [hc]
    refine Finset.sum_eq_zero fun a _ => ite_eq_right ?_
    rintro rfl
    exact h (hd a i)
  · calc
      _ ≤ ∑ m ∈ P.support, ∑ a, if f a = m then |(c a:ℝ)| else 0 := by
        apply Finset.sum_le_sum
        intro m _
        rw [hc,Int.cast_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro a _
        split <;> simp
      _ ≤ _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro a _
        rw [Finset.sum_ite_eq]
        split
        · exact le_rfl
        · exact abs_nonneg _
  · unfold P
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [MvPolynomial.aeval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      algebraMap_int_eq]
    rfl

/-- At one lattice point the positive and negative parts have separate
uniform bounds. Together they cost only one copy of the box width. -/
lemma g0ThueLatticeVanish {I K : Type} [Fintype I] [Field K] [NumberField K]
    (v : InfinitePlace K) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) {A : Type} [Fintype A] (c : A → ℤ)
    (u : A → I → ℕ) (h : A → ℕ) (w : I → ℤ) (d L : I → ℕ) (H : ℕ)
    (hd : ∀ a i, u a i ≤ d i) (hh : ∀ a, h a ≤ H) (hw : ∀ i, (w i).natAbs ≤ L i)
    {B U : ℝ} (hB : 0 ≤ B) (hp : (∑ a, |(c a:ℝ)|) ≤ Real.exp B)
    (hu : ((finrank ℚ K:ℝ) - v.mult)*B +
      (∑ i, (↑(d i + H * L i):ℝ)*(l i*finrank ℚ K)) ≤ v.mult*U)
    (hs : v (∑ a, (c a:K) * (∏ i, x i ^ u a i) * (∏ i, x i ^ w i) ^ h a) <
      Real.exp (-U)) :
    (∑ a, (c a:K) * (∏ i, x i ^ u a i) * (∏ i, x i ^ w i) ^ h a) = 0 := by
  let y := Sum.elim x (fun i => (x i)⁻¹)
  let e (a : A) := Sum.elim (fun i => u a i + (w i).toNat * h a)
    (fun i => (-w i).toNat * h a)
  let D := Sum.elim (fun i => d i + (w i).toNat * H) (fun i => (-w i).toNat * H)
  have he (a) (j) : e a j ≤ D j := by
    cases j with
    | inl i => exact Nat.add_le_add (hd a i) (Nat.mul_le_mul_left _ (hh a))
    | inr i => exact Nat.mul_le_mul_left _ (hh a)
  obtain ⟨P,hdeg,hc,hval⟩ := g0ThueCollect y c e D he
  have hpair (i) : P.degreeOf (.inl i) + P.degreeOf (.inr i) ≤ d i + H * L i := by
    refine (Nat.add_le_add (hdeg _) (hdeg _)).trans ?_
    simp only [D,Sum.elim_inl,Sum.elim_inr,add_assoc,← Nat.add_mul,
      Int.toNat_add_toNat_neg_eq_natAbs]
    rw [Nat.mul_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left H (hw i)) _
  have hz (i) : x i ^ (w i).toNat * (x i)⁻¹ ^ (-w i).toNat = x i ^ w i := by
    cases w i with
    | ofNat n => simp
    | negSucc n => simp [zpow_negSucc]
  have hv : MvPolynomial.aeval y P =
      ∑ a, (c a:K) * (∏ i, x i ^ u a i) * (∏ i, x i ^ w i) ^ h a := by
    rw [hval]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.prod_sum_type,mul_assoc,← Finset.prod_pow,
      ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [e,y,Sum.elim_inl,Sum.elim_inr,pow_add,pow_mul,mul_assoc,← mul_pow,hz]
  rw [← hv] at hs ⊢
  exact g0ThueSignedVanish v x l hl hl' _ P hpair hB (hc.trans hp) hu hs

/-- Powers of total degree less than the field degree span. A stationary
step in the degree filtration is already stable under all generators. -/
lemma g0ThuePowerBasis {I K : Type} [Fintype I] [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : I → K)
    (hg : IntermediateField.adjoin ℚ (Set.range fun i => σ (x i)) = σ.fieldRange) :
    ∃ (b : Basis (Fin (finrank ℚ K)) ℚ K) (u : Fin (finrank ℚ K) → I → ℕ),
      (∀ a, ∑ i, u a i < finrank ℚ K) ∧ ∀ a, b a = ∏ i, x i ^ u a i := by
  have ht : Algebra.adjoin ℚ (Set.range x) = ⊤ := by
    apply IntermediateField.adjoin_eq_top_iff.mp
    apply IntermediateField.map_injective σ
    rw [IntermediateField.adjoin_map,← Set.range_comp,Function.comp_def,hg]
    ext z
    change (∃ y, σ y = z) ↔ ∃ y ∈ (⊤ : IntermediateField ℚ K), σ y = z
    simp
  let S (j : ℕ) : Set K := {y | ∃ u : I → ℕ, (∑ i, u i) ≤ j ∧ y = ∏ i, x i ^ u i}
  let V (j : ℕ) := Submodule.span ℚ (S j)
  have h1 (j) : (1:K) ∈ V j :=
    Submodule.subset_span (show (1:K) ∈ S j from ⟨fun _ => 0,by simp,by simp⟩)
  have hstep (i : I) (j : ℕ) (y : K) (hy : y ∈ V j) : x i * y ∈ V (j+1) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u,hu,rfl⟩ := hy
      apply Submodule.subset_span
      refine ⟨fun a => (if i = a then 1 else 0) + u a,?_,?_⟩
      · simpa [Finset.sum_add_distrib,add_comm] using Nat.succ_le_succ hu
      · simp only [pow_add,Finset.prod_mul_distrib]
        congr 1
        simp
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact (V _).add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact (V _).smul_mem a hy
  have hmono (j) : V j ≤ V (j+1) := by
    apply Submodule.span_mono
    rintro y ⟨u,hu,rfl⟩
    exact ⟨u,hu.trans (Nat.le_succ _),rfl⟩
  have hfull (j) (he : V j = V (j+1)) : V j = ⊤ := by
    apply top_unique
    have heq : (⊤ : Submodule ℚ K) = (Algebra.adjoin ℚ (Set.range x)).toSubmodule := by
      rw [ht]; rfl
    rw [heq,Algebra.adjoin_eq_span]
    apply Submodule.span_le.mpr
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => exact h1 _
    | mul_left a ha y _ hy =>
      obtain ⟨i,rfl⟩ := ha
      exact he.symm ▸ hstep i j y hy
  have hr (j : ℕ) : V j = ⊤ ∨ j < finrank ℚ (V j) := by
    induction j with
    | zero =>
      have h : (⊥ : Submodule ℚ K) < V 0 :=
        bot_lt_iff_ne_bot.mpr ((V 0).ne_bot_iff.mpr ⟨1,h1 _,one_ne_zero⟩)
      exact Or.inr (by simpa using Submodule.finrank_lt_finrank_of_lt h)
    | succ j ih =>
      rcases (hmono j).eq_or_lt with h|h
      · exact Or.inl (h ▸ hfull j h)
      · rcases ih with h'|h'
        · exact Or.inl (top_unique (h' ▸ h.le))
        · exact Or.inr (lt_of_le_of_lt h' (Submodule.finrank_lt_finrank_of_lt h))
  let j := finrank ℚ K - 1
  have hp : 0 < finrank ℚ K := finrank_pos
  have htop : V j = ⊤ := by
    rcases hr j with h|h
    · exact h
    · exact Submodule.eq_top_of_finrank_eq (le_antisymm (V j).finrank_le (by omega))
  obtain ⟨s,hs,hspan,hli⟩ := exists_linearIndependent ℚ (S j)
  let b : Basis s ℚ K := Basis.mk hli (by rw [Subtype.range_val,hspan]; exact htop.ge)
  let e := b.indexEquiv (finBasis ℚ K)
  have hm (a) : b.reindex e a ∈ S j := by
    unfold b
    rw [Basis.reindex_apply,Basis.mk_apply]
    exact hs (e.symm a).property
  choose u hu he using hm
  exact ⟨b.reindex e,u,fun a => by have := hu a; omega,he⟩

/-- The total degree bound controls the distinguished conjugate of
each basis element, without a factor for the number of generators. -/
lemma g0ThueBasisNorm {I K : Type} [Fintype I] [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : I → K) (hx : ∀ i, σ (x i) ≠ 0)
    (l : I → ℝ) (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    {A : ℝ} (ha : ∀ i, l i ≤ A) (ha' : 0 ≤ A)
    (u : I → ℕ) (hu : ∑ i, u i ≤ finrank ℚ K) :
    ‖σ (∏ i, x i ^ u i)‖ ≤ Real.exp ((finrank ℚ K:ℝ)^2*A) := by
  have hD : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  simp only [map_prod,map_pow,norm_prod,norm_pow]
  have hn (i) : 0 < ‖σ (x i)‖ ^ u i := pow_pos (norm_pos_iff.mpr (hx i)) _
  rw [← Real.log_le_iff_le_exp (Finset.prod_pos fun i _ => hn i),
    Real.log_prod (fun i _ => (hn i).ne')]
  calc
    _ ≤ ∑ i, (u i:ℝ) * (A * finrank ℚ K) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        ((g0ThueEmbeddingLog σ _).trans ((div_le_iff₀ hD).mp ((hl i).trans (ha i)))))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Nat.cast_sum]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hu :
        (↑(∑ i, u i):ℝ) ≤ finrank ℚ K) (by positivity)).trans_eq (by ring)

end ThueAuxiliaryPolynomial

section ThueFeldman

open scoped Classical
open NumberField Module

/-- The rising factorials divided by factorials, with the backward
difference identity needed for both positive and negative translates. -/
lemma g0ThueFeldman :
    ∃ F : ℕ → ℂ[X], F 0 = 1 ∧
      (∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j) ∧
      (∀ j, (F j).natDegree = j) ∧
      ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j := by
  let F : ℕ → ℂ[X] := Nat.rec 1 fun j f => C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * f
  have h0 : F 0 = 1 := rfl
  have h (j : ℕ) : F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j := rfl
  have hn (j : ℕ) : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hd (j) : (F j).natDegree = j := by
    induction j with
    | zero => rw [h0,natDegree_one]
    | succ j ih =>
      have hf : F j ≠ 0 := by
        rintro he
        have hj : j = 0 := by rw [← ih,he,natDegree_zero]
        rw [hj,h0] at he
        exact one_ne_zero he
      rw [h,mul_assoc,natDegree_C_mul (inv_ne_zero (hn j)),
        natDegree_mul (X_add_C_ne_zero _) hf,natDegree_X_add_C,ih,add_comm]
  have ht (j) : taylor (-1) (F (j+1)) = C (((j:ℂ)+1)⁻¹) * X * F j := by
    induction j with
    | zero => simp [h,h0,taylor_X,taylor_one]
    | succ j ih =>
      rw [h (j+1),taylor_mul,taylor_mul,taylor_C,map_add,taylor_X,taylor_C,ih,h j]
      rw [add_assoc,← map_add,show (-1:ℂ) + ((↑(j+1:ℕ):ℂ)+1) = (j:ℂ)+1 by
        push_cast; ring]
      ring
  refine ⟨F,h0,h,hd,fun j => ?_⟩
  rw [ht,h, mul_add,← map_mul,inv_mul_cancel₀ (hn j),map_one]
  ring

/-- Multiplication distributes the clearing factor over the coefficient
convolution, including the constant coefficient. -/
lemma g0ThueClearMul (N : ℕ) (p q : ℂ[X])
    (hp : ∀ s, ∃ z : ℤ, (z:ℂ) = (N:ℂ)^s * p.coeff s)
    (hq : ∀ s, ∃ z : ℤ, (z:ℂ) = (N:ℂ)^s * q.coeff s) :
    ∀ s, ∃ z : ℤ, (z:ℂ) = (N:ℂ)^s * (p*q).coeff s := by
  choose a ha using hp
  choose b hb using hq
  intro s
  refine ⟨∑ ij ∈ Finset.antidiagonal s, a ij.1 * b ij.2,?_⟩
  rw [Int.cast_sum,coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Int.cast_mul,ha,hb,← Finset.mem_antidiagonal.mp hij,pow_add]
  ring

/-- Scaled coefficients of every integer translate are integral. In
degree zero the scale is one, even for a negative translate. -/
lemma g0ThueClearTranslate (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {m N : ℕ} (hd : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ N)
    (j : ℕ) (hj : j ≤ m) (a : ℤ) (s : ℕ) :
    ∃ z : ℤ, (z:ℂ) = (N:ℂ)^s * (taylor (a:ℂ) (F j)).coeff s := by
  induction j generalizing a s with
  | zero =>
    rw [h0,taylor_one,map_one]
    cases s with
    | zero => exact ⟨1,by simp⟩
    | succ s => exact ⟨0,by simp [coeff_one]⟩
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have he (z : ℤ) : taylor ((z:ℂ)-1) (F (j+1)) =
        taylor (z:ℂ) (F (j+1)) - taylor (z:ℂ) (F j) := by
      rw [sub_eq_add_neg,← taylor_taylor,ht,map_sub]
    induction a using Int.induction_on with
    | zero =>
      rw [Int.cast_zero,taylor_zero,hf]
      apply g0ThueClearMul N
      · intro n
        have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
        rw [coeff_C_mul,coeff_add,coeff_X,coeff_C]
        match n with
        | 0 => exact ⟨1,by simp [hn]⟩
        | 1 =>
          refine ⟨↑(N / (j+1) : ℕ),?_⟩
          rw [Int.cast_natCast,Nat.cast_div_charZero (hd _ (Nat.succ_pos _) hj)]
          simp [div_eq_mul_inv]
        | n+2 => exact ⟨0,by simp⟩
      · simpa using ih hj' 0
    | succ n h =>
      obtain ⟨b,hb⟩ := h
      obtain ⟨c,hc⟩ := ih hj' (↑n+1) s
      have he' := he (↑n+1)
      rw [Int.cast_add,Int.cast_one,add_sub_cancel_right] at he'
      refine ⟨b+c,?_⟩
      rw [Int.cast_add,hb,hc,Int.cast_add,Int.cast_one,he',coeff_sub,mul_sub]
      ring
    | pred n h =>
      obtain ⟨b,hb⟩ := h
      obtain ⟨c,hc⟩ := ih hj' (-↑n) s
      refine ⟨b-c,?_⟩
      rw [Int.cast_sub,hb,hc,Int.cast_sub,Int.cast_one,he,coeff_sub,mul_sub]

/-- Clear the normalized derivative tests by the same power for all
translations and powers, including the constant test. -/
lemma g0ThueClearTest (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {m N : ℕ} (hd : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ N)
    (a t h s : ℕ) :
    ∃ z : ℤ, (z:ℂ) = (N:ℂ)^s *
      (taylor (h:ℂ) ((taylor (a:ℂ) (F m)) ^ t)).coeff s := by
  rw [taylor_pow,taylor_taylor]
  induction t generalizing s with
  | zero =>
    rw [pow_zero]
    cases s with
    | zero => exact ⟨1,by simp⟩
    | succ s => exact ⟨0,by simp [coeff_one]⟩
  | succ t ih =>
    rw [pow_succ]
    apply g0ThueClearMul N _ _ ih
    simpa only [Int.cast_add,Int.cast_natCast] using
      g0ThueClearTranslate F h0 hf ht hd m le_rfl ((h:ℤ)+a)

/-- A forward difference lowers every positive degree by exactly one.
At the next coefficient only the top monomial contributes. -/
lemma g0ThueDifference (p : ℂ[X]) {n : ℕ} (hp : p.natDegree = n+1) :
    (taylor 1 p - p).natDegree = n := by
  have htop (q : ℂ[X]) (k : ℕ) (hk : q.natDegree ≤ k) :
      (taylor 1 q).coeff k = q.coeff k := by
    rcases hk.eq_or_lt with he|hl
    · rw [← he,coeff_natDegree,← leadingCoeff_taylor (1:ℂ) q,← coeff_natDegree,
        natDegree_taylor]
    · rw [coeff_eq_zero_of_natDegree_lt hl,
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
      rw [coeff_sub,htop _ _ (by omega),sub_self]
  · let q := p - C (p.coeff (n+1)) * X^(n+1)
    have hq : q.natDegree ≤ n := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      unfold q
      rw [coeff_sub,coeff_C_mul,coeff_X_pow]
      split
      · subst k; simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    have he := htop q n hq
    unfold q at he
    rw [map_sub,taylor_mul,taylor_C,taylor_X_pow,coeff_sub,coeff_C_mul,
      coeff_X_add_C_pow,coeff_sub,coeff_C_mul,coeff_X_pow,Nat.choose_succ_self_right] at he
    have hn : p.coeff (n+1) ≠ 0 := by
      rw [← hp,coeff_natDegree,leadingCoeff_ne_zero]
      exact fun h => by rw [h,natDegree_zero] at hp; omega
    simp only [one_pow,one_mul,Nat.ne_of_lt (Nat.lt_succ_self n),ite_false,
      mul_zero,sub_zero] at he
    rw [coeff_sub,sub_eq_iff_eq_add.mp he,add_sub_cancel_left]
    exact mul_ne_zero hn (by exact_mod_cast Nat.succ_ne_zero n)

/-- The translates of the powers, together with the constant test,
detect exactly the same linear functionals as all monomials up to mk. -/
lemma g0ThueTestSpan (L : ℂ[X] →ₗ[ℂ] ℂ) {m : ℕ} (hm : 0 < m)
    (p : ℂ[X]) (hp : p.natDegree = m) (k : ℕ) :
    (∀ a : ℕ, a < m → ∀ t : ℕ, t ≤ k → L ((taylor (a:ℂ) p)^t) = 0) ↔
      ∀ n : ℕ, n ≤ m*k → L (X^n) = 0 := by
  have he (q : ℂ[X]) : L q = ∑ i ∈ Finset.range (q.natDegree+1), q.coeff i * L (X^i) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    simp only [map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul]
  constructor
  · intro ht
    have hdiff (t : ℕ) (ht' : t ≤ k) (j : ℕ) (hj : j < m*t) :
        ∃ q : ℂ[X], q.natDegree + j = m*t ∧
          ∀ a : ℕ, a+j < m → L (taylor (a:ℂ) q) = 0 := by
      induction j with
      | zero =>
        exact ⟨p^t,by rw [natDegree_pow,hp,add_zero,mul_comm],
          fun a ha => by rw [taylor_pow]; exact ht _ ha _ ht'⟩
      | succ j ih =>
        obtain ⟨q,hq,hq'⟩ := ih (by omega)
        obtain ⟨d,hd⟩ : ∃ d, q.natDegree = d+1 := ⟨q.natDegree-1,by omega⟩
        refine ⟨taylor 1 q - q,by rw [g0ThueDifference q hd]; omega,?_⟩
        intro a ha
        rw [map_sub,taylor_taylor,← Nat.cast_succ,map_sub,hq' (a+1) (by omega),
          hq' a (by omega),sub_zero]
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain _ | n := n
      · simpa using ht 0 hm 0 (Nat.zero_le k)
      have hd := Nat.div_add_mod n m
      have hr := Nat.mod_lt n hm
      have ht' : n/m+1 ≤ k := by
        by_contra! h
        have h' := Nat.mul_le_mul_left m (show k ≤ n/m by omega)
        omega
      have he' : m*(n/m+1) = m*(n/m)+m := by rw [Nat.mul_succ]
      let j := m - (n%m+1)
      have hj : j < m := by omega
      obtain ⟨q,hq,hq'⟩ := hdiff _ ht' j (by omega)
      have hdeg : q.natDegree = n+1 := by omega
      have hz := hq' 0 (by omega)
      rw [Nat.cast_zero,taylor_zero,he,hdeg,Finset.sum_range_succ,
        Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_right _
          (ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega))),
        zero_add] at hz
      have hc : q.coeff (n+1) ≠ 0 := by
        rw [← hdeg,coeff_natDegree,leadingCoeff_ne_zero]
        exact fun h => by rw [h,natDegree_zero] at hdeg; omega
      exact (mul_eq_zero.mp hz).resolve_left hc
  · intro h a _ t ht
    rw [he]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range,natDegree_pow,natDegree_taylor,hp,mul_comm t] at hi
    rw [h i ((Nat.le_of_lt_succ hi).trans (Nat.mul_le_mul_left m ht)),mul_zero]

/-- Apply the test equivalence to a weighted sum of normalized
derivatives. The binomial coefficient also handles orders above n. -/
lemma g0ThueTestIff {I : Type} [Fintype I] (A : I → ℂ) (h s : I → ℕ)
    {m : ℕ} (hm : 0 < m) (p : ℂ[X]) (hp : p.natDegree = m) (k : ℕ) :
    (∀ a : ℕ, a < m → ∀ t : ℕ, t ≤ k →
      (∑ i, A i * (taylor (h i:ℂ) ((taylor (a:ℂ) p)^t)).coeff (s i)) = 0) ↔
    ∀ n : ℕ, n ≤ m*k →
      (∑ i, A i * ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ))) = 0 := by
  let L : ℂ[X] →ₗ[ℂ] ℂ := ∑ i, A i • ((lcoeff ℂ (s i)).comp (taylor (h i:ℂ)))
  have he (q : ℂ[X]) : L q = ∑ i, A i * (taylor (h i:ℂ) q).coeff (s i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      lcoeff_apply,smul_eq_mul]
  simpa only [he,taylor_X_pow,coeff_X_add_C_pow] using g0ThueTestSpan L hm p hp k

end ThueFeldman

section ThueAuxiliaryEstimates

open scoped Classical
open NumberField Module Metric

/-- Apply the paired degree estimate at the actual embedding. The
integer weights need not be distinct and can be specified in ℂ. -/
lemma g0ThueEmbeddedVanish {I K : Type} [Fintype I] [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (b : Basis (Fin (finrank ℚ K)) ℚ K)
    (u : Fin (finrank ℚ K) → I → ℕ) (hu : ∀ a, ∑ i, u a i < finrank ℚ K)
    (hb : ∀ a, b a = ∏ i, x i ^ u a i)
    {A : Type} [Fintype A] (δ : A → Fin (finrank ℚ K)) (h : A → ℕ)
    (w : I → ℤ) (L : I → ℕ) (H : ℕ) (hh : ∀ a, h a ≤ H) (hw : ∀ i, (w i).natAbs ≤ L i)
    (c : A → ℂ) (hc : ∀ a, ∃ z : ℤ, (z:ℂ) = c a)
    {B U : ℝ} (hB : 0 ≤ B) (hp : (∑ a, ‖c a‖) ≤ Real.exp B)
    (hv : ((finrank ℚ K:ℝ) - (InfinitePlace.mk σ.toRingHom).mult)*B +
      (∑ i, (↑(finrank ℚ K + H * L i):ℝ)*(l i*finrank ℚ K)) ≤
        (InfinitePlace.mk σ.toRingHom).mult*U)
    (hs : ‖∑ a, c a * σ (b (δ a)) * (∏ i, σ (x i) ^ w i) ^ h a‖ < Real.exp (-U)) :
    (∑ a, c a * σ (b (δ a)) * (∏ i, σ (x i) ^ w i) ^ h a) = 0 := by
  choose z hz using hc
  have he : (∑ a, c a * σ (b (δ a)) * (∏ i, σ (x i) ^ w i) ^ h a) =
      σ (∑ a, (z a:K) * (∏ i, x i ^ u (δ a) i) * (∏ i, x i ^ w i) ^ h a) := by
    simp only [map_sum,map_mul,map_intCast,map_prod,map_pow,map_zpow₀,hz,hb]
  rw [he] at hs ⊢
  have hd (a i) : u (δ a) i ≤ finrank ℚ K :=
    (Finset.single_le_sum (f := u (δ a)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (hu _).le
  have hp' : ∑ a, |(z a:ℝ)| ≤ Real.exp B := by
    simpa only [← hz,Complex.norm_intCast] using hp
  rw [g0ThueLatticeVanish (InfinitePlace.mk σ.toRingHom) x l hl hl' z (fun a => u (δ a))
    h w (fun _ => finrank ℚ K) L H hd hh hw hB hp' hv hs,map_zero]

/-- Bound the sum of the paired degrees against the supplied height
majorants, using the full field degree as the basis allowance. -/
lemma g0ThueLatticeHeight {I : Type} [Fintype I] {D g H : ℕ}
    (L : I → ℕ) (l : I → ℝ) {A U B V c : ℝ}
    (ha : ∀ i, l i ≤ A) (hu : (D:ℝ)^2*A ≤ U)
    (hL : ∀ i, (H:ℝ)*L i*(l i*D) ≤ c*U)
    (hv : ((D:ℝ)-g)*B + Fintype.card I * (c+1)*U ≤ g*V) :
    ((D:ℝ)-g)*B + (∑ i, (↑(D + H * L i):ℝ)*(l i*D)) ≤ g*V := by
  apply le_trans _ hv
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i : I, (c+1)*U := by
      apply Finset.sum_le_sum
      intro i _
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (ha i) (sq_nonneg (D:ℝ)),hu,hL i]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

/-- Correct the exponential at one lattice point. The error estimate
uses the same coefficient vector as the small analytic value. -/
lemma g0ThueExpError {I A : Type} [Fintype I] [Fintype A]
    (α ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = α i)
    (w : I → ℤ) (L : I → ℕ) (hw : ∀ i, (w i).natAbs ≤ L i)
    (r : I) (b : ℤ) (hb : b ≠ 0) (Λ : ℂ) (c : A → ℂ) (h : A → ℕ)
    {H : ℕ} (hh : ∀ a, h a ≤ H) {P V V₁ U : ℝ}
    (hp : ∑ a, ‖c a‖ ≤ Real.exp P) (hΛ : ‖Λ‖ ≤ Real.exp (-V₁))
    (hsmall : H * (L r:ℝ) * Real.exp (-V₁) ≤ 1)
    (hv : Real.exp (-V) + Real.exp P * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U))
    (hs : ‖∑ a, c a * Complex.exp (h a * ((∑ i, (w i:ℂ)*ℓ i) - (w r:ℂ)*Λ/b))‖ ≤
      Real.exp (-V)) :
    ‖∑ a, c a * (∏ i, α i ^ w i) ^ h a‖ < Real.exp (-U) := by
  let z := ∑ i, (w i:ℂ)*ℓ i
  let y := -(w r:ℂ)*Λ/b
  let R := ∑ i, (L i:ℝ)*‖ℓ i‖
  let E := H * (L r:ℝ) * Real.exp (-V₁)
  have hw' (i) : ‖(w i:ℂ)‖ ≤ L i := by
    simpa only [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs] using
      (Nat.cast_le (α := ℝ)).mpr (hw i)
  have hb' : 1 ≤ ‖(b:ℂ)‖ := by
    simpa only [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs] using
      (Nat.one_le_cast (α := ℝ)).mpr (Int.natAbs_pos.mpr hb)
  have hy : ‖y‖ ≤ L r * Real.exp (-V₁) := by
    unfold y
    rw [norm_div,norm_mul,norm_neg]
    exact (div_le_self (by positivity) hb').trans
      (mul_le_mul (hw' _) hΛ (norm_nonneg _) (by positivity))
  have hz : ‖z‖ ≤ R := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw' _) (norm_nonneg _))
  have hprod : (∏ i, α i ^ w i) = Complex.exp z := by
    simp only [z,Complex.exp_sum,Complex.exp_int_mul,he]
  have herr (a) : ‖c a * Complex.exp ((h a:ℂ)*(z+y)) - c a * (∏ i, α i ^ w i) ^ h a‖ ≤
      ‖c a‖ * (Real.exp (H*R) * (2*E)) := by
    have hh' : (h a:ℝ) ≤ H := by exact_mod_cast hh a
    have hs' : ‖(h a:ℂ)*y‖ ≤ E := by
      rw [norm_mul,Complex.norm_natCast]
      exact (mul_le_mul hh' hy (norm_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _).symm
    have hz' : ‖Complex.exp ((h a:ℂ)*z)‖ ≤ Real.exp (H*R) := by
      apply (Complex.norm_exp_le_exp_norm _).trans
      rw [Real.exp_le_exp,norm_mul,Complex.norm_natCast]
      exact mul_le_mul hh' hz (norm_nonneg _) (by positivity)
    rw [hprod,← Complex.exp_nat_mul,mul_add,Complex.exp_add,← mul_sub,
      ← mul_sub_one,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hz'
      ((Complex.norm_exp_sub_one_le (hs'.trans hsmall)).trans
        (mul_le_mul_of_nonneg_left hs' (by norm_num))) (norm_nonneg _) (Real.exp_pos _).le)
      (norm_nonneg _)
  have hsum := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun a _ => herr a)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hsum
  have hs' : ‖∑ a, c a * Complex.exp ((h a:ℂ)*(z+y))‖ ≤ Real.exp (-V) := by
    simpa only [z,y,neg_mul,neg_div,sub_eq_add_neg] using hs
  rw [norm_sub_rev] at hsum
  apply lt_of_le_of_lt _ hv
  apply (norm_le_norm_sub_add _ (∑ a, c a * Complex.exp ((h a:ℂ)*(z+y)))).trans
  rw [add_comm]
  exact add_le_add hs' (hsum.trans (mul_le_mul_of_nonneg_right hp (by unfold E; positivity)))

end ThueAuxiliaryEstimates

section ThueTestEstimates

open scoped Classical
open NumberField Module

/-- The derivative of the divided monomial times an exponential is
exactly the monomial test, also when the derivative order is too small. -/
lemma g0ThueExpDerivative (s n : ℕ) (h : ℂ) :
    iteratedDeriv n (fun z : ℂ => (s.factorial:ℂ)⁻¹ * (z^s * Complex.exp (h*z))) 0 =
      h^(n-s) * (n.choose s:ℂ) := by
  have hf : ContDiffAt ℂ n (fun z : ℂ => z^s) 0 := by fun_prop
  have hg : ContDiffAt ℂ n (fun z : ℂ => Complex.exp (h*z)) 0 := by fun_prop
  rw [iteratedDeriv_const_mul _ (hf.mul hg),iteratedDeriv_fun_mul hf hg,
    Finset.sum_eq_single s]
  · rw [iteratedDeriv_pow,Nat.descFactorial_self,Nat.sub_self,pow_zero,
      iteratedDeriv_cexp_const_mul]
    simp only [mul_zero,Complex.exp_zero,mul_one]
    have hn : (s.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
    field_simp
  · intro k _ hk
    rw [iteratedDeriv_pow]
    rcases hk.lt_or_gt with h'|h'
    · rw [zero_pow (Nat.sub_pos_of_lt h').ne',mul_zero,mul_zero,zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h',Nat.cast_zero,zero_mul,mul_zero,zero_mul]
  · intro hs
    rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hs; omega),
      Nat.cast_zero,zero_mul,zero_mul]

/-- Cauchy's inequality at radius T/R controls all monomial tests at
once for the same sum of exponential polynomials. -/
lemma g0ThueCauchyTests {A : Type} [Fintype A] (c : A → ℂ) (s h : A → ℕ)
    (T : ℕ) (hT : 0 < T) (R : ℝ) (hR : 0 < R) {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ z : ℂ, ‖z‖ ≤ T/R →
      ‖∑ a, c a * (((s a).factorial:ℂ)⁻¹ * (z ^ s a * Complex.exp ((h a:ℂ)*z)))‖ ≤ E)
    (n : ℕ) (hn : n ≤ T) :
    ‖∑ a, c a * ((h a:ℂ)^(n-s a) * (n.choose (s a):ℂ))‖ ≤ R^n * E := by
  let f (a : A) (z : ℂ) := c a * (((s a).factorial:ℂ)⁻¹ * (z ^ s a * Complex.exp ((h a:ℂ)*z)))
  have hd : Differentiable ℂ (fun z => ∑ a, f a z) := by unfold f; fun_prop
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by positivity : 0 < T/R) (hd.diffContOnCl (s := Metric.ball (0:ℂ) (T/R)))
    (fun z hz => hs z (by simpa [Metric.mem_sphere] using le_of_eq (Metric.mem_sphere.mp hz)))
  rw [iteratedDeriv_fun_sum (f := f) (fun a _ => by unfold f; fun_prop)] at hb
  have he (a) : iteratedDeriv n (f a) 0 = c a * ((h a:ℂ)^(n-s a) * (n.choose (s a):ℂ)) := by
    unfold f
    rw [iteratedDeriv_const_mul _ (by fun_prop),g0ThueExpDerivative]
  simp only [he] at hb
  apply hb.trans
  rw [div_pow,div_div_eq_mul_div,div_le_iff₀ (by positivity)]
  have hf : (n.factorial:ℝ) ≤ (T:ℝ)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left hn n)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hE) (by positivity :
    (0:ℝ) ≤ R^n)).trans_eq (by ring)

/-- Multiplying by a translated rising factorial costs at most
(R + |a| + m)^m / m! on a functional bounded geometrically on powers. -/
lemma g0ThueTestStep (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (a : ℂ) (q : ℂ[X]) (m T : ℕ)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hb : ∀ n : ℕ, n ≤ T → ‖L (X^n*q)‖ ≤ R^n * E)
    (j : ℕ) (hj : j ≤ m) (n : ℕ) (hn : n+j ≤ T) :
    ‖L (X^n * (taylor a (F j) * q))‖ ≤ R^n * ((R+‖a‖+m)^j / j.factorial * E) := by
  induction j generalizing n with
  | zero => simpa [h0,taylor_one] using hb n hn
  | succ j ih =>
    let p := taylor a (F j) * q
    let d : ℂ := ↑(j+1:ℕ)
    let B := (R+‖a‖+m)^j / j.factorial * E
    have hB : 0 ≤ B := by unfold B; positivity
    have h1 : ‖L (X^(n+1)*p)‖ ≤ R^(n+1) * B := ih (by omega) _ (by omega)
    have h2 : ‖L (X^n*p)‖ ≤ R^n * B := ih (by omega) _ (by omega)
    have ha : ‖a+d‖ ≤ ‖a‖ + m := (norm_add_le _ _).trans
      (add_le_add le_rfl (by unfold d; rw [Complex.norm_natCast]; exact_mod_cast hj))
    have he : X^n * (taylor a (F (j+1)) * q) =
        d⁻¹ • (X^(n+1)*p + (a+d) • (X^n*p)) := by
      unfold p d
      rw [hf,taylor_mul,taylor_mul,taylor_C,map_add,taylor_X,taylor_C,
        smul_eq_C_mul,smul_eq_C_mul,Nat.cast_succ,map_add C a]
      ring
    rw [he,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,norm_mul,norm_inv,
      show ‖d‖ = (↑(j+1:ℕ):ℝ) from Complex.norm_natCast _]
    apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add h1 ((norm_mul _ _).le.trans
        (mul_le_mul ha h2 (norm_nonneg _) (by positivity))))) (by positivity :
          (0:ℝ) ≤ (↑(j+1:ℕ):ℝ)⁻¹)).trans_eq
    unfold B
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ,pow_succ,mul_comm (↑(j+1:ℕ):ℝ),
      div_eq_mul_inv _ ((j.factorial:ℝ) * _),mul_inv_rev]
    ring

/-- Geometric bound on all translated powers from a single monomial
estimate, with no assumption on the signs of the functional. -/
lemma g0ThueTestBound (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (L : ℂ[X] →ₗ[ℂ] ℂ) (a : ℂ) {m : ℕ} (hm : 0 < m) (k : ℕ)
    {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hb : ∀ n : ℕ, n ≤ m*k → ‖L (X^n)‖ ≤ R^n * E) (t : ℕ) (ht : t ≤ k) :
    ‖L ((taylor a (F m))^t)‖ ≤ (Real.exp 1 * (1+(R+‖a‖)/m))^(m*t) * E := by
  let B := Real.exp 1 * (1+(R+‖a‖)/m)
  have hB : 0 ≤ B := by unfold B; positivity
  have hfac : (R+‖a‖+m)^m / m.factorial ≤ B^m := by
    have he : R+‖a‖+m = m * (1+(R+‖a‖)/(m:ℝ)) := by field_simp; ring
    rw [he,mul_pow,mul_div_right_comm]
    unfold B
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [← Real.exp_nat_mul,mul_one] using
      Real.pow_div_factorial_le_exp m (Nat.cast_nonneg _) m
  have h (j) (hj : j ≤ k) (n) (hn : n + m*j ≤ m*k) :
      ‖L (X^n * (taylor a (F m))^j)‖ ≤ R^n * (B^(m*j) * E) := by
    induction j generalizing n with
    | zero => simpa using hb n (by simpa using hn)
    | succ j ih =>
      rw [pow_succ']
      have hh (i) (hi : i ≤ m*k-m*j) :
          ‖L (X^i * (taylor a (F m))^j)‖ ≤ R^i * (B^(m*j) * E) :=
        ih (by omega) _ (by have := Nat.mul_le_mul_left m (Nat.le_of_succ_le hj); omega)
      rw [Nat.mul_succ] at hn ⊢
      apply (g0ThueTestStep F h0 hf L a _ m _ hR (by positivity) hh m le_rfl n
        (by omega)).trans
      rw [pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_comm (B^(m*j)) (B^m),mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac (by positivity)
  simpa [B] using h t ht 0 (by simpa using Nat.mul_le_mul_left m ht)

/-- Uniform cost for the whole rectangle of Feldman tests. -/
lemma g0ThueTestCost (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (L : ℂ[X] →ₗ[ℂ] ℂ) {m k : ℕ} (hm : 0 < m) {R E : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hb : ∀ n : ℕ, n ≤ m*k → ‖L (X^n)‖ ≤ R^n * E) {a t : ℕ} (ha : a < m) (ht : t ≤ k) :
    ‖L ((taylor (a:ℂ) (F m))^t)‖ ≤ (Real.exp 1 * (R/m+2))^(m*k) * E := by
  apply (g0ThueTestBound F h0 hf L a hm k hR hE hb t ht).trans
  rw [Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ hE
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (show 1+(R+a)/m ≤ R/m+2 by
      rw [add_div]
      linarith only [div_le_one_of_le₀ (by exact_mod_cast ha.le : (a:ℝ) ≤ m)
        (Nat.cast_nonneg m)]) (Real.exp_pos 1).le) (m*t)).trans
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by norm_num)) (by linarith [div_nonneg hR (Nat.cast_nonneg m)]))
    (Nat.mul_le_mul_left _ ht)

/-- The derivative at a nonnegative integer costs at most evaluation
at h+1. The individual monomial inequality is just the binomial sum. -/
lemma g0ThueTestCoeff (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    {m k : ℕ} (hm : 0 < m) {a t : ℕ} (ha : a < m) (ht : t ≤ k)
    {h H : ℕ} (hh : h ≤ H) (s : ℕ) :
    ‖(taylor (h:ℂ) ((taylor (a:ℂ) (F m))^t)).coeff s‖ ≤
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) := by
  let L := (lcoeff ℂ s).comp (taylor (h:ℂ))
  have hb (n : ℕ) (_ : n ≤ m*k) : ‖L (X^n)‖ ≤ ((H:ℝ)+1)^n * 1 := by
    simp only [L,LinearMap.comp_apply,lcoeff_apply,taylor_X_pow,coeff_X_add_C_pow,
      norm_mul,norm_pow,Complex.norm_natCast,mul_one]
    rw [add_comm,add_pow]
    by_cases hs : s ≤ n
    · apply le_trans _ (Finset.single_le_sum (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
      rw [one_pow,one_mul]
      gcongr
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]
      positivity
  simpa only [L,LinearMap.comp_apply,lcoeff_apply,mul_one] using
    g0ThueTestCost F h0 hf L hm (by positivity) zero_le_one hb ha ht

/-- A common base B absorbs all the positive indices. This pointwise
bound remains valid for index zero, without division by that index. -/
lemma g0ThueIndexCost {R B : ℝ} (hR : 0 ≤ R) (hB : 1 ≤ B) (j : ℕ) :
    (Real.exp 1 * (1+R/j))^j ≤ B^j * Real.exp (((j:ℝ)+R)/B) := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  rcases j.eq_zero_or_pos with h|h
  · subst j
    simp only [Nat.cast_zero,pow_zero,zero_add,one_mul]
    exact Real.one_le_exp (by positivity)
  let x := (1+R/j)/B
  have he : (↑j+R)/B = j*x := by unfold x; field_simp
  rw [he,Real.exp_nat_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hx := Real.add_one_le_exp (x-1)
  rw [sub_add_cancel,Real.exp_sub,le_div_iff₀ (Real.exp_pos 1)] at hx
  have hx' : 1+R/j = B*x := by unfold x; field_simp
  rw [hx']
  exact (show Real.exp 1 * (B*x) = B * (x*Real.exp 1) by ring).trans_le
    (mul_le_mul_of_nonneg_left hx hb.le)

/-- The box estimate for products also allows a divided power in one
coordinate. Only the sum of the indices enters the exponent. -/
lemma g0ThueProductCost {I : Type} [Fintype I] (j : I → ℕ)
    {S : ℕ} (hS : 0 < S) (hj : ∑ i, j i ≤ S) {R : ℝ} (hR : 0 ≤ R)
    (x : I → ℂ) (hx : ∀ i, ‖x i‖ ≤ (Real.exp 1 * (1+R/j i))^(j i)) :
    ‖∏ i, x i‖ ≤ (Real.exp 1 * (1+Fintype.card I*R/S))^S := by
  let B := 1+Fintype.card I*R/S
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb : 0 < B := zero_lt_one.trans_le hB
  rw [norm_prod]
  apply (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (hx i).trans (g0ThueIndexCost hR hB _)).trans
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Real.exp_sum,
    ← Finset.sum_div,Finset.sum_add_distrib,← Nat.cast_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_pow,mul_comm (Real.exp 1 ^ S)]
  apply mul_le_mul (pow_le_pow_right₀ hB hj) _ (Real.exp_pos _).le (by positivity)
  rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp,div_le_iff₀ hb]
  have he : S*B = S + Fintype.card I*R := by unfold B; field_simp
  rw [he]
  exact add_le_add (by exact_mod_cast hj) le_rfl

/-- Pointwise growth for one Feldman factor, including F₀. -/
lemma g0ThueFeldmanValue (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (j : ℕ) (z : ℂ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖eval z (F j)‖ ≤ (Real.exp 1 * (1+R/j))^j := by
  rcases j.eq_zero_or_pos with h|h
  · simp [h,h0]
  have hR := (norm_nonneg _).trans hz
  have hb (n : ℕ) (_ : n ≤ j*1) : ‖leval z (X^n)‖ ≤ R^n * 1 := by
    rw [leval_apply,eval_pow,eval_X,norm_pow,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  simpa using g0ThueTestBound F h0 hf (leval z) 0 h 1 hR zero_le_one hb 1 le_rfl

end ThueTestEstimates

section ThueGrid

open scoped Classical
open NumberField Module

/-- Pass from a single disk bound to smallness for every translate
and every power, keeping the constant test as well. -/
lemma g0ThueSmallTests {A : Type} [Fintype A] (c : A → ℂ) (s h : A → ℕ)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (R : ℝ) (hR : 0 < R)
    {E V : ℝ} (hE : 0 ≤ E) (hv : (Real.exp 1 * (R/m+2))^(m*k) * E ≤ Real.exp (-V))
    (hs : ∀ z : ℂ, ‖z‖ ≤ (↑(m*k):ℝ)/R →
      ‖∑ a, c a * (((s a).factorial:ℂ)⁻¹ * (z ^ s a * Complex.exp ((h a:ℂ)*z)))‖ ≤ E)
    {a t : ℕ} (ha : a < m) (ht : t ≤ k) :
    ‖∑ i, c i * (taylor (h i:ℂ) ((taylor (a:ℂ) (F m))^t)).coeff (s i)‖ ≤ Real.exp (-V) := by
  let L : ℂ[X] →ₗ[ℂ] ℂ := ∑ i, c i • ((lcoeff ℂ (s i)).comp (taylor (h i:ℂ)))
  have he (q : ℂ[X]) : L q = ∑ i, c i * (taylor (h i:ℂ) q).coeff (s i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      lcoeff_apply,smul_eq_mul]
  rw [← he]
  apply le_trans _ hv
  apply g0ThueTestCost F h0 hf L hm hR.le hE _ ha ht
  intro n hn
  simp only [he,taylor_X_pow,coeff_X_add_C_pow]
  exact g0ThueCauchyTests c s h _ (Nat.mul_pos hm hk) R hR hE hs n hn

/-- Integrality and growth of the full weight in a single Laurent
monomial, excluding the field basis element. -/
lemma g0ThueGridWeight {J : Type} [Fintype J]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {m k N H S : ℕ} (hm : 0 < m) (hN : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ N)
    (hS : 0 < S) (β : J → ℕ) (hβ : ∑ j, β j ≤ S) (u : J → ℤ)
    {R : ℝ} (hR : 0 ≤ R) (hu : ∀ j, |(u j:ℝ)| ≤ R)
    (p : ℤ) {a t h : ℕ} (ha : a < m) (ht' : t ≤ k) (hh : h ≤ H) (s : ℕ) :
    let Y := ∏ j, eval (u j:ℂ) (F (β j))
    let D := (taylor (h:ℂ) ((taylor (a:ℂ) (F m))^t)).coeff s
    (∃ z : ℤ, (z:ℂ) = (p:ℂ) * (N:ℂ)^s * (Y * D)) ∧
    ‖Y * D‖ ≤ (Real.exp 1 * (1+Fintype.card J*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) := by
  intro Y D
  have hi (j) : ∃ z : ℤ, (z:ℂ) = eval (u j:ℂ) (F (β j)) := by
    simpa only [pow_zero,one_mul,coeff_zero_eq_eval_zero,taylor_eval,zero_add] using
      g0ThueClearTranslate F h0 hf ht (N := (β j).factorial)
        (fun i hi hil => Nat.dvd_factorial hi hil) (β j) le_rfl (u j) 0
  choose v hv using hi
  obtain ⟨d,hd⟩ := g0ThueClearTest F h0 hf ht hN a t h s
  constructor
  · refine ⟨p * (∏ j, v j) * d,?_⟩
    simp only [Int.cast_mul,Int.cast_prod,hv,hd,Y,D]
    ring
  · rw [norm_mul]
    apply mul_le_mul _ (g0ThueTestCoeff F h0 hf hm ha ht' hh s)
      (norm_nonneg _) (by positivity)
    apply g0ThueProductCost β hS hβ hR
    intro j
    exact g0ThueFeldmanValue F h0 hf _ _ (by rw [Complex.norm_intCast]; exact hu j)

/-- A uniform price on each test weight is paid just once in the
sum of absolute values, with or without the embedded basis factor. -/
lemma g0ThueWeightSum {A : Type} [Fintype A] (q W : A → ℂ)
    {P U : ℝ} (hp : ∑ i, ‖q i‖ ≤ Real.exp P) (hw : ∀ i, ‖W i‖ ≤ Real.exp U) :
    ∑ i, ‖q i * W i‖ ≤ Real.exp (P+U) := by
  simp only [norm_mul,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (Real.exp_pos U).le)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)

/-- Proposition 7.2 at a fixed lattice point. A disk estimate for one
integer vector implies simultaneous exact vanishing of all monomial
tests. The two length estimates use that same vector. -/
lemma g0ThueGridVanish {I K : Type} [Fintype I] [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {J A : Type} [Fintype J] [Fintype A]
    {m k N H S : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hN : ∀ i : ℕ, 0 < i → i ≤ m → i ∣ N) (hS : 0 < S)
    (δ : A → Fin (finrank ℚ K)) (s h : A → ℕ) (β : A → J → ℕ)
    (hβ : ∀ a, s a + ∑ j, β a j < S) (hh : ∀ a, h a ≤ H)
    (p : A → ℤ) (w : I → ℤ) (L : I → ℕ) (hw : ∀ i, (w i).natAbs ≤ L i)
    (u : J → ℤ) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ j, |(u j:ℝ)| ≤ R)
    {P₁ P₂ U₂ U₄ V V₁ E T : ℝ} (hT : 0 < T) (hE : 0 ≤ E)
    (hc : (Real.exp 1 * (T/m+2))^(m*k) * E ≤ Real.exp (-V))
    (hB : 0 ≤ P₁+U₂)
    (hU : (Real.exp 1 * (1+Fintype.card J*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) ≤ Real.exp U₂)
    (hv : ((finrank ℚ K:ℝ) - (InfinitePlace.mk σ.toRingHom).mult)*(P₁+U₂) +
      (∑ i, (↑(finrank ℚ K + H*L i):ℝ)*(l i*finrank ℚ K)) ≤
        (InfinitePlace.mk σ.toRingHom).mult*U₄)
    (hsmall : H * (L r:ℝ) * Real.exp (-V₁) ≤ 1)
    (herr : Real.exp (-V) + Real.exp (P₂+U₂) * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U₄)) :
    let Λ := ∑ i, (b i:ℂ)*ℓ i
    let y := (∑ i, (w i:ℂ)*ℓ i) - (w r:ℂ)*Λ/b r
    let q (i) := (p i:ℂ) * (N:ℂ)^s i
    let Y (i) := ∏ j, eval (u j:ℂ) (F (β i j))
    ‖Λ‖ ≤ Real.exp (-V₁) →
    (∑ i, ‖q i‖) ≤ Real.exp P₁ →
    (∑ i, ‖q i * σ (ξ (δ i))‖) ≤ Real.exp P₂ →
    (∀ z : ℂ, ‖z‖ ≤ (↑(m*k):ℝ)/T →
      ‖∑ i, q i * σ (ξ (δ i)) * Y i * Complex.exp (h i * y) *
        (((s i).factorial:ℂ)⁻¹ * (z ^ s i * Complex.exp ((h i:ℂ)*z)))‖ ≤ E) →
    ∀ n : ℕ, n ≤ m*k → (∑ i, q i * σ (ξ (δ i)) * Y i *
      (∏ j, σ (x j) ^ w j) ^ h i * ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ))) = 0 := by
  intro Λ y q Y hΛ hp₁ hp₂ hs
  apply (g0ThueTestIff (fun i => q i * σ (ξ (δ i)) * Y i *
    (∏ j, σ (x j) ^ w j) ^ h i) h s hm (F m) (hdeg m) k).mp
  intro a ha t ht'
  let D (i) := (taylor (h i:ℂ) ((taylor (a:ℂ) (F m))^t)).coeff (s i)
  let W (i) := Y i * D i
  have hwgt (i) := g0ThueGridWeight F h0 hf ht hm hN hS (β i)
    ((Nat.le_add_left _ _).trans (hβ i).le) u hR hu (p i) ha ht' (hh i) (s i)
  have hi (i) : ∃ z : ℤ, (z:ℂ) = q i * W i := (hwgt i).1
  have hW (i) : ‖W i‖ ≤ Real.exp U₂ := (hwgt i).2.trans hU
  have h1 := g0ThueWeightSum q W hp₁ hW
  have h2 := g0ThueWeightSum (fun i => q i * σ (ξ (δ i))) W hp₂ hW
  let c (i) := q i * W i * σ (ξ (δ i))
  have hc' : ∑ i, ‖c i‖ ≤ Real.exp (P₂+U₂) := by
    simpa only [c,mul_right_comm (q _) (W _) (σ _)] using h2
  have hs' : ‖∑ i, c i * Complex.exp (h i * y)‖ ≤ Real.exp (-V) := by
    have h' := g0ThueSmallTests
      (fun i => q i * σ (ξ (δ i)) * Y i * Complex.exp (h i * y))
      s h F h0 hf hm hk T hT hE hc hs ha ht'
    refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) h'
    intro i _
    unfold c W D
    ring
  have hs'' := g0ThueExpError (fun i => σ (x i)) ℓ he w L hw r (b r) hb Λ c h hh
    hc' hΛ hsmall herr hs'
  have hz := g0ThueEmbeddedVanish σ x l hl hl' ξ v hd hξ δ h w L H hh hw
    (fun i => q i * W i) hi hB h1 hv hs''
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i _
  unfold W D
  ring

end ThueGrid

section ThueRadial

open scoped Classical
open NumberField Module

/-- Encode a Feldman factor in a single free coordinate over the
real field generated by the logarithms. -/
lemma g0ThueRadialFactor (W : IntermediateField ℝ ℂ) {J : Type} (j : J)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n) (n : ℕ) :
    ∃ p : MvPolynomial J W[X], p.totalDegree ≤ n ∧ ∀ (z : ℂ) (u : J → ℂ),
      MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom z) u p = eval (u j) (F n) := by
  induction n with
  | zero => exact ⟨1,by simp,by simp [h0]⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih
    let D (c : W) : MvPolynomial J W[X] := MvPolynomial.C (C c)
    let d : W := (n:W)+1
    refine ⟨D d⁻¹ * (MvPolynomial.X j + D d) * p,?_,?_⟩
    · have hD (c) : (D c).totalDegree = 0 := MvPolynomial.totalDegree_C _
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [add_comm n]
      apply Nat.add_le_add _ hp
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [hD,zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp [hD])
    · intro z u
      have hD (c : W) : MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom z) u (D c) =
          W.val c := by rw [MvPolynomial.eval₂Hom_C]; exact eval₂_C _ _
      rw [map_mul,map_mul,map_add,MvPolynomial.eval₂Hom_X',hD,hD,he,hf,
        eval_mul,eval_mul,eval_C,eval_add,eval_X,eval_C]
      simp [d]

/-- Substitute the single linear form minus the free-coordinate part
for the divided-power variable. The result has free degree below S. -/
lemma g0ThueRadialPolynomial (W : IntermediateField ℝ ℂ) {J : Type} [Fintype J]
    (θ : J → W) (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    (c : W) (s : ℕ) (β : J → ℕ) :
    ∃ p : MvPolynomial J W[X], p.totalDegree ≤ s + ∑ j, β j ∧
      ∀ (z : ℂ) (u : J → ℂ), MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom z) u p =
        W.val c * (z - ∑ j, W.val (θ j) * u j)^s * ∏ j, eval (u j) (F (β j)) := by
  choose q hq he using fun j => g0ThueRadialFactor W j F h0 hf (β j)
  let D (c : W) : MvPolynomial J W[X] := MvPolynomial.C (C c)
  let p : MvPolynomial J W[X] := MvPolynomial.C X - ∑ j, D (θ j) * MvPolynomial.X j
  refine ⟨D c * p^s * ∏ j, q j,?_,?_⟩
  · have hD (c) : (D c).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have hp : p.totalDegree ≤ 1 := by
      apply (MvPolynomial.totalDegree_sub _ _).trans
      rw [MvPolynomial.totalDegree_C,max_eq_right (Nat.zero_le _)]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro j _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [hD])
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [hD,zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left s hp)
    · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => hq j)
  · intro z u
    have hD (a : W) : MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom z) u (D a) =
        W.val a := by rw [MvPolynomial.eval₂Hom_C]; exact eval₂_C _ _
    have hx : MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom z) u
        (MvPolynomial.C X) = z := by rw [MvPolynomial.eval₂Hom_C]; exact eval₂_X _ _
    simp only [p,map_mul,map_pow,map_sub,map_prod,map_sum,hD,hx,MvPolynomial.eval₂Hom_X',he]

/-- Extend the support by zeros to all multiindices of order below S.
Radial evaluation separates the homogeneous powers from the one
remaining variable. -/
lemma g0ThueRadialSum (W : IntermediateField ℝ ℂ) {J : Type} [Fintype J] {S : ℕ}
    [Fintype {j : J → ℕ // ∑ i, j i < S}]
    (p : MvPolynomial J W[X]) (hp : p.totalDegree < S) (z v : ℂ) (u : J → ℂ) :
    MvPolynomial.eval₂Hom (eval₂RingHom W.val.toRingHom (z*v)) (fun j => v*u j) p =
    ∑ j : {j : J → ℕ // ∑ i, j i < S}, (∏ i, u i ^ j.val i) *
      (v^(∑ i, j.val i) * eval₂ W.val.toRingHom (z*v)
        (p.coeff (Finsupp.equivFunOnFinite.symm j.val))) := by
  let e : p.support → {j : J → ℕ // ∑ i, j i < S} := fun m =>
    ⟨m.val,by
      have h := (MvPolynomial.le_totalDegree m.property).trans_lt hp
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h⟩
  have hi : Function.Injective e := by
    intro i j h
    exact Subtype.ext (Finsupp.ext (fun a => congrFun (congrArg Subtype.val h) a))
  conv_lhs => rw [p.as_sum]
  rw [map_sum,← Finset.sum_attach]
  apply Fintype.sum_of_injective e hi
  · intro j hj
    have h : Finsupp.equivFunOnFinite.symm j.val ∉ p.support :=
      fun h' => hj ⟨⟨_,h'⟩,Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply _)⟩
    rw [not_iff_not.mpr MvPolynomial.mem_support_iff,not_not] at h
    rw [h,eval₂_zero,mul_zero,mul_zero]
  · intro i
    have hi' : Finsupp.equivFunOnFinite.symm (e i).val = i.val :=
      Finsupp.equivFunOnFinite.symm_apply_apply _
    rw [MvPolynomial.eval₂Hom_monomial,hi',Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    change eval₂ W.val.toRingHom (z*v) (p.coeff i.val) *
        (v ^ (∑ a, i.val a) * ∏ a, u a ^ i.val a) = _
    unfold e
    ring

/-- The exponential preserves the closed real subfield generated by
the logarithms. In particular it contains all the power products. -/
lemma g0ThueLocalPowers {I K : Type} [Fintype I] [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : I → K) (L : I → ℂ) (he : ∀ i, Complex.exp (L i) = σ (x i))
    (u : I → ℕ) :
    σ (∏ i, x i ^ u i) ∈ IntermediateField.adjoin ℝ (Set.range L) := by
  let W := IntermediateField.adjoin ℝ (Set.range L)
  have hc : IsClosed (W : Set ℂ) := W.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  rw [map_prod]
  apply prod_mem
  intro i _
  rw [map_pow,← he,Complex.exp_eq_exp_ℂ]
  exact pow_mem (NormedSpace.exp_mem (R := ℝ) hc
    (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i))) _

/-- The derivatives at zero of a polynomial times exp(hz) belong to
the coefficient field. This gives real dimension g even for g = 1. -/
lemma g0ThueRadialDerivatives (W : IntermediateField ℝ ℂ)
    (p : W[X]) (h n : ℕ) :
    let f (z : ℂ) := eval₂ W.val.toRingHom z p * Complex.exp ((h:ℂ)*z)
    ContDiff ℂ n f ∧ iteratedDeriv n f 0 ∈ W := by
  intro f
  let t (i : ℕ) (z : ℂ) := W.val (p.coeff i) * (z^i * Complex.exp ((h:ℂ)*z))
  have he : f = fun z => ∑ i ∈ Finset.range (p.natDegree+1), t i z := by
    funext z
    simp only [f,t,eval₂_eq_sum_range,Finset.sum_mul,mul_assoc]
    rfl
  have ht (i) : ContDiff ℂ n (t i) := by unfold t; fun_prop
  rw [he]
  constructor
  · exact ContDiff.sum fun i _ => ht i
  rw [iteratedDeriv_fun_sum (fun i _ => (ht i).contDiffAt)]
  apply sum_mem
  intro i _
  unfold t
  have hf : ContDiffAt ℂ n (fun z : ℂ => z^i) 0 := by fun_prop
  have hg : ContDiffAt ℂ n (fun z : ℂ => Complex.exp ((h:ℂ)*z)) 0 := by fun_prop
  rw [iteratedDeriv_const_mul _ (hf.mul hg),iteratedDeriv_fun_mul hf hg]
  apply W.mul_mem (p.coeff i).property
  apply sum_mem
  intro j _
  simp only [iteratedDeriv_pow,iteratedDeriv_cexp_const_mul,mul_zero,Complex.exp_zero,mul_one]
  exact W.mul_mem (W.mul_mem (W.natCast_mem _) (W.mul_mem (W.natCast_mem _)
    (pow_mem W.zero_mem _))) (pow_mem (W.natCast_mem _) _)

/-- Use a single basis for the real coordinates of all jets. -/
lemma g0ThueRealCoordinates (W : IntermediateField ℝ ℂ) {g : ℕ}
    (hg : finrank ℝ W = g) :
    ∃ a : Fin g → ℂ, ∀ z ∈ W, ∃ b : Fin g → ℝ, z = ∑ i, (b i:ℂ)*a i := by
  subst g
  let b := finBasis ℝ W
  refine ⟨fun i => W.val (b i),fun z hz => ⟨b.repr ⟨z,hz⟩,?_⟩⟩
  have he := congrArg W.val.toLinearMap (b.sum_repr ⟨z,hz⟩)
  rw [map_sum] at he
  simp only [map_smul,Complex.real_smul] at he
  exact he.symm

/-- Expansion in the free coordinates of the samples, with jets
explicitly in the real subfield. The identity holds for every radius. -/
lemma g0ThueRadialExpansion (W : IntermediateField ℝ ℂ)
    {J X' : Type} [Fintype J] {S : ℕ} [Fintype {j : J → ℕ // ∑ i, j i < S}]
    (θ : J → W) (Z L : X' → ℂ) (u : X' → J → ℂ)
    (hz : ∀ x, Z x = L x - ∑ j, W.val (θ j) * u x j)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    (c : W) (s h : ℕ) (β : J → ℕ) (hs : s + ∑ j, β j < S) :
    ∃ ψ : {j : J → ℕ // ∑ i, j i < S} → ℂ → ℂ,
      (∀ j (n : ℕ), ContDiff ℂ n (ψ j) ∧ iteratedDeriv n (ψ j) 0 ∈ W) ∧
      ∀ x v, (∑ j, (∏ i, u x i ^ j.val i) * (v^(∑ i, j.val i) * ψ j (L x*v))) =
        W.val c * (v * Z x)^s * (∏ j, eval (v*u x j) (F (β j))) *
          Complex.exp ((h:ℂ)*(L x*v)) := by
  obtain ⟨p,hp,he⟩ := g0ThueRadialPolynomial W θ F h0 hf c s β
  let q (j : {j : J → ℕ // ∑ i, j i < S}) := p.coeff (Finsupp.equivFunOnFinite.symm j.val)
  refine ⟨fun j z => eval₂ W.val.toRingHom z (q j) * Complex.exp ((h:ℂ)*z),
    fun j n => g0ThueRadialDerivatives W (q j) h n,?_⟩
  intro x v
  have hu : L x*v - (∑ j, W.val (θ j) * (v*u x j)) = v*Z x := by
    rw [hz,mul_sub,Finset.mul_sum,mul_comm v (L x)]
    simp only [mul_left_comm v (W.val _)]
  have he' := he (L x*v) (fun j => v*u x j)
  rw [hu,g0ThueRadialSum W p (hp.trans_lt hs)] at he'
  rw [← he',Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [q,mul_assoc]

/-- The multiindices of total degree below S form a finite set. -/
lemma g0ThueMultiFinite (J : Type) [Fintype J] (S : ℕ) :
    Finite {j : J → ℕ // ∑ i, j i < S} := by
  let e (j : {j : J → ℕ // ∑ i, j i < S}) (i : J) : Fin S :=
    ⟨j.val i,(Finset.single_le_sum (f := j.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt j.property⟩
  exact Finite.of_injective e fun i j h =>
    Subtype.ext (funext fun a => congrArg Fin.val (congrFun h a))

/-- Adding the unused degree as a coordinate makes all d coordinates
symmetric. Count the possible orders in the extra variable. -/
lemma g0ThueMultiCount (J : Type) [Fintype J] {S : ℕ} (hS : 0 < S)
    [Fintype {j : J → ℕ // ∑ i, j i < S}]
    [Fintype {j : Option J → ℕ // ∑ i, j i < S}] :
    (Fintype.card J+1) * Fintype.card {j : Option J → ℕ // ∑ i, j i < S} =
      (S + Fintype.card J) * Fintype.card {j : J → ℕ // ∑ i, j i < S} := by
  let B := {j : J → ℕ // ∑ i, j i < S}
  let A := {j : Option J → ℕ // ∑ i, j i < S}
  let T (j : B) := S - ∑ i, j.val i
  let e : (Σ j : B, Fin (T j)) ≃ A :=
    { toFun := fun x => ⟨fun i => match i with
        | none => x.2.val
        | some j => x.1.val j,by
          rw [Fintype.sum_option]
          exact Nat.add_lt_of_lt_sub x.2.isLt⟩
      invFun := fun x => by
        have hx := x.property
        rw [Fintype.sum_option] at hx
        exact ⟨⟨fun i => x.val (some i),by dsimp; omega⟩,
          ⟨x.val none,Nat.lt_sub_of_add_lt hx⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (funext fun i => by cases i <;> rfl) }
  have hc : Fintype.card A = ∑ j : B, T j := by
    rw [← Fintype.card_congr e,Fintype.card_sigma]
    simp only [Fintype.card_fin]
  let f (j : B) : Option J → ℕ := fun i => match i with
    | none => T j - 1
    | some a => j.val a
  have hf (j : B) : ∑ i, f j i = S-1 := by
    rw [Fintype.sum_option]
    simp only [f,T]
    have := j.property
    omega
  have hperm (a : Option J) : ∑ j : B, f j a = ∑ j : B, f j none := by
    let τ := Equiv.swap a none
    have hτ (j : B) : ∑ i, f j (τ (some i)) < S := by
      have h := (Equiv.sum_comp τ (f j)).trans (hf j)
      rw [Fintype.sum_option] at h
      omega
    let d (j : B) : B := ⟨fun i => f j (τ (some i)),hτ j⟩
    have hd (j : B) (i) : f (d j) i = f j (τ i) := by
      cases i with
      | some i => rfl
      | none =>
        have h := (Equiv.sum_comp τ (f j)).trans (hf j)
        rw [Fintype.sum_option] at h
        have h' := hf (d j)
        rw [Fintype.sum_option] at h'
        change f (d j) none + (∑ i, f j (τ (some i))) = S-1 at h'
        omega
    have hdd (j : B) : d (d j) = j := by
      apply Subtype.ext
      funext i
      change f (d (d j)) (some i) = _
      rw [hd j (τ (some i))]
      unfold τ
      rw [Equiv.swap_apply_self]
    exact Fintype.sum_equiv (⟨d,d,hdd,hdd⟩ : B ≃ B) _ _ fun j => by
      change f j a = f (d j) none
      rw [hd j none]
      unfold τ
      rw [Equiv.swap_apply_right]
  have hs : (Fintype.card J+1) * (∑ j : B, f j none) = Fintype.card B * (S-1) := by
    calc
      _ = ∑ i : Option J, ∑ j : B, f j i := by
        simp_rw [hperm]
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_option,smul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp [hf]
  have hT (j : B) : T j = f j none + 1 := by
    simp only [f,T]
    have := j.property
    omega
  change (Fintype.card J+1) * Fintype.card A = (S+Fintype.card J)*Fintype.card B
  rw [hc]
  simp_rw [hT]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    mul_add,hs]
  obtain _ | S := S
  · omega
  · rw [Nat.succ_sub_one]
    ring

/-- Select one nonzero vector for all the exponential sums on the
sample domain. The radial identity supplies both the analytic bound
and its specialization at one. -/
lemma g0ThueRadialUniform (W : IntermediateField ℝ ℂ)
    {g : ℕ} (hg : finrank ℝ W = g)
    {J A X' : Type} [Fintype J] [Fintype A] {S : ℕ}
    [Fintype {j : J → ℕ // ∑ i, j i < S}]
    (θ : J → W) (Z L : X' → ℂ) (u : X' → J → ℂ)
    (hz : ∀ x, Z x = L x - ∑ j, W.val (θ j) * u x j)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    (c : A → W) (s h : A → ℕ) (β : A → J → ℕ) (hs : ∀ i, s i + ∑ j, β i j < S)
    (C : A → ℝ) (hi : 0 < Fintype.card A) (hb : ∀ i, 0 ≤ C i)
    (hm : ∀ i x, ∀ v : ℂ, ‖v‖ ≤ Real.exp 1 →
      ‖W.val (c i) * (v * Z x)^s i * (∏ j, eval (v*u x j) (F (β i j))) *
        Complex.exp ((h i:ℂ)*(L x*v))‖ ≤ C i)
    {P U V t : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : ∑ i, C i ≤ Real.exp U)
    (hθ : 2 ≤ t) (ht : P + 2*Real.log t + Real.log 9 ≤ t - (U+V))
    (hd : g * (Fintype.card {j : J → ℕ // ∑ i, j i < S}:ℝ) * t^2 ≤ Fintype.card A * P) :
    ∃ p : A → ℤ, (∃ i, p i ≠ 0) ∧ (∀ i, |(p i:ℝ)| ≤ Real.exp P) ∧
      ∀ x, ‖∑ i, (p i:ℂ) * (W.val (c i) * (Z x)^s i * (∏ j, eval (u x j) (F (β i j))) *
        Complex.exp ((h i:ℂ)*L x))‖ ≤ Real.exp (-V) := by
  choose ψ hψ he using fun i =>
    g0ThueRadialExpansion W θ Z L u hz F h0 hf (c i) (s i) (h i) (β i) (hs i)
  obtain ⟨a,ha⟩ := g0ThueRealCoordinates W hg
  let B (j : {j : J → ℕ // ∑ i, j i < S}) (x) := ∏ l, u x l ^ j.val l
  let d (j : {j : J → ℕ // ∑ i, j i < S}) := ∑ l, j.val l
  obtain ⟨p,hne,hp,hu⟩ := g0ThueAuxiliaryUniform a L B d ψ
    (fun i j n => (hψ i j n).1) (fun i j n => ha _ (hψ i j n).2) C hi hb
    (fun i x v hv => by
      unfold B d
      rw [he]
      exact hm i x v (by simpa [Metric.mem_closedBall] using hv))
    hP hU hV hB hθ ht hd
  refine ⟨p,hne,hp,fun x => ?_⟩
  apply le_trans _ (hu x)
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simpa only [B,one_pow,one_mul,mul_one] using (he i x 1).symm

/-- A divided power satisfies the same estimate as a Feldman factor. -/
lemma g0ThueDividedPower (j : ℕ) (x : ℂ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(j.factorial:ℂ)⁻¹ * x^j‖ ≤ (Real.exp 1 * (1+R/j))^j := by
  have hR := (norm_nonneg _).trans hx
  rcases j.eq_zero_or_pos with h|h
  · simp [h]
  rw [norm_mul,norm_inv,Complex.norm_natCast,norm_pow,← div_eq_inv_mul]
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg j))) j) (Nat.cast_nonneg _))
  have he : R+j = j * (1+R/(j:ℝ)) := by field_simp; ring
  rw [he,mul_pow,mul_div_right_comm,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [← Real.exp_nat_mul,mul_one] using
    Real.pow_div_factorial_le_exp j (Nat.cast_nonneg _) j

/-- Bound one radial summand with the divided power in the extra
coordinate. The estimate on the linear form pays for the exponential. -/
lemma g0ThueRadialBound {J : Type} [Fintype J]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    {N S H : ℕ} (hN : 0 < N) (hS : 0 < S) (s h : ℕ) (β : J → ℕ)
    (hs : s + ∑ j, β j < S) (hh : h ≤ H)
    (ξ Z L v : ℂ) (u : J → ℂ) {M R Y : ℝ} (hξ : ‖ξ‖ ≤ M)
    (hr : 0 ≤ R) (hz : ‖Z‖ ≤ R) (hu : ∀ j, ‖u j‖ ≤ R)
    (hl : (H:ℝ)*‖L‖*Real.exp 1 ≤ Y) (hv : ‖v‖ ≤ Real.exp 1) :
    ‖((N:ℂ)^s * ξ * (s.factorial:ℂ)⁻¹) * (v*Z)^s *
      (∏ j, eval (v*u j) (F (β j))) * Complex.exp ((h:ℂ)*(L*v))‖ ≤
      (N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
        Real.exp Y := by
  let b : Option J → ℕ := fun i => match i with
    | none => s
    | some j => β j
  let x : Option J → ℂ := fun i => match i with
    | none => (s.factorial:ℂ)⁻¹ * (v*Z)^s
    | some j => eval (v*u j) (F (β j))
  have hb : ∑ i, b i ≤ S := by rw [Fintype.sum_option]; exact hs.le
  have hx (i) : ‖x i‖ ≤ (Real.exp 1 * (1+Real.exp 1*R/b i))^b i := by
    cases i with
    | none =>
      exact g0ThueDividedPower s (v*Z)
        ((norm_mul _ _).le.trans (mul_le_mul hv hz (norm_nonneg _) (Real.exp_pos _).le))
    | some j =>
      exact g0ThueFeldmanValue F h0 hf (β j) (v*u j)
        ((norm_mul _ _).le.trans (mul_le_mul hv (hu j) (norm_nonneg _) (Real.exp_pos _).le))
  have hb' := g0ThueProductCost b hS hb (by positivity : 0 ≤ Real.exp 1*R) x hx
  rw [Fintype.prod_option,Fintype.card_option,Nat.cast_add,Nat.cast_one] at hb'
  have he : ‖Complex.exp ((h:ℂ)*(L*v))‖ ≤ Real.exp Y := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    rw [Real.exp_le_exp,norm_mul,Complex.norm_natCast,norm_mul,← mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast hh : (h:ℝ) ≤ H)
      (norm_nonneg _)) hv (norm_nonneg _) (by positivity)).trans hl
  rw [mul_assoc ((N:ℂ)^s * ξ) _ ((v*Z)^s),
    mul_assoc ((N:ℂ)^s * ξ),norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
  have hM := (norm_nonneg _).trans hξ
  exact mul_le_mul (mul_le_mul (mul_le_mul
    (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (by omega : s ≤ S)) hξ
    (norm_nonneg _) (by positivity)) hb' (norm_nonneg _) (by positivity)) he
    (norm_nonneg _) (by positivity)

end ThueRadial

section ThueAuxiliaryVector

open scoped Classical
open NumberField Module

/-- Convert the dimension inequality to the cardinalities used in
the auxiliary function theorem by exact counting. -/
lemma g0ThueDimension (J : Type) [Fintype J] {S D H g : ℕ} (hS : 0 < S)
    [Fintype {j : J → ℕ // ∑ i, j i < S}]
    [Fintype {j : Option J → ℕ // ∑ i, j i < S}] {t P : ℝ}
    (hd : g * (Fintype.card J+1:ℝ) * t^2 ≤ (S+Fintype.card J:ℝ) * D * (H+1) * P) :
    let A := Fin D × {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    g * (Fintype.card {j : J → ℕ // ∑ i, j i < S}:ℝ) * t^2 ≤ Fintype.card A * P := by
  intro A
  let B := {j : J → ℕ // ∑ i, j i < S}
  let C := {j : Option J → ℕ // ∑ i, j i < S}
  have he : (Fintype.card J+1:ℝ)*Fintype.card C = (S+Fintype.card J:ℝ)*Fintype.card B :=
    by exact_mod_cast g0ThueMultiCount J hS
  have hc : Fintype.card A = D * (Fintype.card C * (H+1)) := by
    simp only [A,C,Fintype.card_prod,Fintype.card_fin]
  rw [hc]
  push_cast
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card J+1:ℝ))
  have h := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  have h' := congrArg (fun x : ℝ => x*D*(H+1)*P) he
  unfold B at *
  linarith only [h,h']

/-- A rough upper bound suffices for the number of summands when
estimating the length of the selected coefficient vector. -/
lemma g0ThueMultiSize (J : Type) [Fintype J] {S D H : ℕ} (hD : 0 < D)
    (hS : 0 < S) [Fintype {j : Option J → ℕ // ∑ i, j i < S}] :
    let A := Fin D × {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    0 < Fintype.card A ∧ Fintype.card A ≤ D * (S^(Fintype.card J+1) * (H+1)) := by
  intro A
  let C := {j : Option J → ℕ // ∑ i, j i < S}
  let e (j : C) (i : Option J) : Fin S := ⟨j.val i,
    (Finset.single_le_sum (f := j.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt j.property⟩
  have h := Fintype.card_le_of_injective e (fun i j he =>
    Subtype.ext (funext fun a => congrArg Fin.val (congrFun he a)))
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option] at h
  constructor
  · exact Fintype.card_pos_iff.mpr ⟨⟨0,hD⟩,⟨fun _ => 0,by simpa⟩,0⟩
  · simp only [A,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)

/-- The first two steps of Proposition 7.2 under the numerical
budgets. The indices include the entire basis and all divided powers,
and the same integers work on the entire sample domain. -/
lemma g0ThueAuxiliaryVector (W : IntermediateField ℝ ℂ)
    {g : ℕ} (hg : finrank ℝ W = g)
    {J X' : Type} [Fintype J] {D S H N : ℕ} (hD : 0 < D) (hS : 0 < S) (hN : 0 < N)
    [Fintype {j : Option J → ℕ // ∑ i, j i < S}]
    (θ : J → W) (Z L : X' → ℂ) (u : X' → J → ℂ)
    (hz : ∀ x, Z x = L x - ∑ j, W.val (θ j) * u x j)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    (ξ : Fin D → ℂ) (hw : ∀ i, ξ i ∈ W)
    {M R Y : ℝ} (hM : 0 ≤ M) (hξ : ∀ i, ‖ξ i‖ ≤ M)
    (hr : 0 ≤ R) (hZ : ∀ x, ‖Z x‖ ≤ R) (hu : ∀ x j, ‖u x j‖ ≤ R)
    (hl : ∀ x, (H:ℝ)*‖L x‖*Real.exp 1 ≤ Y)
    {P U V t : ℝ} (hP : 0 ≤ P) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hθ : 2 ≤ t) (ht : P + 2*Real.log t + Real.log 9 ≤ t - (U+V))
    (hd : g * (Fintype.card J+1:ℝ) * t^2 ≤ (S+Fintype.card J:ℝ) * D * (H+1) * P)
    (hB : (D:ℝ) * (S^(Fintype.card J+1) * (H+1)) *
      ((N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
        Real.exp Y) ≤ Real.exp U) :
    let A := Fin D × {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    let s (i : A) := i.2.1.val none
    let h (i : A) := i.2.2.val
    let β (i : A) (j) := i.2.1.val (some j)
    ∃ p : A → ℤ, (∃ i, p i ≠ 0) ∧ (∀ i, |(p i:ℝ)| ≤ Real.exp P) ∧
      ∀ x, ‖∑ i, (p i:ℂ) * ((N:ℂ)^s i * ξ i.1 * ((s i).factorial:ℂ)⁻¹ *
        Z x ^ s i * (∏ j, eval (u x j) (F (β i j))) * Complex.exp ((h i:ℂ)*L x))‖ ≤
        Real.exp (-V) := by
  intro A s h β
  have := g0ThueMultiFinite J S
  let _ : Fintype {j : J → ℕ // ∑ i, j i < S} := Fintype.ofFinite _
  let c (i : A) : W := (N:W)^s i * ⟨ξ i.1,hw i.1⟩ * ((s i).factorial:W)⁻¹
  have hc (i) : W.val (c i) = (N:ℂ)^s i * ξ i.1 * ((s i).factorial:ℂ)⁻¹ := by
    simp only [c,map_mul,map_pow,map_natCast,map_inv₀]
    rfl
  have hs (i : A) : s i + ∑ j, β i j < S := by
    have h := i.2.1.property
    rwa [Fintype.sum_option] at h
  let C := (N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
    Real.exp Y
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨hi,hsize⟩ := g0ThueMultiSize J (H := H) hD hS
  have hsum : (∑ _i : A, C) ≤ Real.exp U := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    apply le_trans _ hB
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hC
  have hm (i : A) (x) (v : ℂ) (hv : ‖v‖ ≤ Real.exp 1) :
      ‖W.val (c i) * (v * Z x)^s i * (∏ j, eval (v*u x j) (F (β i j))) *
        Complex.exp ((h i:ℂ)*(L x*v))‖ ≤ C := by
    rw [hc]
    exact g0ThueRadialBound F h0 hf hN hS _ _ _ (hs i) (Nat.le_of_lt_succ i.2.2.isLt)
      _ _ _ _ _ (hξ i.1) hr (hZ x) (hu x) (hl x) hv
  simpa only [hc] using g0ThueRadialUniform W hg θ Z L u hz F h0 hf c s h β hs
    (fun _ => C) hi (fun _ => hC) hm hP hU hV hsum hθ ht
    (g0ThueDimension J (H := H) hS hd)

/-- The clearing factor cannot erase a nonzero coefficient. Both
length bounds follow from the same supremum bound before clearing. -/
lemma g0ThueVectorLength {A : Type} [Fintype A] {N S : ℕ}
    (hN : 0 < N) (s : A → ℕ) (hs : ∀ i, s i ≤ S) (p : A → ℤ) (hne : ∃ i, p i ≠ 0)
    {P M P₁ P₂ B : ℝ} (hp : ∀ i, |(p i:ℝ)| ≤ Real.exp P)
    (ξ : A → ℂ) (hM : 0 ≤ M) (hξ : ∀ i, ‖ξ i‖ ≤ M)
    (hb : (Fintype.card A:ℝ) ≤ B) (h₁ : B * (Real.exp P * (N:ℝ)^S) ≤ Real.exp P₁)
    (h₂ : B * (Real.exp P * (N:ℝ)^S) * M ≤ Real.exp P₂) :
    let q (i) := (p i:ℂ)*(N:ℂ)^s i
    (∃ i, q i ≠ 0) ∧ (∑ i, ‖q i‖) ≤ Real.exp P₁ ∧
      (∑ i, ‖q i * ξ i‖) ≤ Real.exp P₂ := by
  intro q
  have h (i) : ‖q i‖ ≤ Real.exp P * (N:ℝ)^S := by
    unfold q
    rw [norm_mul,norm_pow,Complex.norm_intCast,Complex.norm_natCast]
    exact mul_le_mul (hp i) (pow_le_pow_right₀ (Nat.one_le_cast.mpr hN) (hs i))
      (by positivity) (Real.exp_pos _).le
  have hq := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hq
  have hh := hq.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  refine ⟨?_,hh.trans h₁,?_⟩
  · obtain ⟨i,hi⟩ := hne
    exact ⟨i,mul_ne_zero (by exact_mod_cast hi) (pow_ne_zero _ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0))⟩
  · apply le_trans _ ((mul_le_mul_of_nonneg_right hh hM).trans h₂)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hξ i) (norm_nonneg _))

/-- The full free-coordinate chart eliminates the last coordinate
without replacing its signed coefficient by an absolute value. -/
lemma g0ThueFreeChart {m : ℕ} (L : Fin (m+1) → ℂ)
    (b : Fin (m+1) → ℤ) (hb : b (Fin.last m) ≠ 0) :
    let W := IntermediateField.adjoin ℝ (Set.range L)
    let r := Fin.last m
    ∃ θ : Fin m → W, ∀ w : Fin (m+1) → ℤ,
      (∑ i, (w i:ℂ)*L i) - (w r:ℂ)*(∑ i, (b i:ℂ)*L i)/b r =
        ∑ j, W.val (θ j) * (↑(b r*w j.castSucc-b j.castSucc*w r):ℂ) := by
  intro W r
  let a (i) : W := ⟨L i,IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i)⟩
  refine ⟨fun i => a i.castSucc / (b r:W),fun w => ?_⟩
  have hbr : (b r:ℂ) ≠ 0 := by exact_mod_cast hb
  have he (i) : W.val (a i) = L i := rfl
  simp only [map_div₀,map_intCast,he,Int.cast_sub,Int.cast_mul]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (fun i => (b i:ℂ)*L i)]
  change _ + (w r:ℂ)*L r - (w r:ℂ)*(_ + (b r:ℂ)*L r)/b r = _
  rw [mul_add,add_div]
  have hr : (w r:ℂ)*((b r:ℂ)*L r)/b r = (w r:ℂ)*L r := by field_simp
  rw [hr,add_sub_add_right_eq_sub,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- Reading a coefficient of a polynomial identity separates orders
without any assumption that the orders are distinct. -/
lemma g0ThueSeparate {A : Type} [Fintype A] (c : A → ℂ) (n : A → ℕ)
    (h : ∀ z : ℂ, ∑ i, c i * z^n i = 0) (k : ℕ) :
    (∑ i, if n i = k then c i else 0) = 0 := by
  have he : ∑ i, C (c i) * X^n i = (0:ℂ[X]) := by
    apply Polynomial.funext
    intro z
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero] using h z
  have hc := congrArg (fun p : ℂ[X] => p.coeff k) he
  simpa only [finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,
    coeff_zero,eq_comm] using hc

/-- Evaluation at −b−1 annihilates precisely the factors of index
strictly larger than b. -/
lemma g0ThueFeldmanNode (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (b n : ℕ) : eval (-(b:ℂ)-1) (F n) ≠ 0 ↔ n ≤ b := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [hf,eval_mul,eval_mul,eval_C,eval_add,eval_X,eval_C,
      show -(b:ℂ)-1+((n:ℂ)+1) = (n:ℂ)-b by ring]
    simp only [ne_eq,mul_eq_zero,not_or,inv_eq_zero,hn,not_false_eq_true,true_and,
      sub_eq_zero,Nat.cast_inj] at ih ⊢
    rw [ih]
    omega

/-- Products of the Feldman factors are independent on distinct
multiindices. Evaluate at the node of a least nonzero total order. -/
lemma g0ThueFactorIndependent {J A : Type} [Fintype J] [Fintype A]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (β : A → J → ℕ) (c : A → ℂ)
    (hi : ∀ i j, c i ≠ 0 → c j ≠ 0 → β i = β j → i = j)
    (h : ∀ u : J → ℂ, (∑ i, c i * ∏ j, eval (u j) (F (β i j))) = 0) :
    ∀ i, c i = 0 := by
  intro a
  by_contra ha
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => c i ≠ 0)
    (fun i => ∑ j, β i j) ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  let z (j) := -(β b j:ℂ)-1
  have hbn := (Finset.mem_filter.mp hb).2
  have hd (i) (hne : i ≠ b) : c i * (∏ j, eval (z j) (F (β i j))) = 0 := by
    by_contra hi'
    have hc := left_ne_zero_of_mul hi'
    have hle (j) : β i j ≤ β b j := (g0ThueFeldmanNode F h0 hf _ _).mp
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hi') j (Finset.mem_univ _))
    apply hne
    apply hi _ _ hc hbn
    funext j
    exact le_antisymm (hle j) (le_of_not_gt fun hlt =>
      (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)).not_gt
        (Finset.sum_lt_sum (fun l _ => hle l) ⟨j,Finset.mem_univ _,hlt⟩))
  have hh := h z
  rw [Fintype.sum_eq_single b hd] at hh
  exact mul_ne_zero hbn (Finset.prod_ne_zero_iff.mpr fun j _ =>
    (g0ThueFeldmanNode F h0 hf _ _).mpr le_rfl) hh

/-- Separate the two ordinary powers first. For each fixed pair
only distinct free multiindices remain in the Feldman test. -/
lemma g0ThueMixedIndependent {J A : Type} [Fintype J] [Fintype A]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (β : A → J → ℕ) (s h : A → ℕ)
    (hi : ∀ i j, s i = s j → h i = h j → β i = β j → i = j)
    (c : A → ℂ) (hz : ∀ (z y : ℂ) (u : J → ℂ),
      (∑ i, c i * ((s i).factorial:ℂ)⁻¹ * z^s i * (∏ j, eval (u j) (F (β i j))) *
        y^h i) = 0) : ∀ i, c i = 0 := by
  intro a
  let d (i : A) := if s i = s a then
    (if h i = h a then c i * ((s i).factorial:ℂ)⁻¹ else 0) else 0
  have hdi (i : A) (hd : d i ≠ 0) : s i = s a ∧ h i = h a := by
    unfold d at hd
    split at hd
    · split at hd <;> simp_all only [ne_eq,not_true_eq_false, and_self]
    · exact (hd rfl).elim
  have hd (i j : A) (hi' : d i ≠ 0) (hj' : d j ≠ 0) :=
    hi i j ((hdi _ hi').1.trans (hdi _ hj').1.symm) ((hdi _ hi').2.trans (hdi _ hj').2.symm)
  have hu (u : J → ℂ) : (∑ i, d i * ∏ j, eval (u j) (F (β i j))) = 0 := by
    let Y (i) := ∏ j, eval (u j) (F (β i j))
    let C (i) := if h i = h a then c i * ((s i).factorial:ℂ)⁻¹ * Y i else 0
    have hs (z : ℂ) : (∑ i, C i * z^s i) = 0 := by
      have he := g0ThueSeparate (fun i => c i * ((s i).factorial:ℂ)⁻¹ * z^s i * Y i)
        h (fun y => hz z y u) (h a)
      refine Eq.trans (Finset.sum_congr rfl ?_) he
      intro i _
      unfold C
      split <;> ring
    have he := g0ThueSeparate C s hs (s a)
    simpa only [C,Y,d,ite_mul,zero_mul] using he
  have he := g0ThueFactorIndependent F h0 hf β d hd hu a
  have hf' : ((s a).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simpa [d,hf'] using he

/-- Regroup the integer vector by its basis index. At least one
coefficient survives in the embedded field. -/
lemma g0ThueMixedNonzero {J A B : Type} [Fintype J] [Fintype A] [Fintype B]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (β : A → J → ℕ) (s h : A → ℕ)
    (hi : ∀ i j, s i = s j → h i = h j → β i = β j → i = j)
    (ξ : B → ℂ) (hli : LinearIndependent ℚ ξ)
    (q : B × A → ℤ) (hne : ∃ i, q i ≠ 0) :
    ∃ (z y : ℂ) (u : J → ℂ), (∑ i : B × A, (q i:ℂ) * ξ i.1 *
      ((s i.2).factorial:ℂ)⁻¹ * z^s i.2 * (∏ j, eval (u j) (F (β i.2 j))) *
      y^h i.2) ≠ 0 := by
  by_contra! hz
  let c (a) := ∑ b, (q (b,a):ℂ) * ξ b
  obtain ⟨⟨b,a⟩,hb⟩ := hne
  have hc : c a = 0 := by
    apply g0ThueMixedIndependent F h0 hf β s h hi c _ a
    intro z y u
    have he := hz z y u
    rw [Fintype.sum_prod_type,Finset.sum_comm] at he
    simpa only [c,Finset.sum_mul] using he
  have hq : ∑ b, (q (b,a):ℚ) • ξ b = 0 := by
    simpa only [Rat.smul_def,Rat.cast_intCast] using hc
  exact hb (by exact_mod_cast Fintype.linearIndependent_iff.mp hli _ hq b)

/-- Lift one translated-factor coordinate to a polynomial over ℂ. -/
lemma g0ThueAdditiveFactor {J : Type} (j : J)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ n : ℕ, F (n+1) = C (((n:ℂ)+1)⁻¹) * (X + C ((n:ℂ)+1)) * F n)
    (n : ℕ) :
    ∃ p : MvPolynomial J ℂ, p.totalDegree ≤ n ∧
      ∀ u : J → ℂ, MvPolynomial.eval u p = eval (u j) (F n) := by
  induction n with
  | zero => exact ⟨1,by simp,by simp [h0]⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih
    let d := (n:ℂ)+1
    refine ⟨MvPolynomial.C d⁻¹ * (MvPolynomial.X j + MvPolynomial.C d) * p,?_,?_⟩
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [add_comm n]
      apply Nat.add_le_add _ hp
      apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C,zero_add]
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    · intro u
      rw [hf]
      simp only [d,map_mul,map_add,MvPolynomial.eval_C,MvPolynomial.eval_X,he,
        eval_mul,eval_add,eval_C,eval_X]

/-- Realize the weighted sum as a polynomial in Y over the additive
coordinates, with both degree bounds on the actual polynomial. -/
lemma g0ThueMixedPolynomial {J A : Type} [Fintype J] [Fintype A]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    {S H : ℕ} (hS : 0 < S) (c : A → ℂ) (s h : A → ℕ) (β : A → J → ℕ)
    (hs : ∀ i, s i + ∑ j, β i j < S) (hh : ∀ i, h i ≤ H) :
    ∃ Q : Polynomial (MvPolynomial (Option J) ℂ), Q.natDegree ≤ H ∧
      (∀ n, (Q.coeff n).totalDegree < S) ∧
      ∀ (z y : ℂ) (u : J → ℂ),
        eval₂ (MvPolynomial.eval (fun i => Option.elim i z u)) y Q =
        ∑ i, c i * ((s i).factorial:ℂ)⁻¹ * z^s i *
          (∏ j, eval (u j) (F (β i j))) * y^h i := by
  choose P hp he using fun i j => g0ThueAdditiveFactor (some j) F h0 hf (β i j)
  let B (i) := MvPolynomial.C (c i * ((s i).factorial:ℂ)⁻¹) *
    (MvPolynomial.X (none : Option J))^s i * ∏ j, P i j
  have hd (i) : (B i).totalDegree ≤ S-1 := by
    apply le_trans _ (Nat.le_sub_one_of_lt (hs i))
    apply (MvPolynomial.totalDegree_mul _ _).trans
    apply Nat.add_le_add
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [MvPolynomial.totalDegree_C,zero_add]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => hp i j)
  refine ⟨∑ i, C (B i)*X^h i,?_,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact hh i)
  · intro n
    rw [finsetSum_coeff]
    apply lt_of_le_of_lt _ (Nat.sub_one_lt hS.ne')
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    rw [coeff_C_mul,coeff_X_pow]
    split
    · rw [mul_one]; exact hd i
    · simp
  · intro z y u
    rw [eval₂_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    simp only [B,map_mul,map_pow,map_prod,MvPolynomial.eval_X,MvPolynomial.eval_C,he]
    rfl

/-- Multiplicity along (z, u, Y exp z) is exactly the monomial-test
condition. Differentiate the finite sum term by term. -/
lemma g0ThueMixedDerivative {J A : Type} [Fintype J] [Fintype A]
    (F : ℕ → ℂ[X]) (c : A → ℂ) (s h : A → ℕ) (β : A → J → ℕ)
    (Q : Polynomial (MvPolynomial (Option J) ℂ))
    (he : ∀ (z y : ℂ) (u : J → ℂ),
      eval₂ (MvPolynomial.eval (fun i => Option.elim i z u)) y Q =
        ∑ i, c i * ((s i).factorial:ℂ)⁻¹ * z^s i *
          (∏ j, eval (u j) (F (β i j))) * y^h i)
    (u : J → ℂ) (y : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => eval₂ (MvPolynomial.eval (fun i => Option.elim i z u))
      (y * Complex.exp z) Q) 0 =
      ∑ i, c i * (∏ j, eval (u j) (F (β i j))) * y^h i *
        ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ)) := by
  let d (i) := c i * (∏ j, eval (u j) (F (β i j))) * y^h i
  let f (i) (z : ℂ) := ((s i).factorial:ℂ)⁻¹ * (z^s i * Complex.exp ((h i:ℂ)*z))
  have hf (i) : ContDiffAt ℂ n (f i) 0 := by unfold f; fun_prop
  have hfun : (fun z => eval₂ (MvPolynomial.eval (fun i => Option.elim i z u))
      (y * Complex.exp z) Q) = fun z => ∑ i, d i * f i z := by
    funext z
    rw [he]
    apply Finset.sum_congr rfl
    intro i _
    unfold d f
    rw [mul_pow,Complex.exp_nat_mul]
    ring
  rw [hfun,iteratedDeriv_fun_sum (f := fun i z => d i * f i z)
    (fun i _ => contDiffAt_const.mul (hf i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul _ (hf i)]
  exact congrArg (d i * ·) (g0ThueExpDerivative (s i) n (h i))

/-- Holding the free coordinates fixed turns the formal derivative
in the divided-power coordinate into the ordinary complex derivative. -/
lemma g0ThuePartial {J : Type} (p : MvPolynomial (Option J) ℂ)
    (u : J → ℂ) (z : ℂ) :
    HasDerivAt (fun t => MvPolynomial.eval (fun i => Option.elim i t u) p)
      (MvPolynomial.eval (fun i => Option.elim i z u) (MvPolynomial.pderiv none p)) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C,MvPolynomial.pderiv_C,map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    cases i with
    | none =>
      simp only [map_add,map_mul,MvPolynomial.eval_X,MvPolynomial.pderiv_X_self,map_one,
        Option.elim_none]
      simpa only [add_comm,mul_comm,id_eq] using hp.fun_mul (hasDerivAt_id' z)
    | some i =>
      simp only [map_add,map_mul,MvPolynomial.eval_X,
        MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i),map_zero,Option.elim_some]
      simpa only [add_comm,mul_comm] using hp.fun_mul (hasDerivAt_const z (u i))

/-- On the exponential path the coefficient of Yⁱ differentiates by
∂₀ + i. Iteration is the multiplicity operator ∂₀ + Y∂ᵧ. -/
lemma g0ThueMixedOperator {J : Type} (u : J → ℂ) (y : ℂ) :
    let D (Q : Polynomial (MvPolynomial (Option J) ℂ)) :=
      ∑ i ∈ Finset.range (Q.natDegree+1),
        C (MvPolynomial.pderiv none (Q.coeff i) + i * Q.coeff i) * X^i
    let f (Q : Polynomial (MvPolynomial (Option J) ℂ)) (z : ℂ) :=
      eval₂ (MvPolynomial.eval (fun i => Option.elim i z u)) (y * Complex.exp z) Q
    ∀ Q n, iteratedDeriv n (f Q) = f (D^[n] Q) := by
  intro D f
  have hd (Q) : deriv (f Q) = f (D Q) := by
    funext z
    apply HasDerivAt.deriv
    unfold f D
    simp only [eval₂_eq_sum_range (p := Q),eval₂_finsetSum,eval₂_mul,eval₂_pow,eval₂_C,
      eval₂_X]
    simp only [map_add,map_mul,map_natCast]
    apply HasDerivAt.fun_sum
    intro i _
    have hy : HasDerivAt (fun t : ℂ => y * Complex.exp t) (y * Complex.exp z) z := by
      simpa using (Complex.hasDerivAt_exp z).const_mul y
    have hi : HasDerivAt (fun t : ℂ => (y * Complex.exp t)^i)
        ((i:ℂ)*(y*Complex.exp z)^i) z := by
      cases i with
      | zero => simp; exact hasDerivAt_const _ _
      | succ i =>
        convert hy.pow (i+1) using 1
        simp only [Nat.add_sub_cancel,pow_succ,mul_assoc]
    convert (g0ThuePartial (Q.coeff i) u z).fun_mul hi using 1
    ring
  intro Q n
  induction n generalizing Q with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ',hd,ih,Function.iterate_succ_apply]

/-- Package the simultaneous identities as a nonzero polynomial
vanishing with multiplicity on every sample. Both the exponential
path and the iterated formal operator give the same vanishing. -/
lemma g0ThueMixedWitness {J X' : Type} [Fintype J] {D S H T : ℕ}
    [Fintype {j : Option J → ℕ // ∑ i, j i < S}]
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hS : 0 < S) (ξ : Fin D → ℂ) (hli : LinearIndependent ℚ ξ)
    (u : X' → J → ℂ) (y : X' → ℂ) :
    let A := Fin D × {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    let s (i : A) := i.2.1.val none
    let h (i : A) := i.2.2.val
    let β (i : A) (j) := i.2.1.val (some j)
    ∀ q : A → ℤ, (∃ i, q i ≠ 0) →
    (∀ a, ∀ n : ℕ, n ≤ T → (∑ i, (q i:ℂ) * ξ i.1 *
      (∏ j, eval (u a j) (F (β i j))) * y a ^ h i *
      ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ))) = 0) →
    ∃ Q : Polynomial (MvPolynomial (Option J) ℂ), Q ≠ 0 ∧ Q.natDegree ≤ H ∧
      (∀ n, (Q.coeff n).totalDegree < S) ∧
      ∀ a, ∀ n : ℕ, n ≤ T →
        iteratedDeriv n (fun z => eval₂ (MvPolynomial.eval (fun i => Option.elim i z (u a)))
          (y a * Complex.exp z) Q) 0 = 0 ∧
        let Δ (P : Polynomial (MvPolynomial (Option J) ℂ)) :=
          ∑ i ∈ Finset.range (P.natDegree+1),
            C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
        eval₂ (MvPolynomial.eval (fun i => Option.elim i 0 (u a))) (y a) (Δ^[n] Q) = 0 := by
  intro A s h β q hn hz
  let c (i : A) := (q i:ℂ)*ξ i.1
  have hs (i : A) : s i + ∑ j, β i j < S := by
    have hi := i.2.1.property
    rwa [Fintype.sum_option] at hi
  obtain ⟨Q,hQ,hdeg,he⟩ := g0ThueMixedPolynomial F h0 hf hS c s h β hs
    (fun i => Nat.le_of_lt_succ i.2.2.isLt)
  refine ⟨Q,?_,hQ,hdeg,?_⟩
  · let B := {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    have hi (i j : B) (h₁ : i.1.val none = j.1.val none) (h₂ : i.2.val = j.2.val)
        (h₃ : (fun a => i.1.val (some a)) = fun a => j.1.val (some a)) : i = j := by
      apply Prod.ext _ (Fin.ext h₂)
      apply Subtype.ext
      funext a
      cases a with
      | none => exact h₁
      | some a => exact congrFun h₃ a
    obtain ⟨z,Y,U,hne⟩ := g0ThueMixedNonzero F h0 hf (fun i : B => fun j => i.1.val (some j))
      (fun i => i.1.val none) (fun i => i.2.val) hi ξ hli q hn
    intro hzero
    apply hne
    exact (he z Y U).symm.trans (by rw [hzero,eval₂_zero])
  · intro a n hnt
    have hvan := (g0ThueMixedDerivative F c s h β Q he (u a) (y a) n).trans (hz a n hnt)
    refine ⟨hvan,?_⟩
    have hd := congrFun (g0ThueMixedOperator (u a) (y a) Q n) 0
    simp only [Complex.exp_zero,mul_one] at hd
    exact hd.symm.trans hvan

/-- Simultaneous version of the grid test. Take the product of the
lattice sample set with the whole Cauchy disk before selecting integers.
All the remaining inequalities are scalar budgets. -/
lemma g0ThueSimultaneous {I K J X' : Type} [Fintype I] [Fintype J]
    [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (hg : finrank ℝ (IntermediateField.adjoin ℝ (Set.range ℓ)) =
      (InfinitePlace.mk σ.toRingHom).mult)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ a, ‖σ (ξ a)‖ ≤ M)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {m k H S : ℕ} (hm : 0 < m) (hk : 0 < k) (hS : 0 < S)
    [Fintype {j : Option J → ℕ // ∑ i, j i < S}]
    (w : X' → I → ℤ) (L : I → ℕ) (hw : ∀ a i, (w a i).natAbs ≤ L i)
    (u : X' → J → ℤ) (θ : J → IntermediateField.adjoin ℝ (Set.range ℓ))
    {P P₁ P₂ U V V₁ U₂ U₄ t T R Y : ℝ} :
    let D := finrank ℚ K
    let g := (InfinitePlace.mk σ.toRingHom).mult
    let Λ := ∑ i, (b i:ℂ)*ℓ i
    let y (a) := (∑ i, (w a i:ℂ)*ℓ i) - (w a r:ℂ)*Λ/b r
    let N := (Finset.Icc 1 m).lcm id
    let B := (D:ℝ) * (S^(Fintype.card J+1) * (H+1))
    let A := Fin D × {j : Option J → ℕ // ∑ i, j i < S} × Fin (H+1)
    let s (i : A) := i.2.1.val none
    let h (i : A) := i.2.2.val
    let β (i : A) (j) := i.2.1.val (some j)
    (∀ a, y a = ∑ j, (θ j:ℂ) * (u a j:ℂ)) →
    0 < T → (↑(m*k):ℝ)/T ≤ R → (∀ a j, |(u a j:ℝ)| ≤ R) →
    (∀ a, H * ((↑(m*k):ℝ)/T + ‖y a‖) * Real.exp 1 ≤ Y) →
    0 ≤ P → 0 ≤ U → 0 ≤ V → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U+V) →
    g * (Fintype.card J+1:ℝ) * t^2 ≤ (S+Fintype.card J:ℝ) * D * (H+1) * P →
    B * ((N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
      Real.exp Y) ≤ Real.exp U →
    B * (Real.exp P * (N:ℝ)^S) ≤ Real.exp P₁ →
    B * (Real.exp P * (N:ℝ)^S) * M ≤ Real.exp P₂ →
    0 ≤ P₁+U₂ →
    (Real.exp 1 * (1+Fintype.card J*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) ≤ Real.exp U₂ →
    ((D:ℝ)-g)*(P₁+U₂) + (∑ i, (↑(D+H*L i):ℝ)*(l i*D)) ≤ g*U₄ →
    H * (L r:ℝ) * Real.exp (-V₁) ≤ 1 →
    Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k) +
      Real.exp (P₂+U₂) * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U₄) →
    ‖Λ‖ ≤ Real.exp (-V₁) →
    (∃ q : A → ℤ, (∃ i, q i ≠ 0) ∧ (∑ i, |(q i:ℝ)|) ≤ Real.exp P₁ ∧
      (∑ i, ‖(q i:ℂ) * σ (ξ i.1)‖) ≤ Real.exp P₂ ∧
      ∀ a, ∀ n : ℕ, n ≤ m*k → (∑ i, (q i:ℂ) * σ (ξ i.1) *
        (∏ j, eval (u a j:ℂ) (F (β i j))) * (∏ j, σ (x j) ^ w a j) ^ h i *
          ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ))) = 0) ∧
    ∃ Q : Polynomial (MvPolynomial (Option J) ℂ), Q ≠ 0 ∧ Q.natDegree ≤ H ∧
      (∀ n, (Q.coeff n).totalDegree < S) ∧
      ∀ a, ∀ n : ℕ, n ≤ m*k →
        let f (i : Option J) := Option.elim i (0:ℂ) (fun j => (u a j:ℂ))
        let Δ (P : Polynomial (MvPolynomial (Option J) ℂ)) :=
          ∑ i ∈ Finset.range (P.natDegree+1),
            C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
        eval₂ (MvPolynomial.eval f) (∏ j, σ (x j) ^ w a j) (Δ^[n] Q) = 0 := by
  intro D g Λ y N B A s h β hy hT hR hu hY hP hU hV hθ ht' hdim hB h₁ h₂
    hpos hcost hv hsmall herr hΛ
  let W := IntermediateField.adjoin ℝ (Set.range ℓ)
  let X₀ := X' × {z : ℂ // ‖z‖ ≤ (↑(m*k):ℝ)/T}
  let Z (a : X₀) := a.2.val
  let G (a : X₀) := Z a + y a.1
  let U' (a : X₀) (j) := (u a.1 j:ℂ)
  have hz (a) : Z a = G a - ∑ j, W.val (θ j) * U' a j := by
    unfold G
    rw [hy]
    exact (add_sub_cancel_right _ _).symm
  have hn : 0 < N := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi =>
    Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  have hN (i : ℕ) (hi : 0 < i) (hil : i ≤ m) : i ∣ N :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hi,hil⟩)
  have hD : 0 < D := finrank_pos
  have hW (a) : σ (ξ a) ∈ W := by
    rw [hξ]
    exact g0ThueLocalPowers σ x ℓ he _
  have hr : 0 ≤ R := le_trans (by positivity) hR
  have hG (a) : (H:ℝ)*‖G a‖*Real.exp 1 ≤ Y := by
    apply le_trans _ (hY a.1)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add a.2.property le_rfl)) (Nat.cast_nonneg _))
      (Real.exp_pos _).le
  obtain ⟨p,hne,hp,hs⟩ := g0ThueAuxiliaryVector W hg hD hS hn θ Z G U' hz F h0 hf
    (fun a => σ (ξ a)) hW hM hnorm hr (fun a => a.2.property.trans hR)
    (fun a j => by unfold U'; rw [Complex.norm_intCast]; exact hu _ _) hG
    hP hU hV hθ ht' hdim hB
  have hβ (i : A) : s i + ∑ j, β i j < S := by
    have h := i.2.1.property
    rwa [Fintype.sum_option] at h
  have hsize : (Fintype.card A:ℝ) ≤ B := by
    unfold B
    exact_mod_cast (g0ThueMultiSize J (H := H) hD hS).2
  obtain ⟨hq,hp₁,hp₂⟩ := g0ThueVectorLength hn s
    (fun i => (Nat.le_add_right _ _).trans (hβ i).le) p hne hp
    (fun i => σ (ξ i.1)) hM (fun i => hnorm _) hsize h₁ h₂
  let q (i : A) := p i * (N:ℤ)^s i
  have hq' (i) : (q i:ℂ) = (p i:ℂ) * (N:ℂ)^s i := by simp [q]
  have hne' : ∃ i, q i ≠ 0 := by
    obtain ⟨i,hi⟩ := hq
    exact ⟨i,fun h => hi ((hq' i).symm.trans (by rw [h,Int.cast_zero]))⟩
  have hvan : ∀ a, ∀ n : ℕ, n ≤ m*k → (∑ i, (q i:ℂ) * σ (ξ i.1) *
        (∏ j, eval (u a j:ℂ) (F (β i j))) * (∏ j, σ (x j) ^ w a j) ^ h i *
          ((h i:ℂ)^(n-s i) * (n.choose (s i):ℂ))) = 0 := by
    intro a
    let V₀ := -Real.log (Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k))
    have he' : Real.exp (-V₀) = Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k) := by
      unfold V₀
      rw [neg_neg,Real.exp_log (by positivity)]
    simp only [hq']
    apply g0ThueGridVanish (H := H) (V := V₀) σ x l hl hl' ℓ he r b hb ξ v hd hξ F h0 hf hdeg ht hm hk
      hN hS Prod.fst s h β hβ (fun i => Nat.le_of_lt_succ i.2.2.isLt) p (w a) L
      (hw a) (u a) hr (hu a) hT (Real.exp_pos (-V)).le
      (by rw [he',mul_comm]) hpos hcost hv hsmall (by rw [he']; exact herr) hΛ hp₁ hp₂
    intro z hz'
    have hh := hs (a,⟨z,hz'⟩)
    refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) hh
    intro i _
    change _ = (p i:ℂ) * ((N:ℂ)^s i * σ (ξ i.1) * ((s i).factorial:ℂ)⁻¹ * z^s i *
      (∏ j, eval (u a j:ℂ) (F (β i j))) * Complex.exp ((h i:ℂ)*(z+y a)))
    rw [mul_add,Complex.exp_add]
    ring
  have hli : LinearIndependent ℚ (fun a => σ (ξ a)) :=
    ξ.linearIndependent.map' σ.toLinearMap (LinearMap.ker_eq_bot.mpr σ.injective)
  obtain ⟨Q,hQ,hH,hdegQ,hzero⟩ := g0ThueMixedWitness (H := H) (T := m*k) F h0 hf hS
    _ hli (fun a j => (u a j:ℂ)) (fun a => ∏ j, σ (x j) ^ w a j) q hne' hvan
  refine ⟨⟨q,hne',?_,?_,hvan⟩,Q,hQ,hH,hdegQ,fun a n hn => (hzero a n hn).2⟩
  · simpa only [← hq',Complex.norm_intCast] using hp₁
  · simpa only [hq'] using hp₂

end ThueAuxiliaryVector

open NumberField Module in
/-- Liouville excludes the entire difference box at once. Only the
weighted sum of the box widths is needed for this comparison. -/
lemma g0ThueDifferenceBox {n : ℕ} {K : Type} [Field K] [NumberField K]
    (σ : K →ₐ[ℚ] ℂ) (x : Fin n → K) (l : Fin n → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (L : Fin n → ℂ) (he : ∀ i, Complex.exp (L i) = σ (x i)) (b : Fin n → ℤ)
    (hr : ∀ a : ℚ, (∑ i, (b i:ℂ)*L i) ≠ (a:ℂ)*Complex.log (-1))
    {V : ℝ} (hs : ‖∑ i, (b i:ℂ)*L i‖ < Real.exp (-V))
    (w : Fin n → ℕ) (hv : ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (w i:ℝ) * (l i * finrank ℚ K)) ≤ V) :
    ∃ i, 2 * (w i:ℤ) < |b i| := by
  have hD : (0:ℝ) < finrank ℚ K := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have hl' (i) := (div_le_iff₀ hD).mp (hl i)
  have hpos (i) : 0 ≤ Height.logHeight₁ (x i) := by
    rw [NumberField.logHeight₁_eq]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
      (finsum_nonneg fun _ => Real.posLog_nonneg)
  have hv' : 0 ≤ V := by
    apply le_trans _ hv
    exact add_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))
      (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity)
        ((hpos i).trans (hl' i)))
  have h := g0ThueWaldWeight σ x b L he hv' hr hs
  by_contra! hn
  apply h.not_ge
  apply le_trans _ hv
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (by exact_mod_cast hn i) (hl' i) (hpos i) (by positivity)

/-- A single coordinate outside twice the width separates every pair
of points in the box, including coincident points. -/
lemma g0ThueBoxSeparation {I : Type} (b : I → ℤ) (w : I → ℕ)
    (h : ∃ i, 2 * (w i:ℤ) < |b i|)
    (s : Finset (I → ℤ)) (hs : ∀ a ∈ s, ∀ i, (a i).natAbs ≤ w i) :
    ∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j| := by
  obtain ⟨i,hi⟩ := h
  intro x hx y hy
  refine ⟨i,(abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ hi)⟩
  rw [two_mul]
  exact add_le_add (by simpa using (Int.ofNat_le.mpr (hs x hx i)))
    (by simpa using (Int.ofNat_le.mpr (hs y hy i)))

end SmaleB.Paper.Decision.HeightTools
