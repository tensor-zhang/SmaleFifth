import SmaleB.Paper.Rows

/-! §8.1. Only the logarithmic size of the product of bad factors
enters prime selection. No evaluation functional occurs in this module. -/
noncomputable section
namespace SmaleB.Paper
open Filter

namespace Term
variable {π : Profile} {a b : ℕ} (x : Term π a b)

def bad : ℕ :=
  x.U.den * x.L * (x.t / 10^12).factorial *
    (x.M.X 0 * MvPolynomial.eval x.M.X x.M.minor).natAbs

def bound (e : ℕ) := (x.s + 2) ^ e
def cost (e : ℕ) := x.t * (x.bound e : ℝ) * (1 + Real.log ((x.t : ℝ) + 2))

def Budget (e : ℕ) : Prop :=
  RowCounts.countPower b π.k ≤ e ∧ RowCounts.widthPower b π.k + 3 ≤ e ∧
  digitExp a π.k ≤ e ∧ CommonCoordinates.heightPower a b π.k ≤ e ∧
  0 < x.bad ∧ Real.log x.bad ≤ x.cost e

open MvPolynomial

/-- Bound the evaluation of a four-variable integral polynomial by its
coefficient one-norm times the maximum argument size to the total degree. -/
private theorem eval_mass {g : MvPolynomial (Fin 4) ℤ} {D : ℕ} {u : ℝ} {v : Fin 4 → ℤ}
    (hd : g.totalDegree ≤ D) (hu : 1 ≤ u) (hv : ∀ i, |(v i : ℝ)| ≤ u) :
    |(eval v g : ℝ)| ≤ CommonCoordinates.mass g * u ^ D := by
  rw [eval_eq, Int.cast_sum, CommonCoordinates.mass, Finset.sum_mul]
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e he
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ e.support, u ^ e i := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
    _ = u ^ e.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
    _ ≤ _ := pow_le_pow_right₀ hu ((le_totalDegree he).trans hd)

/-- Logarithmic cost of the integral chart value at the target. -/
private theorem chartLog {Z : ℝ} (ht : 1 ≤ (x.t : ℝ)) (hz : 1 ≤ Z)
    (hp : ((x.s : ℝ) + 2) ^ a ≤ Z) (hd : (x.M.D : ℝ) ≤ Z)
    (hb : CommonCoordinates.budget x.s a π.k ≤ Real.exp (100 * Z)) :
    let y := (x.M.X 0 * eval x.M.X x.M.minor).natAbs
    0 < y ∧ Real.log (y : ℝ) ≤ 207 * x.t * Z^2 := by
  intro y
  have hh : x.M.height ≤ (x.t : ℝ) := by
    have h₀ : 0 ≤ x.M.height := Real.log_natCast_nonneg _
    exact le_trans (show x.M.height ≤ H x.M by unfold H; linarith) (Nat.le_ceil _)
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hz
  have ht₀ : 0 ≤ (x.t : ℝ) := zero_le_one.trans ht
  have hu : 1 ≤ Real.exp (2 * x.t * Z) := Real.one_le_exp (by positivity)
  have hx (i : Fin 4) : |(x.M.X i : ℝ)| ≤ Real.exp (2 * x.t * Z) := by
    refine (x.hv.bounds.2.2.2.2.2 i).trans (Real.exp_le_exp.mpr ?_)
    change x.M.height + ((x.s : ℝ) + 2) ^ a ≤ _
    nlinarith only [hh, hp, mul_le_mul_of_nonneg_left hz ht₀, mul_le_mul_of_nonneg_right ht hZ₀]
  let R : ℝ := (x.t : ℝ) * Z ^ 2
  have htz : (x.t : ℝ) * Z ≤ R := by
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hz]) ht₀
  have hzr : Z ≤ R := (le_mul_of_one_le_left hZ₀ ht).trans htz
  have hR : 1 ≤ R := hz.trans hzr
  have hf (i : Fin 2) (j : Fin 4) :
      |(eval x.M.X (pderiv j (x.M.eqn i)) : ℝ)| ≤ Real.exp (102 * R) := by
    obtain ⟨hdeg, hmass⟩ := CommonCoordinates.partialMass x.hv x.hu π.k i j
    refine (eval_mass hdeg hu hx).trans
      ((mul_le_mul_of_nonneg_right (hmass.trans hb) (by positivity)).trans ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hD := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2 * (x.t : ℝ) * Z by positivity)
    unfold R at *
    linarith only [hD, hzr]
  have hmin : |(eval x.M.X x.M.minor : ℝ)| ≤ Real.exp (205 * R) := by
    simp only [Model.minor, map_sub, map_mul, Int.cast_sub, Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hf 0 2) (hf 1 3) (abs_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul (hf 0 3) (hf 1 2) (abs_nonneg _) (Real.exp_pos _).le)).trans ?_
    rw [← two_mul, ← Real.exp_add]
    have h2 : 2 ≤ Real.exp R := by linarith only [hR, Real.add_one_le_exp R]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h0 : x.M.X 0 ≠ 0 := by
    intro h
    have hbad := x.hv.bounds.2.2.2.2.1
    rw [h, Int.cast_zero, abs_zero] at hbad
    exact (Real.exp_pos _).not_ge hbad
  have hy : 0 < y := Int.natAbs_pos.mpr (mul_ne_zero h0 x.hv.localEquations.2.1)
  refine ⟨hy, (Real.log_le_iff_le_exp (Nat.cast_pos.mpr hy)).mpr ?_⟩
  rw [show (y : ℝ) = |((x.M.X 0 * eval x.M.X x.M.minor : ℤ) : ℝ)| by
    simp [y], Int.cast_mul, abs_mul]
  refine (mul_le_mul (hx 0) hmin (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold R at *
  linarith only [htz]

private theorem factorialLog (t : ℕ) :
    Real.log ((t / 10^12).factorial : ℝ) ≤ (t : ℝ) * Real.log ((t : ℝ) + 2) := by
  let J := t / 10^12
  have hj : J ≤ t := Nat.div_le_self _ _
  have hf := (Nat.factorial_le_pow J).trans (Nat.pow_le_pow_left (show J ≤ t + 2 by omega) J)
  have hf' : (J.factorial : ℝ) ≤ ((t : ℝ) + 2) ^ J := by exact_mod_cast hf
  have hlf := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos J)) hf'
  rw [Real.log_pow] at hlf
  exact hlf.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj)
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])))

private theorem polyBound {z : ℝ} (hz : 2 ≤ z) {r e : ℕ} (he : 2*r + 8 ≤ e) :
    256 * (z ^ r) ^ 2 ≤ z ^ e := by
  refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ z by linarith) he)
  rw [pow_add, mul_comm 2 r, pow_mul, mul_comm (256 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((by norm_num : (256 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_left₀ (by norm_num) hz 8))
    (sq_nonneg _)

private theorem combine {Z t N P logT logM logL logJ logY : ℝ}
    (hz : 1 ≤ Z) (ht : 1 ≤ t) (hp : P ≤ Z)
    (hcost : 256 * Z ^ 2 ≤ N) (hlog : 0 ≤ logT)
    (hmlog : logM ≤ P) (hllog : logL ≤ t * (P + logT))
    (hJ : logJ ≤ t * logT) (hylog : logY ≤ 207 * t * Z^2) :
    logM + logL + logJ + logY ≤ t * N * (1 + logT) := by
  have hz₂ : 1 ≤ Z^2 := one_le_pow₀ hz
  have hbudget : 2 ≤ N := by linarith only [hcost, hz₂]
  have hZ₂ : Z ≤ Z ^ 2 := by nlinarith only [hz]
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hP : P ≤ t * Z^2 :=
    (hp.trans hZ₂).trans (le_mul_of_one_le_left (sq_nonneg _) ht)
  have hmul := mul_le_mul_of_nonneg_left (hp.trans hZ₂) ht₀
  have hmul' := mul_le_mul_of_nonneg_left hcost ht₀
  have hlog' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbudget ht₀) hlog
  linarith only [hmlog, hllog, hJ, hylog, hP, hmul, hmul', hlog',
    show 0 ≤ t * Z^2 by positivity]

/-- p. 28, estimate for Nbad from (3.1), the height of the two equations,
(7.2) and log(J!) ≤ J log T. Uniform also in the choice of table. -/
theorem uniformBudget (π : Profile) (a b : ℕ) :
    ∃ e : ℕ, ∀ x : Term π a b, x.Budget e := by
  let r := max a 4 + Nat.clog 2 (π.k + 3)
  let e := max (2*r + 8) (max (RowCounts.countPower b π.k)
    (max (RowCounts.widthPower b π.k + 3)
      (max (digitExp a π.k) (CommonCoordinates.heightPower a b π.k))))
  refine ⟨e, fun x => ?_⟩
  have hcounts : RowCounts.countPower b π.k ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have hw : RowCounts.widthPower b π.k + 3 ≤ e :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hdig : digitExp a π.k ≤ e :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hcoef : CommonCoordinates.heightPower a b π.k ≤ e :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨hcounts, hw, hdig, hcoef, ?_⟩
  let Z := ((x.s : ℝ) + 2) ^ r
  have h2 : 2 ≤ (x.s : ℝ) + 2 := by simp
  have h1 : 1 ≤ (x.s : ℝ) + 2 := by linarith
  have hz : 1 ≤ Z := one_le_pow₀ h1
  have hZ : ((x.s : ℝ) + 2) ^ max a 4 ≤ Z :=
    pow_le_pow_right₀ h1 (Nat.le_add_right _ _)
  have hp := (pow_le_pow_right₀ h1 (le_max_left a 4)).trans hZ
  have hD := (TargetHeights.denseCost x.hv).2.2.2.1.trans hZ
  have ht : 1 ≤ (x.t : ℝ) := Nat.one_le_cast.mpr
    (x.ready.1.2.2.1.trans (Nat.div_le_self _ _))
  obtain ⟨_, _, _, _, _, _, _, _, hm, hmlog, _⟩ := x.hu
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hl, hllog, _⟩ := x.ready
  have hJ : 0 < (x.t / 10^12).factorial := Nat.factorial_pos _
  obtain ⟨hy, hylog⟩ := x.chartLog ht hz hp hD le_rfl
  have hm' : (0 : ℝ) < x.U.den := Nat.cast_pos.mpr hm
  have hl' : (0 : ℝ) < x.L := Nat.cast_pos.mpr hl
  have hJ' : (0 : ℝ) < (x.t / 10^12).factorial := Nat.cast_pos.mpr hJ
  have hy' := Nat.cast_pos (α := ℝ) |>.mpr hy
  refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm hl) hJ) hy, ?_⟩
  rw [bad, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_pos (mul_pos hm' hl') hJ').ne' hy'.ne',
    Real.log_mul (mul_pos hm' hl').ne' hJ'.ne', Real.log_mul hm'.ne' hl'.ne']
  have hcost : 256 * Z ^ 2 ≤ (x.bound e : ℝ) := by
    rw [bound, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact polyBound h2 (show 2*r + 8 ≤ e from le_max_left _ _)
  have hlog : 0 ≤ Real.log ((x.t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x.t])
  exact combine hz ht hp hcost hlog hmlog hllog (factorialLog x.t) hylog

end Term
end SmaleB.Paper
