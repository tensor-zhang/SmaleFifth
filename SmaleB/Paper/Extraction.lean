import SmaleB.Paper.Geometry
import SmaleB.Paper.Grid

/-!
# §8.2, after (8.6). Local integrality of the extraction functional.

Work in the subring of rational numbers integral at the chosen prime and
the subring of series whose coefficients through order j lie in it. There
is no bound on the absolute size of an extraction denominator.
-/

noncomputable section
namespace SmaleB.Paper
namespace Extraction
open MvPowerSeries

abbrev Series := MvPowerSeries (Fin 2) ℚ

variable {ℓ j : ℕ} (hp : ℓ.Prime)

/-- The subring of rationals whose reduced denominators avoid ℓ. -/
def localRing (hp : ℓ.Prime) : Subring ℚ where
  carrier := {q | ¬ ℓ ∣ q.den}
  one_mem' := by simpa using hp.not_dvd_one
  zero_mem' := by simpa using hp.not_dvd_one
  add_mem' {x y} hx hy h :=
    (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' {x y} hx hy h :=
    (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy
  neg_mem' {x} hx := by simpa using hx

theorem invInt {z : ℤ} (hz : ¬ℓ ∣ z.natAbs) : (z : ℚ)⁻¹ ∈ localRing hp := by
  change ¬ℓ ∣ _
  rw [Rat.den_inv, Rat.num_intCast]
  split
  · exact hp.not_dvd_one
  · exact hz

theorem ofScale {m : ℕ} (hm : ¬ℓ ∣ m) {q : ℚ} {w : ℤ}
    (h : (m : ℚ) * q = w) : q ∈ localRing hp := by
  have hm₀ : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by
    intro he
    exact hm (he.symm ▸ dvd_zero _))
  have hinv : (m : ℚ)⁻¹ ∈ localRing hp := by
    simpa using invInt hp (z := m) (by simpa using hm)
  rw [← inv_mul_cancel_left₀ hm₀ q, h]
  exact (localRing hp).mul_mem hinv (intCast_mem _ _)

/-- Local coefficients through a fixed degree. Higher degrees are unrestricted. -/
def jets (hp : ℓ.Prime) (j : ℕ) : Subring Series where
  carrier := {F | ∀ n : Fin 2 →₀ ℕ, n.degree ≤ j → coeff n F ∈ localRing hp}
  one_mem' := by
    intro n _
    rw [coeff_one]
    split
    · exact (localRing hp).one_mem
    · exact (localRing hp).zero_mem
  zero_mem' := by
    intro n _
    rw [coeff_zero]
    exact (localRing hp).zero_mem
  add_mem' := by
    intro f g hf hg n hn
    rw [map_add]
    exact (localRing hp).add_mem (hf n hn) (hg n hn)
  neg_mem' := by
    intro f hf n hn
    rw [map_neg]
    exact (localRing hp).neg_mem (hf n hn)
  mul_mem' := by
    intro f g hf hg n hn
    rw [coeff_mul]
    apply (localRing hp).sum_mem
    intro m hm
    rw [← Finset.mem_antidiagonal.mp hm, map_add] at hn
    exact (localRing hp).mul_mem (hf _ (by omega)) (hg _ (by omega))

theorem jetsC {q : ℚ} (hq : q ∈ localRing hp) : C q ∈ jets hp j := by
  intro n _
  rw [coeff_C]
  split
  · exact hq
  · exact (localRing hp).zero_mem

/-- The recursion for the inverse only needs the inverse of the constant
coefficient and lower coefficients of the inverse itself. -/
theorem jetsInv {F : Series} (hf : F ∈ jets hp j)
    (h₀ : (constantCoeff F)⁻¹ ∈ localRing hp) : F⁻¹ ∈ jets hp j := by
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    intro hn
    rw [coeff_inv]
    split
    · exact h₀
    · apply (localRing hp).mul_mem ((localRing hp).neg_mem h₀)
      apply (localRing hp).sum_mem
      intro m hm
      rw [← Finset.mem_antidiagonal.mp hm, map_add] at hn
      split
      · rename_i hlt
        exact (localRing hp).mul_mem (hf _ (by omega)) (ih _ hlt (by omega))
      · exact (localRing hp).zero_mem

/-- Integral polynomials can be evaluated in any subring. -/
theorem evalMem {R σ : Type} [CommRing R] {A : Subring R} {x : σ → R}
    (hx : ∀ i, x i ∈ A) (F : MvPolynomial σ ℤ) : SixStep.ev x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C n =>
    simp only [SixStep.ev, MvPolynomial.eval₂Hom_C]
    exact intCast_mem _ _
  | add f g hf hg => rw [map_add]; exact A.add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul]
    apply A.mul_mem hf
    change MvPolynomial.eval₂ (Int.castRingHom R) x (MvPolynomial.X i) ∈ A
    rw [MvPolynomial.eval₂_X]
    exact hx i

end Extraction

namespace Term

open Extraction ConeTaylor LocalizedRows

variable {π : Profile} {a b ℓ : ℕ} (x : Term π a b)

/-- A standard basis element has common denominator L = j! Mtab^j
through order j by (3.5) and Lemma 3.3. -/
theorem standardJets (ht : TaylorFacts x.hv x.U x.hu)
    (hp : ℓ.Prime) (hL : ¬ℓ ∣ x.L) (v : x.M.StdIndex) :
    series x.hv.bounds x.U (x.M.standard x.U v) ∈ jets hp x.j := by
  intro η hη
  rw [seriesCoeff]
  obtain ⟨w, hw⟩ := ht.integral x.j η hη v
  exact ofScale hp hL hw

/-- One additional factor Mtab clears the standard coordinates of a
raw variable. Its inverse is a unit at every chosen auxiliary prime. -/
theorem rawJets (ht : TaylorFacts x.hv x.U x.hu)
    (hp : ℓ.Prime) (hL : ¬ℓ ∣ x.L) (hd : ¬ℓ ∣ x.U.den) (i : x.M.Index) :
    series x.hv.bounds x.U (x.M.classOf (MvPolynomial.X i)) ∈ jets hp x.j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := x.hu
  obtain ⟨w, hw, _⟩ := hc i
  have H := congrArg (series x.hv.bounds x.U) hw
  rw [map_mul, map_natCast, Finsupp.sum, map_sum] at H
  have hsum := (jets hp x.j).sum_mem (t := w.support)
    (f := fun v => series x.hv.bounds x.U ((w v : x.M.R) * x.M.standard x.U v))
    (fun i _ => by
      rw [map_mul, map_intCast]
      exact (jets hp x.j).mul_mem (intCast_mem _ _) (x.standardJets ht hp hL i))
  rw [← H] at hsum
  have hinv : (x.U.den : ℚ)⁻¹ ∈ localRing hp := by
    simpa using invInt hp (z := x.U.den) (by simpa using hd)
  have hden : (x.U.den : ℚ) ≠ 0 := by
    exact_mod_cast (show x.U.den ≠ 0 by intro he; exact hd (he.symm ▸ dvd_zero _))
  have hmul := (jets hp x.j).mul_mem (jetsC hp hinv) hsum
  rwa [← mul_assoc, ← map_natCast MvPowerSeries.C, ← map_mul, inv_mul_cancel₀ hden,
    map_one, one_mul] at hmul

/-- First combine the projected coordinates, then evaluate the Jacobian. -/
theorem chartJets (ht : TaylorFacts x.hv x.U x.hu)
    (hp : ℓ.Prime) (hL : ¬ℓ ∣ x.L) (hd : ¬ℓ ∣ x.U.den) :
    series x.hv.bounds x.U (chart x.M) ∈ jets hp x.j := by
  have hpr (i : Fin 4) :
      series x.hv.bounds x.U (projected x.M i) ∈ jets hp x.j := by
    rw [projected, Model.project, map_sum]
    apply (jets hp x.j).sum_mem
    intro k _
    rw [map_mul, map_intCast]
    exact (jets hp x.j).mul_mem (intCast_mem _ _) (x.rawJets ht hp hL hd k)
  rw [chart, map_mul]
  apply (jets hp x.j).mul_mem (hpr 0)
  change (series x.hv.bounds x.U).toRingHom _ ∈ _
  rw [SixStep.evMap]
  exact evalMem hpr _

/-- The denominator assertion between (8.6) and (8.7).
Only the prime divisors of Mtab, L and Λ(Y*) matter for these coefficients. -/
theorem localIntegral (ht : TaylorFacts x.hv x.U x.hu)
    (hp : ℓ.Prime) (_htℓ : x.t < ℓ) (hbad : ¬ℓ ∣ x.bad) :
    ∀ j u, ¬ℓ ∣ (x.extract j u).den := by
  have hd : ¬ℓ ∣ x.U.den := fun h =>
    hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _)
  have hL : ¬ℓ ∣ x.L := fun h =>
    hbad (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have hc : (MvPowerSeries.constantCoeff (series x.hv.bounds x.U (chart x.M)))⁻¹ ∈
      localRing hp := by
    rw [chartValue, ← Int.cast_mul]
    exact invInt hp (fun h => hbad (dvd_mul_of_dvd_right h _))
  have hi := jetsInv hp (x.chartJets ht hp hL hd) hc
  intro j u
  let r := (RowReduction.coordIndex x.U x.nBasis u).val
  have hj := RowExpansion.memColumns.mp (IntegralTargets.columnIndex π.k x.t j).property
  change (x.col j).1.degree + (x.col j).2.1.degree + (x.col j).2.2.degree ≤ x.j at hj
  have hη : (x.col j).2.2.degree ≤ x.j := by omega
  change MvPowerSeries.coeff (x.col j).2.2
    ((MvPolynomial.C ((series x.hv.bounds x.U (chart x.M))⁻¹ ^ (x.N*x.t)) *
       bShift x.hv.bounds x.U (CommonCoordinates.inner x.U r)).coeff (x.col j).2.1) ∈
    localRing hp
  rw [MvPolynomial.coeff_C_mul, bShift, CommonCoordinates.inner, shiftMonomial]
  have hmem := (jets hp x.j).mul_mem ((jets hp x.j).pow_mem hi (x.N*x.t))
    ((jets hp x.j).mul_mem (x.standardJets ht hp hL r.2)
      (intCast_mem _ (ResponseLift.kernel x.M.b r.1 (x.col j).2.1)))
  exact hmem _ hη

end Term
end SmaleB.Paper
