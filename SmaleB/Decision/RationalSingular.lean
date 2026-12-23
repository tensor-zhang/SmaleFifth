import SmaleB.Decision.Algorithm1
import SmaleB.SingularResultant

/-!
# Zhang–Xuan v3, §11, pp. 44–45. The singular search over ℚ

The determinant estimates of §6 are independent of the field where the
equations are relatively prime. Keeping that field explicit lets us apply
the same estimates to factors which split over the algebraic closure.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open SmaleB.Elimination Polynomial

section Eliminate

variable {K : Type*} [Field K] [CharZero K]

/-- A syzygy in the two strict degree ranges would contradict relative
primality. This is the Sylvester kernel argument of §6 over a domain. -/
private theorem coprimeResultant {R : Type*} [CommRing R] [IsDomain R]
    [DecompositionMonoid R[X]] {f g : R[X]} (hf : f ≠ 0) (hc : IsRelPrime f g) :
    resultant f g ≠ 0 := by
  let b := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let c := degreeLT.basis R (f.natDegree + g.natDegree)
  let L := sylvesterMap f g le_rfl le_rfl
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨⟨A, B⟩, rfl⟩ := b.equivFun.surjective v
  have hz : L (A, B) = 0 := by
    apply c.equivFun.injective
    rw [map_zero, Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b]
    rw [show LinearMap.toMatrix b c L = sylvester f g f.natDegree g.natDegree from
      toMatrix_sylvesterMap' f g le_rfl le_rfl]
    exact he
  have eq : f * (B : R[X]) + g * (A : R[X]) = 0 := congrArg Subtype.val hz
  have hdiv : f ∣ (A : R[X]) := by
    apply hc.dvd_of_dvd_mul_left
    rw [eq_neg_of_add_eq_zero_right eq]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ha : (A : R[X]) = 0 := by
    by_contra hn
    have hd := degree_le_of_dvd hdiv hn
    rw [degree_eq_natDegree hf] at hd
    exact (mem_degreeLT.mp A.property).not_ge hd
  rw [ha, mul_zero, add_zero] at eq
  have hb := (mul_eq_zero.mp eq).resolve_left hf
  apply hv
  rw [show (A, B) = 0 from Prod.ext (Subtype.ext ha) (Subtype.ext hb), map_zero]

/-- An integer common root gives a root of the nonzero integral resultant.
When both outer degrees vanish, the common root gives a common inner factor. -/
private theorem integerResultant {f g : ℤ[X][X]}
    (hf : f.map (mapRingHom (Int.castRingHom K)) ≠ 0)
    (hc : IsRelPrime (f.map (mapRingHom (Int.castRingHom K)))
      (g.map (mapRingHom (Int.castRingHom K)))) :
    resultant f g ≠ 0 ∧ ∀ x y : ℤ, eval₂ (evalRingHom x) y f = 0 →
      eval₂ (evalRingHom x) y g = 0 → eval x (resultant f g) = 0 := by
  let ι := Int.castRingHom K
  constructor
  · have inj : Function.Injective (mapRingHom ι) := Polynomial.map_injective _ Int.cast_injective
    have hn := coprimeResultant hf hc
    rw [natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj,
      resultant_map_map] at hn
    exact fun h => hn (by rw [h, map_zero])
  intro x y hF hG
  have fact {p : ℤ[X][X]} (hd : p.natDegree = 0) (hp : eval₂ (evalRingHom x) y p = 0) :
      C (X - C (ι x)) ∣ p.map (mapRingHom ι) := by
    rw [eq_C_of_natDegree_eq_zero hd, eval₂_C] at hp
    rw [eq_C_of_natDegree_eq_zero hd, map_C, coe_mapRingHom]
    apply _root_.map_dvd
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, eval₂_at_apply]
    exact (congrArg ι hp).trans (map_zero ι)
  have h : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0 := by
    by_contra! hz
    exact not_isUnit_X_sub_C _ (isUnit_C.mp (hc (fact hz.1 hF) (fact hz.2 hG)))
  obtain ⟨p, q, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl h
  have hz := congrArg (eval₂ (evalRingHom x) y) he
  rw [eval₂_add, eval₂_mul, eval₂_mul, hF, hG, zero_mul, zero_mul, zero_add, eval₂_C] at hz
  exact hz.symm

/-- Put the variable indexed by e 0 on the outside. -/
private def binary (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  ((MvPolynomial.renameEquiv R e.symm).trans
    (MvPolynomial.finSuccEquiv R 1)).toRingEquiv.trans
    (mapEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv)

private theorem binaryExt (e : Equiv.Perm (Fin 2)) {R : Type*} [CommRing R]
    {φ ψ : Equation →+* R}
    (hu : φ (MvPolynomial.X (e 0)) = ψ (MvPolynomial.X (e 0)))
    (ht : φ (MvPolynomial.X (e 1)) = ψ (MvPolynomial.X (e 1))) : φ = ψ := by
  apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  fin_cases j
  · exact hu
  · exact ht

private theorem outer (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    binary R e (MvPolynomial.X (e 0)) = X := by
  simp [binary, MvPolynomial.finSuccEquiv_X_zero]

private theorem inner (R : Type*) [CommRing R] (e : Equiv.Perm (Fin 2)) :
    binary R e (MvPolynomial.X (e 1)) = C X := by
  have h : MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X 1) =
      C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  simp [binary, h, MvPolynomial.uniqueAlgEquiv_apply]

private theorem binaryBounds (e : Equiv.Perm (Fin 2)) {F : Equation} {D B : ℕ}
    (hd : F.totalDegree ≤ D) (hb : ∀ a, (F.coeff a).natAbs ≤ B) :
    (binary ℤ e F).natDegree ≤ D ∧ ∀ k,
      ((binary ℤ e F).coeff k).natDegree ≤ D ∧
      ∀ j, (((binary ℤ e F).coeff k).coeff j).natAbs ≤ B := by
  have coeff (k j : ℕ) : ((binary ℤ e F).coeff k).coeff j =
      F.coeff (Finsupp.mapDomain e (exponent k j)) := by
    have he : Finsupp.cons k (Finsupp.single (default : Fin 1) j) =
        Finsupp.mapDomain e.symm (Finsupp.mapDomain e (exponent k j)) := by
      ext i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [Finsupp.mapDomain_equiv_apply, exponent]
      · rw [Finsupp.cons_succ]
        fin_cases l
        simp [Finsupp.mapDomain_equiv_apply, exponent]
    change (((MvPolynomial.finSuccEquiv ℤ 1 (MvPolynomial.rename e.symm F)).map
      (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv.toRingHom).coeff k).coeff j = _
    rw [coeff_map]
    change (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1) _).coeff j = _
    rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff, he,
      MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
  have zero (k j : ℕ) (hk : D < k ∨ D < j) : ((binary ℤ e F).coeff k).coeff j = 0 := by
    rw [coeff]
    by_contra hn
    have bound (i : Fin 2) :=
      ((MvPolynomial.le_degreeOf_of_mem_support (e i)
        (MvPolynomial.mem_support_iff.mpr hn)).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans hd
    rcases hk with h | h
    · exact h.not_ge (by simpa [Finsupp.mapDomain_equiv_apply, exponent] using bound 0)
    · exact h.not_ge (by simpa [Finsupp.mapDomain_equiv_apply, exponent] using bound 1)
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    ext j
    rw [zero k j (.inl hk), coeff_zero]
  · intro k
    exact ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => zero k j (.inr hj),
      fun j => by rw [coeff]; exact hb _⟩

/-- Quantitative elimination for two integral equations relatively prime over K.
One nonzero polynomial covers the chosen coordinate of every common integral
zero. Its bounds use only the degrees and coefficient bounds of the input pair. -/
theorem integralProjection {f g : Equation} {D B : ℕ}
    (hf : f ≠ 0) (hc : IsRelPrime (MvPolynomial.map (Int.castRingHom K) f)
      (MvPolynomial.map (Int.castRingHom K) g))
    (hd : f.totalDegree ≤ D) (hd' : g.totalDegree ≤ D)
    (hb : ∀ a, (f.coeff a).natAbs ≤ B) (hb' : ∀ a, (g.coeff a).natAbs ≤ B) (i : Fin 2) :
    ∃ (N : ℕ) (R : ℤ[X]), N ≤ 2 * D ∧ R ≠ 0 ∧
      (∀ P : Fin 2 → ℤ, MvPolynomial.eval P f = 0 → MvPolynomial.eval P g = 0 →
        eval (P i) R = 0) ∧ R.natDegree ≤ N * D ∧
      ∀ j, (R.coeff j).natAbs ≤ N.factorial * ((D + 1) * B) ^ N := by
  let e := Equiv.swap i (1 : Fin 2)
  let ι := Int.castRingHom K
  let F := binary ℤ e f
  let G := binary ℤ e g
  have split (p : Equation) : (binary ℤ e p).map (mapRingHom ι) =
      binary K e (MvPolynomial.map ι p) := by
    suffices (mapRingHom (mapRingHom ι)).comp (binary ℤ e).toRingHom =
        (binary K e).toRingHom.comp (MvPolynomial.map ι) from RingHom.congr_fun this p
    apply binaryExt e <;> simp [outer, inner]
  have hn : F.map (mapRingHom ι) ≠ 0 := by
    rw [split]
    have inj : Function.Injective ι := Int.cast_injective
    simpa using ((binary K e).injective.comp (MvPolynomial.map_injective _ inj)).ne hf
  have hr : IsRelPrime (F.map (mapRingHom ι)) (G.map (mapRingHom ι)) := by
    rw [split, split]
    apply IsRelPrime.of_map (binary K e).symm
    simpa using hc
  obtain ⟨hR, hzero⟩ := integerResultant hn hr
  obtain ⟨hD, hF⟩ := binaryBounds e hd hb
  obtain ⟨hD', hG⟩ := binaryBounds e hd' hb'
  let M := sylvester F G F.natDegree G.natDegree
  have entries (r k : Fin (F.natDegree + G.natDegree)) :
      (M r k).natDegree ≤ D ∧ ∀ j, ((M r k).coeff j).natAbs ≤ B := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact hG _
      · simp
    · simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact hF _
      · simp
  refine ⟨_, resultant F G, (Nat.add_le_add hD hD').trans_eq (two_mul D).symm, hR, ?_,
    detBounds M (fun r k => (entries r k).1) (fun r k => (entries r k).2)⟩
  intro P hp hp'
  have atPoint (p : Equation) :
      eval₂ (evalRingHom (P (e 1))) (P (e 0)) (binary ℤ e p) = MvPolynomial.eval P p := by
    suffices (eval₂RingHom (evalRingHom (P (e 1))) (P (e 0))).comp
        (binary ℤ e).toRingHom = MvPolynomial.eval P from RingHom.congr_fun this p
    apply binaryExt e <;> simp [outer, inner, coe_eval₂RingHom]
  rw [← show e 1 = i from Equiv.swap_apply_right _ _]
  exact hzero _ _ ((atPoint f).trans hp) ((atPoint g).trans hp')

end Eliminate

open MvPolynomial in
/-- A nonconstant equation has a nonzero partial of strictly smaller degree. -/
private theorem choosePartial {f : Equation} (hd : f.totalDegree ≠ 0) :
    ∃ i, pderiv i f ≠ 0 ∧ (pderiv i f).totalDegree < f.totalDegree ∧
      ∀ b, ((pderiv i f).coeff b).natAbs ≤ (f.totalDegree + 1) * 2 ^ denseSize f := by
  rw [ne_eq, totalDegree_eq_zero_iff] at hd
  push Not at hd
  obtain ⟨a, ha, i, hi⟩ := hd
  have hpos := Nat.pos_of_ne_zero hi
  have dh : 0 < f.totalDegree :=
    hpos.trans_le ((le_degreeOf_of_mem_support i ha).trans (degreeOf_le_totalDegree f i))
  refine ⟨i, ?_, ?_, ?_⟩
  · let b := a - Finsupp.single i 1
    have he : b + Finsupp.single i 1 = a :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
    have hn : (pderiv i f).coeff b ≠ 0 := by
      rw [coeff_pderiv, he]
      exact mul_ne_zero (mem_support_iff.mp ha) (by positivity)
    exact fun h => hn (by rw [h]; rfl)
  · apply (Finset.sup_lt_iff dh).mpr
    intro b hb
    have hc := mem_support_iff.mp hb
    rw [coeff_pderiv] at hc
    have ht := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)] at ht
    exact ht
  · intro b
    rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
    by_cases hb : f.coeff (b + Finsupp.single i 1) = 0
    · simp [hb]
    refine Nat.mul_le_mul ?_ ((denseBounds f).2 _)
    have h := (le_degreeOf_of_mem_support i (mem_support_iff.mpr hb)).trans
      (degreeOf_le_totalDegree f i)
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, Int.natAbs_natCast]
    exact Nat.le_succ_of_le (by simpa using h)

/-- The polynomial bit bound uses irreducibility over the chosen coefficient
field only. In §11 this field is ℚ, even if the curve splits geometrically. -/
theorem singularBoundOver {K : Type*} [Field K] [CharZero K] {f : Equation}
    (hf : Irreducible (MvPolynomial.map (Int.castRingHom K) f)) {P : Fin 2 → ℤ}
    (hp : MvPolynomial.eval P f = 0) (hs : SingularAt f P) (i : Fin 2) :
    (P i).natAbs ≤ 2 ^ (10 * denseSize f ^ 2) := by
  have hd : f.totalDegree ≠ 0 := by
    intro hz
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hz, MvPolynomial.map_C] at hf
    exact hf.not_isUnit ((isUnit_iff_ne_zero.mpr
      (fun hz => hf.ne_zero (by rw [hz, map_zero]))).map MvPolynomial.C)
  obtain ⟨j, hn, hj, hb⟩ := choosePartial hd
  have hc := hf.isRelPrime_iff_not_dvd (n :=
    MvPolynomial.map (Int.castRingHom K) (MvPolynomial.pderiv j f))
  have no : ¬ MvPolynomial.map (Int.castRingHom K) f ∣
      MvPolynomial.map (Int.castRingHom K) (MvPolynomial.pderiv j f) := by
    intro h
    have inj : Function.Injective (Int.castRingHom K) := Int.cast_injective
    have hg := (MvPolynomial.map_injective _ inj).ne hn
    rw [map_zero] at hg
    have hle := MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hg
    unfold MvPolynomial.totalDegree at hle
    simp only [MvPolynomial.support_map_of_injective _ inj] at hle
    exact hj.not_ge hle
  obtain ⟨hsz, hcoeff⟩ := denseBounds f
  have hne : f ≠ 0 := fun h => hd (by rw [h, MvPolynomial.totalDegree_zero])
  obtain ⟨N, R, hN, hR, hroot, _, hbound⟩ :=
    integralProjection hne (hc.mpr no) le_rfl hj.le
      (fun a => (hcoeff a).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hb i
  rw [← mul_assoc (f.totalDegree + 1), ← pow_two] at hbound
  obtain ⟨hbudget, hsize⟩ := detBudget hsz hN
  have he : aeval (P i : ℚ) R = 0 := by
    rw [aeval_def, show (P i : ℚ) = algebraMap ℤ ℚ (P i) from rfl, eval₂_at_apply,
      hroot P hp (hs j), map_zero]
  have h := rationalRootBound hR hbound he
  exact (show (P i).natAbs ≤ _ by simpa only [Rat.num_intCast] using (le_max_left _ _).trans h).trans
    (hbudget.trans hsize)

/-- §11, pp. 44–45. A single exponent covers singular points of all
rationally irreducible factors in the first search of Algorithm 1. -/
theorem rationalSingularBox : RationalSingularBox := by
  refine ⟨4, ?_⟩
  intro f hf P hp hs i
  refine (singularBoundOver (K := ℚ) hf hp hs i).trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) ?_)
  ring_nf
  omega

end SmaleB.Paper.Decision
