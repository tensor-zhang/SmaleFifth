import SmaleB.Decision.Algorithm1
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Zhang–Xuan v3, §11, p. 44. Rational points on split factors

The Galois argument only needs two vanishing factors in the product rule.
If the component through the point were unique and simple, it would be
Galois invariant up to a scalar. Normalize one coefficient to descend the
factorization to ℚ, contradicting rational irreducibility.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open MvPolynomial

private abbrev GeometricEquation := MvPolynomial (Fin 2) Qbar

private theorem component_through (T : Fin 2 → Qbar) (g : GeometricEquation)
    (hne : g ≠ 0) (hz : eval T g = 0) :
    ∃ p : GeometricEquation, Irreducible p ∧ eval T p = 0 ∧ p ∣ g := by
  induction g using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hne rfl).elim
  | unit u hu => exact ((hu.map (eval T)).ne_zero hz).elim
  | mul a i ha hi ih =>
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact ⟨i, hi, h, dvd_mul_right ..⟩
    · obtain ⟨p, hp, hP, hd⟩ := ih ha h
      exact ⟨p, hp, hP, hd.mul_left _⟩

private theorem normalized_component (T : Fin 2 → Qbar) (g : GeometricEquation)
    (hne : g ≠ 0) (hz : eval T g = 0) :
    ∃ (p q : GeometricEquation) (m : Fin 2 →₀ ℕ),
      g = p * q ∧ Irreducible p ∧ eval T p = 0 ∧ p.coeff m = 1 := by
  obtain ⟨a, ha, he, b, hab⟩ := component_through T g hne hz
  obtain ⟨m, hm⟩ := (Finset.nonempty_iff_ne_empty.mpr
    (show a.support ≠ ∅ by simpa using ha.ne_zero))
  have h := mem_support_iff.mp hm
  have hu : IsUnit (C (a.coeff m)⁻¹ : GeometricEquation) := (isUnit_iff_ne_zero.mpr (inv_ne_zero h)).map C
  refine ⟨a * C (a.coeff m)⁻¹, C (a.coeff m) * b, m, ?_,
    (associated_mul_unit_right _ _ hu).irreducible ha, by simp [he], ?_⟩
  · rw [hab, mul_assoc, ← mul_assoc (C _), ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]
  · rw [mul_comm, coeff_C_mul, inv_mul_cancel₀ h]

private theorem descends (p : GeometricEquation)
    (h : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, MvPolynomial.map σ.toRingEquiv.toRingHom p = p) :
    ∃ p₀ : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (algebraMap ℚ Qbar) p₀ = p := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have he := congrArg (fun t : GeometricEquation => t.coeff m) (h σ)
  simp only [coeff_map] at he
  exact he

private theorem invariant_component {p q : GeometricEquation} {m : Fin 2 →₀ ℕ}
    (T : Fin 2 → Qbar) (hi : Irreducible p) (hp : eval T p = 0)
    (hm : p.coeff m = 1) (hq : eval T q ≠ 0) (σ : Qbar ≃ₐ[ℚ] Qbar)
    (ht : σ.toRingEquiv.toRingHom ∘ T = T)
    (hf : MvPolynomial.map σ.toRingEquiv.toRingHom (p * q) = p * q) :
    MvPolynomial.map σ.toRingEquiv.toRingHom p = p ∧
    MvPolynomial.map σ.toRingEquiv.toRingHom q = q := by
  let s := σ.toRingEquiv.toRingHom
  have hq' : eval T (MvPolynomial.map s q) ≠ 0 := by
    have e := eval₂_comp s T q
    rw [show s ∘ T = T from ht] at e
    rw [eval_map, ← e]
    exact (map_ne_zero_iff s s.injective).mpr hq
  rw [map_mul] at hf
  have hd : p ∣ MvPolynomial.map s p * MvPolynomial.map s q := hf.symm ▸ dvd_mul_right _ q
  obtain ⟨u, hu⟩ := (hi.prime.dvd_or_dvd hd).resolve_right (by
    rintro ⟨r, hr⟩
    exact hq' (by rw [hr, map_mul, hp, zero_mul]))
  have hi' : Irreducible (MvPolynomial.map s p) :=
    (MulEquiv.irreducible_iff (mapEquiv (Fin 2) σ.toRingEquiv)).mpr hi
  have unit := (hi'.isUnit_or_isUnit hu).resolve_left hi.not_isUnit
  have hc := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp unit).2
  rw [hc, mul_comm] at hu
  have hv := congrArg (fun t : GeometricEquation => t.coeff m) hu
  have he : u.coeff 0 = 1 := by
    simpa only [coeff_map, hm, map_one, coeff_C_mul, mul_one] using hv.symm
  rw [he, map_one, one_mul] at hu
  refine ⟨hu, mul_left_cancel₀ hi.ne_zero ?_⟩
  change MvPolynomial.map s p * MvPolynomial.map s q = p * q at hf
  rwa [hu] at hf

/-- Integral points on a rationally irreducible factor that splits geometrically
are singular. Only this branch uses the Galois action in Algorithm 1. -/
theorem splitSingular : SplitSingular := by
  intro f hir hsplit P hP
  let T := Int.castRingHom Qbar ∘ P
  let g := MvPolynomial.map (Int.castRingHom Qbar) f
  let ι := algebraMap ℚ Qbar
  have hι : Function.Injective (MvPolynomial.map (σ := Fin 2) ι) := map_injective ι ι.injective
  have hg : MvPolynomial.map ι (MvPolynomial.map (Int.castRingHom ℚ) f) = g := by
    rw [map_map, show ι.comp (Int.castRingHom ℚ) = Int.castRingHom Qbar from Subsingleton.elim ..]
  have hn : g ≠ 0 := hg ▸ (map_ne_zero_iff _ hι).mpr (show
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) from hir).ne_zero
  have hz : eval T g = 0 := by
    unfold g T
    rw [eval_map, ← eval₂_comp, hP, map_zero]
  obtain ⟨p, q, m, hpq, hi, hp, hm⟩ := normalized_component T g hn hz
  have hq : eval T q = 0 := by
    by_contra hq
    have fixed (σ : Qbar ≃ₐ[ℚ] Qbar) := invariant_component T hi hp hm hq σ
      (by ext i; simp [T]) (by
        rw [← hpq]
        unfold g
        rw [map_map, show σ.toRingEquiv.toRingHom.comp (Int.castRingHom Qbar) =
          Int.castRingHom Qbar from Subsingleton.elim ..])
    obtain ⟨a, ha⟩ := descends p (fun σ => (fixed σ).1)
    obtain ⟨b, hb⟩ := descends q (fun σ => (fixed σ).2)
    have hab : MvPolynomial.map (Int.castRingHom ℚ) f = a * b := by
      apply hι
      rw [hg, map_mul, hpq, show MvPolynomial.map ι a = p from ha,
        show MvPolynomial.map ι b = q from hb]
    unfold RationallyIrreducible at hir
    rcases hir.isUnit_or_isUnit hab with hua | hub
    · exact hi.not_isUnit (ha ▸ hua.map (MvPolynomial.map ι))
    · have huq : IsUnit q := hb ▸ hub.map (MvPolynomial.map ι)
      apply hsplit
      change Irreducible g
      rw [hpq]
      exact (associated_mul_unit_right _ _ huq).irreducible hi
  intro i
  have hge : eval T (pderiv i g) = 0 := by
    rw [hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      hp, hq, zero_mul, zero_mul, zero_add]
  unfold g T at hge
  rw [pderiv_map, eval_map, ← eval₂_comp] at hge
  simpa only [Int.coe_castRingHom, Int.cast_eq_zero] using hge

end SmaleB.Paper.Decision
