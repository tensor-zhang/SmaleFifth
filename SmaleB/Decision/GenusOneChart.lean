import SmaleB.Decision.Search
import SmaleB.Paper.Geometry

/-!
# An affine chart of the normalization for §10.3

Use the coordinates from the proof of Theorem B. The exclusion of a vertical
line needs positive genus only, so we can use the same argument in genus one
without applying the high-genus version of `normalizationChart`.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.GenusOne
open AlgebraicGeometry CategoryTheory MvPolynomial

theorem genusOneChart {F : Equation} (hi : AbsolutelyIrreducible F)
    (hg : cohomologicalGenus (normalizedPlaneMap F) = 1) :
    ∃ M : CurveModel, Normalizes F M ∧ M.genus = 1 ∧
    ∃ x y : M.K, Transcendental Qbar x ∧
      IntermediateField.adjoin Qbar {x,y} = ⊤ ∧
      eval₂ (Int.castRingHom M.K) ![x,y] F = 0 := by
  unfold AbsolutelyIrreducible at hi
  obtain ⟨hs,hp,hi'⟩ := normalization_is_curve hi
  let M : CurveModel := { X := normalization (PlaneClosure F), π := normalizedPlaneMap F,
                          smooth := hs, proper := hp, integral := hi' }
  have hν : Normalizes F M := ⟨Iso.refl _, Category.id_comp _⟩
  rw [hν.genus_eq] at hg
  have hM : M.genus = 1 := by exact_mod_cast hg
  refine ⟨M,hν,hM,?_⟩
  let I := Ideal.span {MvPolynomial.map (Int.castRingHom Qbar) F}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  obtain ⟨e⟩ := hν.fractionField hi
  obtain ⟨x,y,_,hx,hxy,he⟩ := affineCoordinates hi M e
  refine ⟨x,y,?_,hxy,he⟩
  intro h
  obtain ⟨c,hc⟩ := hx.mp h
  have hz := verticalGenusZero M I c ((verticalLine_iff hi c).mp hc) e
  omega

end SmaleB.Paper.Decision.GenusOne
