import SmaleB.Definitions
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The projective closure and its normalization in Theorem B

We use the normalization in the disjoint union of the spectra of the
residue fields of the generic points (Stacks Project, Tag 035E).
This construction works even before imposing absolute irreducibility.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "𝒢" => homogeneousSubmodule (Fin 3) Qbar

/-- Homogenization in coordinates (X,Y,Z), including terms of degree d. -/
def homogenized (F : Equation) : MvPolynomial (Fin 3) Qbar :=
  ∑ e ∈ F.support, C (F.coeff e : Qbar) * X 0 ^ e 0 * X 1 ^ e 1 *
    X 2 ^ (F.totalDegree - e.degree)

/-- Reduced projective closure over the algebraic closure. -/
def planeIdeal (F : Equation) : (Proj 𝒢).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(↑(Proj.basicOpen 𝒢 (homogenized F)) : Set (Proj 𝒢))ᶜ,
      (Proj.basicOpen 𝒢 (homogenized F)).isOpen.isClosed_compl⟩

abbrev PlaneClosure (F : Equation) := (planeIdeal F).subscheme

def planeMap (F : Equation) : PlaneClosure F ⟶ Spec (.of Qbar) :=
  (planeIdeal F).subschemeι ≫ Proj.toSpecZero 𝒢 ≫
    Spec.map (CommRingCat.ofHom (algebraMap Qbar (𝒢 0)))

/-- Forgetting homogeneity induces exactly the topology on Proj. -/
private theorem plane_noetherian : NoetherianSpace (Proj 𝒢) := by
  let i : ProjectiveSpectrum 𝒢 → PrimeSpectrum (MvPolynomial (Fin 3) Qbar) :=
    fun x => ⟨x.asHomogeneousIdeal.toIdeal, x.isPrime⟩
  have hi : Topology.IsInducing i := by
    refine ⟨TopologicalSpace.ext_isClosed fun Z ↦ ?_⟩
    rw [isClosed_induced_iff, ProjectiveSpectrum.isClosed_iff_zeroLocus]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, PrimeSpectrum.isClosed_zeroLocus s, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus T).mp hT
      exact ⟨s, rfl⟩
  exact hi.noetherianSpace

instance planeClosure_noetherian (F : Equation) : NoetherianSpace (PlaneClosure F) := by
  let _ := plane_noetherian
  exact (planeIdeal F).subschemeι.isEmbedding.isInducing.noetherianSpace

section
variable (Y : Scheme.{0}) [NoetherianSpace Y]

/-- One copy of Spec κ(η) for each generic point η of Y. -/
abbrev genericSpectra (η : genericPoints Y) := Spec (Y.residueField η.val)

/-- The morphism used to define absolute normalization (Stacks 29.55.1). -/
def genericInclusion : (∐ genericSpectra Y) ⟶ Y :=
  Sigma.desc fun η ↦ Y.fromSpecResidueField η.val

instance finiteGenericPoints : Finite (genericPoints Y) :=
  genericPoints.finite NoetherianSpace.finite_irreducibleComponents

instance genericInclusion_qc : QuasiCompact (genericInclusion Y) := by
  have : Finite (∐ genericSpectra Y : Scheme.{0}) :=
    (sigmaMk _).finite_iff.mp inferInstance
  exact ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩

instance genericInclusion_qs : QuasiSeparated (genericInclusion Y) := by
  infer_instance

/-- On affine opens, Mathlib takes the integral closure in the sections
of the inverse image, then glues the resulting affine schemes. -/
abbrev normalization : Scheme.{0} := (genericInclusion Y).normalization

abbrev normalizationMap : normalization Y ⟶ Y :=
  (genericInclusion Y).fromNormalization
end

/-- The structure morphism of the normalization over the algebraic closure. -/
def normalizedPlaneMap (F : Equation) : normalization (PlaneClosure F) ⟶ Spec (.of Qbar) :=
  normalizationMap (PlaneClosure F) ≫ planeMap F

end SmaleB.Paper
