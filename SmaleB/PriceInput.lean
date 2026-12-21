module
import all OAI.NumberTheory.ABC.HeightPrice.Close
public import OAI.NumberTheory.ABC.HeightPrice.Height
public import OAI.NumberTheory.ABC.HeightPrice.Menu
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.HeightProfile
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Obstruction
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.TensorHeight
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Envelope.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Descent
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Restrict
import Mathlib.Analysis.Complex.IsIntegral
open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height
open OAI.NumberTheory.ABC.HeightPrice

/-! Select one price for both height and residue comparison.
Adapted from OpenAI, ABC/HeightPrice/Close.lean (Apache-2.0).
The upstream conclusion drops the archimedean obstruction after deriving Menu.
We retain it for the quantitative all-place theorem ABC.HeightPrice.height. -/
namespace SmaleBReuse
open IntermediateField
public theorem exists_price_strong (K : Type) [Field K] [NumberField K] :
    ∃ H : ColdPrice K, ArchOnly H ∧ Menu H ∧ H.ProductFormulaAt (RingHom.id K) := by
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let E := ℚ⟮Complex.I⟯
  let B := f.fieldRange ⊔ E
  have : FiniteDimensional ℚ f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ E := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let F := B.toSubfield
  have : NumberField F := show NumberField B from .mk
  have hi : Complex.I ∈ F := (show E ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let ι : K →+* F :=
    ((inclusion (show f.fieldRange ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  obtain ⟨H,harch,htp⟩ := exists_of_heightObstruction heightObstruction F hi
  have ha : ArchOnly (H.restrict ι) := arch_restrict ι harch
  have hpf : H.ProductFormulaAt (RingHom.id F) := Envelope.thermalize H (archOnly_height harch) htp
  exact ⟨H.restrict ι,ha,menu ha,pf_restrict ι hpf⟩
end SmaleBReuse
