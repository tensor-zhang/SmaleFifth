import SmaleB.Paper.Obstruction
import SmaleB.Paper.Witt
import SmaleB.Paper.LocalLift
import SmaleB.Paper.Certificate

/-! Zhang–Xuan v3, Theorem B, pp. 31–32.
The final proof combines the geometry, arithmetic obstruction,
local identities, simulation, and polynomial certificates. -/
namespace SmaleB.Paper
open Filter

/-- Beginning of §6. Use the same uniform exponent on the entire smooth tail. -/
theorem highSequence (h : ¬SmaleB.TheoremB)
    (model : ∃ a : ℕ, ∀ d : PointOnCurve, ¬d.Singular →
      ∃ M : Model, M.Valid d a ∧ d.height ≤ ((d.size : ℝ) + 2) ^ a * (1 + M.height)) :
    ∃ (c : ℕ → PointOnCurve) (M : ℕ → Model) (a : ℕ),
      (∀ᶠ i in atTop, (M i).Valid (c i) a) ∧ Outgrows c M := by
  classical
  obtain ⟨c, hc⟩ := counterexamples h
  have hs := eventually_smooth c hc singularHeight
  obtain ⟨a, ha⟩ := model
  obtain ⟨i₀, hi₀⟩ := hs.exists
  obtain ⟨M₀, _⟩ := ha (c i₀) hi₀
  let M := fun i => if hi : ¬ (c i).Singular then (ha (c i) hi).choose else M₀
  have hv : ∀ᶠ i in atTop, (M i).Valid (c i) a := by
    refine hs.mono fun i hi => ?_
    dsimp only [M]
    rw [dite_eq_left hi]
    exact (ha (c i) hi).choose_spec.1
  exact ⟨c, M, a, hv, height_transfer c hc (fun i => (M i).height)
    ⟨a, hv.mono fun _ hi => hi.comparison⟩⟩

/-- Combine the five inputs to contradict the single-target obstruction. -/
theorem assemble
    (arith : ∃ π : Profile, Obstructs π)
    (model : ∃ a : ℕ, ∀ d : PointOnCurve, ¬d.Singular →
      ∃ M : Model, M.Valid d a ∧ d.height ≤ ((d.size : ℝ) + 2) ^ a * (1 + M.height))
    (localEq : ∀ a : ℕ, ∃ b : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      LocalChart.HasIdentity M ((d.size + 2) ^ b))
    (simulate : ∀ {π : Profile} {a b : ℕ} (x : Term π a b) {D : x.Coords} {C e : ℕ},
      x.Budget e → x.Grid e C → ∀ {S}, x.Primes C S → x.SmallLabels → x.Common D →
      ∃ I : Helpers x.A, HelperBound π (x.level C) x.A I ∧
        Simulates π (x.level C) x.A I ∧ (x.system D).SharedLift x.t I)
    (cert : ∀ {π : Profile} {a b : ℕ} (x : Term π a b) {D : x.Coords},
      x.Common D → ∀ {I : Helpers x.A}, (x.system D).SharedLift x.t I →
      Errors.Available x.M x.N →
      ∀ᶠ p : ℕ in atTop, p.Prime → p % 4 = 1 → x.Certificate91 I p) :
    SmaleB.TheoremB := by
  by_contra h
  obtain ⟨π, hobs⟩ := arith
  obtain ⟨c, M, a, hv, hg⟩ := highSequence h model
  obtain ⟨a₅, h₅⟩ := localEq a
  obtain ⟨b, h₆⟩ := sixErrors a a₅
  -- Fix all exponents and the grid coefficient before selecting the term.
  obtain ⟨e, hb⟩ := Term.uniformBudget π a b
  obtain ⟨C, _, hgrid⟩ := Term.grids π a b e hg
  obtain ⟨i, ⟨x, hd, hm, hz⟩, hi⟩ := ((rowLists π c M a b hv hg).and hgrid).exists
  have hg' := hi x hd hm (hb x)
  have hjets : Errors.Available x.M x.N := h₆ x.d x.M x.hv (h₅ x.d x.M x.hv)
  obtain ⟨_, _, _, _, _, _, h₁⟩ := x.proposition72 C
  obtain ⟨S, hS⟩ := x.selectPrimes hg' (hb x)
  obtain ⟨D, hD⟩ := x.commonBasis
  obtain ⟨I, h₂, h₃, hl⟩ := simulate x (hb x) hg' hS hz hD
  -- Only now vary p, keeping the rows, labels and integer matrices fixed.
  have h₄ := x.conditionIV C I (cert x hD hl hjets)
  exact hobs (x.level C) x.A I hg'.admissible h₁ h₂ h₃ h₄

/-- Theorem B with the genus of the normalization and one real exponent. -/
theorem theoremB : PaperTheoremB := by
  apply input_iff.mpr
  exact assemble obstruction models sections Term.simulation8 Term.proposition91

end SmaleB.Paper
