import SmaleB.SingularResultant

/-!
# Zhang–Xuan v3, §10, pp. 32–33. The initial search for singular points

The elimination argument of §6 applies before imposing any condition on the
genus. For integral coordinates the reduced numerator gives a direct bit bound.
-/

set_option autoImplicit false

namespace SmaleB.Paper.Decision
open MvPolynomial SmaleB.Elimination

/-- Every integral singular point of an absolutely irreducible equation is
covered by the initial search with a uniform polynomial coordinate bit bound. -/
theorem absoluteSingularBox :
    ∃ k : ℕ, ∀ f : Equation, Irreducible (MvPolynomial.map (Int.castRingHom Qbar) f) →
      ∀ P : Fin 2 → ℤ, eval P f = 0 → (∀ i, eval P (pderiv i f) = 0) →
      ∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ k) := by
  refine ⟨4, ?_⟩
  intro f hf P hP hs i
  have lift {g : Equation} (h : eval P g = 0) :
      eval₂ (Int.castRingHom ℚ) (Int.castRingHom ℚ ∘ P) g = 0 := by
    rw [← eval₂_comp, h, map_zero]
  obtain ⟨j, _, hd, hb, hp, hnd⟩ := partialBounds hf
  obtain ⟨R, hR, hr, _, hc⟩ :=
    coordinateResultant (lift hP) (lift (hs j)) hp hnd hd.le hb i
  have h := rationalRootBound hR (fun k => (hc k).2) hr
  have hcoord : (P i).natAbs ≤ 2 ^ (10 * denseSize f ^ 2) := by
    simpa only [Function.comp_apply, Int.coe_castRingHom, Rat.num_intCast] using
      (le_max_left _ _).trans h
  refine hcoord.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) ?_)
  ring_nf
  omega

end SmaleB.Paper.Decision
