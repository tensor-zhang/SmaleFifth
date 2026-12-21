import SmaleB.Thickening

/-! # §5. Uniform, denominator-cleared ideal membership -/

noncomputable section
namespace SmaleB
open Filter MvPolynomial

namespace LocalChart

/-- Reduction modulo cone relations is implicit in the choice of representatives.
After clearing one common denominator we bound each product separately. -/
def Controlled (M : Model) (p N : ℕ) (A : Fin 2 → Poly M p) : Prop :=
  ∃ e ≤ N, ∃ r ∈ cone M p, lambda M p ^ e * difference M p A - r ∈
    Submodule.span (ZMod p) {w : Poly M p |
      (∃ f ∈ generators M p, ∃ q : Poly M p, w = f * q) ∧
      ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N}

/-- The constant in the degree estimate is independent of the prime. -/
def HasIdentity (M : Model) (N : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    ∃ A, Representatives M p A ∧ Controlled M p N A

end LocalChart

end SmaleB
