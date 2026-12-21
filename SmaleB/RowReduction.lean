import SmaleB.CommonCoordinates

/-!
# Reduction of the fixed rows and the response test

Zhang–Xuan v3, §§7–9. Fix the integral coordinates before choosing the
prime. Reduce the cleared identities in the full cone and read the two
jet coefficients separately, keeping the same matrix throughout.
-/

set_option autoImplicit false

noncomputable section
namespace SmaleB.RowReduction

open MvPolynomial
open IntegralTargets (target rowIndex columnIndex scale)
open RowExpansion (Row Key kind columns)
open CommonCoordinates (inner denominator heightPower)
open RowCounts (coordinates)

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Pair" M:max => ((Fin 2 →₀ ℕ) × Model.StdIndex M)
local notation "Labels" k:max => MvPolynomial (Idx k) ℤ
local notation "RowNo" U:max k:max t:max w:max => Fin (Fintype.card (Row U k t w))
local notation "listWidth" s:max b:max k:max =>
  (RowCost.width ((s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))) k)
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)
local notation "limit" s:max b:max k:max t:max => (RowCounts.cap s b k * t)

variable {M : Model} {U : M.Table} {P : ℝ} {c : PointOnCurve}
  {s a b k t n w p N l₀ : ℕ}

/-- §8.2, (8.5), p. 29. Number only the coordinates in the common cutoff. -/
def coordIndex (U : M.Table) (n : ℕ) :
    Fin (coordinates U n).card ≃ ↥(coordinates U n) :=
  (coordinates U n).equivFin.symm

/-- §8.2, (8.5). Sum over the subtype before changing to finite indices. -/
lemma sumCoordinates (U : M.Table) (n : ℕ) {A : Type*} [AddCommMonoid A] (g : Pair M → A) :
    ∑ q ∈ coordinates U n, g q = ∑ l, g (coordIndex U n l).val := by
  rw [← Finset.sum_coe_sort]
  exact ((coordIndex U n).sum_comp (fun q => g q.val)).symm

/-- §7.1 and (8.5), pp. 26, 29. Use the same numbering for each
integral row and keep the two equations of (6.3). -/
def rows (h : M.liftBounds P) (U : M.Table) (z₀ : Idx k → ℤ) (t w n : ℕ)
    (D : RowNo U k t w → Pair M → Labels k) : Rows where
  A := target h U z₀ t w
  kind i := kind (rowIndex U k t w i)
  dim := (coordinates U n).card
  coeff i l := D i (coordIndex U n l).val
  eqn := DigitLabel.equation M k

/-- (6.2)–(6.3), p. 22 and (8.8), p. 30. Translate the selected
coordinate and attach the sign of its row. -/
lemma responseEntry (h : M.liftBounds P) (U : M.Table) (z₀ : Idx k → ℤ) (t w n : ℕ)
    (D : RowNo U k t w → Pair M → Labels k) (z : Idx k → ℤ) :
    let R := rows h U z₀ t w n D
    (R.Allowed z ↔ ∀ j, eval z (DigitLabel.equation M k j) = 0) ∧
    ∀ α l i, R.response z α l i =
      (if kind (rowIndex U k t w i) = 0 then 1 else -1) *
        (ResponseLift.shift z (D i (coordIndex U n l).val)).coeff α :=
  ⟨Iff.rfl, fun _ _ _ => rfl⟩

/-- §8.2, p. 29. Specialize the coordinate count at the prescribed
cutoff, retaining the large-T hypotheses in the estimates. -/
lemma dimensionBound (h : M.liftBounds P) (he : RowCounts.Estimates c U b k)
    (z₀ : Idx k → ℤ) (D : RowNo U k (T M) (listWidth c.size b k) → Pair M → Labels k) :
    (rows h U z₀ (T M) (listWidth c.size b k) (limit c.size b k (T M)) D).dim ≤
      (c.size + 2) ^ RowCounts.countPower b k * T M ^ 4 :=
  he.2.2.2.2.2.2.2.2.2.1

/-- (8.5)–(8.7). Keep the full rational identity, without any height
restriction on the denominator of the evaluating functional. -/
theorem fixedRows (hv : M.Valid c a) (hu : M.tables U (((c.size : ℝ) + 2) ^ a))
    (hk : 1 ≤ k) (b t : ℕ) {z : Idx k → ℤ}
    (hm : LocalizedRows.Matches hv.bounds U z t ((c.size + 2) ^ b) (listWidth c.size b k)) :
    let n := limit c.size b k t
    let A := target hv.bounds U z t (listWidth c.size b k)
    ∃ D, CommonCoordinates.Expansion U c.size a b k t D ∧
      ∀ (i : Fin A.r) (j : Fin A.d),
        let δ := (columnIndex k t j).val
        (denominator U n : ℚ) * ((A.S₁ i j : ℚ) - A.S₂ i j) =
          ∑ l : Fin (coordinates U n).card,
            LocalizedRows.functional hv.bounds U ((c.size + 2) ^ b * t)
              δ.2.1 δ.2.2 (inner U (coordIndex U n l).val) *
              ((rows hv.bounds U z t (listWidth c.size b k) n D).response z δ.1 l i : ℚ) := by
  intro n A
  obtain ⟨D, hd, _, he⟩ := CommonCoordinates.signedExpansion hv hu hk b t hm
  refine ⟨D, hd, ?_⟩
  intro i j δ
  have hi := he i j
  dsimp only at hi
  rw [sumCoordinates] at hi
  exact hi

end SmaleB.RowReduction
