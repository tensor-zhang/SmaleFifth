import SmaleB.RowReduction
import SmaleB.Parameters
import SmaleB.SimulationEstimates

/-! Zhang–Xuan §§6–7. A term remembers the data of the actual row lists.
The predicate Ready contains (7.2)–(7.4) estimates and a rational
Taylor identity. No integral extraction hypothesis is part of these data. -/
noncomputable section
namespace SmaleB.Paper

open Filter MvPolynomial
open IntegralTargets (target scale columnIndex)
open RowReduction (coordIndex rows)
open CommonCoordinates (inner denominator)
open RowCounts (coordinates)

abbrev Labels (k : ℕ) := Fin (4 * (k + 1) + 4)
abbrev width (s b k : ℕ) :=
  RowCost.width ((s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))) k
def digitExp (a k : ℕ) := a + 2 + Nat.clog 2 (3 * k + 10000)

/-- Data from (6.2)–(6.3), the three lists of §7.1 and Proposition 7.2. -/
structure Term (π : Profile) (a b : ℕ) where
  d : PointOnCurve
  M : Model
  hv : M.Valid d a
  U : M.Table
  hu : M.tables U (((d.size : ℝ) + 2) ^ a)
  z : Labels π.k → ℤ
  values : (fun j => eval z (DigitLabel.input π.k j)) =
    ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0]
  eqs : ∀ j, eval z (DigitLabel.equation M π.k j) = 0
  ready : LocalizedRows.Ready π hv b U z

variable {π : Profile} {a b : ℕ}
namespace Term
variable (x : Term π a b)

abbrev t := T x.M
abbrev s := x.d.size
abbrev w := width x.s b π.k
abbrev N := (x.s + 2) ^ b
abbrev j := x.t / 10^12 / 2
abbrev L := scale x.U x.j
abbrev nBasis := RowCounts.cap x.s b π.k * x.t
abbrev A := target x.hv.bounds x.U x.z x.t x.w
abbrev level (C : ℕ) : Scale := ⟨grid π C x.s, H x.M, x.t⟩
abbrev Index := Fin (coordinates x.U x.nBasis).card
abbrev Coords := Fin x.A.r → ((Fin 2 →₀ ℕ) × x.M.StdIndex) → MvPolynomial (Labels π.k) ℤ
abbrev system (D : x.Coords) := rows x.hv.bounds x.U x.z x.t x.w x.nBasis D
abbrev M₀ := denominator x.U x.nBasis
abbrev col (j : Fin x.A.d) := (columnIndex π.k x.t j).val
def extract (j : Fin x.A.d) (u : x.Index) : ℚ :=
  LocalizedRows.functional x.hv.bounds x.U (x.N * x.t)
    (x.col j).2.1 (x.col j).2.2 (inner x.U (coordIndex x.U x.nBasis u).val)

/-- (8.4) before absorbing polynomial costs. This construction is independent of p. -/
def SmallLabels : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∃ z : Labels π.k → ℤ,
    (∀ j, eval z (DigitLabel.equation x.M π.k j) = 0) ∧
    (∀ j, z j ≡ x.z j [ZMOD (ℓ : ℤ) ^ 2]) ∧
    Real.log (max 1 (Probe.labelSize z)) ≤
      ((x.s : ℝ) + 2) ^ digitExp a π.k * (1 + Real.log ℓ)

/-- §8.2. R.coeff is already scaled by M₀. The rational identity also
fixes the enumeration of the basis used to lift every row. -/
structure Common (D : x.Coords) : Prop where
  expansion : CommonCoordinates.Expansion x.U x.s a b π.k x.t D
  identity : ∀ i j, (x.M₀ : ℚ) * ((x.A.S₁ i j : ℚ) - x.A.S₂ i j) =
    ∑ u : x.Index, x.extract j u * ((x.system D).response x.z (x.col j).1 u i : ℚ)

theorem commonBasis : ∃ D : x.Coords, x.Common D := by
  have hk : 1 ≤ π.k := (by decide : 1 ≤ 10^8).trans π.klarge.le
  obtain ⟨D, h, hi⟩ := RowReduction.fixedRows x.hv x.hu hk b x.t x.ready.2.1
  exact ⟨D, h, hi⟩

/-- Proposition 7.2. The row count in Estimates also gives the bound on
the size of the common basis. The matrices have integral entries by type. -/
theorem proposition72 (C : ℕ) :
    RowCounts.Estimates x.d x.U b π.k ∧
    x.A.d = Nat.choose (x.j + (x.A.f + 4)) (x.A.f + 4) ∧
    0 < x.A.d ∧ x.A.d ≤ x.A.r ∧
    (x.A.r : ℝ) / x.A.d ≤ (((x.s + 2) ^ RowCounts.countPower b π.k : ℕ) : ℝ) ∧
    Real.log x.A.r ≤ H x.M ∧ TargetBound π (x.level C) x.A := by
  obtain ⟨hc, _, _, _, _, hd, hp, hr, hi, hl, _⟩ := x.ready
  exact ⟨hc, hd, hp, (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hr,
    hi, hl, x.ready.targetBound _⟩

end Term

/-- §6.1 and §7.1, with all choices made for the very same term. -/
theorem rowLists (π : Profile) (c : ℕ → PointOnCurve) (M : ℕ → Model) (a b : ℕ)
    (hv : ∀ᶠ i in atTop, (M i).Valid (c i) a) (hg : Outgrows c M) :
    ∀ᶠ i in atTop, ∃ x : Term π a b, x.d = c i ∧ x.M = M i ∧ x.SmallLabels := by
  filter_upwards [LocalizedRows.eventuallyRows π c M a b hv hg] with i h
  obtain ⟨hm, U, z, hu, hr, hx, he, _, _, hz⟩ := h
  exact ⟨⟨c i, M i, hm, U, hu, z, hx, he, hr⟩, rfl, rfl, hz⟩

end SmaleB.Paper
