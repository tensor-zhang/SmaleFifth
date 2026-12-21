import SmaleB.Paper.Rows

/-! Lemmas 6.1, 6.2 and 7.1 for the very same representatives.
Use the proved digit substitution, binomial tail, and separated jets.
The common Λ power is cleared before taking the extended cone quotient. -/
noncomputable section
namespace SmaleB.Paper.Term

open MvPolynomial Filter JetSeparation
open WittDigits (Poly pull value)
open RowCost (Fits)
open ConeBasis (Good)
open BinomialTail (phiA)

variable {π : Profile} {a b p : ℕ} (x : Term π a b)

abbrev Ordinary (p : ℕ) := Family x.M p π.k
abbrev Scalar (_x : Term π a b) (p : ℕ) := WittJet.Scalar (4 * (π.k + 1) + 4) p
abbrev J := x.t / 10^12
abbrev u (p : ℕ) : ℝ := (1 / 10^12 : ℝ) * x.t * p
abbrev Lbig := (x.s + 2) ^ (b + 13 + Nat.clog 2 (π.k + 2))
abbrev cap := x.t * (x.Lbig + π.k + 101)
abbrev atTarget (p : ℕ) : x.Ordinary p →+* ZMod p :=
  eval₂Hom (value x.M p x.z) fun i => (x.z i : ZMod p)
abbrev den (p : ℕ) := RowExpansion.denominator x.M p π.k x.N x.t
abbrev factor (p : ℕ) := RowExpansion.secondFactor x.M p π.k x.t

/-- A simultaneous witness for (6.9)–(6.10), in numerator coordinates.
Ψa=A, Ψb=Y₀^(100T)B, Ψe=∑ Eᵢ^(3J)Hᵢ / Λ^(NT). -/
structure Products (p : ℕ) where
  A : x.Ordinary p
  B : x.Ordinary p
  H : Fin 6 → x.Ordinary p
  rem : x.Ordinary p

structure Separated (g : x.Products p) : Prop where
  nonzero : x.atTarget p g.A ≠ 0
  denUnit : x.atTarget p (x.den p) ≠ 0
  first : Bounds (x.t * x.Lbig) (x.t * x.Lbig) (2 * x.t * p) g.A
  second : Bounds (x.t * x.Lbig) (x.t * x.Lbig + 100 * x.t) (2 * x.t * p)
    (x.factor p * g.B)
  quotient : ∀ i, Bounds x.cap x.cap (2 * x.t * p) (g.H i)
  errors : ∀ i, Bounds x.cap x.cap (2 * x.t * p)
    (error x.M p π.k i ^ (3 * x.J) * g.H i)
  identity : x.den p * (x.factor p * g.B - g.A) -
    ((∑ i, error x.M p π.k i ^ (3 * x.J) * g.H i) + g.rem) ∈
      RowExpansion.extendedIdeal x.M p π.k
  vanishes : ∀ z, (∀ i, eval z (DigitLabel.equation x.M π.k i) = 0) →
    Vanishing x.t z g.rem

def Costs (g : x.Products p) : Prop :=
  Fits (9996 * x.t) g.A ∧ Fits (21100 * x.t) g.B

/-- §6.3 fixes the first two polynomials by (6.8) and ordinary separation. -/
def heads (A₀ : Fin 2 → LocalChart.Poly x.M p) :
    x.Ordinary p × x.Ordinary p :=
  let chart := fun F => pull x.M p π.k (Errors.substChart x.M p F)
  let Y := x.M.project (fun j => (X (.inl j) : Poly x.M p π.k))
  let Pₐ := (x.M.c : Poly x.M p π.k) * chart (A₀ 0)
  let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
  (separate x.t (transfer (phiA x.t Pₐ (Y 0 ^ 100 * B'))),
   separate x.t (transfer (B' ^ x.t)))

theorem lemma62 [Fact p.Prime]
    (hp : max x.M.c (max (x.M.X 0).natAbs (eval x.M.X x.M.minor).natAbs) < p)
    {A₀ : Fin 2 → LocalChart.Poly x.M p} (ha : LocalChart.Representatives x.M p A₀)
    (hd : Errors.Decomposition x.M p x.N A₀) :
    ∃ g : x.Products p, (g.A, g.B) = x.heads A₀ ∧ x.Separated g := by
  obtain ⟨hu, _, hn, hA, _, hB, _, _, _, _, _, _, _, _, _, H, R, hh, hid, hr⟩ :=
    separatedTail b x.t x.hv x.values x.eqs hp ha hd (weightThreshold x.ready.1.1)
  refine ⟨⟨(x.heads A₀).1, (x.heads A₀).2, H, R⟩, rfl, hn, ?_, hA, hB,
    fun i => (hh i).2.2, ?_, hid, fun z hz => vanishingIff.mpr (hr z hz)⟩
  · unfold den RowExpansion.denominator atTarget
    rw [map_pow, eval₂Hom_C]
    exact pow_ne_zero _ hu
  · intro i
    have he := (hh i).2.1
    rw [(hh i).1] at he
    exact he

theorem lemma71 [Fact p.Prime] (hp : 1000 ≤ p)
    {A₀ : Fin 2 → LocalChart.Poly x.M p} (ha : LocalChart.Representatives x.M p A₀)
    {g : x.Products p} (he : (g.A, g.B) = x.heads A₀) : x.Costs g := by
  unfold Costs
  rw [show g.A = _ from congrArg Prod.fst he, show g.B = _ from congrArg Prod.snd he]
  exact RowCost.separatedCosts π x.t hp ha.1

/-- All lists and their sizes are already fixed. No auxiliary prime or
certificate prime is used to choose the row system. -/
theorem products (h : Errors.Available x.M x.N) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ g : x.Products p, x.Separated g ∧ x.Costs g := by
  unfold Errors.Available at h
  filter_upwards [h, eventually_ge_atTop 1000,
    eventually_gt_atTop (max x.M.c (max (x.M.X 0).natAbs (eval x.M.X x.M.minor).natAbs))]
    with p hav hp hgood
  intro hp'
  obtain ⟨A₀, ha, hd⟩ := hav hp'.out
  obtain ⟨g, he, hs⟩ := x.lemma62 hgood ha hd
  exact ⟨g, hs, x.lemma71 hp ha he⟩

end SmaleB.Paper.Term
