import SmaleB.RowExpansion
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Counts for the fixed lists and the common coefficient space

Zhang–Xuan v3, §§6.1, 7.1 and 8.2, pp. 22, 25–29. Count the ordinary
columns, locate both pencil copies, and bound the sizes in (7.3) and (8.5)
for every admissible table before choosing a prime.
-/

noncomputable section
namespace SmaleB.RowCounts

open Filter RowExpansion
open ResponseLift (orders memOrders cardOrders)
open RowCost (width)

local notation "labels" k:max => (4 * (k + 1) + 4)
local notation "dirs" k:max => (labels k + 4)
local notation "Triple" k:max => ((Fin (labels k) →₀ ℕ) × (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))
local notation "ord₀" t:max => (t / 10 ^ 12 / 2)
local notation "q₀" => (2 * 10 ^ 12 : ℕ)

variable {M : Model} {U : M.Table} {P : ℝ} {c : PointOnCurve}
variable {a b k j t : ℕ}

/-- §7.1, p. 26. Add one slack position to the three blocks of a column. -/
abbrev Slots (k : ℕ) := (Fin (labels k) ⊕ (Fin 2 ⊕ Fin 2)) ⊕ Unit

/-- §7.1. Read the three blocks and the slack separately. -/
def unpack (k : ℕ) : (Slots k →₀ ℕ) ≃ Triple k × ℕ :=
  Finsupp.sumFinsuppEquivProdFinsupp.trans <| Equiv.prodCongr
    (Finsupp.sumFinsuppEquivProdFinsupp.trans <|
      Equiv.prodCongr (Equiv.refl _) Finsupp.sumFinsuppEquivProdFinsupp)
    (Finsupp.uniqueEquiv ())

/-- The four disjoint sums account for the entire degree. -/
lemma unpackDegree (m : Slots k →₀ ℕ) :
    m.degree = (unpack k m).1.1.degree + (unpack k m).1.2.1.degree +
      (unpack k m).1.2.2.degree + (unpack k m).2 := by
  simp only [Finsupp.degree_eq_sum, Slots, Fintype.sum_sum_type, Fintype.sum_unique,
    Nat.add_assoc]
  rfl

/-- Complete a column through order j to a monomial of degree j. -/
def withSlack (j : ℕ) (δ : Triple k) : Slots k →₀ ℕ :=
  (unpack k).symm (δ, j - (δ.1.degree + δ.2.1.degree + δ.2.2.degree))

/-- §7.1. The slack is uniquely determined by the three original blocks. -/
lemma slackBijection (k j : ℕ) :
    (columns k j).card = ((Finset.univ : Finset (Slots k)).finsuppAntidiag j).card := by
  have mem (m : Slots k →₀ ℕ) :
      m ∈ Finset.univ.finsuppAntidiag j ↔ m.degree = j := by
    rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
    exact and_iff_left (Finset.subset_univ _)
  refine Finset.card_bij (fun δ _ => withSlack j δ) ?_ ?_ ?_
  · intro δ hδ
    rw [mem, unpackDegree, withSlack, Equiv.apply_symm_apply]
    exact Nat.add_sub_of_le (memColumns.mp hδ)
  · intro δ _ ε _ he
    have h := congrArg (fun m => (unpack k m).1) he
    simpa only [withSlack, Equiv.apply_symm_apply] using h
  · intro m hm
    rw [mem, unpackDegree] at hm
    refine ⟨(unpack k m).1, memColumns.mpr (by omega), (unpack k).injective ?_⟩
    rw [withSlack, Equiv.apply_symm_apply]
    exact Prod.ext rfl (by dsimp only; omega)

/-- Zhang–Xuan v3, §7.1, (7.3), pp. 26–27. Stars and bars with one
slack position counts all ordinary columns, including the constant. -/
theorem columnCard (k j : ℕ) :
    (columns k j).card = Nat.choose (j + dirs k) (dirs k) := by
  rw [slackBijection, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  have hs : Fintype.card (Slots k) = dirs k + 1 := by
    simp only [Slots, Fintype.card_sum, Fintype.card_fin, Fintype.card_unique]
  rw [hs, show dirs k + 1 + j - 1 = j + dirs k by omega, Nat.choose_symm_add]

/-- The constant column is present even at order zero. -/
lemma columnPos (k j : ℕ) : 0 < (columns k j).card := by
  rw [columnCard]
  exact Nat.choose_pos (by omega)

/-- (7.3). Keep the smallest factor j + 1 in the falling factorial. -/
lemma columnPower (k j : ℕ) :
    (j + 1) ^ dirs k ≤ Nat.factorial (dirs k) * (columns k j).card := by
  rw [columnCard, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.pow_sub_le_descFactorial (j + dirs k) (dirs k)
  rwa [show j + dirs k + 1 - dirs k = j + 1 by omega] at h

/-- Zhang–Xuan v3, §§6.1, 7.1, pp. 22, 27. The two divisions have
combined denominator q₀. Retaining the remainder bound covers j₀ = 0. -/
theorem scaledColumns (k t : ℕ) :
    t ^ dirs k ≤ (q₀ ^ dirs k * Nat.factorial (dirs k)) * (columns k (ord₀ t)).card := by
  have ht : t ≤ q₀ * (ord₀ t + 1) := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm (10 ^ 12) 2, Nat.mul_add, Nat.mul_one]
    have hd := Nat.div_add_mod t q₀
    have hm := Nat.mod_lt t (by decide : 0 < q₀)
    omega
  refine (Nat.pow_le_pow_left ht (dirs k)).trans ?_
  rw [mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (columnPower k (ord₀ t))

/-- Zhang–Xuan v3, §7.1, pp. 26–27. Inspect the constant coefficient
of the unit supplied by the homogeneous table of §3.3. -/
lemma unitIndex (h : M.tables U P) : ∃ ν, U.u ν = 1 ∧ U.degree ν = 0 := by
  obtain ⟨ν, hν⟩ := h.1
  refine ⟨ν, hν, ?_⟩
  by_contra hd
  have hz := (h.2.1 ν).2.1.coeff_eq_zero (d := 0) (by simpa using Ne.symm hd)
  simp [hν] at hz

/-- §7.1. The two cone exponents become powers of the two pencil variables. -/
def pencilKey (ν : Fin M.D) (δ : Triple k) : Key M k :=
  (δ.1, δ.2.1, δ.2.2 0, δ.2.2 1, ν)

/-- The two recorded powers determine the full last exponent. -/
lemma pencilKeyInjective (ν : Fin M.D) (k : ℕ) :
    Function.Injective (pencilKey (k := k) ν) := by
  intro δ ε he
  simp only [pencilKey, Prod.mk.injEq] at he
  refine Prod.ext he.1 (Prod.ext he.2.1 ?_)
  ext i
  fin_cases i
  · exact he.2.2.1
  · exact he.2.2.2.1

/-- Zhang–Xuan v3, (7.1), p. 25. With a degree-zero generator the
largest of the three cost coefficients is 110k. -/
lemma pencilCost (hk : 1 ≤ k) {ν : Fin M.D} (hd : U.degree ν = 0) (δ : Triple k) :
    cost U (pencilKey ν δ) ≤ 110 * k * (δ.1.degree + δ.2.1.degree + δ.2.2.degree) := by
  simp only [cost, pencilKey, ConeBasis.degree, hd, add_zero]
  rw [Finsupp.degree_eq_sum δ.2.2, Fin.sum_univ_two]
  have hα := Nat.le_mul_of_pos_left δ.1.degree hk
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm k 110]
  omega

/-- §7.1, lists (1) and (2), p. 26. Charge in hundredths as in
`memCostKeys`, using 11000 j₀ ≤ T even before the large-height tail. -/
lemma pencilLists (hk : 1 ≤ k) {ν : Fin M.D} (hd : U.degree ν = 0)
    {δ : Triple k} (hδ : δ ∈ columns k (ord₀ t)) :
    pencilKey ν δ ∈ costKeys U k (9997 * t) ∧
    pencilKey ν δ ∈ costKeys U k (22000 * t) := by
  have hj : 11000 * ord₀ t ≤ t := by
    rw [Nat.div_div_eq_div_mul]
    exact (Nat.mul_le_mul_right _ (by decide : 11000 ≤ 10 ^ 12 * 2)).trans
      (Nat.mul_div_le _ _)
  have hc : 100 * cost U (pencilKey ν δ) ≤ k * t := calc
    _ ≤ 100 * (110 * k * ord₀ t) := Nat.mul_le_mul_left _
      ((pencilCost hk hd δ).trans (Nat.mul_le_mul_left _ (memColumns.mp hδ)))
    _ = k * (11000 * ord₀ t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hj
  rw [memCostKeys hk, memCostKeys hk]
  exact ⟨hc.trans (Nat.mul_le_mul_left k (by omega)),
    hc.trans (Nat.mul_le_mul_left k (by omega))⟩

/-- §7.1, list (1). Locate the unprefactored copy at the chosen generator. -/
def firstRow (hk : 1 ≤ k) {ν : Fin M.D} (hd : U.degree ν = 0) (t N' : ℕ)
    (δ : ↥(columns k (ord₀ t))) : Row U k t N' :=
  .inl ⟨pencilKey ν δ.val, (pencilLists hk hd δ.property).1⟩

/-- §7.1, list (2). Use the same key with the second list's prefactor. -/
def secondRow (hk : 1 ≤ k) {ν : Fin M.D} (hd : U.degree ν = 0) (t N' : ℕ)
    (δ : ↥(columns k (ord₀ t))) : Row U k t N' :=
  .inr (.inl ⟨pencilKey ν δ.val, (pencilLists hk hd δ.property).2⟩)

/-- Zhang–Xuan v3, §7.1, pp. 26–27. Keep both injections and their
distinct tags for the two copies of the pencil monomials. -/
lemma pencilRows (hk : 1 ≤ k) {ν : Fin M.D} (hd : U.degree ν = 0) (t N' : ℕ) :
    Function.Injective (firstRow hk hd t N') ∧
    Function.Injective (secondRow hk hd t N') ∧
    ∀ δ, kind (firstRow hk hd t N' δ) = 0 ∧ kind (secondRow hk hd t N' δ) = 1 := by
  refine ⟨?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · intro δ ε he
    exact Subtype.ext (pencilKeyInjective ν k (congrArg Subtype.val (Sum.inl.inj he)))
  · intro δ ε he
    exact Subtype.ext (pencilKeyInjective ν k
      (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj he))))

/-- Zhang–Xuan v3, Proposition 7.2, p. 27. Count two disjoint copies
using one unit generator. Independence of their jets is a separate step. -/
theorem twiceColumns (h : M.tables U P) (hk : 1 ≤ k) (t N' : ℕ) :
    2 * (columns k (ord₀ t)).card ≤ Fintype.card (Row U k t N') := by
  obtain ⟨ν, _, hd⟩ := unitIndex h
  obtain ⟨hi, hj, hkind⟩ := pencilRows hk hd t N'
  have hne (δ ε) : firstRow hk hd t N' δ ≠ secondRow hk hd t N' ε := by
    intro he
    have he' := congrArg kind he
    rw [(hkind δ).1, (hkind ε).2] at he'
    exact zero_ne_one he'
  have hinj : Function.Injective (Sum.elim (firstRow hk hd t N') (secondRow hk hd t N')) := by
    rintro (δ | δ) (ε | ε) he
    · exact congrArg Sum.inl (hi he)
    · exact (hne δ ε he).elim
    · exact (hne ε δ he.symm).elim
    · exact congrArg Sum.inr (hj he)
  simpa only [Fintype.card_sum, Fintype.card_coe, two_mul] using
    Fintype.card_le_of_injective _ hinj

/-- Zhang–Xuan v3, §8.2, (8.5), p. 29. Index the b and standard
monomials in the common numerator, leaving all label powers outside. -/
def coordinates (U : M.Table) (t : ℕ) : Finset ((Fin 2 →₀ ℕ) × M.StdIndex) :=
  (orders 2 t ×ˢ Finset.range (t + 1) ×ˢ Finset.range (t + 1) ×ˢ Finset.univ).filter
    fun x => x.1.degree + ConeBasis.degree U x.2 ≤ t

/-- The total degree test bounds both pencil powers and the b exponent. -/
lemma memCoordinates {β : Fin 2 →₀ ℕ} {v : M.StdIndex} :
    (β, v) ∈ coordinates U t ↔ β.degree + ConeBasis.degree U v ≤ t := by
  rw [coordinates, Finset.mem_filter]
  simp only [Finset.mem_product, memOrders, Finset.mem_range, Finset.mem_univ, and_true,
    ConeBasis.degree]
  omega

/-- Zhang–Xuan v3, §8.2, (8.5), p. 29. Count the two b exponents and
both pencil powers in the surrounding box for each generator. -/
lemma coordinateCard (U : M.Table) (t : ℕ) :
    (coordinates U t).card ≤ M.D * (t + 1) ^ 4 := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ (cardOrders _ _)).trans_eq ?_
  ring

/-- §7.1. The exponent for the maximum of the fixed list widths. -/
def widthPower (b k : ℕ) := b + 21 + Nat.clog 2 (k + 2)

/-- §8.2. Three further powers allow the simultaneous numerator bounds. -/
def cap (s b k : ℕ) := (s + 2) ^ (widthPower b k + 3)

local notation "listWidth" s:max b:max k:max =>
  (width ((s + 2) ^ (b + 13 + Nat.clog 2 (k + 2))) k)

/-- Zhang–Xuan v3, §7.1, p. 27. Bound the number of generators via
the dense degree bound and the degree clause of model validity. -/
lemma modelDegree (hv : M.Valid c a) :
    M.D ≤ (c.size + 2) ^ 4 ∧ 8 * M.D ≤ (c.size + 2) ^ 7 := by
  have hs : c.F.totalDegree + 1 ≤ c.size := (Elimination.denseBounds c.F).1
  have hx : 2 ≤ c.size + 2 := by omega
  have hD : M.D ≤ (c.size + 2) ^ 4 := calc
    _ ≤ 3 * (c.F.totalDegree - 1) * (c.F.totalDegree - 2) := hv.degree
    _ ≤ (c.size + 2) ^ 2 * (c.size + 2) * (c.size + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul ((by decide : 3 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_left hx _)) (by omega)) (by omega)
    _ = _ := by ring
  refine ⟨hD, ?_⟩
  rw [show 7 = 3 + 4 by rfl, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hx 3) hD

/-- Zhang–Xuan v3, §§7.1, 8.2, pp. 26, 29. A common power covers
the list width, the cost of clearing Λ, and the prefactor degrees. -/
lemma listBounds (hv : M.Valid c a) (b k : ℕ) :
    let x := c.size + 2
    let W := x ^ widthPower b k
    max (220 * k) (listWidth c.size b k) ≤ W ∧ (2 * M.D + 1) * x ^ b ≤ W ∧
      100 ≤ W ∧ k + 101 ≤ W := by
  intro x W
  obtain ⟨_, _, _, hmax, hpow⟩ := RowCost.widthEstimate c.size b k
  have hV : max (220 * k) (listWidth c.size b k) ≤ W := hmax.trans hpow
  have hk : k + 101 ≤ W := le_trans (le_trans (by unfold width; omega)
    (le_max_right _ _)) hV
  refine ⟨hV, ?_, by omega, hk⟩
  have hx : 2 ≤ x := by unfold x; omega
  have hD : M.D ≤ x ^ 4 := (modelDegree hv).1
  have h4 : 1 ≤ x ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ (3 * x ^ 4) * x ^ b := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (x ^ 2 * x ^ 4) * x ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      ((by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hx _)))
    _ = x ^ (2 + 4 + b) := by rw [← pow_add, ← pow_add]
    _ ≤ W := Nat.pow_le_pow_right (by omega) (by unfold widthPower; omega)

/-- Zhang–Xuan v3, §§7.1, 8.2, pp. 26–29. Add the bounds for the key,
second prefactor, clearing power and third-list error prefactor. -/
theorem commonRoom (hv : M.Valid c a) (b k t : ℕ) :
    max (220 * k) (listWidth c.size b k) * t + 100 * t +
      (2 * M.D + 1) * ((c.size + 2) ^ b * t) + (k + 101) * (3 * (t / 10 ^ 12)) ≤
      cap c.size b k * t := by
  let W := (c.size + 2) ^ widthPower b k
  obtain ⟨hV, hD, hm, hk⟩ := listBounds hv b k
  have hJ : t / 10 ^ 12 ≤ t := Nat.div_le_self _ _
  have hsum : max (220 * k) (listWidth c.size b k) + 100 +
      (2 * M.D + 1) * (c.size + 2) ^ b + (k + 101) * 3 ≤ W * 6 := by
    unfold W
    omega
  have hcap : W * 6 ≤ cap c.size b k := by
    unfold cap
    rw [pow_add]
    exact Nat.mul_le_mul_left W ((by decide : 6 ≤ 2 ^ 3).trans
      (Nat.pow_le_pow_left (by omega) 3))
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (k + 101)
    (Nat.mul_le_mul_left 3 hJ)) _) ?_
  simp only [← Nat.mul_assoc, ← Nat.add_mul]
  exact Nat.mul_le_mul_right t (hsum.trans hcap)

/-- (8.5), p. 29. Split the numerical degree test into the label
bound and membership in the same coefficient set. -/
lemma fitsCoordinates (hv : M.Valid c a) (U : M.Table) (b k t n : ℕ)
    (β : Fin 2 →₀ ℕ) (v : M.StdIndex)
    (h : n + β.degree + ConeBasis.degree U v ≤
      max (220 * k) (listWidth c.size b k) * t + 100 * t +
      (2 * M.D + 1) * ((c.size + 2) ^ b * t) + (k + 101) * (3 * (t / 10 ^ 12))) :
    n ≤ cap c.size b k * t ∧ (β, v) ∈ coordinates U (cap c.size b k * t) := by
  have hs := h.trans (commonRoom hv b k t)
  rw [memCoordinates]
  omega

/-- (7.3). Seven powers cover 8D and the rest bound the box side lengths. -/
def boxPower (b k : ℕ) := 7 + (widthPower b k + 4) * dirs k

/-- Zhang–Xuan v3, pp. 27, 29. Absorb the inclusive endpoint using
T ≥ 1. Only the exponent of the input size needs enlarging for (8.5). -/
lemma boxBound (hv : M.Valid c a) (b k : ℕ) (ht : 1 ≤ t) :
    8 * M.D * (cap c.size b k * t + 1) ^ dirs k ≤
      (c.size + 2) ^ boxPower b k * t ^ dirs k ∧
    M.D * (cap c.size b k * t + 1) ^ 4 ≤ (c.size + 2) ^ boxPower b k * t ^ 4 := by
  let x := c.size + 2
  have hx : 2 ≤ x := by unfold x; omega
  have hc : 1 ≤ cap c.size b k * t :=
    Nat.mul_pos (Nat.pow_pos (by omega : 0 < x)) ht
  have hs : cap c.size b k * t + 1 ≤ x ^ (widthPower b k + 4) * t := calc
    _ ≤ 2 * (cap c.size b k * t) := by omega
    _ ≤ x * (cap c.size b k * t) := Nat.mul_le_mul_right _ hx
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm x, pow_succ x (widthPower b k + 3)]; rfl
  have hD := (modelDegree hv).2
  have bound (d n : ℕ) (hd : d ≤ x ^ 7) (hn : n ≤ dirs k) :
      d * (cap c.size b k * t + 1) ^ n ≤ x ^ boxPower b k * t ^ n := by
    refine (Nat.mul_le_mul hd (Nat.pow_le_pow_left hs n)).trans ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _))
  exact ⟨bound _ _ hD le_rfl, bound _ _ ((by omega : M.D ≤ 8 * M.D).trans hD) (by omega)⟩

/-- Zhang–Xuan v3, Proposition 7.2, (7.3) and §8.2, (8.5), pp. 27–29.
Count the full fixed row lists and the common coefficient indices. -/
theorem finiteCounts (hv : M.Valid c a) (U : M.Table) (b : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    Fintype.card (Row U k t (listWidth c.size b k)) ≤
      (c.size + 2) ^ boxPower b k * t ^ dirs k ∧
    (coordinates U (cap c.size b k * t)).card ≤ (c.size + 2) ^ boxPower b k * t ^ 4 := by
  have hct : max (220 * k) (listWidth c.size b k) * t ≤ cap c.size b k * t := by
    have h := commonRoom hv b k t
    omega
  obtain ⟨hr, hc⟩ := boxBound hv b k ht
  refine ⟨(rowCard U hk t (listWidth c.size b k)).trans (le_trans ?_ hr),
    (coordinateCard U _).trans hc⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hct 1) _)

/-- (7.3). The fixed factor from the column lower bound costs this
additional binary logarithm in the exponent. -/
def countPower (b k : ℕ) :=
  boxPower b k + Nat.clog 2 (q₀ ^ dirs k * Nat.factorial (dirs k))

/-- Absorb the factorial and floor loss at every input size. -/
lemma absorbCount (s b k : ℕ) :
    boxPower b k ≤ countPower b k ∧
    (s + 2) ^ boxPower b k * (q₀ ^ dirs k * Nat.factorial (dirs k)) ≤
      (s + 2) ^ countPower b k := by
  have bound (d : ℕ) : d ≤ (s + 2) ^ Nat.clog 2 d :=
    (Nat.le_pow_clog (by decide : 1 < 2) d).trans (Nat.pow_le_pow_left (by omega) _)
  unfold countPower
  rw [pow_add (s + 2) (boxPower b k)]
  exact ⟨Nat.le_add_right _ _, Nat.mul_le_mul_left _ (bound _)⟩

/-- Zhang–Xuan v3, (7.3), p. 27. Cancel the scale by the natural-number
column bound before dividing by the positive count in the reals. -/
theorem ratioBound (s b k t r : ℕ)
    (hr : r ≤ (s + 2) ^ boxPower b k * t ^ dirs k) :
    r ≤ (s + 2) ^ countPower b k * (columns k (ord₀ t)).card ∧
    (r : ℝ) / (columns k (ord₀ t)).card ≤ (((s + 2) ^ countPower b k : ℕ) : ℝ) := by
  have he := hr.trans (Nat.mul_le_mul_left _ (scaledColumns k t))
  rw [← mul_assoc] at he
  have h := he.trans (Nat.mul_le_mul_right _ (absorbCount s b k).2)
  refine ⟨h, (div_le_iff₀ (by exact_mod_cast columnPos k (ord₀ t) :
    (0 : ℝ) < (columns k (ord₀ t)).card)).mpr ?_⟩
  exact_mod_cast h

/-- Zhang–Xuan v3, §6.1, p. 22. Compare the chosen ceiling with H
and allow two extra units for the logarithmic costs. -/
lemma ceilingBounds (hH : 1 ≤ H M) :
    H M ≤ T M ∧ (T M : ℝ) ≤ 2 * H M ∧ 1 ≤ T M ∧ (T M : ℝ) + 2 ≤ 4 * H M := by
  have hlo : H M ≤ T M := Nat.le_ceil _
  have hhi : (T M : ℝ) < H M + 1 := Nat.ceil_lt_add_one (by linarith)
  have ht := hH.trans hlo
  exact ⟨hlo, by linarith, by exact_mod_cast ht, by linarith⟩

local notation "logCost" t:max => (1 + Real.log ((t : ℝ) + 2))

/-- Zhang–Xuan v3, (7.2)–(7.3), pp. 26–27. Apply log y ≤ y − 1 at
the square root, then compare its square to 4H. -/
lemma logSqrt (hH : 1 ≤ H M) :
    1 ≤ logCost (T M) ∧ logCost (T M) ≤ 4 * Real.sqrt (H M) := by
  have h0 : 0 ≤ H M := by linarith
  have ht : 1 ≤ (T M : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) (T M); linarith
  refine ⟨le_add_of_nonneg_right (Real.log_nonneg ht), ?_⟩
  let y := Real.sqrt ((T M : ℝ) + 2)
  have hy : 0 < y := Real.sqrt_pos_of_pos (by linarith)
  have hs : y ≤ 2 * Real.sqrt (H M) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt h0]
    norm_num
    exact (ceilingBounds hH).2.2.2
  have hlog : Real.log ((T M : ℝ) + 2) = 2 * Real.log y := by
    have he : y ^ 2 = (T M : ℝ) + 2 := Real.sq_sqrt (by linarith)
    simpa only [he, Nat.cast_ofNat] using Real.log_pow y 2
  rw [hlog]
  linarith [Real.log_le_sub_one_of_pos hy]

/-- §§6.1, 7.1. Square the power that absorbs 4, the scale 1000
and a multiplier with one spare unit. -/
def heightPower (m e : ℕ) := 2 * (e + Nat.clog 2 (4000 * (m + 1)))

/-- Zhang–Xuan v3, pp. 22, 26–27. A single power comparison absorbs a
fixed multiple of the polynomial and logarithmic cost, strictly. -/
theorem smallCost (s m e : ℕ) (hh : ((s : ℝ) + 2) ^ heightPower m e < M.height) :
    1 ≤ H M ∧ (m : ℝ) * ((s : ℝ) + 2) ^ e * logCost (T M) < M.height := by
  let x := (s : ℝ) + 2
  let n := e + Nat.clog 2 (4000 * (m + 1))
  have hx : 1 ≤ x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hh1 : 1 < M.height := lt_of_le_of_lt (one_le_pow₀ hx) hh
  have hH : 1 ≤ H M := by unfold H; linarith
  have hhH : M.height ≤ H M := by unfold H; linarith
  have hs : x ^ n ≤ Real.sqrt (H M) := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul, Nat.mul_comm n]
    exact hh.le.trans hhH
  have hclog : 4000 * ((m : ℝ) + 1) ≤ x ^ Nat.clog 2 (4000 * (m + 1)) := by
    have hc := (Nat.le_pow_clog (by decide : 1 < 2) (4000 * (m + 1))).trans
      (Nat.pow_le_pow_left (by omega : 2 ≤ s + 2) _)
    unfold x
    exact_mod_cast hc
  have hm : 4000 * ((m : ℝ) + 1) * x ^ e ≤ Real.sqrt (H M) := by
    apply le_trans _ hs
    unfold n
    rw [pow_add, mul_comm _ (x ^ e)]
    exact mul_le_mul_of_nonneg_left hclog (by positivity)
  obtain ⟨hl, hu⟩ := logSqrt hH
  have hbound : 1000 * (((m : ℝ) + 1) * x ^ e * logCost (T M)) ≤ H M := calc
    _ = (4000 * ((m : ℝ) + 1) * x ^ e) * (logCost (T M) / 4) := by ring
    _ ≤ Real.sqrt (H M) * Real.sqrt (H M) :=
      mul_le_mul hm (by linarith) (by linarith) (Real.sqrt_nonneg _)
    _ = H M := Real.mul_self_sqrt (by linarith)
  have hp : 0 < x ^ e * logCost (T M) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  refine ⟨hH, ?_⟩
  change (m : ℝ) * x ^ e * logCost (T M) < M.height
  unfold H at hbound
  linarith only [hbound, hp]

/-- Zhang–Xuan v3, §§6.1, 7.1. Use growth once at a fixed exponent,
with no growth hypothesis on the dense input size itself. -/
theorem eventuallySmall {c : ℕ → PointOnCurve} {M : ℕ → Model}
    (hg : Outgrows c M) (m e : ℕ) :
    ∀ᶠ i in atTop, 1 ≤ H (M i) ∧
      (m : ℝ) * (((c i).size : ℝ) + 2) ^ e * logCost (T (M i)) < (M i).height :=
  (hg (heightPower m e)).mono fun i hi => smallCost (c i).size m e hi

/-- Zhang–Xuan v3, Proposition 7.2, (7.3), p. 27. Split the logarithm
of the row bound into the polynomial and scale contributions. -/
lemma logRows (x e A r t : ℕ) (hr : 0 < r) (ht : 1 ≤ t) (hx : 2 ≤ x)
    (h : r ≤ x ^ e * t ^ A) :
    Real.log r ≤ ((A : ℝ) + 1) * (x : ℝ) ^ e * logCost t := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx' : 1 ≤ (x : ℝ) ^ e := one_le_pow₀ hx1
  have hx0 : 0 < (x : ℝ) ^ e := by linarith
  have ht0 : 0 < (t : ℝ) := by linarith
  have hl : 1 ≤ logCost t := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hlog : Real.log t ≤ logCost t := by
    have le := Real.log_le_log ht0 (show (t : ℝ) ≤ (t : ℝ) + 2 by linarith)
    linarith
  have h₁ : Real.log ((x : ℝ) ^ e) ≤ (x : ℝ) ^ e * logCost t :=
    (Real.log_le_sub_one_of_pos hx0).trans
      ((sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right hx0.le hl))
  have h₂ : Real.log t ≤ (x : ℝ) ^ e * logCost t :=
    hlog.trans (le_mul_of_one_le_left (by linarith) hx')
  calc
    _ ≤ Real.log ((x : ℝ) ^ e * (t : ℝ) ^ A) :=
      Real.log_le_log (Nat.cast_pos.mpr hr) (by exact_mod_cast h)
    _ = Real.log ((x : ℝ) ^ e) + (A : ℝ) * Real.log t := by
      rw [Real.log_mul hx0.ne' (pow_pos ht0 A).ne', Real.log_pow (t : ℝ)]
    _ ≤ (x : ℝ) ^ e * logCost t + (A : ℝ) * ((x : ℝ) ^ e * logCost t) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

local notation "scaleFactor" k:max => (q₀ + 2 * labels k + dirs k + 1)

/-- Zhang–Xuan v3, §§6.1, 7.1, pp. 22, 27. Use the same multiplier
for the scale thresholds and the final logarithm bound. -/
lemma largeScale (s k e : ℕ) (hH : 1 ≤ H M)
    (h : (scaleFactor k : ℝ) * ((s : ℝ) + 2) ^ e * logCost (T M) < M.height) :
    2 * labels k ≤ T M ∧ q₀ ≤ T M ∧ 1 ≤ T M / 10 ^ 12 ∧
      ((dirs k : ℝ) + 1) * ((s : ℝ) + 2) ^ e * logCost (T M) ≤ H M := by
  have hx : 1 ≤ ((s : ℝ) + 2) ^ e :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hl := (logSqrt hH).1
  have hh : M.height ≤ H M := by unfold H at *; linarith only [hH]
  have hm : (scaleFactor k : ℝ) ≤ H M := calc
    _ ≤ (scaleFactor k : ℝ) * ((s : ℝ) + 2) ^ e := le_mul_of_one_le_right (by positivity) hx
    _ ≤ _ := (le_mul_of_one_le_right (by positivity) hl).trans (h.le.trans hh)
  have ht : scaleFactor k ≤ T M := by exact_mod_cast hm.trans (ceilingBounds hH).1
  have hq : q₀ ≤ T M := by omega
  refine ⟨by omega, hq, by omega, le_trans ?_ (h.le.trans hh)⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (by linarith only [hl])
  exact_mod_cast (by omega : dirs k + 1 ≤ scaleFactor k)

/-- Zhang–Xuan v3, §§6.1, 7.1, 8.2. Simultaneous estimates (7.3)
and the count and numerical inclusion test for the indices of (8.5). -/
def Estimates (c : PointOnCurve) (U : M.Table) (b k : ℕ) : Prop :=
  let x := c.size + 2
  let t := T M
  let N' := listWidth c.size b k
  let r := Fintype.card (Row U k t N')
  let d := (columns k (ord₀ t)).card
  let C := cap c.size b k
  let E := countPower b k
  2 * labels k ≤ t ∧ q₀ ≤ t ∧ 1 ≤ t / 10 ^ 12 ∧
  d = Nat.choose (ord₀ t + dirs k) (dirs k) ∧ 0 < d ∧ 2 * d ≤ r ∧
  r ≤ x ^ E * t ^ dirs k ∧ (r : ℝ) / d ≤ ((x ^ E : ℕ) : ℝ) ∧ Real.log r ≤ H M ∧
  (coordinates U (C * t)).card ≤ x ^ E * t ^ 4 ∧
  ∀ (n : ℕ) (β : Fin 2 →₀ ℕ) (v : M.StdIndex),
    n + β.degree + ConeBasis.degree U v ≤ max (220 * k) N' * t + 100 * t +
      (2 * M.D + 1) * (x ^ b * t) + (k + 101) * (3 * (t / 10 ^ 12)) →
    n ≤ C * t ∧ (β, v) ∈ coordinates U (C * t)

/-- Zhang–Xuan v3, Proposition 7.2, (7.3) and §8.2, (8.5), pp. 27–29.
Use the original box exponent for the ratio, then enlarge it once for
both counts and logarithmic absorption at this term. -/
theorem countAtTerm (b : ℕ) (hk : 1 ≤ k) (hv : M.Valid c a)
    (hU : M.tables U (((c.size : ℝ) + 2) ^ a)) (hH : 1 ≤ H M)
    (h : (scaleFactor k : ℝ) * ((c.size : ℝ) + 2) ^ countPower b k *
      logCost (T M) < M.height) : Estimates c U b k := by
  obtain ⟨hf, hq, hJ, hlog⟩ := largeScale c.size k (countPower b k) hH h
  have ht := (ceilingBounds hH).2.2.1
  have hd := columnPos k (ord₀ (T M))
  have htwo := twiceColumns hU hk (T M) (listWidth c.size b k)
  have hr0 := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 2) hd) htwo
  obtain ⟨hr, hc⟩ := finiteCounts hv U b hk ht
  have hratio := (ratioBound c.size b k (T M) _ hr).2
  have hpow := Nat.pow_le_pow_right (by omega : 0 < c.size + 2) (absorbCount c.size b k).1
  have hr' := hr.trans (Nat.mul_le_mul_right _ hpow)
  have hc' := hc.trans (Nat.mul_le_mul_right _ hpow)
  refine ⟨hf, hq, hJ, columnCard _ _, hd, htwo, hr', hratio, ?_, hc',
    fitsCoordinates hv U b k (T M)⟩
  have hl := logRows (c.size + 2) (countPower b k) (dirs k) _ (T M) hr0 ht (by omega) hr'
  exact hl.trans (by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hlog)

/-- Zhang–Xuan v3, §§6.1, 7.1, 8.2, pp. 22, 26–29. Intersect the
validity and height tails before quantifying over tables of that term.
The exponent depends only on b and the profile's k. -/
theorem eventuallyCounts (π : Profile) {c : ℕ → PointOnCurve} {M : ℕ → Model} (a b : ℕ)
    (hv : ∀ᶠ i in atTop, (M i).Valid (c i) a) (hg : Outgrows c M) :
    ∀ᶠ i in atTop, ∀ U : (M i).Table, (M i).tables U ((((c i).size : ℝ) + 2) ^ a) →
      Estimates (c i) U b π.k := by
  have hk : 1 ≤ π.k := le_trans (by decide : 1 ≤ 10 ^ 8) π.klarge.le
  filter_upwards [hv, eventuallySmall hg (scaleFactor π.k) (countPower b π.k)]
    with i hi hs
  intro U hU
  apply countAtTerm b hk hi hU hs.1
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hs.2

end SmaleB.RowCounts
