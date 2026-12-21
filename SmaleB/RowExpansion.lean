import SmaleB.ConeBasis
import SmaleB.RowCosts
import SmaleB.ResponseTranslation

/-!
# Expansion on the three fixed lists

Zhang–Xuan v3, §§3.3, 3.5, 7.1, (8.8) and (9.1). Choose the lists
before reduction, collect the products in the homogeneous cone basis,
and form all columns before inversion at the target.
-/

noncomputable section
namespace SmaleB.RowExpansion

open MvPolynomial WittJet JetSeparation Filter
open ResponseLift (orders memOrders cardOrders)
open WittDigits (Poly pull value)
open ConeBasis (Good classP basisP standardPolyP)
open RowCost (Fits Joint scaled column width)
open BinomialTail (phiA)

local notation "Idx" k:max => Fin (4 * (k + 1) + 4)
local notation "Witt" k:max p:max => Scalar (4 * (k + 1) + 4) p

variable {M : Model} {U : M.Table} {P : ℝ} {h : M.tables U P}
variable {k p T N N' L₀ d w n : ℕ}

/-- §7.1, p. 26. A label exponent, a b-exponent and a full standard index. -/
abbrev Key (M : Model) (k : ℕ) := (Idx k →₀ ℕ) × (Fin 2 →₀ ℕ) × M.StdIndex

/-- §7.1, list (3). Count both pencil powers and the generator degree. -/
def order (U : M.Table) (x : Key M k) : ℕ :=
  x.1.degree + x.2.1.degree + ConeBasis.degree U x.2.2

/-- (7.1), p. 25. Multiply the ordinary cost by k. -/
def cost (U : M.Table) (x : Key M k) : ℕ :=
  x.1.degree + k * (110 * x.2.1.degree + ConeBasis.degree U x.2.2)

/-- The scaled cost dominates the total ordinary order. -/
theorem orderLeCost (U : M.Table) (hk : 1 ≤ k) (x : Key M k) : order U x ≤ cost U x := by
  unfold order cost
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)) _

/-- A common finite box for all the indices of order at most d. -/
def box (M : Model) (k d : ℕ) : Finset (Key M k) :=
  orders (4 * (k + 1) + 4) d ×ˢ orders 2 d ×ˢ
    Finset.range (d + 1) ×ˢ Finset.range (d + 1) ×ˢ Finset.univ

/-- Each individual degree or power is bounded by the order. -/
theorem memBox {x : Key M k} (hx : order U x ≤ d) : x ∈ box M k d := by
  simp only [box, Finset.mem_product, memOrders, Finset.mem_range, Finset.mem_univ, and_true]
  unfold order ConeBasis.degree at hx
  omega

/-- §7.1, p. 26. The two pencil powers supply two of the four extra directions. -/
theorem cardBox (M : Model) (k d : ℕ) :
    (box M k d).card ≤ M.D * (d + 1) ^ (4 * (k + 1) + 4 + 4) := by
  simp only [box, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  refine (Nat.mul_le_mul (cardOrders _ _) (Nat.mul_le_mul (cardOrders _ _) le_rfl)).trans_eq ?_
  rw [pow_add _ (4 * (k + 1) + 4)]
  ring

/-- The cutoff n is expressed in hundredths of one unit of cost. -/
def costKeys (U : M.Table) (k n : ℕ) : Finset (Key M k) :=
  (box M k (k * n / 100)).filter fun x => 100 * cost U x ≤ k * n

/-- §7.1, lists (1) and (2). The auxiliary box loses no allowed index. -/
theorem memCostKeys (hk : 1 ≤ k) {x : Key M k} :
    x ∈ costKeys U k n ↔ 100 * cost U x ≤ k * n := by
  rw [costKeys, Finset.mem_filter]
  exact and_iff_right_of_imp fun hx => memBox ((orderLeCost U hk x).trans (by omega))

/-- List (3) uses total order in place of cost. -/
def degreeKeys (U : M.Table) (k d : ℕ) : Finset (Key M k) :=
  (box M k d).filter fun x => order U x ≤ d

/-- §7.1, list (3). Every allowed monomial is in the box. -/
theorem memDegreeKeys {x : Key M k} : x ∈ degreeKeys U k d ↔ order U x ≤ d := by
  rw [degreeKeys, Finset.mem_filter]
  exact and_iff_right_of_imp memBox

/-- Zhang–Xuan v3, §7.1, p. 26. One copy per prefactor, even for zero rows. -/
abbrev Row (U : M.Table) (k T N' : ℕ) :=
  ↥(costKeys U k (9997 * T)) ⊕ ↥(costKeys U k (22000 * T)) ⊕
    (Fin 6 × ↥(degreeKeys U k (N' * T)))

/-- The three kinds used to sign responses in (8.8). -/
def kind : Row U k T N' → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- Zhang–Xuan v3, §7.1, pp. 26–27. Bound each of the eight lists by
the same box before introducing the prime. -/
theorem rowCard (U : M.Table) (hk : 1 ≤ k) (T N' : ℕ) :
    let t := max (220 * k) N' * T
    Fintype.card (Row U k T N') ≤ 8 * M.D * (t + 1) ^ (4 * (k + 1) + 4 + 4) := by
  intro t
  have hc (n : ℕ) (hn : n ≤ 22000 * T) : (costKeys U k n).card ≤ (box M k t).card := by
    apply Finset.card_le_card
    intro x hx
    apply memBox
    have hcost := (memCostKeys hk |>.mp hx).trans (Nat.mul_le_mul_left k hn)
    rw [show k * (22000 * T) = 100 * (220 * k * T) by ring] at hcost
    exact (orderLeCost U hk x).trans ((by omega : cost U x ≤ 220 * k * T).trans
      (Nat.mul_le_mul_right T (le_max_left _ _)))
  have hd : (degreeKeys U k (N' * T)).card ≤ (box M k t).card := by
    apply Finset.card_le_card
    exact fun _ hx => memBox ((memDegreeKeys.mp hx).trans (Nat.mul_le_mul_right T (le_max_right _ _)))
  simp only [Row, Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  rw [mul_assoc 8]
  have ha := hc (9997 * T) (by omega)
  have hb := hc (22000 * T) le_rfl
  have hbox := cardBox M k t
  omega

/-- §7.1, pp. 26–27. All label, b and projected exponents through order j. -/
def columns (k j : ℕ) : Finset ((Idx k →₀ ℕ) × (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
  (orders (4 * (k + 1) + 4) j ×ˢ orders 2 j ×ˢ orders 2 j).filter fun δ =>
    δ.1.degree + δ.2.1.degree + δ.2.2.degree ≤ j

/-- Total degree already implies all three individual bounds. -/
theorem memColumns {j : ℕ} {δ : (Idx k →₀ ℕ) × (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)} :
    δ ∈ columns k j ↔ δ.1.degree + δ.2.1.degree + δ.2.2.degree ≤ j := by
  simp only [columns, Finset.mem_filter, Finset.mem_product, memOrders]
  omega

/-- §6.3 and §7.1. Extend the original cone ideal through the digit and label maps. -/
def extendedIdeal (M : Model) (p k : ℕ) : Ideal (Family M p k) :=
  Ideal.map (C : Poly M p k →+* Family M p k)
    (Ideal.map (pull M p k) (Errors.coneIdeal M p))

/-- Take classes after both extensions. -/
def quotient (M : Model) (p k : ℕ) :=
  Ideal.Quotient.mk (R := Family M p k) (extendedIdeal M p k)

/-- Include a Witt polynomial as a constant in both ordinary families. -/
def includeWitt (M : Model) (p k : ℕ) : Witt k p →+* Family M p k :=
  C.comp C

/-- §§3.3, 3.5. Put the full cone variables in the ordinary cone slots. -/
def coneMap (M : Model) (p k : ℕ) : MvPolynomial M.Index (ZMod p) →+* Family M p k :=
  eval₂Hom ((includeWitt M p k).comp C) (fun j => C (X (.inl j)))

/-- Zhang–Xuan v3, §3.5, p. 15. Follow an integral relation through the
two maps. Digit substitution fixes its ordinary variables. -/
theorem coneRelation (p k : ℕ) {r : MvPolynomial M.Index ℤ} (hr : r ∈ M.relations) :
    coneMap M p k (MvPolynomial.map (Int.castRingHom (ZMod p)) r) ∈ extendedIdeal M p k := by
  let y := fun j : M.Index => (X (.inl j) : Errors.Poly M p)
  have hy : SixStep.ev y r ∈ Errors.coneIdeal M p :=
    Ideal.subset_span ⟨r, hr, rfl⟩
  have he := Ideal.mem_map_of_mem (C : Poly M p k →+* Family M p k)
    (Ideal.mem_map_of_mem (pull M p k) hy)
  rw [SixStep.evMap, SixStep.evMap (R := Poly M p k) (S := Family M p k) C] at he
  simp only [y, WittDigits.pull, map_X] at he
  change eval₂ ((includeWitt M p k).comp C) (fun j => C (X (.inl j)))
    (MvPolynomial.map (Int.castRingHom (ZMod p)) r) ∈ _
  rw [eval₂_map, RingHom.ext_int (((includeWitt M p k).comp C).comp
    (Int.castRingHom (ZMod p))) (Int.castRingHom (Family M p k))]
  exact he

/-- §3.5. The preimage of the extended ideal contains the entire reduced ideal. -/
theorem coneCongr (k : ℕ) {F G : MvPolynomial M.Index (ZMod p)}
    (he : classP M p F = classP M p G) :
    quotient M p k (coneMap M p k F) = quotient M p k (coneMap M p k G) := by
  have hle : ConeBasis.idealP M p ≤ (extendedIdeal M p k).comap (coneMap M p k) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r, hr, rfl⟩
    exact coneRelation p k hr
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub (coneMap M p k) F G]
  exact hle (Ideal.Quotient.eq.mp he)

variable [Fact p.Prime]

/-- §3.3, p. 13. Take finite coordinates in the full reduced basis of the given table. -/
def coords (hg : Good h p) (q : M.Index →₀ ℕ) : M.StdIndex →₀ ZMod p :=
  (basisP hg).repr (classP M p (monomial q 1))

/-- §§3.3, 3.5, pp. 13, 15. Every surviving coordinate preserves homogeneous degree. -/
theorem coordsDegree (hg : Good h p) (hl : M.liftBounds P)
    {q : M.Index →₀ ℕ} {v : M.StdIndex} (hv : coords hg q v ≠ 0) :
    ConeBasis.degree U v = q.degree := by
  apply ConeBasis.degreeP hg hl _ hv
  exact isWeightedHomogeneous_monomial 1 q 1 (by rw [Finsupp.degree_eq_weight_one]; rfl)

/-- Zhang–Xuan v3, §§3.3, 3.5, pp. 13, 15. Reconstruct the class in the
cone first, then map the equality of representatives to the extended quotient. -/
theorem coneExpansion (hg : Good h p) (k : ℕ) (q : M.Index →₀ ℕ) :
    quotient M p k (coneMap M p k (monomial q 1)) =
      quotient M p k (∑ v ∈ (coords hg q).support,
        includeWitt M p k (C (coords hg q v)) * coneMap M p k (standardPolyP U p v)) := by
  have he : classP M p (monomial q 1) = classP M p
      (∑ v ∈ (coords hg q).support, coords hg q v • standardPolyP U p v) := by
    have hb (v : M.StdIndex) : classP M p (standardPolyP U p v) = basisP hg v :=
      (ConeBasis.basisP_apply hg v).symm
    simp only [map_sum, map_smul, hb]
    exact ((basisP hg).linearCombination_repr _).symm
  rw [coneCongr k he]
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, coneMap, eval₂Hom_C,
    RingHom.comp_apply]

/-- Restrict an ordinary exponent to the cone and b summands. -/
def parts (m : Errors.Ordinary M →₀ ℕ) : (M.Index →₀ ℕ) × (Fin 2 →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp m

/-- (7.1), p. 25. Split the total degree and the cost along the same disjoint union. -/
theorem partsSpec (hk : 1 ≤ k) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ) :
    m.degree = (parts m).1.degree + (parts m).2.degree ∧
    scaled k I m = I.degree + k * ((parts m).1.degree + 110 * (parts m).2.degree) := by
  rw [(RowCost.scaledSpec hk I m).1]
  simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_two]
  exact ⟨rfl, rfl⟩

/-- The label and b powers outside the ordinary cone. -/
def outside (M : Model) (p : ℕ) (I : Idx k →₀ ℕ) (β : Fin 2 →₀ ℕ) : Family M p k :=
  monomial I 1 * C (X (.inr 0) ^ β 0 * X (.inr 1) ^ β 1)

/-- §7.1. The standard monomial before the scale and the list prefactor. -/
def term (U : M.Table) (p : ℕ) [Fact p.Prime] (x : Key M k) : Family M p k :=
  outside M p x.1 x.2.1 * coneMap M p k (standardPolyP U p x.2.2)

/-- §7.1, p. 26. Separate a monomial in the polynomial ring by splitting
the ordinary product, including its factors of exponent zero. -/
theorem splitMonomial (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ) (g : Witt k p) :
    (monomial I (monomial m g) : Family M p k) =
      includeWitt M p k g * outside M p I (parts m).2 *
        coneMap M p k (monomial (parts m).1 1) := by
  unfold outside coneMap
  rw [eval₂Hom_monomial, monomial_eq, monomial_eq (s := m),
    monomial_eq (s := I)]
  rw [Finsupp.prod_fintype m _ (by simp), Fintype.prod_sum_type, Fin.prod_univ_two,
    Finsupp.prod_fintype (parts m).1 _ (by simp)]
  simp only [map_one, one_mul, map_mul, map_prod, map_pow, includeWitt, RingHom.comp_apply]
  have hc (j : M.Index) : (parts m).1 j = m (.inl j) := rfl
  have hb (i : Fin 2) : (parts m).2 i = m (.inr i) := rfl
  simp only [hc, hb]
  ring

/-- §7.1. Realize a finite family by multiplying its Witt coefficients
by the indicated standard monomials and adding in the polynomial ring. -/
def realize (U : M.Table) (p k : ℕ) [Fact p.Prime] :
    (Key M k →₀ Witt k p) →+ Family M p k :=
  Finsupp.liftAddHom fun x =>
    (AddMonoidHom.mulRight (term U p x)).comp (includeWitt M p k).toAddMonoidHom

/-- Realization of a family supported at a single index. -/
theorem realizeSingle (U : M.Table) (x : Key M k) (g : Witt k p) :
    realize U p k (Finsupp.single x g) = includeWitt M p k g * term U p x := by
  rw [realize, Finsupp.liftAddHom_apply_single]
  rfl

/-- Enlarge the summation to a fixed list by inserting all its zero entries. -/
theorem realizeOver (U : M.Table) {a : Key M k →₀ Witt k p} {S : Finset (Key M k)}
    (ha : a.support ⊆ S) :
    realize U p k a = ∑ x ∈ S, includeWitt M p k (a x) * term U p x := by
  rw [realize, Finsupp.liftAddHom_apply]
  refine Finset.sum_subset ha ?_
  intro x _ hx
  rw [Finsupp.notMem_support_iff.mp hx]
  exact map_zero _

/-- §7.1. Insert a whole Witt coefficient at every standard coordinate of this monomial. -/
def atom (hg : Good h p) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ)
    (g : Witt k p) : Key M k →₀ Witt k p :=
  let c := coords hg (parts m).1
  ∑ v ∈ c.support, Finsupp.single (I, (parts m).2, v) (C (c v) * g)

/-- §§3.3, 7.1. Factor the common label, b and Witt parts out of the cone expansion. -/
theorem atomEq (hg : Good h p) (I : Idx k →₀ ℕ) (m : Errors.Ordinary M →₀ ℕ)
    (g : Witt k p) :
    quotient M p k (realize U p k (atom hg I m g)) =
      quotient M p k (monomial I (monomial m g)) := by
  rw [splitMonomial, map_mul (quotient M p k), coneExpansion hg, ← map_mul]
  apply congrArg (quotient M p k)
  simp only [atom, map_sum, realizeSingle, term, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Collect twice, first indexing each label coefficient and then its ordinary support. -/
def collect (hg : Good h p) (F : Family M p k) : Key M k →₀ Witt k p :=
  ∑ I ∈ F.support, ∑ m ∈ (F.coeff I).support, atom hg I m ((F.coeff I).coeff m)

/-- Zhang–Xuan v3, §7.1, p. 26, and (9.1), p. 31. Reconstruct in the
extended quotient by summing the original ordinary and label expansions. -/
theorem collectEq (hg : Good h p) (F : Family M p k) :
    quotient M p k (realize U p k (collect hg F)) = quotient M p k F := by
  simp only [collect, map_sum, atomEq hg]
  conv_rhs => rw [F.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [← map_sum, ← map_sum, ← MvPolynomial.as_sum]

variable {F G : Family M p k} {x : Key M k} {e : Idx k × Fin 2 →₀ ℕ}

/-- A surviving Witt coefficient in an atom comes from the same exponent
of the input and a nonzero cone coordinate at that index. -/
theorem atomWitness (hg : Good h p) {I : Idx k →₀ ℕ} {m : Errors.Ordinary M →₀ ℕ}
    {g : Witt k p} (he : (atom hg I m g x).coeff e ≠ 0) :
    ∃ v, x = (I, (parts m).2, v) ∧ coords hg (parts m).1 v ≠ 0 ∧ g.coeff e ≠ 0 := by
  simp only [atom, Finset.sum_apply', coeff_sum] at he
  obtain ⟨v, hv, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finsupp.single_apply] at hn
  split at hn
  next hx =>
    rw [coeff_C_mul] at hn
    exact ⟨v, hx.symm, Finsupp.mem_support_iff.mp hv, right_ne_zero_of_mul hn⟩
  next => simp at hn

/-- Zhang–Xuan v3, §§3.5, 7.1, pp. 15, 26. Trace a surviving coefficient
through both sums. The very same input gives the b-exponent and cone degree. -/
theorem collectWitness (hg : Good h p) (hl : M.liftBounds P)
    (he : (collect hg F x).coeff e ≠ 0) :
    ∃ m, Occurs F x.1 m e ∧ (parts m).2 = x.2.1 ∧
      (parts m).1.degree = ConeBasis.degree U x.2.2 := by
  simp only [collect, Finset.sum_apply', coeff_sum] at he
  obtain ⟨I, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨v, rfl, hv, hn⟩ := atomWitness hg hm
  exact ⟨m, hn, rfl, (coordsDegree hg hl hv).symm⟩

/-- (7.1), p. 25. A single occurrence preserves both cost and order. -/
theorem transfer (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k)
    (he : (collect hg F x).coeff e ≠ 0) :
    ∃ m, Occurs F x.1 m e ∧ cost U x = scaled k x.1 m ∧ order U x = x.1.degree + m.degree := by
  obtain ⟨m, hm, hb, hd⟩ := collectWitness hg hl he
  obtain ⟨hdeg, hcost⟩ := partsSpec hk x.1 m
  refine ⟨m, hm, ?_, ?_⟩
  · rw [cost, hcost, hb, hd, Nat.add_comm (ConeBasis.degree U x.2.2)]
  · rw [order, hdeg, hb, hd, Nat.add_assoc, Nat.add_comm x.2.1.degree]

/-- A nonzero Witt polynomial has a nonzero coefficient. -/
theorem supportWitness (hg : Good h p) (hx : x ∈ (collect hg F).support) :
    ∃ e, (collect hg F x).coeff e ≠ 0 := by
  by_contra! hz
  apply Finsupp.mem_support_iff.mp hx
  ext e
  exact hz e

/-- §7.1, lists (1) and (2). The cost test holds on the collected support. -/
theorem costSupport (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k) (hf : Fits n F) :
    (collect hg F).support ⊆ costKeys U k n := by
  intro x hx
  obtain ⟨e, he⟩ := supportWitness hg hx
  obtain ⟨m, hm, hc, _⟩ := transfer hg hl hk he
  rw [memCostKeys hk, hc]
  exact hf _ _ _ hm

/-- Zhang–Xuan v3, §7.1 and (9.1), pp. 26, 31. Bound the support by
ordinary order and bound every surviving coefficient by its input Witt weight. -/
theorem jointSupport (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k)
    (hf : Joint d w F) :
    (collect hg F).support ⊆ degreeKeys U k d ∧ ∀ x, degreeLE (collect hg F x) w := by
  have bound (x : Key M k) (e : Idx k × Fin 2 →₀ ℕ) (he : (collect hg F x).coeff e ≠ 0) :
      order U x ≤ d ∧ weight p e ≤ w := by
    obtain ⟨m, hm, _, ho⟩ := transfer hg hl hk he
    rw [ho]
    exact hf _ _ _ hm
  refine ⟨?_, fun x e he => (bound x e (mem_support_iff.mp he)).2⟩
  intro x hx
  obtain ⟨e, he⟩ := supportWitness hg hx
  exact memDegreeKeys.mpr (bound x e he).1

/-- (9.1), p. 31. Insert the sign and divide the collected coefficient by L₀. -/
def normalized (hg : Good h p) (L₀ : ℕ) (σ : ZMod p) (F : Family M p k) (x : Key M k) :
    Witt k p :=
  C (σ * (L₀ : ZMod p)⁻¹) * collect hg F x

/-- Multiplication by a constant cannot add a new Witt exponent. -/
theorem normalizedDegree (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k)
    (hf : Joint d w F) (L₀ : ℕ) (σ : ZMod p) (x : Key M k) :
    degreeLE (normalized hg L₀ σ F x) w := by
  intro e he
  rw [mem_support_iff, normalized, coeff_C_mul] at he
  exact (jointSupport hg hl hk hf).2 x e (mem_support_iff.mpr (right_ne_zero_of_mul he))

/-- §7.1. Sum on the full list, including the scale on each unsigned monomial. -/
def block (U : M.Table) (L₀ : ℕ) (S : Finset (Key M k)) (a : ↥S → Witt k p) :
    Family M p k :=
  ∑ x : S, includeWitt M p k (a x) * includeWitt M p k (C (L₀ : ZMod p)) * term U p x.val

/-- Zhang–Xuan v3, §7.1 and (9.1), pp. 26, 31. Cancel the nonzero
scale in the prime field and reconstruct over a superset of the support. -/
theorem blockEq (hg : Good h p) (hL : (L₀ : ZMod p) ≠ 0) (σ : ZMod p)
    {S : Finset (Key M k)} (hs : (collect hg F).support ⊆ S) :
    quotient M p k (block U L₀ S (fun x => normalized hg L₀ σ F x.val)) =
      quotient M p k (includeWitt M p k (C σ) * F) := by
  have he : block U L₀ S (fun x => normalized hg L₀ σ F x.val) =
      includeWitt M p k (C σ) * realize U p k (collect hg F) := by
    rw [block, realizeOver U hs, ← Finset.sum_coe_sort S, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hc : includeWitt M p k (C (σ * (L₀ : ZMod p)⁻¹)) *
        includeWitt M p k (C (L₀ : ZMod p)) = includeWitt M p k (C σ) := by
      rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ hL, mul_one]
    rw [normalized, map_mul, mul_right_comm _ _ (includeWitt M p k (C (L₀ : ZMod p))), hc,
      mul_assoc]
  rw [he, map_mul, collectEq, map_mul]

/-- (9.1), p. 31. The six numerators enter with a single minus sign. -/
def entry (hg : Good h p) (T N' L₀ : ℕ) (F G : Family M p k)
    (H : Fin 6 → Family M p k) : Row U k T N' → Witt k p
  | .inl x => normalized hg L₀ 1 F x.val
  | .inr (.inl x) => normalized hg L₀ 1 G x.val
  | .inr (.inr (i, x)) => normalized hg L₀ (-1) (H i) x.val

/-- §9, (9.1). Keep all eight equalities before inserting the prefactors. -/
def Blocks (U : M.Table) (T N' L₀ : ℕ) (a : Row U k T N' → Witt k p)
    (F G : Family M p k) (H : Fin 6 → Family M p k) : Prop :=
  quotient M p k (block U L₀ (costKeys U k (9997 * T)) (fun x => a (.inl x))) =
    quotient M p k F ∧
  quotient M p k (block U L₀ (costKeys U k (22000 * T)) (fun x => a (.inr (.inl x)))) =
    quotient M p k G ∧
  ∀ i, quotient M p k (block U L₀ (degreeKeys U k (N' * T))
    (fun x => a (.inr (.inr (i, x))))) = quotient M p k (-H i)

/-- Zhang–Xuan v3, §7.1 and (9.1), pp. 26, 31. Use the two cost lists
and six order lists, with one Witt weight bound on all entries. -/
theorem entrySpec (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k)
    (hL : (L₀ : ZMod p) ≠ 0) {H : Fin 6 → Family M p k}
    (hf : Fits (9997 * T) F) (hg' : Fits (22000 * T) G)
    (hF : Joint (N' * T) (2 * T * p) F) (hG : Joint (N' * T) (2 * T * p) G)
    (hH : ∀ i, Joint (N' * T) (2 * T * p) (H i)) :
    let a := entry hg T N' L₀ F G H
    Blocks U T N' L₀ a F G H ∧ ∀ r, degreeLE (a r) (2 * T * p) := by
  intro a
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · refine (blockEq hg hL 1 (costSupport hg hl hk hf)).trans ?_
    rw [map_one, map_one, one_mul]
  · refine (blockEq hg hL 1 (costSupport hg hl hk hg')).trans ?_
    rw [map_one, map_one, one_mul]
  · intro i
    refine (blockEq hg hL (-1) (jointSupport hg hl hk (hH i)).1).trans ?_
    rw [map_neg C, map_one, map_neg (includeWitt M p k), map_one]
    exact congrArg (quotient M p k) (by ring)
  · rintro (x | x | ⟨i, x⟩)
    · exact normalizedDegree hg hl hk hF L₀ 1 x.val
    · exact normalizedDegree hg hl hk hG L₀ 1 x.val
    · exact normalizedDegree hg hl hk (hH i) L₀ (-1) x.val

/-- §7.1, list (3). Clear the same power of the pulled-back chart denominator. -/
def denominator (M : Model) (p k N T : ℕ) : Family M p k :=
  C (pull M p k (Errors.substChart M p (LocalChart.lambda M p))) ^ (N * T)

/-- §7.1, list (2). Keep the full first projection power outside the expansion. -/
def secondFactor (M : Model) (p k T : ℕ) : Family M p k :=
  C (M.project (fun j => (X (.inl j) : Poly M p k)) 0) ^ (100 * T)

/-- Zhang–Xuan v3, §7.1, p. 26. Each unsigned row contains L₀. Clearing Λ
leaves only the error power in front of a third-list monomial. -/
def clearedRow (U : M.Table) (p k T N N' L₀ : ℕ) [Fact p.Prime] :
    Row U k T N' → Family M p k
  | .inl x => denominator M p k N T * includeWitt M p k (C (L₀ : ZMod p)) * term U p x.val
  | .inr (.inl x) => denominator M p k N T * secondFactor M p k T *
      includeWitt M p k (C (L₀ : ZMod p)) * term U p x.val
  | .inr (.inr (i, x)) => error M p k i ^ (3 * (T / 10^12)) *
      includeWitt M p k (C (L₀ : ZMod p)) * term U p x.val

/-- (8.8), p. 30. Apply the response signs to the unsigned rows. -/
def signed (U : M.Table) (T N N' L₀ : ℕ) (a : Row U k T N' → Witt k p) : Family M p k :=
  ∑ r, (if kind r = 0 then 1 else -1) * includeWitt M p k (a r) * clearedRow U p k T N N' L₀ r

/-- Zhang–Xuan v3, (8.8), p. 30. Split the two disjoint sums and the
six copies of the third list, taking each common prefactor outside. -/
theorem signedBlocks (U : M.Table) (T N N' L₀ : ℕ) (a : Row U k T N' → Witt k p) :
    signed U T N N' L₀ a = denominator M p k N T *
      (block U L₀ (costKeys U k (9997 * T)) (fun x => a (.inl x)) -
       secondFactor M p k T * block U L₀ (costKeys U k (22000 * T)) (fun x => a (.inr (.inl x)))) -
      ∑ i, error M p k i ^ (3 * (T / 10^12)) *
        block U L₀ (degreeKeys U k (N' * T)) (fun x => a (.inr (.inr (i, x)))) := by
  rw [signed, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have distribute {A : Type} [CommRing A] (l a q b c : A) :
      l * (a - q * b) - c = l * a + (-(l * q * b) + -c) := by ring
  have negSum {A ι : Type} [CommRing A] [Fintype ι] (f : ι → A) :
      -(∑ i, f i) = ∑ i, -f i := (Finset.sum_neg_distrib f).symm
  rw [distribute (denominator M p k N T)]
  simp only [kind, clearedRow, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    ↓reduceIte, block, Finset.mul_sum, negSum (A := Family M p k)]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
  · apply Finset.sum_congr rfl
    intro x _
    ring
  · apply Finset.sum_congr rfl
    intro x _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    ring

/-- Zhang–Xuan v3, (8.8) and (9.1), pp. 30–31. The two minus signs
on the error blocks cancel. Use the quotient kernel without dividing by Λ. -/
theorem signedEq {a : Row U k T N' → Witt k p} {H : Fin 6 → Family M p k}
    {R : Family M p k} (ha : Blocks U T N' L₀ a F G H)
    (hr : denominator M p k N T * (F - secondFactor M p k T * G) +
      (∑ i, error M p k i ^ (3 * (T / 10^12)) * H i) + R ∈ extendedIdeal M p k) :
    signed U T N N' L₀ a + R ∈ extendedIdeal M p k := by
  obtain ⟨h₁, h₂, h₃⟩ := ha
  rw [signedBlocks]
  have sign {A : Type} [CommRing A] (b : A) (f g : Fin 6 → A) :
      b - (∑ i, f i * -g i) = b + ∑ i, f i * g i := by
    simp only [mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [← sign _ (fun i => error M p k i ^ (3 * (T / 10^12))) H] at hr
  replace hr := (Ideal.Quotient.eq_zero_iff_mem (R := Family M p k)
    (I := extendedIdeal M p k)).mpr hr
  apply (Ideal.Quotient.eq_zero_iff_mem (R := Family M p k) (I := extendedIdeal M p k)).mp
  unfold quotient at h₁ h₂ h₃
  simp only [map_add, map_sub, map_mul, map_sum, h₁, h₂, h₃] at hr ⊢
  exact hr

/-- Zhang–Xuan v3, (6.9), (8.8) and (9.1), pp. 24–25, 30–31. Retain one
cleared identity and its remainder, the eight equations and signed test
for each column, and both inclusive jet tests at every allowed center. -/
def Expansion (U : M.Table) (T N N' L₀ : ℕ) (A B₀ : Family M p k)
    (H : Fin 6 → Family M p k) (R' : Family M p k)
    (W : Matrix ↥(columns k (T / 10^12 / 2)) (Row U k T N') (Witt k p)) : Prop :=
  denominator M p k N T * (secondFactor M p k T * B₀ - A) -
    ((∑ i, error M p k i ^ (3 * (T / 10^12)) * H i) + R') ∈ extendedIdeal M p k ∧
  (∀ z, (∀ t, eval z (DigitLabel.equation M k t) = 0) → Vanishing T z R') ∧
  ∀ δ : ↥(columns k (T / 10^12 / 2)),
    let V := column M p δ.val.1 δ.val.2.1 δ.val.2.2
    (∀ r, degreeLE (W δ r) (2 * T * p)) ∧
    Blocks U T N' L₀ (W δ) (V * A) (V * B₀) (fun i => V * H i) ∧
    signed U T N N' L₀ (W δ) + V * R' ∈ extendedIdeal M p k ∧
    ∀ z, (∀ t, eval z (DigitLabel.equation M k t) = 0) → Vanishing T z (V * R')

/-- Zhang–Xuan v3, Proposition 9.1, (9.1), p. 31. Assemble a matrix of
ordinary column products before target inversion. The same representatives
work for all columns and centers, including those with vanishing entries. -/
theorem expandProducts (hg : Good h p) (hl : M.liftBounds P) (hk : 1 ≤ k)
    (hL : (L₀ : ZMod p) ≠ 0) {A B₀ R' : Family M p k} {H : Fin 6 → Family M p k}
    (hid : denominator M p k N T * (secondFactor M p k T * B₀ - A) -
      ((∑ i, error M p k i ^ (3 * (T / 10^12)) * H i) + R') ∈ extendedIdeal M p k)
    (hr : ∀ z, (∀ t, eval z (DigitLabel.equation M k t) = 0) → Vanishing T z R')
    (hv : ∀ (α : Idx k →₀ ℕ) (β η : Fin 2 →₀ ℕ),
      α.degree + β.degree + η.degree ≤ T / 10^12 / 2 →
      let V := column M p α β η
      Fits (9997 * T) (V * A) ∧ Fits (22000 * T) (V * B₀) ∧
      Joint (N' * T) (2 * T * p) (V * A) ∧ Joint (N' * T) (2 * T * p) (V * B₀) ∧
      (∀ i, Joint (N' * T) (2 * T * p) (V * H i)) ∧
      denominator M p k N T * (V * A - secondFactor M p k T * (V * B₀)) +
        (∑ i, error M p k i ^ (3 * (T / 10^12)) * (V * H i)) + V * R' ∈ extendedIdeal M p k ∧
      ∀ z, (∀ t, eval z (DigitLabel.equation M k t) = 0) → Vanishing T z (V * R')) :
    ∃ W, Expansion U T N N' L₀ A B₀ H R' W := by
  let W : Matrix ↥(columns k (T / 10^12 / 2)) (Row U k T N') (Witt k p) :=
    Matrix.of fun δ =>
      let V := column M p δ.val.1 δ.val.2.1 δ.val.2.2
      entry hg T N' L₀ (V * A) (V * B₀) (fun i => V * H i)
  refine ⟨W, hid, hr, ?_⟩
  intro δ V
  obtain ⟨hf, hg', hF, hG, hH, hs, hvR⟩ := hv δ.val.1 δ.val.2.1 δ.val.2.2
    (memColumns.mp δ.property)
  obtain ⟨ha, hw⟩ := entrySpec hg hl hk hL hf hg' hF hG hH
  exact ⟨hw, ha, signedEq ha hs, hvR⟩

/-- Zhang–Xuan v3, §7.1, p. 26, and (9.1), p. 31. Apply the product
bounds once to the given pair. Fix H and R' before expanding any column,
and retain the two target evaluations of these same chart data. -/
theorem expandAtPrime (π : Profile) {c : PointOnCurve} {a : ℕ} (b T : ℕ)
    (hv : M.Valid c a) {h : M.tables U (((c.size : ℝ) + 2) ^ a)}
    {z : Idx π.k → ℤ}
    (hz : (fun i => eval z (DigitLabel.input π.k i)) =
      ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ l, eval z (DigitLabel.equation M π.k l) = 0)
    (ht : 2 * (4 * (π.k + 1) + 4) ≤ T)
    (hp : 1000 ≤ p)
    (hgood : max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs) < p)
    (hg : Good h p) (hL : (L₀ : ZMod p) ≠ 0)
    {A₀ : Fin 2 → LocalChart.Poly M p} (ha : LocalChart.Representatives M p A₀)
    (hd : Errors.Decomposition M p ((c.size + 2) ^ b) A₀) :
    let k := π.k
    let N := (c.size + 2) ^ b
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    let N' := width L k
    let Y := M.project (fun j => (X (.inl j) : Poly M p k))
    let chart := fun F => pull M p k (Errors.substChart M p F)
    let Λ := chart (LocalChart.lambda M p)
    let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
    let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
    let Pᵦ := Y 0 ^ 100 * B'
    let A := separate T (JetSeparation.transfer (phiA T Pₐ Pᵦ))
    let B₀ := separate T (JetSeparation.transfer (B' ^ T))
    let ε := value M p z
    let ε' := eval₂Hom ε (fun i => (z i : ZMod p))
    ε Λ ≠ 0 ∧ ε' A = ε Pₐ ^ T ∧ ε' A ≠ 0 ∧
    ∃ H R' W, Expansion U T N N' L₀ A B₀ H R' W := by
  intro k N L N' Y chart Λ Pₐ B' Pᵦ A B₀ ε ε'
  obtain ⟨_, _, _, _, _, hΛ, hA, hne, _, _, H, R', hid, hr, hv'⟩ :=
    RowCost.rowProducts π b T hv hz heq ht hp hgood ha hd
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 10^8) π.klarge.le
  exact ⟨hΛ, hA, hne, H, R', expandProducts (A := A) (B₀ := B₀) (H := H) (R' := R')
    (N := N) (T := T) (N' := N') hg hv.bounds hk hL hid hr hv'⟩

/-- Zhang–Xuan v3, §§3.5, 7.1 and (9.1), pp. 15, 26–27, 31. The table,
scale and both finite index sets precede the prime. Intersect the single
table and availability tails with the fixed numerical lower bounds. -/
theorem eventuallyExpansion (π : Profile) {c : PointOnCurve} {a : ℕ} (b T : ℕ)
    (hv : M.Valid c a) (h : M.tables U (((c.size : ℝ) + 2) ^ a))
    {z : Idx π.k → ℤ}
    (hz : (fun i => eval z (DigitLabel.input π.k i)) =
      ![M.X 0, M.X 1, M.X 2, M.X 3, 0, 0, 0])
    (heq : ∀ l, eval z (DigitLabel.equation M π.k l) = 0)
    (ht : 2 * (4 * (π.k + 1) + 4) ≤ T) (hL : 0 < L₀)
    (hav : Errors.Available M ((c.size + 2) ^ b)) :
    let k := π.k
    let N := (c.size + 2) ^ b
    let L := (c.size + 2) ^ (b + 13 + Nat.clog 2 (k + 2))
    let N' := width L k
    let t := max (220 * k) N' * T
    0 < N ∧ N ≤ L ∧ 0 < N' ∧
    Fintype.card (Row U k T N') ≤ 8 * M.D * (t + 1) ^ (4 * (k + 1) + 4 + 4) ∧
    max (220 * k) N' ≤ 256 * L ∧ 256 * L ≤ (c.size + 2) ^ (b + 21 + Nat.clog 2 (k + 2)) ∧
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p ∧ (L₀ : ZMod p) ≠ 0 ∧
      ∃ A₀ : Fin 2 → LocalChart.Poly M p, LocalChart.Representatives M p A₀ ∧
        Errors.Decomposition M p N A₀ ∧
        let Y := M.project (fun j => (X (.inl j) : Poly M p k))
        let chart := fun F => pull M p k (Errors.substChart M p F)
        let Λ := chart (LocalChart.lambda M p)
        let Pₐ := (M.c : Poly M p k) * chart (A₀ 0)
        let B' := X (.inr 0) * chart (A₀ 0) + X (.inr 1) * chart (A₀ 1)
        let Pᵦ := Y 0 ^ 100 * B'
        let A := separate T (JetSeparation.transfer (phiA T Pₐ Pᵦ))
        let B₀ := separate T (JetSeparation.transfer (B' ^ T))
        let ε := value M p z
        let ε' := eval₂Hom ε (fun i => (z i : ZMod p))
        ε Λ ≠ 0 ∧ ε' A = ε Pₐ ^ T ∧ ε' A ≠ 0 ∧
        ∃ H R' W, Expansion U T N N' L₀ A B₀ H R' W := by
  intro k N L N' t
  have hk : 1 ≤ k := le_trans (by decide : 1 ≤ 10^8) π.klarge.le
  obtain ⟨hn, hnl, hn', hmax, hpow⟩ := RowCost.widthEstimate c.size b k
  refine ⟨hn, hnl, hn', rowCard U hk T N', hmax, hpow, ?_⟩
  unfold Errors.Available at hav
  filter_upwards [ConeBasis.eventuallyGood h, hav, eventually_ge_atTop 1000,
    eventually_gt_atTop L₀,
    eventually_gt_atTop (max M.c (max (M.X 0).natAbs (eval M.X M.minor).natAbs))]
    with p hg hp hp₀ hLp hgood
  intro hprime
  have hu : (L₀ : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff L₀ p).mp (Nat.not_dvd_of_pos_of_lt hL hLp)
  obtain ⟨A₀, ha, hd⟩ := hp hprime.out
  exact ⟨hg, hu, A₀, ha, hd, expandAtPrime π b T hv hz heq ht hp₀ hgood hg hu ha hd⟩

end SmaleB.RowExpansion
