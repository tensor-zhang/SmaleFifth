import SmaleB.Tricanonical
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Standard coordinates of the full tricanonical cone

Zhang–Xuan v3, Proposition 3.1(3), §3.3 and §3.5. Starting from the
given rational table, specialize the finitely many products of a full
coordinate and a generator. Multiplication by the pencil then shifts
indices in both rings, so the same primes work in every degree.
-/

noncomputable section

namespace SmaleB.ConeBasis

open MvPolynomial Filter
open scoped BigOperators

variable {M : Model} {U : M.Table} {P : ℝ}

/-- §3.3, p. 13. Add both pencil exponents to the degree of the lift. -/
def degree (U : M.Table) (v : M.StdIndex) : ℕ :=
  v.1 + v.2.1 + U.degree v.2.2

/-- §3.3. Take a row of the integral projection on all the cone variables. -/
def pencilForm (M : Model) (i : Fin 2) : MvPolynomial M.Index ℤ :=
  M.project X (i.castLE (by decide))

/-- §3.3, p. 13. Lift a standard vector using the integral pencil product. -/
def standardPoly (U : M.Table) (v : M.StdIndex) : M.Poly :=
  MvPolynomial.map (Int.castRingHom ℚ)
    (pencilForm M 0 ^ v.1 * pencilForm M 1 ^ v.2.1) * U.u v.2.2

/-- §3.3. The two maps preserve the projection rows, products and powers. -/
theorem classStandard (U : M.Table) (v : M.StdIndex) :
    M.classOf (standardPoly U v) = M.standard U v := by
  simp only [standardPoly, Model.standard, pencilForm, Model.pencil, Model.project,
    map_mul, map_pow, map_sum, map_intCast, map_X]

/-- §3.3. The pencil forms have degree one and the lift has its table degree. -/
theorem standardHomogeneous (h : M.tables U P) (v : M.StdIndex) :
    (standardPoly U v).IsHomogeneous (degree U v) := by
  have hL (i : Fin 2) : (pencilForm M i).IsHomogeneous 1 := by
    unfold pencilForm Model.project
    apply IsHomogeneous.sum
    intro j _
    simpa using (isHomogeneous_C M.Index (M.proj (i.castLE (by decide)) j)).mul
      (isHomogeneous_X ℤ j)
  have hprod := ((hL 0).pow v.1).mul ((hL 1).pow v.2.1)
  simpa only [standardPoly, degree, one_mul] using
    (hprod.map (Int.castRingHom ℚ)).mul (h.2.1 v.2.2).2.1

section Grading

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Proposition 3.1, §3.3. The integral relations generate a homogeneous ideal over ℚ. -/
theorem idealHomogeneous (hl : M.liftBounds P) :
    M.ideal.IsHomogeneous (homogeneousSubmodule M.Index ℚ) := by
  apply Ideal.homogeneous_span
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨e, he⟩ := (hl.2.1 f hf).1
  exact ⟨e, (mem_homogeneousSubmodule _ _).2 (he.map _)⟩

end Grading

/-- Proposition 3.1(3), p. 10. Use both freeness clauses of the given table. -/
def basisQ (h : M.tables U P) : Module.Basis M.StdIndex ℚ M.R :=
  Module.Basis.mk h.2.2.1 h.2.2.2.1.ge

/-- §3.3. The original vectors and their unit coordinates in the rational basis. -/
theorem basisQ_apply (h : M.tables U P) (v : M.StdIndex) :
    basisQ h v = M.standard U v ∧
    (basisQ h).repr (M.standard U v) = Finsupp.single v 1 := by
  have he : basisQ h v = M.standard U v := Module.Basis.mk_apply _ _ _
  exact ⟨he, he ▸ (basisQ h).repr_self v⟩

/-- §3.3, p. 13. Lift the finite coordinate expansion back to the polynomial ring. -/
theorem expandQ (h : M.tables U P) (F : M.Poly) :
    let c := (basisQ h).repr (M.classOf F)
    F - ∑ v ∈ c.support, c v • standardPoly U v ∈ M.ideal := by
  dsimp only
  apply Ideal.Quotient.eq.mp
  change M.classOf F = M.classOf _
  simp only [map_sum, map_smul, classStandard, ← fun v => (basisQ_apply h v).1]
  exact ((basisQ h).linearCombination_repr _).symm

/-- §3.3, p. 13. Take the homogeneous component of the expansion error in the
ideal, then apply a single basis coordinate to rule out every other degree. -/
theorem degreeQ (h : M.tables U P) (hl : M.liftBounds P)
    {a : ℕ} {F : M.Poly} (hf : F.IsHomogeneous a) {v : M.StdIndex}
    (hv : (basisQ h).repr (M.classOf F) v ≠ 0) : degree U v = a := by
  by_contra hn
  have he := homogeneousComponent_mem_of_mem (idealHomogeneous hl) (expandQ h F) a
  simp only [map_sub, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hf),
    ↓reduceIte, map_sum] at he
  have eq := Ideal.Quotient.eq.mpr he
  change M.classOf F = M.classOf _ at eq
  apply hv
  rw [eq, map_sum, map_sum, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro w _
  rw [map_smul, homogeneousComponent_of_mem
    ((mem_homogeneousSubmodule _ _).2 (standardHomogeneous h w))]
  split_ifs with hw
  · have hne : w ≠ v := fun e => hn (e ▸ hw.symm)
    rw [map_smul, classStandard, map_smul, (basisQ_apply h w).2]
    simp [hne]
  · simp

/-! ## Reduction of scalars and finite vectors (§3.5, p. 15) -/

variable {p : ℕ} [Fact p.Prime] {q r : ℚ} {z t : ZMod p}

/-- The rational cast is the numerator divided by the denominator.
Only use its arithmetic laws when that denominator survives. -/
def Red (q : ℚ) (z : ZMod p) : Prop :=
  (q.den : ZMod p) ≠ 0 ∧ (q : ZMod p) = z

/-- Integers have reduced denominator one. -/
theorem redInt (n : ℤ) : Red (n : ℚ) (n : ZMod p) := by
  simp [Red]

/-- Clear the two invertible denominators in a sum. -/
theorem Red.add (hq : Red q z) (hr : Red r t) : Red (q + r) (z + t) := by
  refine ⟨?_, (Rat.cast_add_of_ne_zero hq.1 hr.1).trans (congrArg₂ (· + ·) hq.2 hr.2)⟩
  intro he
  obtain ⟨k, hk⟩ := Rat.add_den_dvd q r
  apply mul_ne_zero hq.1 hr.1
  rw [← Nat.cast_mul, hk, Nat.cast_mul, he, zero_mul]

/-- Reduction of a product only cancels factors of invertible denominators. -/
theorem Red.mul (hq : Red q z) (hr : Red r t) : Red (q * r) (z * t) := by
  refine ⟨?_, (Rat.cast_mul_of_ne_zero hq.1 hr.1).trans (congrArg₂ (· * ·) hq.2 hr.2)⟩
  intro he
  obtain ⟨k, hk⟩ := Rat.mul_den_dvd q r
  apply mul_ne_zero hq.1 hr.1
  rw [← Nat.cast_mul, hk, Nat.cast_mul, he, zero_mul]

variable {ι A σ : Type*} {s : Finset ι}

/-- Add corresponding residues on a common finite set. -/
theorem redSum {f : ι → ℚ} {g : ι → ZMod p} (h : ∀ i ∈ s, Red (f i) (g i)) :
    Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (redInt (p := p) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- §3.5. All primes larger than the positive denominator suffice for one scalar. -/
theorem eventuallyRed (q : ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Red q (q : ZMod p) := by
  filter_upwards [eventually_gt_atTop q.den] with p hp
  intro _
  exact ⟨fun he => hp.not_ge (Nat.le_of_dvd q.den_pos
    ((ZMod.natCast_eq_zero_iff _ _).mp he)), rfl⟩

variable {a b : A →₀ ℚ} {u w : A →₀ ZMod p}

/-- Test all coordinates, including zeros off the supports. -/
def RedVec (a : A →₀ ℚ) (u : A →₀ ZMod p) : Prop := ∀ i, Red (a i) (u i)

/-- The coefficient formula defines a finite vector even at excluded primes. -/
def residueVec (p : ℕ) [Fact p.Prime] (a : A →₀ ℚ) : A →₀ ZMod p :=
  a.mapRange (fun q : ℚ => (q : ZMod p)) (by simp)

/-- Uniqueness of each reduced entry gives equality and support inclusion. -/
theorem RedVec.eq (h : RedVec a u) :
    u = residueVec p a ∧ u.support ⊆ a.support := by
  have he : u = residueVec p a := Finsupp.ext fun i => (h i).2.symm
  exact ⟨he, he.symm ▸ (show (residueVec p a).support ⊆ a.support from
    Finsupp.support_mapRange)⟩

/-- Vector addition preserves reduction at each index. -/
theorem RedVec.add (ha : RedVec a u) (hb : RedVec b w) : RedVec (a + b) (u + w) :=
  fun i => (ha i).add (hb i)

/-- Scale a vector by any pair of related scalars. -/
theorem RedVec.smul (ha : RedVec a u) (hq : Red q z) : RedVec (q • a) (z • u) :=
  fun i => hq.mul (ha i)

/-- Evaluate the two finite sums at a fixed coordinate. -/
theorem redVecSum {f : ι → A →₀ ℚ} {g : ι → A →₀ ZMod p}
    (h : ∀ i ∈ s, RedVec (f i) (g i)) :
    RedVec (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro j
  rw [Finset.sum_apply', Finset.sum_apply']
  exact redSum fun i hi => h i hi j

/-- The two coordinate units at the same index reduce to one another. -/
theorem redSingle (i : A) :
    RedVec (Finsupp.single i (1 : ℚ)) (Finsupp.single i (1 : ZMod p)) := by
  classical
  intro j
  by_cases h : i = j
  · subst j
    simpa using (redInt (p := p) 1)
  · simpa [h] using (redInt (p := p) 0)

/-- §3.5. Only finitely many entries of a fixed rational vector require tests. -/
theorem eventuallyVec (a : A →₀ ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], RedVec a (residueVec p a) := by
  have hs : ∀ᶠ p : ℕ in atTop, ∀ i ∈ a.support, ∀ [Fact p.Prime],
      Red (a i) (a i : ZMod p) :=
    (eventually_all_finset _).2 fun i _ => eventuallyRed _
  filter_upwards [hs] with p hp
  intro _ i
  change Red (a i) (a i : ZMod p)
  by_cases hi : i ∈ a.support
  · exact hp i hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    simpa using (redInt (p := p) 0)

/-! ## Polynomial coefficients and the cone ideals (§3.5) -/

variable {F H : MvPolynomial σ ℚ} {G K : MvPolynomial σ (ZMod p)}

/-- Compare coefficients at all exponent vectors by the scalar relation. -/
def RedPoly (F : MvPolynomial σ ℚ) (G : MvPolynomial σ (ZMod p)) : Prop :=
  RedVec F.coeff G.coeff

/-- Turn the reduced finite vector on exponents back into a polynomial. -/
def residuePoly (p : ℕ) [Fact p.Prime] (F : MvPolynomial σ ℚ) : MvPolynomial σ (ZMod p) :=
  AddMonoidAlgebra.ofCoeff (residueVec p F.coeff)

/-- §3.5. The support of a fixed polynomial needs only finitely many exclusions. -/
theorem eventuallyPoly (F : MvPolynomial σ ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], RedPoly F (residuePoly p F) :=
  eventuallyVec F.coeff

/-- Mapping integral coefficients gives related polynomials for every prime. -/
theorem redPolyInt (F : MvPolynomial σ ℤ) :
    RedPoly (MvPolynomial.map (Int.castRingHom ℚ) F)
      (MvPolynomial.map (Int.castRingHom (ZMod p)) F) := by
  intro m
  rw [coeff_map, coeff_map]
  exact redInt _

/-- Addition of coefficient vectors is polynomial addition. -/
theorem RedPoly.add (hf : RedPoly F G) (hh : RedPoly H K) : RedPoly (F + H) (G + K) :=
  RedVec.add hf hh

/-- Scale all polynomial coefficients by a related pair. -/
theorem RedPoly.smul (hf : RedPoly F G) (hq : Red q z) : RedPoly (q • F) (z • G) :=
  RedVec.smul hf hq

/-- Take a common finite sum of related polynomials. -/
theorem redPolySum {f : ι → MvPolynomial σ ℚ} {g : ι → MvPolynomial σ (ZMod p)}
    (h : ∀ i ∈ s, RedPoly (f i) (g i)) :
    RedPoly (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m
  rw [coeff_sum, coeff_sum]
  simpa only [Finset.sum_apply'] using
    redVecSum (f := fun i => (f i).coeff) (g := fun i => (g i).coeff) h m

/-- Sum products over the same antidiagonal, allowing cancellation in either ring. -/
theorem RedPoly.mul (hf : RedPoly F G) (hh : RedPoly H K) : RedPoly (F * H) (G * K) := by
  classical
  intro m
  rw [coeff_mul, coeff_mul]
  exact redSum fun i _ => (hf i.1).mul (hh i.2)

/-- §3.5, p. 15. Reduce the given integral equations on the full cone. -/
def idealP (M : Model) (p : ℕ) : Ideal (MvPolynomial M.Index (ZMod p)) :=
  Ideal.span ((MvPolynomial.map (Int.castRingHom (ZMod p))) '' (M.relations : Set _))

/-- The quotient uses all the variables of the complete series. -/
abbrev RingP (M : Model) (p : ℕ) := MvPolynomial M.Index (ZMod p) ⧸ idealP M p

/-- The prime-field algebra map taking a polynomial to its class. -/
def classP (M : Model) (p : ℕ) : MvPolynomial M.Index (ZMod p) →ₐ[ZMod p] RingP M p :=
  Ideal.Quotient.mkₐ (ZMod p) (idealP M p)

/-- §3.5, p. 15. Spread out a fixed ideal membership by excluding the finitely
many denominators appearing in its polynomial multipliers as well. -/
theorem eventuallyMem {F : M.Poly} (hf : F ∈ M.ideal) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ G ∈ idealP M p, RedPoly F G := by
  unfold Model.ideal Ideal.span at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, rfl⟩ := hx
    exact Eventually.of_forall fun p _ =>
      ⟨_, Ideal.subset_span ⟨f, h, rfl⟩, redPolyInt f⟩
  | zero =>
    filter_upwards with p
    intro _
    exact ⟨0, (idealP M p).zero_mem, by simpa using (redPolyInt (p := p)
      (0 : MvPolynomial M.Index ℤ))⟩
  | add x y _ _ ihx ihy =>
    filter_upwards [ihx, ihy] with p hp hq
    intro _
    obtain ⟨f, hf, hr⟩ := hp
    obtain ⟨g, hg, hs⟩ := hq
    exact ⟨_, (idealP M p).add_mem hf hg, hr.add hs⟩
  | smul a x _ ih =>
    filter_upwards [eventuallyPoly a, ih] with p ha hx
    intro _
    obtain ⟨f, hf, hr⟩ := hx
    exact ⟨_, (idealP M p).mul_mem_left (residuePoly p a) hf, RedPoly.mul ha hr⟩

/-- §3.5. Lift the generators and each polynomial multiplier integrally, so
the same ideal expression over ℚ represents the zero class. -/
theorem liftIdeal {G : MvPolynomial M.Index (ZMod p)} (hg : G ∈ idealP M p) :
    ∃ H : MvPolynomial M.Index ℤ, MvPolynomial.map (Int.castRingHom (ZMod p)) H = G ∧
      MvPolynomial.map (Int.castRingHom ℚ) H ∈ M.ideal := by
  unfold idealP Ideal.span at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, h, rfl⟩ := hx
    exact ⟨f, rfl, Ideal.subset_span ⟨f, h, rfl⟩⟩
  | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact M.ideal.zero_mem⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨f, rfl, hf⟩ := ihx
    obtain ⟨g, rfl, hg⟩ := ihy
    refine ⟨f + g, map_add _ _ _, ?_⟩
    rw [map_add]
    exact M.ideal.add_mem hf hg
  | smul a x _ ih =>
    obtain ⟨f, rfl, hf⟩ := ih
    obtain ⟨b, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
      ZMod.intCast_surjective a
    refine ⟨b * f, map_mul _ _ _, ?_⟩
    rw [map_mul]
    exact M.ideal.mul_mem_left _ hf

/-! ## Finite multiplication tests (§3.5, after Lemma 3.3) -/

/-- §3.3. Keep the entire pencil product integral and reduce only the fixed lift. -/
def standardPolyP (U : M.Table) (p : ℕ) [Fact p.Prime] (v : M.StdIndex) :
    MvPolynomial M.Index (ZMod p) :=
  MvPolynomial.map (Int.castRingHom (ZMod p))
    (pencilForm M 0 ^ v.1 * pencilForm M 1 ^ v.2.1) * residuePoly p (U.u v.2.2)

/-- §3.5. The candidate vectors have the same indices as over ℚ. -/
def standardP (U : M.Table) (p : ℕ) [Fact p.Prime] (v : M.StdIndex) : RingP M p :=
  classP M p (standardPolyP U p v)

/-- The integral factor introduces no denominator, whatever the exponents. -/
theorem standardRed (hu : ∀ i, RedPoly (U.u i) (residuePoly p (U.u i)))
    (v : M.StdIndex) : RedPoly (standardPoly U v) (standardPolyP U p v) :=
  (redPolyInt _).mul (hu v.2.2)

/-- §3.5. A single vector both reduces the rational coordinates and gives
a linear combination in the prime-field quotient, before proving freeness there. -/
def Matches (h : M.tables U P) (x : M.R) (y : RingP M p) : Prop :=
  ∃ w : M.StdIndex →₀ ZMod p, RedVec ((basisQ h).repr x) w ∧
    Finsupp.linearCombination (ZMod p) (standardP U p) w = y

variable {h : M.tables U P} {x x' : M.R} {y y' : RingP M p}

/-- The unit vector gives matching standard elements without assuming independence. -/
theorem matchesStandard (h : M.tables U P) (v : M.StdIndex) :
    Matches h (M.standard U v) (standardP U p v) := by
  refine ⟨Finsupp.single v 1, ?_, ?_⟩
  · rw [(basisQ_apply h v).2]
    exact redSingle _
  · rw [Finsupp.linearCombination_single, one_smul]

/-- Add the finite witnesses for two matching pairs. -/
theorem Matches.add (ha : Matches h x y) (hb : Matches h x' y') :
    Matches h (x + x') (y + y') := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨w, hw, rfl⟩ := hb
  exact ⟨u + w, by rw [map_add]; exact hu.add hw, map_add _ _ _⟩

/-- Linearity on both sides allows related scalar multiples. -/
theorem Matches.smul (ha : Matches h x y) (hq : Red q z) : Matches h (q • x) (z • y) := by
  obtain ⟨u, hu, rfl⟩ := ha
  exact ⟨z • u, by rw [map_smul]; exact hu.smul hq, map_smul _ _ _⟩

/-- Sum a finite family of matching pairs, starting from the zero witness. -/
theorem matchesSum {f : ι → M.R} {g : ι → RingP M p}
    (hs : ∀ i ∈ s, Matches h (f i) (g i)) :
    Matches h (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨0, ?_, map_zero _⟩
    rw [map_zero]
    intro i
    simpa using (redInt (p := p) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hs i (by simp)).add (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))

/-- §3.5. Enlarge the reduced support to the rational support, inserting zeros. -/
theorem Matches.expand (ha : Matches h x y) :
    let c := (basisQ h).repr x
    x = ∑ v ∈ c.support, c v • M.standard U v ∧
    y = ∑ v ∈ c.support, (c v : ZMod p) • standardP U p v ∧
    RedVec c (residueVec p c) := by
  obtain ⟨w, hw, he⟩ := ha
  obtain ⟨rfl, hsub⟩ := hw.eq
  refine ⟨?_, he.symm.trans ?_, hw⟩
  · simp only [← fun v => (basisQ_apply h v).1]
    exact ((basisQ h).linearCombination_repr x).symm
  · exact Finsupp.linearCombination_apply_of_mem_supported _
      ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.mpr hsub))

/-- §3.5, p. 15. For one fixed polynomial, reduce the expansion error in
the ideal and add back the finite standard sum. Its class is unchanged. -/
theorem eventuallyMatches (h : M.tables U P) (F : M.Poly) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Matches h (M.classOf F) (classP M p (residuePoly p F)) := by
  let c := (basisQ h).repr (M.classOf F)
  have hu : ∀ᶠ p : ℕ in atTop, ∀ i, ∀ [Fact p.Prime],
      RedPoly (U.u i) (residuePoly p (U.u i)) :=
    eventually_all.2 fun i => eventuallyPoly _
  filter_upwards [eventuallyMem (expandQ h F), eventuallyVec c, hu] with p hm hc hp
  intro _
  obtain ⟨G, hg, hG⟩ := hm
  have hr : RedVec c (residueVec p c) := hc
  have hs : RedPoly (∑ v ∈ c.support, c v • standardPoly U v)
      (∑ v ∈ c.support, residueVec p c v • standardPolyP U p v) :=
    redPolySum fun v _ => (standardRed (U := U) (fun i => hp i) v).smul (hr v)
  have hF := hG.add hs
  rw [sub_add_cancel] at hF
  have he : G + (∑ v ∈ c.support, residueVec p c v • standardPolyP U p v) =
      residuePoly p F := congrArg AddMonoidAlgebra.ofCoeff (RedVec.eq hF).1
  have hz : classP M p G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
  refine ⟨_, hr, ?_⟩
  rw [← he, map_add, hz, zero_add, map_sum]
  simp only [map_smul]
  exact Finsupp.linearCombination_apply_of_mem_supported _
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.mpr hr.eq.2))

/-- §3.5. Only test the finitely many lifts and their products by full coordinates. -/
def Good (h : M.tables U P) (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ i, RedPoly (U.u i) (residuePoly p (U.u i))) ∧
  ∀ (j : M.Index) (i : Fin M.D),
    Matches h (M.classOf (X j * U.u i)) (classP M p (X j * residuePoly p (U.u i)))

/-- §3.5, after Lemma 3.3, p. 15. Collect the finite exceptional sets before
introducing any pencil powers, degree, or varying input polynomial. -/
theorem eventuallyGood (h : M.tables U P) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Good h p := by
  have hu : ∀ᶠ p : ℕ in atTop, ∀ i, ∀ [Fact p.Prime],
      RedPoly (U.u i) (residuePoly p (U.u i)) :=
    eventually_all.2 fun i => eventuallyPoly _
  have hm : ∀ᶠ p : ℕ in atTop, ∀ (j : M.Index) (i : Fin M.D), ∀ [Fact p.Prime],
      Matches h (M.classOf (X j * U.u i)) (classP M p (residuePoly p (X j * U.u i))) :=
    eventually_all.2 fun j => eventually_all.2 fun i => eventuallyMatches h _
  filter_upwards [hu, hm] with p hp htest
  intro _
  refine ⟨fun i => hp i, ?_⟩
  intro j i
  have hx : RedPoly (X j) (X j : MvPolynomial M.Index (ZMod p)) := by
    simpa only [map_X] using redPolyInt (p := p) (X j)
  have he : X j * residuePoly p (U.u i) = residuePoly p (X j * U.u i) :=
    congrArg AddMonoidAlgebra.ofCoeff (RedVec.eq (hx.mul (hp i))).1
  rw [he]
  exact htest j i

/-! ## Propagation in every degree -/

/-- §3.5. Distribute a multiplier over the common finite expansion and
use the matching hypothesis on each standard vector. -/
theorem Matches.mulOfStandard (ha : Matches h x y) {r : M.R} {t : RingP M p}
    (hm : ∀ v, Matches h (r * M.standard U v) (t * standardP U p v)) :
    Matches h (r * x) (t * y) := by
  obtain ⟨hx, hy, hc⟩ := ha.expand
  rw [hx, hy, Finset.mul_sum, Finset.mul_sum]
  apply matchesSum
  intro v _
  rw [mul_smul_comm, mul_smul_comm]
  exact (hm v).smul (hc v)

/-- §3.3, p. 13. Multiplying by a pencil product shifts the two exponents
by the same amounts in both quotients. -/
theorem Matches.pencil (ha : Matches h x y) (a b : ℕ) :
    Matches h (M.pencil 0 ^ a * M.pencil 1 ^ b * x)
      (classP M p (MvPolynomial.map (Int.castRingHom (ZMod p))
        (pencilForm M 0 ^ a * pencilForm M 1 ^ b)) * y) := by
  apply ha.mulOfStandard
  rintro ⟨i, j, ν⟩
  have shift {R : Type} [CommMonoid R] (u v w z e : R) :
      u * v * (w * z * e) = u * w * (v * z) * e := by
    rw [← mul_assoc, mul_mul_mul_comm]
  simpa only [Model.standard, standardP, standardPolyP, pow_add, map_mul, shift] using
    matchesStandard (p := p) h (a + i, b + j, ν)

/-- §3.5. Commute a full variable past the pencil powers, reducing the
calculation to one of the finitely many generator tests. -/
theorem Matches.mulCoord (ha : Matches h x y) (hg : Good h p) (j : M.Index) :
    Matches h (M.classOf (X j) * x) (classP M p (X j) * y) := by
  apply ha.mulOfStandard
  rintro ⟨a, b, ν⟩
  simp only [Model.standard, standardP, standardPolyP, map_mul]
  rw [mul_left_comm (M.classOf _), mul_left_comm (classP M p (X j))]
  simpa only [map_mul] using (hg.2 j ν).pencil a b

/-- §3.5, p. 15. Start at the generator equal to one, then use integer
scaling, addition and multiplication by variables. The prime stays fixed. -/
theorem matchesIntegral (hg : Good h p) (H : MvPolynomial M.Index ℤ) :
    Matches h (M.classOf (MvPolynomial.map (Int.castRingHom ℚ) H))
      (classP M p (MvPolynomial.map (Int.castRingHom (ZMod p)) H)) := by
  have hone : Matches h 1 (1 : RingP M p) := by
    obtain ⟨ν, hν⟩ := h.1
    have hr : RedPoly (1 : M.Poly) (1 : MvPolynomial M.Index (ZMod p)) := by
      simpa using redPolyInt (p := p) (1 : MvPolynomial M.Index ℤ)
    have he : (1 : MvPolynomial M.Index (ZMod p)) = residuePoly p (1 : M.Poly) :=
      congrArg AddMonoidAlgebra.ofCoeff (RedVec.eq hr).1
    simpa [Model.standard, standardP, standardPolyP, hν, ← he] using
      matchesStandard (p := p) h (0, 0, ν)
  induction H using MvPolynomial.induction_on with
  | C n =>
    rw [map_C, map_C, ← mul_one (C _), C_mul', map_smul, map_one,
      ← mul_one (C _), C_mul', map_smul, map_one]
    exact hone.smul (redInt n)
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | mul_X x j hx =>
    rw [mul_comm]
    simp only [map_mul, map_X]
    exact hx.mulCoord hg j

/-- §3.5. Lift a representative to the integers and read its matching
witness as a finite expression in the reduced standard vectors. -/
theorem spanP (hg : Good h p) :
    Submodule.span (ZMod p) (Set.range (standardP U p)) = ⊤ := by
  rw [← Finsupp.range_linearCombination, eq_top_iff]
  intro r _
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨H, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective G
  obtain ⟨w, _, hw⟩ := matchesIntegral hg H
  exact ⟨w, hw⟩

/-! ## Reading coordinates before passing to the quotient -/

/-- §3.5. Extend the residues of rational monomial coordinates linearly
on the polynomial ring, independently of any basis of the quotient. -/
def readP (h : M.tables U P) (p : ℕ) [Fact p.Prime] :
    MvPolynomial M.Index (ZMod p) →ₗ[ZMod p] (M.StdIndex →₀ ZMod p) :=
  (basisMonomials M.Index (ZMod p)).constr (ZMod p) fun m =>
    residueVec p ((basisQ h).repr (M.classOf (monomial m 1)))

/-- §3.5. Integral monomials give the denominator test for every value
prescribed on the monomial basis. -/
theorem readMonomial (hg : Good h p) (m : M.Index →₀ ℕ) :
    RedVec ((basisQ h).repr (M.classOf (monomial m 1))) (readP h p (monomial m 1)) := by
  have hm := matchesIntegral hg (monomial m 1)
  simp only [map_monomial, map_one] at hm
  have he : readP h p (monomial m 1) =
      residueVec p ((basisQ h).repr (M.classOf (monomial m 1))) :=
    (basisMonomials M.Index (ZMod p)).constr_basis (ZMod p)
      (fun n => residueVec p ((basisQ h).repr (M.classOf (monomial n 1)))) m
  rw [he]
  exact hm.expand.2.2

/-- §3.5, p. 15. Expand on the rational monomial support and reduce
term by term. The input polynomials may both depend on the prime. -/
theorem readRed (hg : Good h p) {F : M.Poly} {G : MvPolynomial M.Index (ZMod p)}
    (hr : RedPoly F G) :
    RedVec ((basisQ h).repr (M.classOf F)) (readP h p G) := by
  have he : G = ∑ m ∈ F.support, monomial m (G.coeff m) := by
    refine G.as_sum.trans (Finset.sum_subset (RedVec.eq hr).2 ?_)
    intro m _ hm
    rw [Finsupp.notMem_support_iff.mp hm, map_zero]
  rw [F.as_sum, he, map_sum, map_sum, map_sum]
  apply redVecSum
  intro m _
  simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
    (readMonomial hg m).smul (hr m)

/-- §3.5. Lift the entire ideal expression integrally. Its rational class
is zero, so each of the read coordinates is zero as well. -/
theorem readIdeal (hg : Good h p) {G : MvPolynomial M.Index (ZMod p)}
    (hG : G ∈ idealP M p) : readP h p G = 0 := by
  obtain ⟨H, rfl, hH⟩ := liftIdeal hG
  have hz : M.classOf (MvPolynomial.map (Int.castRingHom ℚ) H) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hH
  have hr := readRed hg (redPolyInt H)
  rw [hz, map_zero] at hr
  ext v
  simpa using (hr v).2.symm

/-- §3.5. The standard representatives have the same unit coordinates
by reduction and uniqueness. -/
theorem readStandard (hg : Good h p) (v : M.StdIndex) :
    readP h p (standardPolyP U p v) = Finsupp.single v 1 := by
  have hr := readRed hg (standardRed hg.1 v)
  rw [classStandard, (basisQ_apply h v).2] at hr
  exact hr.eq.1.trans (redSingle (p := p) v).eq.1.symm

/-- §3.5, p. 15. Read a finite relation in the ideal one coordinate at
a time. The unit vectors force every coefficient to vanish. -/
theorem independentP (hg : Good h p) : LinearIndependent (ZMod p) (standardP U p) := by
  rw [linearIndependent_iff']
  intro s f hf v hv
  have hz : classP M p (∑ i ∈ s, f i • standardPolyP U p i) = 0 := by
    simpa only [map_sum, map_smul, standardP] using hf
  have he := readIdeal hg (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  rw [map_sum] at he
  have he' := DFunLike.congr_fun he v
  rw [Finset.sum_apply', Finset.sum_eq_single_of_mem v hv] at he'
  · simpa [readStandard hg] using he'
  · intro i _ hi
    simp [readStandard hg, hi]

/-- §3.5. The spanning and independence proofs use the same standard family. -/
def basisP (hg : Good h p) : Module.Basis M.StdIndex (ZMod p) (RingP M p) :=
  Module.Basis.mk (independentP hg) (spanP hg).ge

/-- No change of vectors is made when passing to the prime-field basis. -/
theorem basisP_apply (hg : Good h p) (v : M.StdIndex) :
    basisP hg v = standardP U p v :=
  Module.Basis.mk_apply _ _ _

/-- §3.5. An integral lift provides a matching witness, which agrees with
the linear reading map by uniqueness of coefficient residues. -/
theorem reprP (hg : Good h p) (G : MvPolynomial M.Index (ZMod p)) :
    (basisP hg).repr (classP M p G) = readP h p G := by
  obtain ⟨H, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
    ZMod.intCast_surjective G
  obtain ⟨w, hw, he⟩ := matchesIntegral hg H
  have hr := readRed hg (redPolyInt H)
  rw [← he, ← funext (basisP_apply hg), Module.Basis.repr_linearCombination]
  exact hw.eq.1.trans hr.eq.1.symm

/-- §§3.3 and 3.5, pp. 13, 15. A nonzero coordinate comes from a monomial
of the given degree. Its rational coordinate survives the support test. -/
theorem degreeP (hg : Good h p) (hl : M.liftBounds P)
    {a : ℕ} {G : MvPolynomial M.Index (ZMod p)} (hG : G.IsHomogeneous a)
    {v : M.StdIndex} (hv : (basisP hg).repr (classP M p G) v ≠ 0) :
    degree U v = a := by
  rw [reprP hg, G.as_sum, map_sum, Finset.sum_apply'] at hv
  obtain ⟨m, hm, hmv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hn : readP h p (monomial m 1) v ≠ 0 := by
    intro hz
    apply hmv
    rw [show monomial m (G.coeff m) = G.coeff m • monomial m 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, Finsupp.smul_apply, hz, smul_zero]
  have hd : (monomial m (1 : ℚ)).IsHomogeneous a :=
    isWeightedHomogeneous_monomial 1 m 1 (hG (mem_support_iff.mp hm))
  exact degreeQ h hl hd (Finsupp.mem_support_iff.mp
    ((readMonomial hg m).eq.2 (Finsupp.mem_support_iff.mpr hn)))

/-- Zhang–Xuan v3, Proposition 3.1(3), p. 10, §3.3, p. 13, and §3.5
after Lemma 3.3, p. 15. Take one table at the given cost. Specializing
its finite multiplication identities gives a single tail of primes for
the standard bases, coordinate reduction and degree assertions in all degrees. -/
theorem eventuallyBasis {d : PointOnCurve} {a : ℕ} (hm : M.Valid d a) :
    ∃ (U : M.Table) (h : M.tables U (((d.size : ℝ) + 2) ^ a)),
      (∀ F : M.Poly, let c := (basisQ h).repr (M.classOf F)
        F - ∑ v ∈ c.support, c v • standardPoly U v ∈ M.ideal) ∧
      (∀ (e : ℕ) (F : M.Poly), F.IsHomogeneous e →
        ∀ v, (basisQ h).repr (M.classOf F) v ≠ 0 → degree U v = e) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], ∃ hg : Good h p,
        (∀ v, basisP hg v = standardP U p v) ∧
        (∀ G, (basisP hg).repr (classP M p G) = readP h p G) ∧
        (∀ (F : M.Poly) (G : MvPolynomial M.Index (ZMod p)), RedPoly F G →
          RedVec ((basisQ h).repr (M.classOf F)) ((basisP hg).repr (classP M p G))) ∧
        ∀ (e : ℕ) (G : MvPolynomial M.Index (ZMod p)), G.IsHomogeneous e →
          ∀ v, (basisP hg).repr (classP M p G) v ≠ 0 → degree U v = e := by
  obtain ⟨U, h⟩ := hm.freeBasis
  refine ⟨U, h, expandQ h, fun _ _ hf _ hv => degreeQ h hm.bounds hf hv, ?_⟩
  filter_upwards [eventuallyGood h] with p hp
  intro _
  have hg : Good h p := hp
  refine ⟨hg, basisP_apply hg, reprP hg, ?_, fun _ _ hG _ hv => degreeP hg hm.bounds hG hv⟩
  intro F G hr
  rw [reprP hg]
  exact readRed hg hr

end SmaleB.ConeBasis
