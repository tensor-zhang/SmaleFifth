import SmaleB.ProductJets
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic

/-! # §6.2. The six errors in coordinates before digit substitution

The seven Witt inputs are X₀,...,X₃,u,w₁,w₂. Pulling the first four back by
(6.2) preserves the filtration at integral centers. Ordinary coefficients use
the full cone coordinates and two additional variables b₀,b₁. We clear one
common power of Λ and take the equality modulo the cone relations.
-/
noncomputable section
namespace SmaleB
open MvPolynomial Filter

namespace Errors
abbrev Ordinary (M : Model) := LocalChart.Coord M ⊕ Fin 2
abbrev Poly (M : Model) (p : ℕ) := MvPolynomial (Ordinary M) (WittJet.Scalar 7 p)

variable (M : Model) (p : ℕ)

def slot (i : Fin 7) (j : Fin 2) : Poly M p := C (X (i, j))
def coneCoord (i : Fin 4) : Poly M p := M.project (fun j => X (.inl j)) i

def substChart (f : LocalChart.Poly M p) : Poly M p :=
  eval₂ (C.comp C) (fun
    | .inl (i, j) => slot M p (i.castLE (by decide)) j
    | .inr k => X (.inl k)) f

def coneIdeal : Ideal (Poly M p) :=
  Ideal.span {r | ∃ f ∈ M.relations,
    r = eval₂ (Int.castRingHom _) (fun j => (X (.inl j) : Poly M p)) f}

/-- The four graph errors, the u-error and the Bézout error of (6.6). -/
def term (i : Fin 6) : Poly M p :=
  if hi : i.val < 4 then
    slot M p (i.castLE (by decide)) 0 ^ p - coneCoord M p ⟨i.val, hi⟩
  else if i = 4 then slot M p 4 0 ^ p
  else (M.c : Poly M p) - X (.inr 0) * coneCoord M p 0 ^ 100 -
    X (.inr 1) * coneCoord M p 1 ^ 100

def allowed (z : Fin 7 → ℤ) : Prop :=
  ∀ j, eval (fun i => z (i.castLE (by decide))) (M.eqn j) =
    z 4 ^ 1000 * z ⟨5 + j.val, by omega⟩

def rhsDifference (A : Fin 2 → LocalChart.Poly M p) : Poly M p :=
  coneCoord M p 0 ^ 100 * (X (.inr 0) * substChart M p (A 0) +
    X (.inr 1) * substChart M p (A 1)) - (M.c : Poly M p) * substChart M p (A 0)

def Cost (N : ℕ) (f : Poly M p) : Prop :=
  f.totalDegree ≤ N ∧ ∀ m ∈ f.support, ∀ e ∈ (f.coeff m).support,
    (∑ i : Fin 7, e (i, 0)) ≤ N * p ∧ (∑ i : Fin 7, e (i, 1)) ≤ 1

def Decomposition (N : ℕ) (A : Fin 2 → LocalChart.Poly M p) : Prop :=
  ∃ k ≤ N, ∃ (L : Fin 6 → Poly M p) (E : Poly M p),
    (substChart M p (LocalChart.lambda M p)) ^ k * rhsDifference M p A -
      ((∑ i, L i * term M p i) + E) ∈ coneIdeal M p ∧
    (∀ i, Cost M p N (L i * term M p i)) ∧ Cost M p N E ∧
    ∀ z, allowed M z → ∀ m, WittJet.congruent z ((p : ℝ) / 1000) (E.coeff m) 0

def Available (N : ℕ) : Prop :=
  ∀ᶠ q : ℕ in atTop, q.Prime → ∃ A, LocalChart.Representatives M q A ∧
    Decomposition M q N A
end Errors

namespace SixStep
open Errors

variable {M : Model} {p N K : ℕ} {d : PointOnCurve} {a : ℕ}

/-- Exact version of (6.7), before reducing the one cone relation. -/
def Expansion (M : Model) (p K : ℕ) (P : Poly M p) : Prop :=
  ∃ (L : Fin 6 → Poly M p) (E : Poly M p),
    P = (∑ i, L i * term M p i) + E ∧
    (∀ i, Cost M p K (L i * term M p i)) ∧ Cost M p K E ∧
    ∀ z, allowed M z → ∀ m, WittJet.congruent z ((p : ℝ) / 1000) (E.coeff m) 0

/-- An inner support witness already guarantees membership in the outer support. -/
theorem outerMem {P : Poly M p} {m e} (he : e ∈ (P.coeff m).support) : m ∈ P.support := by
  refine mem_support_iff.mpr fun h => ?_
  simp [h] at he

/-- Sums retain the same three bounds even in the presence of cancellation. -/
theorem costAdd {P Q : Poly M p} (h : Cost M p K P) (g : Cost M p K Q) :
    Cost M p K (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le h.1 g.1), fun m _ e he => ?_⟩
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  rcases Finset.mem_union.mp (support_add he) with H | H
  · exact h.2 m (outerMem H) e H
  · exact g.2 m (outerMem H) e H

/-- Place the product in its own error slot, with zero remainder. -/
theorem expandSingle (i : Fin 6) (L : Poly M p) (h : Cost M p K (L * term M p i)) :
    Expansion M p K (L * term M p i) := by
  refine ⟨fun j => if j = i then L else 0, 0, by simp [ite_mul], ?_,
    by simp [Cost], by simp [WittJet.congruent]⟩
  intro j
  dsimp only
  split
  · subst j
    exact h
  · simp [Cost]

/-- The zero product case makes no assumption on its factors. -/
theorem expandZero : Expansion M p K 0 := by
  simpa using expandSingle (M := M) (p := p) (K := K) 0 0 (by simp [Cost])

/-- Add the witnesses, with the same cutoff for both translated remainders. -/
theorem expansionAdd {P Q : Poly M p} (h : Expansion M p K P) (g : Expansion M p K Q) :
    Expansion M p K (P + Q) := by
  obtain ⟨L, E, rfl, hl, he, hz⟩ := h
  obtain ⟨J, F, rfl, hj, hf, hw⟩ := g
  refine ⟨fun i => L i + J i, E + F, ?_, ?_, costAdd he hf, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]
    abel
  · intro i
    rw [add_mul]
    exact costAdd (hl i) (hj i)
  · intro z ha m e hwgt
    simpa using
      congrArg₂ (· + ·) (hz z ha m e hwgt) (hw z ha m e hwgt)

/-- The chart substitution as a ring homomorphism. -/
def φ (M : Model) (p : ℕ) : LocalChart.Poly M p →+* Poly M p :=
  eval₂Hom (C.comp C) (fun
    | .inl (i, j) => slot M p (i.castLE (by decide)) j
    | .inr k => X (.inl k))

/-- The linear span only needs addition because each scalar is a natural cast. -/
theorem expandSpan [Fact p.Prime] {W : Set (LocalChart.Poly M p)}
    (h : ∀ w ∈ W, Expansion M p K (-X (.inr 1) * φ M p w))
    {w} (hw : w ∈ Submodule.span (ZMod p) W) :
    Expansion M p K (-X (.inr 1) * φ M p w) := by
  let P : LocalChart.Poly M p → Prop := fun x => Expansion M p K (-X (.inr 1) * φ M p x)
  change P w
  refine Submodule.span_induction (s := W) (R := ZMod p)
    (p := fun x _ => P x) ?_ ?_ ?_ ?_ hw <;> unfold P
  · intro x hx
    exact h x hx
  · simpa using (expandZero (M := M) (p := p) (K := K))
  · intro x y _ _ hx hy
    rw [map_add, mul_add]
    exact expansionAdd hx hy
  · intro c x _ hx
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    induction c.val with
    | zero => simpa using (expandZero (M := M) (p := p) (K := K))
    | succ n ih =>
      rw [succ_nsmul, map_add, mul_add]
      exact expansionAdd ih hx

/-- Substitution carries even unbounded cone relations into the extended ideal. -/
theorem substCone {r : LocalChart.Poly M p} (hr : r ∈ LocalChart.cone M p) :
    φ M p r ∈ coneIdeal M p := by
  suffices LocalChart.cone M p ≤ Ideal.comap (φ M p) (coneIdeal M p) from this hr
  apply Ideal.span_le.mpr
  rintro _ ⟨f, hf, rfl⟩
  apply Ideal.subset_span (s := {r | ∃ f ∈ M.relations, r = eval₂ (Int.castRingHom _)
    (fun j => (X (.inl j) : Poly M p)) f})
  refine ⟨f, hf, ?_⟩
  rw [eval₂_comp_left, RingHom.ext_int ((φ M p).comp _) (Int.castRingHom _)]
  congr 1
  funext j
  simp [φ]

/-- Dense size absorbs the model degree and all fixed costs in §6.2. -/
theorem costBound (h : M.Valid d a) (b : ℕ) :
    let N := (d.size + 2) ^ b
    let B := N * (2 * M.D + 1) + M.D + 1202
    N ≤ B ∧ B ≤ (d.size + 2) ^ (b + 13) := by
  let S := d.size + 2
  let n := S ^ b
  have hs : 2 ≤ S := by unfold S; omega
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by omega)
  have hd : d.F.totalDegree + 1 ≤ d.size := (Elimination.denseBounds d.F).1
  have hD : M.D ≤ 3 * S ^ 2 := by
    rw [sq, ← mul_assoc]
    exact h.degree.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold S; omega))
      (by unfold S; omega))
  have hs2 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hs11 : 1212 ≤ S ^ 11 :=
    le_trans (by decide : 1212 ≤ 2 ^ 11) (Nat.pow_le_pow_left hs _)
  change n ≤ n * (2 * M.D + 1) + M.D + 1202 ∧ _ ≤ S ^ (b + 13)
  constructor
  · exact le_trans (Nat.le_mul_of_pos_right n (Nat.succ_pos (2 * M.D)))
      (le_trans (Nat.le_add_right _ M.D) (Nat.le_add_right _ 1202))
  · calc
      _ ≤ n * (2 * M.D + 1) + n * (M.D + 1202) := by
        rw [add_assoc]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hn) _
      _ = n * (3 * M.D + 1203) := by ring
      _ ≤ n * (S ^ 11 * S ^ 2) :=
        Nat.mul_le_mul_left _ (le_trans (by omega : 3 * M.D + 1203 ≤ 1212 * S ^ 2)
          (Nat.mul_le_mul_right _ hs11))
      _ = _ := by rw [← pow_add, pow_add S b]

/-- Separate bounds on ordinary, first-slot and second-slot degrees. -/
def Box (o u v : ℕ) (P : Poly M p) : Prop :=
  P.totalDegree ≤ o ∧ ∀ m, ∀ e ∈ (P.coeff m).support,
    (∑ i : Fin 7, e (i, 0)) ≤ u ∧ (∑ i : Fin 7, e (i, 1)) ≤ v

section Degrees
variable {o u v o' u' v' : ℕ} {P Q : Poly M p}

/-- Enlarge the three bounds independently. -/
theorem Box.mono (h : Box o u v P) (ho : o ≤ o') (hu : u ≤ u') (hv : v ≤ v') :
    Box o' u' v' P :=
  ⟨h.1.trans ho, fun m e he => ⟨(h.2 m e he).1.trans hu, (h.2 m e he).2.trans hv⟩⟩

/-- Specialize the separate degree bounds to the cost of (6.7). -/
theorem Box.cost (h : Box o u v P) (ho : o ≤ K) (hu : u ≤ K * p) (hv : v ≤ 1) :
    Cost M p K P :=
  ⟨h.1.trans ho, fun m _ => (h.mono ho hu hv).2 m⟩

/-- Negation preserves the supported exponents. -/
theorem Box.neg (h : Box o u v P) : Box o u v (-P) := by
  refine ⟨by simpa using h.1, fun m e he => h.2 m e ?_⟩
  simpa using he

/-- All monomials of a sum occur in one of its summands. -/
theorem Box.add (h : Box o u v P) (g : Box o u v Q) : Box o u v (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le h.1 g.1), fun m e he => ?_⟩
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
  exact (Finset.mem_union.mp (support_add he)).elim (h.2 m e) (g.2 m e)

/-- Common bounds survive a finite sum. -/
theorem boxSum {ι : Type} {s : Finset ι} {f : ι → Poly M p}
    (h : ∀ i ∈ s, Box o u v (f i)) : Box o u v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Box]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Both convolutions in the iterated polynomial ring add exponents. -/
theorem Box.mul (h : Box o u v P) (g : Box o' u' v' Q) :
    Box (o + o') (u + u') (v + v') (P * Q) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 g.1), fun m e he => ?_⟩
  rw [mem_support_iff, coeff_mul, coeff_sum] at he
  obtain ⟨⟨x,y⟩, _, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨b, hb, c, hc, rfl⟩ :=
    Finset.mem_add.mp (support_mul (P.coeff x) (Q.coeff y) (mem_support_iff.mpr hxy))
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨Nat.add_le_add (h.2 x b hb).1 (g.2 y c hc).1,
    Nat.add_le_add (h.2 x b hb).2 (g.2 y c hc).2⟩

/-- An embedded slot polynomial has only a constant outer coefficient. -/
theorem boxC {f : WittJet.Scalar 7 p}
    (h : ∀ e ∈ f.support, (∑ i : Fin 7, e (i, 0)) ≤ u ∧ (∑ i : Fin 7, e (i, 1)) ≤ v) :
    Box (M := M) 0 u v (C f) := by
  refine ⟨by simp, fun m e he => h e ?_⟩
  rw [coeff_C] at he
  split at he
  · exact he
  · simp at he

/-- Constants have zero cost in each grading. -/
theorem boxConst (c : ZMod p) : Box (M := M) 0 0 0 (C (C c)) := by
  apply boxC
  intro e he
  rw [mem_support_iff, coeff_C] at he
  split at he
  · subst e
    simp
  · contradiction

/-- Powers multiply each of the three bounds by the exponent. -/
theorem Box.pow (h : Box o u v P) (n : ℕ) : Box (n * o) (n * u) (n * v) (P ^ n) := by
  induction n with
  | zero => simpa using (boxConst (M := M) (1 : ZMod p))
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- Products add bounds over the indexing set. -/
theorem boxProd {ι : Type} {s : Finset ι} {f : ι → Poly M p} {O U V : ι → ℕ}
    (h : ∀ i ∈ s, Box (O i) (U i) (V i) (f i)) :
    Box (∑ i ∈ s, O i) (∑ i ∈ s, U i) (∑ i ∈ s, V i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boxConst (M := M) (1 : ZMod p))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

variable [Fact p.Prime]

/-- Each ordinary variable contributes one only to the outer degree. -/
theorem boxX (i : Ordinary M) : Box (p := p) 1 0 0 (X i : Poly M p) := by
  refine ⟨by simp, fun m e he => ?_⟩
  rw [coeff_X] at he
  split at he
  · simp at he
    subst e
    simp
  · simp at he

/-- Each slot contributes one to its own group. -/
theorem boxSlot (i : Fin 7) (j : Fin 2) :
    Box (M := M) 0 (if j = 0 then 1 else 0) (if j = 1 then 1 else 0) (slot M p i j) := by
  apply boxC
  intro e he
  rw [support_X, Finset.mem_singleton] at he
  subst e
  fin_cases j <;> simp [Finsupp.single_apply]
end Degrees

section Chart
open LocalChart (udeg vdeg ydeg)
/-- A monomial substitution contributes the sum of the costs of its factors. -/
theorem boxMonomial {σ R : Type} [Fintype σ] [CommRing R]
    (c : R →+* Poly M p) (g : σ → Poly M p) (m : σ →₀ ℕ) (r : R)
    (hc : Box 0 0 0 (c r)) (O U V : σ → ℕ) (h : ∀ i, Box (O i) (U i) (V i) (g i)) :
    Box (∑ i, m i * O i) (∑ i, m i * U i) (∑ i, m i * V i)
      (eval₂ c g (monomial m r)) := by
  rw [eval₂_monomial, Finsupp.prod_fintype m _ (by simp)]
  simpa only [zero_add] using hc.mul (boxProd (s := Finset.univ)
    (f := fun i => g i ^ m i) (O := fun i => m i * O i) (U := fun i => m i * U i)
    (V := fun i => m i * V i) (fun i _ => (h i).pow (m i)))

variable [Fact p.Prime]

/-- Moving the slots to the coefficient ring preserves each chart degree. -/
theorem boxSubst {w : LocalChart.Poly M p} {o u v : ℕ}
    (h : ∀ m ∈ w.support, vdeg M m ≤ v ∧ udeg M m ≤ u ∧ ydeg M m ≤ o) :
    Box o u v (φ M p w) := by
  rw [w.as_sum, map_sum]
  apply boxSum
  intro m hm
  let O : LocalChart.Variable M → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  let S (j : Fin 2) : LocalChart.Variable M → ℕ :=
    Sum.elim (fun t => if t.2 = j then 1 else 0) (fun _ => 0)
  let g : LocalChart.Variable M → Poly M p := fun
    | .inl (i,j) => slot M p (i.castLE (by decide)) j
    | .inr k => X (.inl k)
  have hg (i) : Box (O i) (S 0 i) (S 1 i) (g i) := by
    rcases i with ⟨i,j⟩ | i
    · exact boxSlot (i.castLE (by decide)) j
    · exact boxX _
  have B := boxMonomial (C.comp C) g m (w.coeff m) (boxConst _) O (S 0) (S 1) hg
  simp only [O, S, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, mul_zero, mul_one, Finset.sum_const_zero, zero_add,
    add_zero, ite_true, ite_false, Fin.zero_ne_one, one_ne_zero] at B
  exact B.mono (h m hm).2.2 (h m hm).2.1 (h m hm).1

/-- The projected linear forms commute with chart substitution. -/
theorem substY (i : Fin 4) : φ M p (LocalChart.Y M p i) = coneCoord M p i := by
  unfold LocalChart.Y coneCoord Model.project
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  simp only [φ, eval₂Hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    eval₂_X, map_intCast]

/-- Each projected coordinate is linear in the ordinary variables alone. -/
theorem boxY (i : Fin 4) : Box 1 0 0 (coneCoord M p i) := by
  apply boxSum
  intro j _
  have h : Box (M := M) (p := p) 0 0 0 (M.proj i j : Poly M p) := by
    simpa using (boxConst (M := M) (M.proj i j : ZMod p))
  exact h.mul (boxX _)

/-- Evaluation of an integral chart polynomial commutes with substitution. -/
theorem substLift (f : MvPolynomial (Fin 4) ℤ) (x : Fin 4 → LocalChart.Poly M p) :
    φ M p (LocalChart.liftFour M p f x) =
      eval₂ (Int.castRingHom _) (fun i => φ M p (x i)) f := by
  unfold LocalChart.liftFour
  rw [eval₂_comp_left, RingHom.ext_int ((φ M p).comp _) (Int.castRingHom _)]
  rfl

/-- Total degree controls a substitution with uniformly bounded arguments. -/
theorem boxEval {f : MvPolynomial (Fin 4) ℤ} {D o u v : ℕ} (hf : f.totalDegree ≤ D)
    {x : Fin 4 → Poly M p} (hx : ∀ i, Box o u v (x i)) :
    Box (D * o) (D * u) (D * v) (eval₂ (Int.castRingHom _) x f) := by
  change Box _ _ _ (eval₂Hom (Int.castRingHom _) x f)
  rw [f.as_sum, map_sum]
  apply boxSum
  intro m hm
  have hc : Box 0 0 0 (Int.castRingHom (Poly M p) (f.coeff m)) := by
    simpa using (boxConst (M := M) (f.coeff m : ZMod p))
  have B := boxMonomial _ x m _ hc (fun _ => o) (fun _ => u) (fun _ => v) hx
  simp only [← Finset.sum_mul] at B
  have H : ∑ i, m i ≤ D := by
    simpa only [Finsupp.sum_fintype m (fun _ e => e) (by simp)] using (le_totalDegree hm).trans hf
  exact B.mono (Nat.mul_le_mul_right _ H) (Nat.mul_le_mul_right _ H) (Nat.mul_le_mul_right _ H)

/-- Differentiation only removes a variable from a monomial. -/
theorem partialDegree (f : MvPolynomial (Fin 4) ℤ) (i : Fin 4) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [pderiv_monomial]
  exact (totalDegree_monomial_le _ _).trans
    ((Finsupp.degree_mono tsub_le_self).trans (le_totalDegree hm))

/-- The Jacobian determinant is a difference of two products of derivatives. -/
theorem minorDegree (h : M.Valid d a) : M.minor.totalDegree ≤ 2 * M.D := by
  have hd (j i) := (partialDegree (M.eqn j) i).trans (h.localEquations.1 j).1.totalDegree_le
  rw [two_mul]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hd 0 2) (hd 1 3)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hd 0 3) (hd 1 2))))

/-- §6.2, (6.6). Charge the graph product as a whole, including the extra b₁. -/
theorem expandGraph (i : Fin 4) (q : LocalChart.Poly M p) (hk : N + 1 ≤ K)
    (h : ∀ m ∈ ((LocalChart.U M p i ^ p - LocalChart.Y M p i) * q).support,
      vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N) :
    Expansion M p K (-X (.inr 1) * φ M p ((LocalChart.U M p i ^ p - LocalChart.Y M p i) * q)) := by
  have B := ((boxX (p := p) (Sum.inr 1 : Ordinary M)).neg.mul (boxSubst h)).cost
    (K := K) (by omega) (by simpa using Nat.mul_le_mul_right p (show N ≤ K by omega))
    (by decide)
  have he : φ M p (LocalChart.U M p i ^ p - LocalChart.Y M p i) =
      term M p (i.castLE (by decide)) := by
    rw [map_sub, map_pow, substY]
    simp [term, i.isLt, LocalChart.U, φ]
  rw [map_mul, he, mul_comm (term _ _ _), ← mul_assoc] at B ⊢
  exact expandSingle _ _ B
end Chart

/-- §6.2, (6.5). Bound the pencil error together with its representative and denominator. -/
theorem expandBezout [Fact p.Prime] (h : M.Valid d a)
    {A : LocalChart.Poly M p} (hA : LocalChart.Shape M p A) {k : ℕ} (hk : k ≤ N)
    (hK : N * (2 * M.D + 1) + M.D + 1202 ≤ K) :
    Expansion M p K (-(φ M p (LocalChart.lambda M p) ^ k) * φ M p A * term M p 5) := by
  have hrep : Box 100 (100 * p) 1 (φ M p A) := by
    apply boxSubst
    intro m hm
    obtain ⟨hv, _, he⟩ := hA m hm
    refine ⟨hv, by omega, ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
    rw [mul_comm p 100]
    omega
  have hl : Box (2 * M.D + 1) 0 0 (φ M p (LocalChart.lambda M p)) := by
    rw [LocalChart.lambda, map_mul, substY, substLift]
    simp only [substY]
    simpa only [mul_zero, mul_one, zero_add, add_comm 1] using
      (boxY (M := M) (p := p) 0).mul (boxEval (minorDegree h) (boxY (M := M) (p := p)))
  have he : Box 101 0 0 (term M p 5) := by
    have hc : Box 101 0 0 (M.c : Poly M p) := by
      simpa using (boxConst (M := M) (M.c : ZMod p)).mono (by decide : 0 ≤ 101) le_rfl le_rfl
    have hb (i : Fin 2) : Box 101 0 0 (X (.inr i) * coneCoord M p (i.castLE (by decide)) ^ 100) :=
      (boxX _).mul ((boxY _).pow _)
    simp only [term, show ¬ (5 : Fin 6).val < 4 by decide,
      show (5 : Fin 6) ≠ 4 by decide, sub_eq_add_neg]
    exact (hc.add (hb 0).neg).add (hb 1).neg
  apply expandSingle
  apply (((hl.pow k).neg.mul hrep).mul he).cost
  · have := Nat.mul_le_mul_right (2 * M.D + 1) hk
    omega
  · simpa using Nat.mul_le_mul_right p (by omega : 100 ≤ K)
  · simp

/-- The two highest parts multiply without cancellation in a domain.
This works for any of the three additive chart degrees, including zero weights. -/
theorem factorDegree {σ R : Type} [CommRing R] [IsDomain R]
    {f q : MvPolynomial σ R} (w : (σ →₀ ℕ) → ℕ)
    (hw : ∀ i j, w (i + j) = w i + w j) (hn : f * q ≠ 0)
    (hb : ∀ i ∈ (f * q).support, w i ≤ N) :
    ∀ i ∈ f.support, ∀ j ∈ q.support, w i + w j ≤ N := by
  classical
  obtain ⟨i, hi, hfi⟩ := Finset.exists_max_image f.support w
    (support_nonempty.mpr (left_ne_zero_of_mul hn))
  obtain ⟨j, hj, hqj⟩ := Finset.exists_max_image q.support w
    (support_nonempty.mpr (right_ne_zero_of_mul hn))
  let top (P : MvPolynomial σ R) (n : ℕ) : MvPolynomial σ R :=
    AddMonoidAlgebra.ofCoeff (P.coeff.filter fun k => w k = n)
  have ht (P : MvPolynomial σ R) (n k) :
      (top P n).coeff k = if w k = n then P.coeff k else 0 := Finsupp.filter_apply _ _ _
  have hm (P : MvPolynomial σ R) (n k) :
      k ∈ (top P n).support ↔ w k = n ∧ k ∈ P.support := by
    simp only [mem_support_iff, ht]
    by_cases H : w k = n <;> simp [H]
  have hf := support_nonempty.mp ⟨i, (hm f (w i) i).mpr ⟨rfl, hi⟩⟩
  have hq := support_nonempty.mp ⟨j, (hm q (w j) j).mpr ⟨rfl, hj⟩⟩
  obtain ⟨k,hk⟩ := support_nonempty.mpr (mul_ne_zero hf hq)
  have hkw : w k = w i + w j := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hk)
    rw [hw, ((hm _ _ _).mp hx).1, ((hm _ _ _).mp hy).1]
  have hke : (f * q).coeff k = (top f (w i) * top q (w j)).coeff k := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨x,y⟩ hxy
    change f.coeff x * q.coeff y = (top _ _).coeff x * (top _ _).coeff y
    rw [ht, ht]
    by_cases hx : f.coeff x = 0
    · simp [hx]
    by_cases hy : q.coeff y = 0
    · simp [hy]
    have he : x + y = k := Finset.mem_antidiagonal.mp hxy
    have := hfi x (mem_support_iff.mpr hx)
    have := hqj y (mem_support_iff.mpr hy)
    rw [← he, hw] at hkw
    rw [ite_eq_left (by omega : w x = w i), ite_eq_left (by omega : w y = w j)]
  have hbk := hb k (mem_support_iff.mpr (hke.symm ▸ mem_support_iff.mp hk))
  intro x hx y hy
  exact (Nat.add_le_add (hfi x hx) (hqj y hy)).trans (hkw ▸ hbk)

open LocalChart (udeg vdeg ydeg)

/-- The chart bounds pass to the multiplier, reserving the specified V-degree. -/
theorem boxFactor [Fact p.Prime] {f q : LocalChart.Poly M p} {v : ℕ}
    (hn : f * q ≠ 0)
    (hb : ∀ m ∈ (f * q).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N)
    (hv : ∃ i ∈ f.support, 1 ≤ vdeg M i + v) :
    Box N (N * p) v (φ M p q) := by
  obtain ⟨i, hi, hiv⟩ := hv
  apply boxSubst
  intro j hj
  have h₁ := factorDegree (vdeg M) (by simp [vdeg, Finset.sum_add_distrib]) hn
    (fun m hm => (hb m hm).1) i hi j hj
  have h₂ := factorDegree (udeg M) (by simp [udeg, Finset.sum_add_distrib]) hn
    (fun m hm => (hb m hm).2.1) i hi j hj
  have h₃ := factorDegree (ydeg M) (by simp [ydeg, Finset.sum_add_distrib]) hn
    (fun m hm => (hb m hm).2.2) i hi j hj
  exact ⟨by omega, (Nat.le_add_left _ _).trans h₂, (Nat.le_add_left _ _).trans h₃⟩

/-- A nonzero Jacobian minor modulo p gives a nonzero entry in either row. -/
theorem rowEntry (h : M.Valid d a) (hp : (eval M.X M.minor).natAbs < p) (j : Fin 2) :
    ∃ i, (eval M.X (pderiv i (M.eqn j)) : ZMod p) ≠ 0 := by
  by_contra! H
  have hzero : (eval M.X M.minor : ZMod p) = 0 := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [Model.minor, H]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  have := Int.natAbs_le_of_dvd_ne_zero hd h.localEquations.2.1
  exact (not_le.mpr hp) (by simpa using this)

/-- Detect V-dependence by evaluating at zero and one unit vector over X*. -/
theorem secondV [Fact p.Prime] (h : M.Valid d a)
    (hp : (eval M.X M.minor).natAbs < p) (j : Fin 2) :
    ∃ i ∈ (LocalChart.second M p (M.eqn j)).support, 1 ≤ vdeg M i + 0 := by
  obtain ⟨l,hl⟩ := rowEntry h hp j
  let z (t : ZMod p) : LocalChart.Variable M → ZMod p := fun
    | .inl (i,k) => if k = 0 then M.X i else if i = l then t else 0
    | .inr _ => 0
  have hv (t) (f : MvPolynomial (Fin 4) ℤ) :
      eval (z t) (LocalChart.liftFour M p f (LocalChart.U M p)) = (eval M.X f : ZMod p) := by
    unfold LocalChart.liftFour
    rw [eval_eval₂, RingHom.ext_int ((eval (z t)).comp _) (Int.castRingHom _), eval₂_eq_eval_map]
    have hm := map_eval (Int.castRingHom (ZMod p)) M.X f
    simp only [LocalChart.U, eval_X, z, ite_true]
    exact hm.symm
  have he (t) : eval (z t) (LocalChart.second M p (M.eqn j)) =
      (eval M.X (LocalChart.carry p (M.eqn j)) : ZMod p) +
      (eval M.X (pderiv l (M.eqn j)) : ZMod p) ^ p * t := by
    simp [LocalChart.second, hv, LocalChart.V, z, mul_ite]
  by_contra! H
  have hh : eval (z 0) (LocalChart.second M p (M.eqn j)) =
      eval (z 1) (LocalChart.second M p (M.eqn j)) := by
    rw [(LocalChart.second M p (M.eqn j)).as_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    rintro (⟨i,k⟩ | i) _
    · fin_cases k
      · rfl
      · have hle : m (.inl (i,1)) ≤ vdeg M m :=
          Finset.single_le_sum (f := fun i : Fin 4 => m (.inl (i,1)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have := H m hm
        simp [show m (.inl (i,1)) = 0 by omega]
    · rfl
  rw [he, he, mul_zero, mul_one, add_right_inj] at hh
  exact pow_ne_zero p hl hh.symm

/-- Minimum weighted degree, also used over the integers before division by p. -/
def High (p n : ℕ) {R : Type} [CommRing R] (f : MvPolynomial (Fin 7 × Fin 2) R) : Prop :=
  ∀ e ∈ f.support, n ≤ WittJet.weight p e

section Filtration
variable {R : Type} [CommRing R] {n l : ℕ}
  {F G F' G' : MvPolynomial (Fin 7 × Fin 2) R}

/-- Lower a minimum weight. -/
theorem High.mono (h : High p n F) (hl : l ≤ n) : High p l F :=
  fun e he => hl.trans (h e he)

/-- A sum cannot introduce a smaller weight. -/
theorem High.add (h : High p n F) (g : High p n G) : High p n (F + G) :=
  fun e he => (Finset.mem_union.mp (support_add he)).elim (h e) (g e)

/-- The same minimum is valid for differences. -/
theorem High.sub (h : High p n F) (g : High p n G) : High p n (F - G) :=
  fun e he => (Finset.mem_union.mp (support_sub _ _ _ he)).elim (h e) (g e)

/-- Minimum weights add under products. -/
theorem High.mul (h : High p n F) (g : High p l G) : High p (n + l) (F * G) := by
  intro e he
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
  have hw : WittJet.weight p (x + y) = WittJet.weight p x + WittJet.weight p y := by
    unfold WittJet.weight
    simp only [Finsupp.sum_fintype _ (fun (i : Fin 7 × Fin 2) a => a * p ^ i.2.val) (by simp),
      Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hw]
  exact Nat.add_le_add (h x hx) (g y hy)

/-- All weights are nonnegative. -/
theorem highZero (p : ℕ) (f : MvPolynomial (Fin 7 × Fin 2) R) : High p 0 f :=
  fun _ _ => Nat.zero_le _

/-- A fixed minimum weight survives multiplication by any polynomial. -/
theorem High.times (h : High p n F) (g : MvPolynomial (Fin 7 × Fin 2) R) :
    High p n (F * g) := by simpa using h.mul (highZero p g)

/-- All factors of a power contribute to the minimum weight. -/
theorem High.pow (h : High p n F) (k : ℕ) : High p (k * n) (F ^ k) := by
  induction k with
  | zero => simpa using highZero p (1 : MvPolynomial (Fin 7 × Fin 2) R)
  | succ k ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

/-- Differences of products respect the minimum weight filtration. -/
theorem High.mulDiff (h : High p n (F - F')) (g : High p n (G - G')) :
    High p n (F * G - F' * G') := by
  rw [show F * G - F' * G' = (F - F') * G + (G - G') * F' by ring]
  exact (h.times G).add (g.times F')

/-- Changing the base by a high-weight polynomial changes a power by one too. -/
theorem High.powDiff (h : High p n (F - F')) (k : ℕ) : High p n (F ^ k - F' ^ k) := by
  induction k with
  | zero => simp [High]
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mulDiff h

/-- Each slot increment has its assigned weight. -/
theorem highX [Nontrivial R] (i : Fin 7) (j : Fin 2) :
    High p (p ^ j.val) (X (i,j) : MvPolynomial (Fin 7 × Fin 2) R) := by
  intro e he
  rw [support_X, Finset.mem_singleton] at he
  subst e
  simp [WittJet.weight]
end Filtration

/-- Integral polynomials in the fourteen increments. -/
abbrev Integral := MvPolynomial (Fin 7 × Fin 2) ℤ

/-- Evaluation of an integral polynomial in an arbitrary commutative ring. -/
abbrev ev {σ R : Type} [CommRing R] (x : σ → R) := eval₂Hom (Int.castRingHom R) x

/-- Evaluation preserves agreement with an integer center through lower weights. -/
theorem highEval {σ : Type} {n : ℕ} {x : σ → Integral} {z : σ → ℤ}
    (h : ∀ i, High p n (x i - C (z i))) (f : MvPolynomial σ ℤ) :
    High p n (ev x f - C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [ev, High]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul, map_mul, map_mul, eval_X, ev, eval₂Hom_X']
    exact hf.mulDiff (h i)

/-- Reduction mod p cannot lower a minimum weight. -/
theorem High.reduce {n : ℕ} {F : Integral} (h : High p n F) :
    High p n (MvPolynomial.map (Int.castRingHom (ZMod p)) F) :=
  fun e he => h e (support_map_subset _ _ he)

/-- Division by p is exact in this application and preserves every zero coefficient. -/
theorem High.cancel {n : ℕ} {F : Integral} (h : High p n ((p : Integral) * F))
    (hp : 0 < p) : High p n F := by
  intro e he
  apply h
  rw [mem_support_iff, ← map_natCast (C : ℤ →+* Integral), coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.ne') (mem_support_iff.mp he)

/-- Integer evaluation commutes with all ring homomorphisms. -/
theorem evMap {R S σ : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
    (x : σ → R) (f : MvPolynomial σ ℤ) : ρ (ev x f) = ev (fun i => ρ (x i)) f := by
  change ρ (eval₂ _ x f) = eval₂ _ _ f
  rw [eval₂_comp_left, RingHom.ext_int (ρ.comp _) (Int.castRingHom _)]
  rfl

/-- An integral polynomial is determined by its values on the variables under a map. -/
theorem evVars {R σ : Type} [CommRing R] (ρ : MvPolynomial σ ℤ →+* R)
    (f : MvPolynomial σ ℤ) : ev (fun i => ρ (X i)) f = ρ f :=
  eval₂Hom_X _ ρ f

/-- In characteristic p, pth powers commute with integer evaluation. -/
theorem evFrob {R σ : Type} [CommRing R] [Fact p.Prime] [CharP R p]
    (x : σ → R) (f : MvPolynomial σ ℤ) : ev (fun i => x i ^ p) f = ev x f ^ p :=
  (evMap (frobenius R p) x f).symm

/-- Substituting pth powers into integral polynomials commutes with evaluation. -/
theorem evBind {R : Type} [CommRing R] (ρ : MvPolynomial (Fin 4) ℤ →+* R)
    (f : MvPolynomial (Fin 4) ℤ) (p : ℕ) :
    ρ (bind₁ (fun i => X i ^ p) f) = ev (fun i => ρ (X i) ^ p) f := by
  let b := (bind₁ (fun i : Fin 4 => (X i : MvPolynomial (Fin 4) ℤ) ^ p)).toRingHom
  change (ρ.comp b) f = _
  rw [← evVars (ρ.comp b)]
  simp [b]

/-- Formula (4.1) before reduction. Every coefficient of the numerator is divisible by p. -/
theorem carryExact [Fact p.Prime] (f : MvPolynomial (Fin 4) ℤ) :
    (p : MvPolynomial (Fin 4) ℤ) * LocalChart.carry p f =
      bind₁ (fun i => X i ^ p) f - f ^ p := by
  let ρ := MvPolynomial.map (σ := Fin 4) (Int.castRingHom (ZMod p))
  let F := bind₁ (fun i => X i ^ p) f - f ^ p
  have hz : ρ F = 0 := by
    unfold F
    rw [map_sub, map_pow, evBind, evFrob, evVars, sub_self]
  have hd (m) : (p : ℤ) ∣ F.coeff m := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change Int.castRingHom (ZMod p) (F.coeff m) = 0
    rw [← coeff_map]
    change (ρ F).coeff m = 0
    simp [hz]
  change (p : MvPolynomial (Fin 4) ℤ) *
    (∑ m ∈ F.support, monomial m (F.coeff m / (p : ℤ))) = F
  conv_rhs => rw [F.as_sum]
  rw [Finset.mul_sum, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 4) ℤ)]
  apply Finset.sum_congr rfl
  intro m _
  rw [C_mul_monomial, Int.mul_ediv_cancel' (hd m)]

/-- Reduction on the polynomial ring of the fourteen increments. -/
abbrev red (p : ℕ) : Integral →+* WittJet.Scalar 7 p :=
  MvPolynomial.map (Int.castRingHom _)

/-- First-order Taylor expansion at an integral polynomial tuple.
The quotient is constructed integrally, and only then reduced. -/
theorem taylor {σ : Type} [Fintype σ] (p : ℕ) (x w : σ → Integral)
    (f : MvPolynomial σ ℤ) :
    ∃ r : Integral, ev (fun i => x i + p * w i) f = ev x f + p * r ∧
      red p r = ∑ i, red p (ev x (pderiv i f)) * red p (w i) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [ev], by simp⟩
  | add f g hf hg =>
    obtain ⟨s, hs, hs'⟩ := hf
    obtain ⟨t, ht, ht'⟩ := hg
    refine ⟨s + t, ?_, ?_⟩
    · rw [map_add, hs, ht, map_add]
      ring
    · simp only [map_add, hs', ht', add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    obtain ⟨s, hs, hs'⟩ := hf
    refine ⟨s * x j + ev x f * w j + p * s * w j, ?_, ?_⟩
    · rw [map_mul, hs, map_mul]
      simp only [ev, eval₂Hom_X']
      ring
    · have hz : (p : WittJet.Scalar 7 p) = 0 := by
        rw [← map_natCast (C : ZMod p →+* WittJet.Scalar 7 p), ZMod.natCast_self, map_zero]
      simp only [map_add, map_mul, map_natCast, hz, zero_mul, add_zero, hs',
        pderiv_mul, ev, eval₂Hom_X', add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      simp [pderiv_X, Pi.single_apply, mul_ite, ite_mul]
      congr 1
      funext i
      ring

/-- Mixed binomial terms, dividing the natural coefficients before any cast. -/
def cross {R : Type} [CommRing R] (p : ℕ) (a b : R) :=
  ∑ i ∈ Finset.Ico 1 p, ((p.choose i / p : ℕ) : R) * a ^ (p - i) * b ^ i

/-- The two end terms and the integral binomial correction. -/
theorem crossIdentity {R : Type} [CommRing R] [Fact p.Prime] (a b : R) :
    (a + b) ^ p = a ^ p + b ^ p + p * cross p a b := by
  have hp : p.Prime := Fact.out
  rw [add_comm a b, add_pow, Finset.sum_range_succ,
    show Finset.range p = Finset.Ico 0 p by ext; simp,
    Finset.sum_eq_sum_Ico_succ_bot hp.pos]
  simp only [tsub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
    tsub_self, Nat.choose_self]
  unfold cross
  rw [Finset.mul_sum, add_right_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hi'⟩ := Finset.mem_Ico.mp hi
  have hc : (p : R) * ((p.choose i / p : ℕ) : R) = p.choose i := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hi')]
  rw [← hc]
  ring

/-- First slot of the integral lift of translation in Definition 2.1. -/
def tr0 (z : Fin 7 → ℤ) (i : Fin 7) : Integral := C (z i) + X (i,0)

/-- Second slot of the same integral lift. -/
def tr1 (p : ℕ) (z : Fin 7 → ℤ) (i : Fin 7) : Integral :=
  C ((z i - z i ^ p) / (p : ℤ)) + X (i,1) - cross p (C (z i)) (X (i,0))

/-- The first slot of the integral translation reduces to the prescribed one. -/
theorem redTr0 (z : Fin 7 → ℤ) (i : Fin 7) :
    red p (tr0 z i) = WittJet.translateVar p z (i,0) := by
  simp [red, tr0, WittJet.translateVar]

/-- The second slot does too, with exactly the integral binomial quotients. -/
theorem redTr1 (z : Fin 7 → ℤ) (i : Fin 7) :
    red p (tr1 p z i) = WittJet.translateVar p z (i,1) := by
  simp [red, tr1, cross, WittJet.translateVar]

/-- The first integral increments have minimum weight one. -/
theorem tr0High (z : Fin 7 → ℤ) (i : Fin 7) :
    High p 1 (tr0 z i - C (z i)) := by
  simpa [tr0] using highX (p := p) (R := ℤ) i 0

/-- Over the integers all mixed terms cancel in the translated ghost component. -/
theorem ghostHigh [Fact p.Prime] (z : Fin 7 → ℤ) (i : Fin 7) :
    High p p (tr0 z i ^ p + (p : Integral) * tr1 p z i - C (z i)) := by
  have hd := Int.modEq_iff_dvd.mp (Int.ModEq.pow_prime_eq_self (Fact.out : p.Prime) (z i))
  have hc : (p : Integral) * C ((z i - z i ^ p) / (p : ℤ)) = C (z i) - C (z i) ^ p := by
    rw [← map_natCast (C : ℤ →+* Integral), ← map_mul, Int.mul_ediv_cancel' hd,
      map_sub, map_pow]
  unfold tr0 tr1
  rw [crossIdentity, mul_sub, mul_add, hc,
    show ∀ x y t a b : Integral, x + y + t + (a - x + b - t) - a = y + b from by
      intros; ring]
  have h₀ := (highX (p := p) (R := ℤ) i 0).pow p
  have h₁ := (highX (p := p) (R := ℤ) i 1).times (p : Integral)
  rw [mul_comm (p : Integral)]
  exact (by simpa using h₀ : High p p ((X (i,0) : Integral) ^ p)).add (by simpa using h₁)

/-- Scalar polynomial of the first slot of an equation. -/
def first (M : Model) (p : ℕ) (j : Fin 2) : WittJet.Scalar 7 p :=
  ev (fun i : Fin 4 => X (i.castLE (by decide), 0)) (M.eqn j)

/-- Scalar version of (4.1) in the seven inputs. -/
def secondSlot (M : Model) (p : ℕ) (j : Fin 2) : WittJet.Scalar 7 p :=
  let x := fun i : Fin 4 => (X (i.castLE (by decide), 0) : WittJet.Scalar 7 p)
  ev x (LocalChart.carry p (M.eqn j)) +
    ∑ i, ev x (pderiv i (M.eqn j)) ^ p * X (i.castLE (by decide), 1)

/-- Index of the auxiliary input paired with the jth equation. -/
def aux (j : Fin 2) : Fin 7 := ⟨5 + j.val, by omega⟩

/-- First slot of u^1000 w. -/
def a0 (p : ℕ) (j : Fin 2) : WittJet.Scalar 7 p := X (4,0) ^ 1000 * X (aux j,0)

/-- Second slot of u^1000 w, in the form of Lemma 6.1. -/
def a1 (p : ℕ) (j : Fin 2) : WittJet.Scalar 7 p :=
  X (4,0) ^ (1000 * p) * X (aux j,1) +
    1000 * X (4,0) ^ (999 * p) * X (4,1) * X (aux j,0) ^ p

/-- The first-slot difference, fixed before choosing the center. -/
def eps (M : Model) (p : ℕ) (j : Fin 2) := first M p j - a0 p j

/-- Integer ghost identity for (4.1), with the reduced second slot identified. -/
theorem liftSecond [Fact p.Prime] (x w : Fin 4 → Integral) (f : MvPolynomial (Fin 4) ℤ) :
    ∃ s : Integral, ev (fun i => x i ^ p + p * w i) f = ev x f ^ p + p * s ∧
      red p s = ev (fun i => red p (x i)) (LocalChart.carry p f) +
        ∑ i, ev (fun i => red p (x i)) (pderiv i f) ^ p * red p (w i) := by
  obtain ⟨r, hr, hr'⟩ := taylor p (fun i => x i ^ p) w f
  have hc := congrArg (ev x) (carryExact (p := p) f)
  rw [map_mul, map_natCast, map_sub, evBind, map_pow] at hc
  simp only [ev, eval₂Hom_X'] at hc
  refine ⟨ev x (LocalChart.carry p f) + r, ?_, ?_⟩
  · rw [hr, mul_add]
    unfold ev
    rw [hc]
    ring
  · rw [map_add, hr', evMap]
    simp only [evMap, map_pow, evFrob]

/-- Integer ghost identity for the other side of the equation.
Apply the same Taylor expansion to the two-variable monomial. -/
theorem liftAux (p : ℕ) (x y v w : Integral) :
    ∃ t : Integral, (x ^ p + p * v) ^ 1000 * (y ^ p + p * w) =
      (x ^ 1000 * y) ^ p + p * t ∧
      red p t = red p x ^ (1000 * p) * red p w +
        1000 * red p x ^ (999 * p) * red p v * red p y ^ p := by
  obtain ⟨t, ht, he⟩ := taylor p ![x ^ p, y ^ p] ![v,w] (X 0 ^ 1000 * X 1)
  refine ⟨t, ?_, ?_⟩
  · simp only [map_mul, map_pow, ev, eval₂Hom_X', Matrix.cons_val_zero,
      Matrix.cons_val_one] at ht
    rw [ht, mul_pow, ← pow_mul, ← pow_mul, mul_comm p 1000]
  · simp [Fin.sum_univ_two, pderiv_X, Pi.single_apply, ev] at he
    rw [he]
    ring

/-- The same allowed-center equality applies to first and ghost coordinates. -/
theorem highEquation {n : ℕ} {z : Fin 7 → ℤ} (hz : allowed M z) (j : Fin 2)
    {x : Fin 7 → Integral} (hx : ∀ i, High p n (x i - C (z i))) :
    High p n (ev (fun i : Fin 4 => x (i.castLE (by decide))) (M.eqn j) -
      x 4 ^ 1000 * x (aux j)) := by
  have h := highEval (z := fun i : Fin 4 => z (i.castLE (by decide)))
    (x := fun i : Fin 4 => x (i.castLE (by decide))) (fun i => hx _) (M.eqn j)
  have g := h.sub (((hx 4).powDiff 1000).mulDiff (hx (aux j)))
  rw [hz j, map_mul, map_pow, aux, sub_sub_sub_cancel_right] at g
  exact g

/-- Subtract the two integral ghost identities before division. The mixed
terms have the sign dictated by Witt addition. -/
theorem highSecond [Fact p.Prime] {F A S T : Integral} (h : High p 1 (F - A))
    (hg : High p p (F ^ p + (p : Integral) * S - (A ^ p + (p : Integral) * T))) :
    High p p (S - T + cross p A (F - A)) := by
  have hpow : High p p ((F - A) ^ p) := by simpa using h.pow p
  have hid := crossIdentity (p := p) A (F - A)
  rw [add_sub_cancel] at hid
  apply High.cancel _ (Fact.out : p.Prime).pos
  convert hg.sub hpow using 1
  rw [hid]
  ring

/-- Translation at the chosen center, as a ring homomorphism. -/
abbrev τ (p : ℕ) (z : Fin 7 → ℤ) : WittJet.Scalar 7 p →+* WittJet.Scalar 7 p :=
  (bind₁ (WittJet.translateVar p z)).toRingHom

/-- Zhang–Xuan v3, pp. 5, 16, 23. Translate the integral ghost identities,
cancel p, and reduce. Both estimates hold for each allowed center. -/
theorem equationWeights [Fact p.Prime] (j : Fin 2) {z : Fin 7 → ℤ} (hz : allowed M z) :
    High p 1 (τ p z (eps M p j)) ∧
    High p p (τ p z (secondSlot M p j - a1 p j + cross p (a0 p j) (eps M p j))) := by
  let x := fun i : Fin 4 => tr0 z (i.castLE (by decide))
  let w := fun i : Fin 4 => tr1 p z (i.castLE (by decide))
  let F := ev x (M.eqn j)
  let A := tr0 z 4 ^ 1000 * tr0 z (aux j)
  have hX (i) : τ p z (X i) = WittJet.translateVar p z i := bind₁_X_right _ _
  have h₀ : High p 1 (F - A) := highEquation hz j (tr0High z)
  obtain ⟨s,hs,hs'⟩ := liftSecond (p := p) x w (M.eqn j)
  obtain ⟨t,ht,ht'⟩ := liftAux p (tr0 z 4) (tr0 z (aux j)) (tr1 p z 4) (tr1 p z (aux j))
  have hg : High p p (F ^ p + (p : Integral) * s - (A ^ p + (p : Integral) * t)) := by
    unfold F A
    rw [← hs, ← ht]
    exact highEquation hz j (x := fun i => tr0 z i ^ p + (p : Integral) * tr1 p z i)
      (ghostHigh z)
  have ha : red p A = τ p z (a0 p j) := by
    simp only [A, a0, map_mul, map_pow, redTr0, hX]
  have he : red p (F - A) = τ p z (eps M p j) := by
    rw [map_sub, ha, eps, map_sub, first, evMap, evMap]
    simp only [x, redTr0, hX]
  have hS : red p s = τ p z (secondSlot M p j) := by
    rw [hs']
    simp only [secondSlot, map_add, map_sum, map_mul, map_pow, evMap, x, w, redTr0, redTr1,
      hX]
  have hT : red p t = τ p z (a1 p j) := by
    rw [ht']
    simp only [a1, map_add, map_mul, map_pow, map_ofNat, redTr0, redTr1, hX]
  refine ⟨he ▸ h₀.reduce, ?_⟩
  have h₁ : High p p (red p (s - t + cross p A (F - A))) := (highSecond h₀ hg).reduce
  rw [map_add, map_sub, hS, hT] at h₁
  rw [map_add, map_sub]
  simpa only [cross, map_sum, map_mul, map_natCast, map_pow, ha, he] using h₁

/-- Retain a bounded multiple of u₀^p agreeing with F at all allowed centers. -/
def Piece (M : Model) (p v : ℕ) (F : WittJet.Scalar 7 p) : Prop :=
  ∃ G : WittJet.Scalar 7 p, X (4,0) ^ p ∣ G ∧
    Box (M := M) 0 ((M.D + 1001) * p) v (C G) ∧
    ∀ z, allowed M z → High p (p / 1000 + 1) (τ p z (F - G))

section Pieces
variable {v : ℕ} {F G : WittJet.Scalar 7 p}

/-- A uniformly high term can be discarded in full. -/
theorem discard (h : ∀ z, allowed M z → High p (p / 1000 + 1) (τ p z F)) :
    Piece M p v F :=
  ⟨0, dvd_zero _, by simp [Box], by simpa using h⟩

/-- Retain a bounded term divisible by the fifth error. -/
theorem retain (h : X (4,0) ^ p ∣ F)
    (b : Box (M := M) 0 ((M.D + 1001) * p) v (C F)) : Piece M p v F :=
  ⟨F, h, b, by simp [High]⟩

/-- The retained multiples add, with no choice depending on z. -/
theorem Piece.add (h : Piece M p v F) (g : Piece M p v G) : Piece M p v (F + G) := by
  obtain ⟨f,hf,bf,ef⟩ := h
  obtain ⟨g,hg,bg,eg⟩ := g
  refine ⟨f + g, dvd_add hf hg, by rw [map_add]; exact bf.add bg, ?_⟩
  intro z hz
  rw [add_sub_add_comm, map_add]
  exact (ef z hz).add (eg z hz)

/-- Subtract two retained multiples, with the signed remainder. -/
theorem Piece.sub (h : Piece M p v F) (g : Piece M p v G) : Piece M p v (F - G) := by
  obtain ⟨f,hf,bf,ef⟩ := h
  obtain ⟨g,hg,bg,eg⟩ := g
  refine ⟨f - g, dvd_sub hf hg, by rw [map_sub, sub_eq_add_neg]; exact bf.add bg.neg, ?_⟩
  intro z hz
  rw [sub_sub_sub_comm, map_sub]
  exact (ef z hz).sub (eg z hz)

/-- Collect the low and high terms of a finite expansion. -/
theorem pieceSum {ι : Type} {s : Finset ι} {f : ι → WittJet.Scalar 7 p}
    (h : ∀ i ∈ s, Piece M p v (f i)) : Piece M p v (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact discard (by simp [High])
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- A strict lower weight bound implies vanishing through the inclusive real cutoff. -/
theorem throughCutoff {z : Fin 7 → ℤ} (h : High p (p / 1000 + 1) (τ p z F)) :
    WittJet.congruent z ((p : ℝ) / 1000) F 0 := by
  intro e he
  rw [sub_zero]
  by_contra hn
  have hle : WittJet.weight p e * 1000 ≤ p := by
    exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mp he
  have hh := h e (mem_support_iff.mpr hn)
  omega

/-- Multiply by the chart multiplier. Bound the remainder by subtracting
the bounded retained product from the original bounded product. -/
theorem expandPiece [Fact p.Prime] {f q : LocalChart.Poly M p}
    (hk : N * (2 * M.D + 1) + M.D + 1202 ≤ K)
    (hf : φ M p f = C F) (h : Piece M p v F)
    (hq : Box N (N * p) (1 - v) (φ M p q)) (hv : v ≤ 1)
    (hb : ∀ m ∈ (f * q).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N) :
    Expansion M p K (-X (.inr 1) * φ M p (f * q)) := by
  have hn : N + M.D + 1001 ≤ K := by rw [mul_add, mul_one] at hk; omega
  let b : Poly M p := -X (.inr 1)
  have bb : Box 1 0 0 b := (boxX _).neg
  obtain ⟨G, ⟨L,hL⟩, bg, hg⟩ := h
  have bp : Box K (K * p) 1 (b * φ M p (f * q)) :=
    (bb.mul (boxSubst hb)).mono (by omega)
      (by simpa using Nat.mul_le_mul_right p (by omega : N ≤ K)) le_rfl
  change Expansion M p K (b * φ M p (f * q))
  rw [map_mul, hf, mul_left_comm] at bp ⊢
  have bg' : Box K (K * p) 1 (C G * (b * φ M p q)) := by
    apply (bg.mul (bb.mul hq)).mono
    · omega
    · rw [zero_add, ← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · omega
  have ex : Expansion M p K (C G * (b * φ M p q)) := by
    have he : C G * (b * φ M p q) = C L * (b * φ M p q) * term M p 4 := by
      rw [hL, map_mul, map_pow]
      simp only [term, show ¬ (4 : Fin 6).val < 4 by decide, dite_false, ite_true, slot]
      ring
    rw [he] at bg' ⊢
    exact expandSingle _ _ (bg'.cost le_rfl le_rfl le_rfl)
  have er : Expansion M p K (C F * (b * φ M p q) - C G * (b * φ M p q)) := by
    refine ⟨0, C F * (b * φ M p q) - C G * (b * φ M p q), by simp, by simp [Cost], ?_, ?_⟩
    · rw [sub_eq_add_neg]
      exact (bp.add bg'.neg).cost le_rfl le_rfl le_rfl
    · intro z hz m
      rw [← sub_mul, ← map_sub, coeff_C_mul]
      apply throughCutoff
      rw [map_mul]
      exact (hg z hz).times _
  simpa only [sub_add_cancel] using expansionAdd er ex
end Pieces

section Equations
variable [Fact p.Prime]

/-- Substitution of first slots produces an ordinary constant polynomial. -/
theorem substFirst (f : MvPolynomial (Fin 4) ℤ) :
    φ M p (LocalChart.liftFour M p f (LocalChart.U M p)) =
      C (ev (fun i : Fin 4 => (X (i.castLE (by decide),0) : WittJet.Scalar 7 p)) f) := by
  rw [substLift, evMap]
  simp [LocalChart.U, φ, slot, ev]

/-- The same identification for the linear second slot (4.1). -/
theorem substSecond (j : Fin 2) :
    φ M p (LocalChart.second M p (M.eqn j)) = C (secondSlot M p j) := by
  have hv (i : Fin 4) : φ M p (LocalChart.V M p i) = slot M p (i.castLE (by decide)) 1 := by
    simp [φ, LocalChart.V]
  simp only [LocalChart.second, secondSlot, map_add, map_sum, map_mul, map_pow, substFirst,
    hv, slot]

/-- Natural coefficients contribute zero to all three degrees. -/
theorem boxNat (n : ℕ) : Box (M := M) 0 0 0 (C (n : WittJet.Scalar 7 p)) := by
  simpa using boxConst (M := M) (n : ZMod p)

/-- u₀^1000 w₀ contains 1001 first slots and no second slots. -/
theorem boxA0 (j : Fin 2) : Box (M := M) 0 (M.D + 1001) 0 (C (a0 p j)) := by
  rw [a0, map_mul, map_pow]
  have h := ((boxSlot (M := M) (p := p) 4 0).pow 1000).mul (boxSlot (aux j) 0)
  exact h.mono le_rfl (Nat.le_add_left _ _) le_rfl

/-- The first-slot difference has the same enlarged bound as its two summands. -/
theorem boxEps (h : M.Valid d a) (j : Fin 2) :
    Box (M := M) 0 (M.D + 1001) 0 (C (eps M p j)) := by
  rw [eps, map_sub, sub_eq_add_neg]
  refine Box.add ?_ (boxA0 j).neg
  rw [first, evMap]
  have hb := boxEval (p := p) (M := M) (o := 0) (u := 1) (v := 0)
    (h.localEquations.1 j).1.totalDegree_le
    (fun i => boxSlot (i.castLE (by decide)) 0)
  exact hb.mono (by simp) (by simp) (by simp)

omit [Fact p.Prime] in
/-- Each retained a₀ factor contributes a thousand powers of u₀. -/
theorem a0Dvd (j : Fin 2) (n : ℕ) :
    X (4,0) ^ (1000 * n) ∣ a0 p j ^ n := by
  rw [a0, mul_pow, pow_mul]
  exact dvd_mul_right _ _

/-- One binomial summand in the product of first components. -/
def summand (M : Model) (p : ℕ) (j : Fin 2) (n i : ℕ) :=
  eps M p j ^ i * a0 p j ^ (n - i) * (n.choose i : WittJet.Scalar 7 p)

/-- Binomial expansion in powers of the first-slot difference. -/
theorem firstPow (M : Model) (p : ℕ) (j : Fin 2) (n : ℕ) :
    first M p j ^ n = ∑ i ∈ Finset.range (n + 1), summand M p j n i := by
  unfold summand
  rw [← add_pow, eps, sub_add_cancel]

/-- Three bounds for a single binomial summand. -/
theorem boxSummand (h : M.Valid d a) (j : Fin 2) {i n : ℕ} (hi : i ≤ n) :
    Box (M := M) 0 (n * (M.D + 1001)) 0 (C (summand M p j n i)) := by
  rw [summand, map_mul, map_mul, map_pow, map_pow]
  have hb := (((boxEps (p := p) h j).pow i).mul ((boxA0 j).pow (n - i))).mul
    (boxNat (n.choose i))
  simpa only [mul_zero, add_zero, ← add_mul, Nat.add_sub_of_le hi] using hb

omit [Fact p.Prime] in
/-- The u₀ divisibility of one summand. -/
theorem summandDvd (M : Model) (j : Fin 2) (n i : ℕ) :
    X (4,0) ^ (1000 * (n - i)) ∣ summand M p j n i :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (a0Dvd _ _) _) _

/-- A translated summand has minimum weight at least its index. -/
theorem summandHigh (j : Fin 2) (n i : ℕ) {z : Fin 7 → ℤ} (hz : allowed M z) :
    High p i (τ p z (summand M p j n i)) := by
  rw [summand, map_mul, map_mul, map_pow]
  have h := (equationWeights (p := p) j hz).1.pow i
  rw [mul_one] at h
  exact (h.times _).times _

/-- §6.2, p. 23. Split by the combined number of epsilon factors
in both powers, before testing the centers. -/
theorem powersPiece (h : M.Valid d a) (hp : 1000 ≤ p) {n m : ℕ} (hl : n + m = p / 200) :
    Piece M p 0 (first M p 0 ^ n * first M p 1 ^ m) := by
  rw [firstPow, firstPow, Finset.sum_mul]
  apply pieceSum
  intro i hi
  rw [Finset.mul_sum]
  apply pieceSum
  intro j hj
  replace hi := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  replace hj := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  by_cases ht : i + j ≤ p / 1000
  · apply retain
    · have hpow : p ≤ 1000 * (n - i) + 1000 * (m - j) := by omega
      apply (pow_dvd_pow _ hpow).trans
      rw [pow_add]
      exact mul_dvd_mul (summandDvd _ _ _ _) (summandDvd _ _ _ _)
    · rw [map_mul]
      apply ((boxSummand h 0 hi).mul (boxSummand h 1 hj)).mono le_rfl _ le_rfl
      rw [← add_mul, mul_comm (M.D + 1001)]
      exact Nat.mul_le_mul_right _ (by omega)
  · apply discard
    intro z hz
    rw [map_mul]
    exact ((summandHigh 0 n i hz).mul (summandHigh 1 m j hz)).mono (by omega)

/-- §6.2, Lemma 6.1. Multiply the split powers by the same chart multiplier. -/
theorem expandPowers (h : M.Valid d a) (hp : 1000 ≤ p)
    (hk : N * (2 * M.D + 1) + M.D + 1202 ≤ K)
    (n : ℕ) (hn : n ≤ p / 200) (q : LocalChart.Poly M p) :
    let f := LocalChart.liftFour M p (M.eqn 0) (LocalChart.U M p) ^ n *
      LocalChart.liftFour M p (M.eqn 1) (LocalChart.U M p) ^ (p / 200 - n)
    (∀ m ∈ (f * q).support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N) →
      Expansion M p K (-X (.inr 1) * φ M p (f * q)) := by
  intro f hb
  by_cases hf : f * q = 0
  · rw [hf, map_zero, mul_zero]
    exact expandZero
  obtain ⟨i,hi⟩ := support_nonempty.mpr (left_ne_zero_of_mul hf)
  refine expandPiece hk ?_ (powersPiece h hp (Nat.add_sub_of_le hn)) ?_ (by decide) hb
  · simp only [f, map_mul, map_pow, substFirst, first]
  · exact boxFactor hf hb ⟨i, hi, by omega⟩
end Equations

section Second
variable [Fact p.Prime]

/-- Both terms of a₁ are retained and linear in the second slots. -/
theorem auxPiece (j : Fin 2) : Piece M p 1 (a1 p j) := by
  apply retain
  · apply dvd_add
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _
  · unfold a1
    rw [map_add, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, map_pow]
    have h₀ : ∀ i, Box (M := M) (p := p) 0 1 0 (slot M p i 0) := fun i => boxSlot i 0
    have h₁ : ∀ i, Box (M := M) (p := p) 0 0 1 (slot M p i 1) := fun i => boxSlot i 1
    have hN : Box (M := M) (p := p) 0 0 0 (C (1000 : WittJet.Scalar 7 p)) := boxNat 1000
    apply Box.add
    · apply (((h₀ 4).pow (1000 * p)).mul (h₁ (aux j))).mono
      · simp
      · rw [add_mul M.D]
        omega
      · simp
    · apply (((hN.mul ((h₀ 4).pow (999 * p))).mul (h₁ 4)).mul ((h₀ (aux j)).pow p)).mono
      · simp
      · rw [add_mul M.D]
        omega
      · simp

/-- §6.2. In the mixed correction, discard indices strictly above the cutoff. -/
theorem crossPiece (h : M.Valid d a) (j : Fin 2) :
    Piece M p 1 (cross p (a0 p j) (eps M p j)) := by
  apply pieceSum
  intro i hi
  obtain ⟨_, hlt⟩ := Finset.mem_Ico.mp hi
  by_cases ht : i ≤ p / 1000
  · apply retain
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        ((pow_dvd_pow _ (by omega : p ≤ 1000 * (p - i))).trans (a0Dvd _ _)) _) _
    · rw [map_mul, map_mul, map_pow, map_pow]
      apply (((boxNat _).mul ((boxA0 j).pow (p - i))).mul ((boxEps h j).pow i)).mono
      · simp
      · rw [zero_add, ← add_mul, Nat.sub_add_cancel hlt.le, mul_comm]
      · simp
  · apply discard
    intro z hz
    rw [map_mul, map_pow, mul_comm]
    have he := (equationWeights (p := p) j hz).1.pow i
    exact (he.mono (by omega : p / 1000 + 1 ≤ i * 1)).times _

/-- Solve the Witt addition identity for the second slot with the signed correction. -/
theorem secondPiece (h : M.Valid d a) (j : Fin 2) : Piece M p 1 (secondSlot M p j) := by
  have he : Piece M p 1 (secondSlot M p j - a1 p j + cross p (a0 p j) (eps M p j)) := by
    apply discard
    intro z hz
    have := (Fact.out : p.Prime).pos
    exact (equationWeights j hz).2.mono (by omega)
  simpa only [add_sub_cancel_right, sub_add_cancel] using
    (he.sub (crossPiece h j)).add (auxPiece j)

/-- §6.2, Lemma 6.1. The nonzero row forces V-degree one in the bounded
product, leaving no second slots in its multiplier. -/
theorem expandSecond (h : M.Valid d a) (hp : (eval M.X M.minor).natAbs < p)
    (hk : N * (2 * M.D + 1) + M.D + 1202 ≤ K) (j : Fin 2) (q : LocalChart.Poly M p)
    (hb : ∀ m ∈ (LocalChart.second M p (M.eqn j) * q).support,
      vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N) :
    Expansion M p K (-X (.inr 1) * φ M p (LocalChart.second M p (M.eqn j) * q)) := by
  by_cases hf : LocalChart.second M p (M.eqn j) * q = 0
  · rw [hf, map_zero, mul_zero]
    exact expandZero
  exact expandPiece hk (substSecond j) (secondPiece h j)
    (boxFactor hf hb (secondV h hp j)) le_rfl hb
end Second

/-- Apply the three branches to the individual bounded products of (5.1),
then take their linear span at the same cost. -/
theorem expandControlled [Fact p.Prime] (h : M.Valid d a) (hp : 1000 ≤ p)
    (hm : (eval M.X M.minor).natAbs < p) (hk : N * (2 * M.D + 1) + M.D + 1202 ≤ K)
    {w : LocalChart.Poly M p}
    (hw : w ∈ Submodule.span (ZMod p) {w : LocalChart.Poly M p |
      (∃ f ∈ LocalChart.generators M p, ∃ q : LocalChart.Poly M p, w = f * q) ∧
      ∀ m ∈ w.support, vdeg M m ≤ 1 ∧ udeg M m ≤ N * p ∧ ydeg M m ≤ N}) :
    Expansion M p K (-X (.inr 1) * φ M p w) := by
  refine expandSpan ?_ hw
  rintro _ ⟨⟨f, hf, q, rfl⟩, hb⟩
  rcases hf with ((⟨i,rfl⟩ | ⟨j,rfl⟩) | ⟨n,hn,rfl⟩)
  · exact expandGraph i q (N := N) (by rw [mul_add, mul_one] at hk; omega) hb
  · exact expandSecond h hm hk j q hb
  · exact expandPowers h hp hk n hn q hb

/-- The underlying function of the chart ring homomorphism. -/
theorem substEq (f : LocalChart.Poly M p) : substChart M p f = φ M p f := by
  unfold substChart φ
  apply eval₂Hom_congr rfl _ rfl
  funext i
  rcases i with ⟨i,j⟩ | k <;> rfl

/-- (6.7) reverses the subtraction in (6.5). -/
theorem rhsSign [Fact p.Prime] (A : Fin 2 → LocalChart.Poly M p) :
    rhsDifference M p A = -(φ M p (A 0) * term M p 5 +
      X (.inr 1) * φ M p (LocalChart.difference M p A)) := by
  rw [rhsDifference, substEq, substEq, LocalChart.difference]
  rw [← neg_sub, splitDifference (y₁ := coneCoord M p 1)]
  simp only [map_sub, map_mul, map_pow, substY, term, show ¬ (5 : Fin 6).val < 4 by decide,
    show (5 : Fin 6) ≠ 4 by decide, dite_false, ite_false]

/-- §6.2, (6.5)–(6.7). Use the same k in both expansions. The only
unbounded polynomial left over is the substituted cone relation. -/
theorem decompose [Fact p.Prime] (h : M.Valid d a) (hp : 1000 ≤ p)
    (hm : (eval M.X M.minor).natAbs < p) (hk : N * (2 * M.D + 1) + M.D + 1202 ≤ K)
    {A : Fin 2 → LocalChart.Poly M p} (hA : LocalChart.Representatives M p A)
    (hc : LocalChart.Controlled M p N A) : Decomposition M p K A := by
  obtain ⟨k, hkn, r, hr, hw⟩ := hc
  obtain ⟨L,E,he,hl,hec,hz⟩ := expansionAdd (expandBezout h (hA.1 0) hkn hk)
    (expandControlled h hp hm hk hw)
  refine ⟨k, by rw [mul_add, mul_one] at hk; omega, L, E, ?_, hl, hec, hz⟩
  rw [← he, rhsSign, map_sub, map_mul, map_pow]
  rw [substEq]
  convert (coneIdeal M p).mul_mem_left (-X (.inr 1)) (substCone hr) using 1
  ring

end SixStep

open SixStep

/-- Lemma 6.1, with the digit map factored out. -/
theorem sixErrors (a b : ℕ) :
    ∃ e : ℕ, ∀ (d : PointOnCurve) (M : Model), M.Valid d a →
      LocalChart.HasIdentity M ((d.size + 2) ^ b) →
      Errors.Available M ((d.size + 2) ^ e) := by
  refine ⟨b + 13, fun d M h hc => ?_⟩
  have hk := (costBound h b).2
  filter_upwards [hc, eventually_ge_atTop 1000,
    eventually_gt_atTop (eval M.X M.minor).natAbs] with p hA hp hm
  intro hprime
  let _ : Fact p.Prime := ⟨hprime⟩
  obtain ⟨A, ha, hw⟩ := hA hprime
  exact ⟨A, ha, decompose h hp hm hk ha hw⟩

end SmaleB
