import SmaleB.Decision.Search
import SmaleB.Decision.Height

/-!
# Zhang–Xuan v3, §11, Algorithm 1

Logical correctness of the two searches. The construction and running time of
the factorization and low-genus procedures, and the two rational irreducibility
lemmas on p. 44, are separate obligations. Theorem B is used directly.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open MvPolynomial

/-- §11, lines 3–4. Repeat factors according to multiplicity. The nonzero
integer c absorbs the content and sign. The exponent r is common to all inputs. -/
structure FactorizationSpec (factors : Equation → List Equation) (r : ℕ) : Prop where
  product : ∀ F, F.totalDegree ≠ 0 → ∃ c : ℤ, c ≠ 0 ∧ F = C c * (factors F).prod
  count : ∀ F, F.totalDegree ≠ 0 → (factors F).length ≤ F.totalDegree
  primitive : ∀ F, F.totalDegree ≠ 0 → ∀ f ∈ factors F,
    ∀ n : ℤ, (∀ a, n ∣ f.coeff a) → IsUnit n
  irreducible : ∀ F, F.totalDegree ≠ 0 → ∀ f ∈ factors F, RationallyIrreducible f
  size : ∀ F, F.totalDegree ≠ 0 → ∀ f ∈ factors F,
    denseSize f + 2 ≤ (denseSize F + 2) ^ r

/-- Passing to the primitive part and its positive-degree factors preserves zeros. -/
theorem FactorizationSpec.zeros {factors : Equation → List Equation} {r : ℕ}
    (h : FactorizationSpec factors r) {F : Equation} (hd : F.totalDegree ≠ 0) :
    HasIntegralZero F ↔ ∃ f ∈ factors F, HasIntegralZero f := by
  obtain ⟨c, hc, hF⟩ := h.product F hd
  have hp (P : Fin 2 → ℤ) : eval P F = 0 ↔ ∃ f ∈ factors F, eval P f = 0 := by
    conv_lhs => rw [hF]
    rw [map_mul, eval_C, map_list_prod, mul_eq_zero, List.prod_eq_zero_iff,
      List.mem_map, or_iff_right hc]
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨f, hf, hfp⟩ := (hp P).mp hP
    exact ⟨f, hf, P, hfp⟩
  · rintro ⟨f, hf, P, hP⟩
    exact ⟨P, (hp P).mpr ⟨f, hf, hP⟩⟩

/-- §11, p. 44. The Galois argument for geometrically split factors. -/
def SplitSingular : Prop :=
  ∀ f, RationallyIrreducible f → ¬ AbsolutelyIrreducible f →
    ∀ P : Fin 2 → ℤ, eval P f = 0 → SingularAt f P

/-- §11, pp. 44–45. Elimination over ℚ, with no absolute irreducibility premise. -/
def RationalSingularBox : Prop :=
  ∃ j : ℕ, ∀ f, RationallyIrreducible f → ∀ P : Fin 2 → ℤ,
    eval P f = 0 → SingularAt f P → ∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ j)

/-- Algorithm 1. Both tests use the same factor and L is fixed before the loop.
The algorithm never branches on the genus or on absolute irreducibility. -/
def algorithm1 (factors : Equation → List Equation) (low : Equation → Bool)
    (k : ℕ) (F : Equation) : Bool :=
  if F = 0 then true
  else if F.totalDegree = 0 then false
  else
    let L := (denseSize F + 2) ^ k
    (factors F).any fun f => boxSearch L f || low f

/-- Convert a factor's coordinate bound into the common box of Algorithm 1. -/
theorem commonBox {r k j : ℕ} {F f : Equation} {P : Fin 2 → ℤ}
    (hs : denseSize f + 2 ≤ (denseSize F + 2) ^ r) (hk : r * j ≤ k)
    (hp : eval P f = 0) (hb : ∀ i, (P i).natAbs < 2 ^ ((denseSize f + 2) ^ j)) :
    boxSearch ((denseSize F + 2) ^ k) f = true := by
  refine (boxSearch_iff _ _).mpr ⟨P, hp, fun i => (hb i).trans_le ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ ((denseSize F + 2) ^ r) ^ j := Nat.pow_le_pow_left hs j
    _ = _ := (pow_mul _ r j).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hk

/-- Algorithm 1 is correct for every sufficiently large *uniform* exponent.
This theorem concerns the answers. The machine implementation and bit cost
are separate requirements in Theorem A. -/
theorem algorithm1_correct {factors : Equation → List Equation} {low : Equation → Bool}
    {r : ℕ} (hf : FactorizationSpec factors r) (hl : LowGenusCorrect low)
    (hgs : SplitSingular) (hs : RationalSingularBox) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ F, algorithm1 factors low k F = true ↔ HasIntegralZero F := by
  obtain ⟨b, hB⟩ := highGenusBox
  obtain ⟨j, hj⟩ := hs
  refine ⟨max (r * b) (r * j), ?_⟩
  intro k hk F
  by_cases hz : F = 0
  · subst F
    exact iff_of_true (by simp [algorithm1]) ⟨0, map_zero _⟩
  by_cases hd : F.totalDegree = 0
  · have he := totalDegree_eq_zero_iff_eq_C.mp hd
    have hn : F.coeff 0 ≠ 0 := fun hc => hz (he.trans (by rw [hc, map_zero]))
    have no : ¬ HasIntegralZero F := by
      rintro ⟨P, hp⟩
      rw [he, eval_C] at hp
      exact hn hp
    simp [algorithm1, hz, hd, no]
  rw [hf.zeros hd]
  simp only [algorithm1, ite_eq_right hz, ite_eq_right hd, List.any_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨f, hmem, hbox | hlow⟩
    · exact ⟨f, hmem, boxSearch_sound hbox⟩
    · exact ⟨f, hmem, hl.sound f hlow⟩
  · rintro ⟨f, hmem, P, hp⟩
    refine ⟨f, hmem, ?_⟩
    have hsize := hf.size F hd f hmem
    by_cases ha : AbsolutelyIrreducible f
    · by_cases hg : GenusAtLeastTwo f
      · exact .inl (commonBox hsize (le_trans (le_max_left _ _) hk) hp (hB f ha hg P hp))
      · exact .inr (hl.complete f ha ((genusZeroOrOne_iff f).mpr hg) ⟨P, hp⟩)
    · have hir := hf.irreducible F hd f hmem
      exact .inl (commonBox hsize (le_trans (le_max_right _ _) hk) hp
        (hj f hir P hp (hgs f hir ha P hp)))

end SmaleB.Paper.Decision
