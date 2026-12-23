import SmaleB.Paper.Statement

/-!
# Zhang–Xuan v3, §§10–11. Integral zeros and bounded enumeration

The input to either search is an integer polynomial. Geometric conditions appear
only in proofs of coverage. The Boolean specifications here still require a
time-bounded implementation on the dense binary encoding.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision
open MvPolynomial

def HasIntegralZero (f : Equation) : Prop :=
  ∃ P : Fin 2 → ℤ, eval P f = 0

def RationallyIrreducible (f : Equation) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f)

def SingularAt (f : Equation) (P : Fin 2 → ℤ) : Prop :=
  ∀ i, eval P (pderiv i f) = 0

def AbsolutelyIrreducible (f : Equation) : Prop :=
  Irreducible (MvPolynomial.map (Int.castRingHom Qbar) f)

/-- Use exactly the same normalized projective closure and cohomology as Theorem B. -/
def GenusZeroOrOne (f : Equation) : Prop :=
  cohomologicalGenus (normalizedPlaneMap f) = 0 ∨
  cohomologicalGenus (normalizedPlaneMap f) = 1

theorem genusZeroOrOne_iff (f : Equation) : GenusZeroOrOne f ↔ ¬ GenusAtLeastTwo f := by
  rw [GenusZeroOrOne, GenusAtLeastTwo, Cardinal.two_le_iff_one_lt, not_lt,
    Cardinal.le_one_iff]

/-- The two logical guarantees in Theorem 10.1, separate from the time bound. -/
structure LowGenusCorrect (test : Equation → Bool) : Prop where
  sound : ∀ f, test f = true → HasIntegralZero f
  complete : ∀ f, AbsolutelyIrreducible f → GenusZeroOrOne f →
    HasIntegralZero f → test f = true

/-- Signed integers of magnitude strictly less than 2^L, in increasing order. -/
def coordinateList (L : ℕ) : List ℤ :=
  (List.range (2 * 2 ^ L - 1)).map (fun (n : ℕ) => (n : ℤ) + 1 - (↑(2 ^ L : ℕ) : ℤ))

theorem mem_coordinateList (L : ℕ) (z : ℤ) :
    z ∈ coordinateList L ↔ z.natAbs < 2 ^ L := by
  simp only [coordinateList, List.mem_map, List.mem_range]
  have h : 0 < (2 : ℕ) ^ L := by positivity
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro hz
    exact ⟨(z + (↑(2 ^ L : ℕ) : ℤ) - 1).toNat, by omega, by omega⟩

/-- §11, Algorithm 1, Search 1. Also used as the preliminary box in §10. -/
def boxSearch (L : ℕ) (f : Equation) : Bool :=
  (coordinateList L).any fun x =>
    (coordinateList L).any fun y => decide (eval ![x, y] f = 0)

theorem boxSearch_iff (L : ℕ) (f : Equation) :
    boxSearch L f = true ↔
      ∃ P : Fin 2 → ℤ, eval P f = 0 ∧ ∀ i, (P i).natAbs < 2 ^ L := by
  simp only [boxSearch, List.any_eq_true, mem_coordinateList, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨![x, y], h, Fin.forall_fin_two.mpr ⟨hx, hy⟩⟩
  · rintro ⟨P, h, hb⟩
    refine ⟨P 0, hb 0, P 1, hb 1, ?_⟩
    rwa [show ![P 0, P 1] = P by ext i; fin_cases i <;> rfl]

theorem boxSearch_sound {L : ℕ} {f : Equation} (h : boxSearch L f = true) :
    HasIntegralZero f := by
  obtain ⟨P, hp, _⟩ := (boxSearch_iff L f).mp h
  exact ⟨P, hp⟩

/-- Number of candidate pairs in the full double loop, before early termination. -/
theorem boxSearch_pair_bound (L : ℕ) :
    (coordinateList L).length ^ 2 ≤ 2 ^ (2 * (L + 1)) := by
  simp only [coordinateList, List.length_map, List.length_range]
  rw [Nat.mul_comm 2 (L + 1), pow_mul, pow_succ 2 L, Nat.mul_comm (2^L) 2]
  exact Nat.pow_le_pow_left (Nat.sub_le ..) _

end SmaleB.Paper.Decision
