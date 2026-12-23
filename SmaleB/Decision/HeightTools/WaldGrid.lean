import SmaleB.Decision.HeightTools.WaldAuxiliary
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Polynomial.Homogenize

/-!
# Zero estimates, lattice projections and the Waldschmidt grid argument

Extracted from the genus-zero Thue argument, independently of the binary form.
-/

set_option autoImplicit false
noncomputable section
namespace SmaleB.Paper.Decision.HeightTools
open Polynomial

section ThueZeroComponents

open scoped Classical

/-- The ambient mixed polynomial ring has one dimension in addition
to the additive coordinates. -/
lemma g0ThueMixedDimension (J : Type) [Fintype J] :
    ringKrullDim (Polynomial (MvPolynomial (Option J) ℂ)) = ↑(Fintype.card J + 2) := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ),Nat.card_eq_fintype_card,
    Fintype.card_option,zero_add]
  norm_cast

/-- The first stage at which the height does not exceed the stage
number gives a component whose translates are all minimal at the
preceding stage. Work away from the multiplicative coordinate zero. -/
lemma g0ThueCommonPrime {R A : Type} [Nonempty A] [CommRing R] [IsDomain R]
    (I : ℕ → Ideal R) (Y : R) (τ : A → R →+* R)
    (hτ : ∀ a, Function.Bijective (τ a))
    (hY' : ∀ a, τ a Y ∣ Y) {d : ℕ} (hd : ringKrullDim R ≤ d)
    (h0 : I 0 ≠ ⊥)
    (hstep : ∀ j, j < d → ∀ a, I j ≤ (I (j+1)).comap (τ a))
    (hmax : ∃ P : Ideal R, P.IsPrime ∧ I d ≤ P ∧ Y ∉ P) :
    ∃ (j : ℕ) (P : Ideal R), j < d ∧ P.IsPrime ∧ I (j+1) ≤ P ∧ Y ∉ P ∧
      P.height = ↑(j+1) ∧ ∀ a, P.comap (τ a) ∈ (I j).minimalPrimes := by
  let H (j : ℕ) := ∃ P : Ideal R, P.IsPrime ∧ I j ≤ P ∧ Y ∉ P ∧ P.height ≤ j
  have hend : H d := by
    obtain ⟨P,hp,hI,hy⟩ := hmax
    refine ⟨P,hp,hI,hy,?_⟩
    have h := (ringKrullDim_le_iff_height_le _).mp hd hp
    exact WithBot.coe_le_coe.mp (by simpa using h)
  have hex : ∃ j, H j := ⟨d,hend⟩
  have hz : ¬ H 0 := by
    rintro ⟨P,hp,hI,_,h⟩
    rw [Nat.cast_zero,nonpos_iff_eq_zero,Ideal.height_eq_zero_iff_eq_bot] at h
    exact h0 (bot_unique (h ▸ hI))
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from
    fun h => hz (h ▸ Nat.find_spec hex))
  have hspec := Nat.find_spec hex
  have hle := Nat.find_min' hex hend
  rw [hj] at hspec hle
  obtain ⟨P,hp,hI,hy,hh⟩ := hspec
  have hjd : j < d := hle
  have hmin : ¬ H j := Nat.find_min hex (by omega)
  have low (Q : Ideal R) (hq : Q.IsPrime) (hle : I j ≤ Q) (hy' : Y ∉ Q) :
      ↑(j+1) ≤ Q.height := by
    rw [Nat.cast_add,Nat.cast_one,ENat.add_one_le_iff (by simp)]
    exact lt_of_not_ge fun h => hmin ⟨Q,hq,hle,hy',h⟩
  have ht (a) : I j ≤ P.comap (τ a) :=
    (hstep j hjd a).trans (Ideal.comap_mono hI)
  have hyn (a) : Y ∉ P.comap (τ a) := fun h =>
    hy (P.mem_of_dvd (hY' a) h)
  have he (a) : (P.comap (τ a)).height = P.height :=
    RingEquiv.height_comap (RingEquiv.ofBijective _ (hτ a)) P
  have hm (a) : P.comap (τ a) ∈ (I j).minimalPrimes := by
    refine ⟨⟨Ideal.comap_isPrime _ _,ht a⟩,?_⟩
    intro Q hQ hle
    by_contra hn
    have hle' : (P.comap (τ a)).height ≤ ↑(j+1) := (he a).le.trans hh
    have hlt := Ideal.height_le_iff.mp hle' Q hQ.1 (lt_of_le_not_ge hle hn)
    exact hlt.not_ge (low Q hQ.1 hQ.2 fun h => hyn a (hle h))
  refine ⟨j,P,hjd,hp,hI,hy,le_antisymm hh ?_,hm⟩
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  exact (low _ (Ideal.comap_isPrime _ _) (ht a) (hyn a)).trans_eq (he a)

/-- Mixed translation by an additive vector and a multiplicative
scalar. This action is polynomial and fixes the derivative coordinate. -/
lemma g0ThueTranslations {J B : Type} [AddCommGroup B]
    (u : B → J → ℂ) (y : B → ℂ) (hu : ∀ a b, u (a+b) = u a + u b)
    (hy : ∀ a b, y (a+b) = y a * y b) (hy₀ : y 0 = 1) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    ∃ τ : B → R →+* R, (∀ a, Function.Bijective (τ a)) ∧
      (∀ a, τ a X ∣ X) ∧ (∀ Q, τ 0 Q = Q) ∧ (∀ a b Q, τ a (τ b Q) = τ (a+b) Q) ∧
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) ∧
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) ∧
      ∀ a Q, eval₂ (MvPolynomial.eval (fun _ => (0:ℂ))) 1 (τ a Q) =
        eval₂ (MvPolynomial.eval (fun i => Option.elim i 0 (u a))) (y a) Q := by
  intro R
  let M := MvPolynomial (Option J) ℂ
  let v (a : B) (j : Option J) := Option.elim j 0 (u a)
  let f (a : B) : M →+* M := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (v a i))
  let τ (a : B) : R →+* R := eval₂RingHom (C.comp (f a)) (C (MvPolynomial.C (y a)) * X)
  have hu₀ : u 0 = 0 := by simpa using hu 0 0
  have hC (a) (z : ℂ) : f a (MvPolynomial.C z) = MvPolynomial.C z :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hX (a) (i) : f a (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (v a i) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hτC (a) (p : M) : τ a (C p) = C (f a p) := eval₂_C _ _
  have hτX (a) : τ a X = C (MvPolynomial.C (y a)) * X := eval₂_X _ _
  have hf₀ : f 0 = RingHom.id M := by
    apply MvPolynomial.ringHom_ext (fun _ => hC _ _)
    intro i
    rw [hX]
    cases i <;> simp [v,hu₀] <;> rfl
  have hcomp (a b) : (f a).comp (f b) = f (a+b) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply,hC,hC,hC]
    intro i
    rw [RingHom.comp_apply,hX,hX,map_add,hX,hC,add_assoc,← map_add]
    cases i <;> simp [v,hu]
  have hτ₀ : τ 0 = RingHom.id R := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [hτC,hf₀]
      rfl
    · rw [hτX,hy₀,map_one,map_one,one_mul]; rfl
  have hadd (a b) : (τ a).comp (τ b) = τ (a+b) := by
    apply Polynomial.ringHom_ext
    · intro p
      rw [RingHom.comp_apply,hτC,hτC,hτC]
      exact congrArg C (DFunLike.congr_fun (hcomp a b) p)
    · rw [RingHom.comp_apply,hτX,hτX,map_mul,hτC,hC,hτX,hy,map_mul,map_mul]
      ring
  have hinv (a) (Q : R) : τ (-a) (τ a Q) = Q := by
    rw [← RingHom.comp_apply,hadd,neg_add_cancel,hτ₀]; rfl
  refine ⟨τ,fun a => ⟨Function.LeftInverse.injective (hinv a),fun p =>
    ⟨τ (-a) p,by simpa using hinv (-a) p⟩⟩,?_,fun p => by rw [hτ₀]; rfl,
    fun a b p => DFunLike.congr_fun (hadd a b) p,hτX,hτC,?_⟩
  · intro a
    have he := hy a (-a)
    rw [add_neg_cancel,hy₀] at he
    rw [hτX]
    refine ⟨C (MvPolynomial.C (y (-a))),?_⟩
    rw [mul_right_comm,← map_mul,← map_mul,← he,map_one,map_one,one_mul]
  · intro a Q
    let E := MvPolynomial.eval (fun _ : Option J => (0:ℂ))
    have hE : E.comp (f a) = MvPolynomial.eval (v a) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        rw [RingHom.comp_apply,hC,MvPolynomial.eval_C,MvPolynomial.eval_C]
      intro i
      rw [RingHom.comp_apply,hX,map_add]
      simp [E]
    have h' : (eval₂RingHom E 1).comp (τ a) = eval₂RingHom (MvPolynomial.eval (v a)) (y a) := by
      apply Polynomial.ringHom_ext
      · intro p
        rw [RingHom.comp_apply,hτC,coe_eval₂RingHom,eval₂_C,coe_eval₂RingHom,eval₂_C,
          ← RingHom.comp_apply,hE]
      · rw [RingHom.comp_apply,hτX,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,mul_one,
          coe_eval₂RingHom,eval₂_X]
        exact MvPolynomial.eval_C _
    exact DFunLike.congr_fun h' Q

/-- Build the successive ideals of translated jets on smaller boxes.
The last ideal vanishes at the identity. The common prime therefore
has all its small translates among the minimal primes one stage back. -/
lemma g0ThueZeroComponent {I J : Type} [Fintype J]
    (u : (I → ℤ) → J → ℂ) (y : (I → ℤ) → ℂ)
    (hu : ∀ a b, u (a+b) = u a + u b) (hy : ∀ a b, y (a+b) = y a * y b) (hy₀ : y 0 = 1)
    (V : AddSubgroup (I → ℤ)) (L w : I → ℕ)
    (hw : ∀ i, (Fintype.card J + 2) * w i ≤ L i)
    (Q : Polynomial (MvPolynomial (Option J) ℂ)) (hne : Q ≠ 0) (T : ℕ) :
    let d := Fintype.card J+2
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let E (j : ℕ) := {a : I → ℤ // a ∈ V ∧ ∀ i, (a i).natAbs ≤ j * w i}
    (∀ a ∈ V, (∀ i, (a i).natAbs ≤ L i) → ∀ n : ℕ, n ≤ T →
      eval₂ (MvPolynomial.eval (fun i => Option.elim i 0 (u a))) (y a) (Δ^[n] Q) = 0) →
    ∃ τ : (I → ℤ) → R →+* R,
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) ∧
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) ∧
      (∀ a b p, τ a (τ b p) = τ (a+b) p) ∧
      let B (j : ℕ) := Ideal.span {p : R | ∃ a : E j, ∃ n ≤ j*(T/d), p = τ a.val (Δ^[n] Q)}
      ∃ (j : ℕ) (P : Ideal R), j < d ∧ P.IsPrime ∧ B (j+1) ≤ P ∧ X ∉ P ∧
        P.height = ↑(j+1) ∧ ∀ a : E 1, P.comap (τ a.val) ∈ (B j).minimalPrimes := by
  intro d R Δ E hz
  obtain ⟨τ,hτ,hY,h0,ht,hX,hC,he⟩ := g0ThueTranslations u y hu hy hy₀
  refine ⟨τ,hX,hC,ht,?_⟩
  intro B
  have hzero (j) : (0:I → ℤ) ∈ V ∧ ∀ i, ((0:I → ℤ) i).natAbs ≤ j*w i :=
    ⟨V.zero_mem,by simp⟩
  let _ : Nonempty (E 1) := ⟨⟨0,hzero 1⟩⟩
  have hB : B 0 ≠ ⊥ := by
    have h : Q ∈ B 0 :=
      Ideal.subset_span ⟨⟨0,hzero 0⟩,0,Nat.zero_le _,(h0 Q).symm⟩
    exact fun e => hne (Ideal.mem_bot.mp (e ▸ h))
  have hstep (j) (_ : j < d) (a : E 1) : B j ≤ (B (j+1)).comap (τ a.val) := by
    apply Ideal.span_le.mpr
    rintro p ⟨b,n,hn,rfl⟩
    have hab : ∀ i, ((a.val+b.val) i).natAbs ≤ (j+1)*w i := by
      intro i
      rw [Pi.add_apply,add_mul,add_comm (j * w i)]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (a.property.2 i) (b.property.2 i))
    exact Ideal.subset_span ⟨⟨a.val+b.val,V.add_mem a.property.1 b.property.1,hab⟩,n,
      hn.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),ht _ _ _⟩
  let f : R →+* ℂ := eval₂RingHom (MvPolynomial.eval (fun _ => (0:ℂ))) 1
  have htop : B d ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro p ⟨a,n,hn,rfl⟩
    apply RingHom.mem_ker.mpr
    exact (he _ _).trans (hz _ a.property.1 (fun i => (a.property.2 i).trans (hw i)) _
      (hn.trans (Nat.mul_div_le T d)))
  have hx : X ∉ RingHom.ker f := fun h =>
    one_ne_zero ((eval₂_X _ _).symm.trans (RingHom.mem_ker.mp h))
  exact g0ThueCommonPrime B X (fun a : E 1 => τ a.val) (fun _ => hτ _) (fun _ => hY _)
    (g0ThueMixedDimension J).le hB hstep ⟨_,RingHom.ker_isPrime f,htop,hx⟩

end ThueZeroComponents

/-- Each prime power exceeding both halves contributes a carry to
the central binomial coefficient. The preceding power fits in a half. -/
lemma g0ThueLcmHalf (n : ℕ) :
    (Finset.Icc 1 n).lcm id ∣
      (Finset.Icc 1 (n-n/2)).lcm id * n.choose (n/2) := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hpos,hmax⟩ := Finset.mem_Icc.mp hd
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ d).mpr
  intro p a hp ha
  have hle := (Nat.le_of_dvd hpos ha).trans hmax
  have h (i : ℕ) (hi : p^i ≤ n-n/2) : p^i ∣ (Finset.Icc 1 (n-n/2)).lcm id :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨pow_pos hp.pos _,hi⟩)
  by_cases hsmall : p^a ≤ n-n/2
  · exact (h a hsmall).mul_right _
  obtain _ | a := a
  · rw [pow_zero]; exact one_dvd _
  have hhalf : p^a ≤ n-n/2 := by
    rw [pow_succ] at hle
    have h2 := (Nat.mul_le_mul_left (p^a) hp.two_le).trans hle
    omega
  have hn := Nat.div_le_self n 2
  have hdvd : p ∣ n.choose (n/2) := by
    rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos hn).ne',
      Nat.factorization_choose hp hn (Nat.lt_succ_self (Nat.log p n))]
    apply Finset.card_pos.mpr
    refine ⟨a+1,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.succ_pos _,Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hle)⟩,?_⟩⟩
    rw [Nat.mod_eq_of_lt (show n/2 < p^(a+1) by omega),
      Nat.mod_eq_of_lt (lt_of_not_ge hsmall)]
    omega
  rw [pow_succ]
  exact Nat.mul_dvd_mul (h a hhalf) hdvd

/-- An elementary growth bound for the exact clearing integer used
in the simultaneous tests. -/
lemma g0ThueLcmBound (n : ℕ) :
    (Finset.Icc 1 n).lcm id ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n+2 =>
      let k := n+2
      have hp : 0 < (Finset.Icc 1 (k-k/2)).lcm id :=
        Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi =>
          Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
      apply (Nat.le_of_dvd (Nat.mul_pos hp (Nat.choose_pos (Nat.div_le_self k 2)))
        (g0ThueLcmHalf k)).trans
      apply (Nat.mul_le_mul (ih (k-k/2) (by omega))
        (Nat.choose_succ_le_two_pow (n+1) (k/2))).trans
      rw [show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For the internal choice m = floor(5x/7), the elementary bound
already meets the 107x/103 log budget, while m remains at least x/2. -/
lemma g0ThueLcmBudget {x : ℝ} (hx : 9/2 ≤ x) :
    let m := ⌊5*x/7⌋₊
    x/2 ≤ m ∧ (m:ℝ) ≤ x ∧
      Real.log (↑((Finset.Icc 1 m).lcm id):ℝ) ≤ 107*x/103 := by
  intro m
  have hx' : 0 < x := by linarith
  have h : (m:ℝ) ≤ 5*x/7 := Nat.floor_le (by positivity)
  have hm : (3:ℝ) ≤ m := by
    exact_mod_cast (Nat.le_floor (by push_cast; linarith : (↑(3:ℕ):ℝ) ≤ 5*x/7))
  have hm' : 5*x/7 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨by linarith,by linarith,?_⟩
  have hpos : 0 < (Finset.Icc 1 m).lcm id :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi =>
      Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  apply (Real.log_le_log (Nat.cast_pos.mpr hpos)
    (by exact_mod_cast g0ThueLcmBound m :
      (↑((Finset.Icc 1 m).lcm id):ℝ) ≤ 4^m)).trans
  rw [Real.log_pow,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg m),h,hx]

section ThueJetMultiplicity

open scoped Classical

/-- The mixed derivative satisfies the product rule in the polynomial
ring itself, by splitting the exponent of Y in each coefficient. -/
lemma g0ThueJetProduct (J : Type) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    (∀ p q, Δ (p+q) = Δ p + Δ q) ∧ (∀ p q, Δ (p*q) = Δ p * q + p * Δ q) ∧
    (∀ a, Δ (C a) = C (MvPolynomial.pderiv none a)) ∧ Δ X = X := by
  intro R Δ
  have hc (p : R) (n) : (Δ p).coeff n =
      MvPolynomial.pderiv none (p.coeff n) + n * p.coeff n := by
    unfold Δ
    rw [finsetSum_coeff,Finset.sum_eq_single n,coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
    · intro hn
      have h : p.natDegree < n := by simp only [Finset.mem_range] at hn; omega
      simp [coeff_eq_zero_of_natDegree_lt h]
  refine ⟨?_,?_,?_,?_⟩
  · intro p q
    ext n : 1
    rw [coeff_add,hc,hc,hc,coeff_add,map_add]
    ring
  · intro p q
    ext n : 1
    rw [hc,coeff_add,coeff_mul,coeff_mul,coeff_mul,map_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hc,hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      ← Finset.mem_antidiagonal.mp ha,Nat.cast_add]
    ring
  · intro a
    ext n : 1
    rw [hc,coeff_C,coeff_C]
    split_ifs with h
    · simp [h]
    simp
  · ext n : 1
    rw [hc,coeff_X]
    split_ifs with h
    · simp [h]
    simp

/-- Translations commute with the mixed derivative. The Y multiplier
is constant and every additive coordinate changes by a constant. -/
lemma g0ThueJetTranslate {J : Type} (u : J → ℂ) (y : ℂ) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    ∀ τ : R →+* R, τ X = C (MvPolynomial.C y) * X →
    (∀ p, τ (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 u)) p)) →
    ∀ p, Δ (τ p) = τ (Δ p) := by
  intro R Δ τ hX hC
  obtain ⟨ha,hm,hc,hx⟩ := g0ThueJetProduct J
  change ∀ p q, Δ (p+q) = Δ p + Δ q at ha
  change ∀ p q, Δ (p*q) = Δ p * q + p * Δ q at hm
  change ∀ a, Δ (C a) = C (MvPolynomial.pderiv none a) at hc
  change Δ X = X at hx
  let f := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 u))
  change ∀ p, τ (C p) = C (f p) at hC
  have h (p) : MvPolynomial.pderiv none (f p) = f (MvPolynomial.pderiv none p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [f]
    | add a b h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add,map_add]
    | mul_X a i hi =>
      have hi' : MvPolynomial.pderiv none (f (MvPolynomial.X i)) =
          f (MvPolynomial.pderiv none (MvPolynomial.X i)) := by
        rw [show f (MvPolynomial.X i) = _ from MvPolynomial.eval₂Hom_X' _ _ _,
          map_add,MvPolynomial.pderiv_C,add_zero,MvPolynomial.pderiv_X]
        cases i <;> simp
      rw [map_mul,Derivation.leibniz,hi,hi',Derivation.leibniz]
      simp only [smul_eq_mul,map_add,map_mul]
  have ht : Δ (τ X) = τ (Δ X) := by
    rw [hX,hm,hc,MvPolynomial.pderiv_C,map_zero,zero_mul,zero_add,hx,hX]
  intro p
  induction p using Polynomial.induction_on with
  | C a =>
    rw [hC,hc,hc,hC,h]
  | add a b h₁ h₂ => rw [map_add,ha,h₁,h₂,ha,map_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,hm,ih,ht,← map_mul,← map_mul,← map_add,← hm]

/-- The first n derivatives lying in an ideal define a decreasing
family of ideals, including the order-zero condition when n is positive. -/
lemma g0ThueJetIdeals {R : Type} [CommRing R] (D : R → R)
    (ha : ∀ p q, D (p+q) = D p + D q) (hm : ∀ p q, D (p*q) = D p * q + p * D q)
    (P : Ideal R) :
    ∃ A : ℕ → Ideal R, Antitone A ∧
      (∀ n p, p ∈ A n ↔ ∀ i < n, D^[i] p ∈ P) ∧
      (∀ n p, p ∈ A (n+1) ↔ p ∈ P ∧ D p ∈ A n) := by
  let T (n : ℕ) (p : R) := ∀ i < n, D^[i] p ∈ P
  have hs (n p) : T (n+1) p ↔ p ∈ P ∧ T n (D p) := by
    constructor
    · intro h
      exact ⟨h 0 (Nat.succ_pos _),fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact h _ (Nat.succ_lt_succ hi)⟩
    · rintro ⟨hp,hd⟩ (_|i) hi
      · exact hp
      · rw [Function.iterate_succ_apply]
        exact hd _ (Nat.lt_of_succ_lt_succ hi)
  have add (n p q) (hp : T n p) (hq : T n q) : T n (p+q) := by
    induction n generalizing p q with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      rw [hs,ha]
      rw [hs] at hp hq
      exact ⟨P.add_mem hp.1 hq.1,ih _ _ hp.2 hq.2⟩
  have mul (n p q) (hq : T n q) : T n (p*q) := by
    induction n generalizing p q with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      rw [hs,hm]
      exact ⟨P.mul_mem_left _ ((hs _ _).mp hq).1,add _ _ _
        (ih _ _ fun i hi => hq i (Nat.lt_succ_of_lt hi)) (ih _ _ ((hs _ _).mp hq).2)⟩
  have hz : D 0 = 0 := by simpa using hm 0 0
  let A (n : ℕ) : Ideal R :=
    { carrier := {p | T n p}
      add_mem' := fun hp hq => add n _ _ hp hq
      zero_mem' := fun i _ => (Function.iterate_fixed hz i).symm ▸ P.zero_mem
      smul_mem' := fun r _ hp => mul n r _ hp }
  exact ⟨A,fun _ _ h _ hp i hi => hp i (hi.trans_le h),fun _ _ => Iff.rfl,hs⟩

/-- At a transverse prime the powers of a transverse equation have
exact successive orders, even after multiplication by a denominator
outside the prime. Thus each step survives localization. -/
lemma g0ThueJetLayers {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
    (D : R → R) (ha : ∀ p q, D (p+q) = D p + D q)
    (hm : ∀ p q, D (p*q) = D p * q + p * D q)
    (P : Ideal R) [hp : P.IsPrime] {y : R} (hy : y ∈ P) (hd : D y ∉ P) :
    ∃ A : ℕ → Ideal R, (∀ n p, p ∈ A n ↔ ∀ i < n, D^[i] p ∈ P) ∧
      StrictAnti (fun n => (A n).map (algebraMap R (Localization.AtPrime P))) := by
  obtain ⟨A,hA,hmem,hs⟩ := g0ThueJetIdeals D ha hm P
  have hpow (n : ℕ) : D (y^(n+1)) = ((n: R)+1) * D y * y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ _ (n+1),hm,ih,pow_succ,Nat.cast_succ]
      ring
  have hpos (n : ℕ) : (n:R)+1 ∉ P := by
    have hu : IsUnit ((n:R)+1) := by
      simpa using (isUnit_iff_ne_zero.mpr
        (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)).map (algebraMap ℂ R)
    exact fun h => hp.ne_top (P.eq_top_of_isUnit_mem h hu)
  have hex (n : ℕ) : y^n ∈ A n ∧ ∀ s ∉ P, s*y^n ∉ A (n+1) := by
    induction n with
    | zero =>
      refine ⟨(hmem _ _).mpr fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
      intro s h
      rw [pow_zero,mul_one,hs]
      exact fun h' => h h'.1
    | succ n ih =>
      have hw : y^(n+1) ∈ A (n+1) := by
        rw [hs,hpow,pow_succ]
        exact ⟨P.mul_mem_left _ hy,(A n).mul_mem_left _ ih.1⟩
      refine ⟨hw,?_⟩
      intro s h hn
      have he := ((hs _ _).mp hn).2
      rw [hm,hpow,← mul_assoc s _ (y^n)] at he
      apply ih.2 (s * (((n:R)+1)*D y)) _
      · exact ((A (n+1)).add_mem_iff_right ((A _).mul_mem_left (D s) hw)).mp he
      · intro h'
        exact hd ((hp.mem_or_mem ((hp.mem_or_mem h').resolve_left h)).resolve_left (hpos n))
  let S := Localization.AtPrime P
  let f := algebraMap R S
  refine ⟨A,hmem,strictAnti_nat_of_succ_lt fun n =>
    lt_of_le_not_ge (Ideal.map_mono (hA (Nat.le_succ n))) ?_⟩
  intro h
  have hm' : f (y^n) ∈ (A (n+1)).map f := h (Ideal.mem_map_of_mem f (hex n).1)
  obtain ⟨⟨p,s⟩,he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp hm'
  change f (y^n) * f s.val = f p.val at he
  rw [mul_comm,← map_mul] at he
  have he' := IsLocalization.injective S P.primeCompl_le_nonZeroDivisors he
  exact (hex n).2 s.val s.property (he'.symm ▸ p.property)

/-- Each transverse translated minimal prime carries a chain of
length t+1 in the local ring above the preceding jet ideal. -/
lemma g0ThueJetMultiplicity {I J : Type} (u : (I → ℤ) → J → ℂ)
    (y : (I → ℤ) → ℂ) (V : AddSubgroup (I → ℤ)) (w : I → ℕ)
    (Q : Polynomial (MvPolynomial (Option J) ℂ)) (t j : ℕ) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let E (k : ℕ) := {a : I → ℤ // a ∈ V ∧ ∀ i, (a i).natAbs ≤ k*w i}
    ∀ τ : (I → ℤ) → R →+* R,
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) →
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) →
      (∀ a b p, τ a (τ b p) = τ (a+b) p) →
      let B (k : ℕ) := Ideal.span {p : R | ∃ a : E k, ∃ n ≤ k*t, p = τ a.val (Δ^[n] Q)}
      ∀ (P : Ideal R), B (j+1) ≤ P → ∀ a : E 1,
        let M := P.comap (τ a.val)
        ∀ [M.IsPrime], (∃ p ∈ M, Δ p ∉ M) →
          let f := algebraMap R (Localization.AtPrime M)
          ∃ A : ℕ → Ideal (Localization.AtPrime M), StrictAnti A ∧ (B j).map f ≤ A (t+1) := by
  intro R Δ E τ hX hC hτ B P hB a M hM ht
  obtain ⟨p,hp,hd⟩ := ht
  obtain ⟨ha,hm,_⟩ := g0ThueJetProduct J
  obtain ⟨A,hA,hanti⟩ := g0ThueJetLayers Δ ha hm M hp hd
  refine ⟨_,hanti,Ideal.map_mono (Ideal.span_le.mpr ?_)⟩
  rintro q ⟨b,n,hn,rfl⟩
  apply (hA _ _).mpr
  intro i hi
  have hb : ∀ v, Δ (τ b.val v) = τ b.val (Δ v) :=
    g0ThueJetTranslate (u b.val) (y b.val) (τ b.val) (hX _) (hC _)
  have hab : ∀ i, ((a.val+b.val) i).natAbs ≤ (j+1)*w i := by
    intro i
    rw [Pi.add_apply,add_mul,add_comm (j * w i)]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (a.property.2 i) (b.property.2 i))
  apply Ideal.mem_comap.mpr
  rw [Function.Commute.iterate_left hb i (Δ^[n] Q),← Function.iterate_add_apply,hτ]
  apply hB
  apply Ideal.subset_span
  exact ⟨⟨a.val+b.val,V.add_mem a.property.1 b.property.1,hab⟩,i+n,
    by rw [add_mul,one_mul]; omega,rfl⟩

end ThueJetMultiplicity

section ThueStabilizers

open scoped Classical

/-- Generalized eigenspaces are preserved by a linear map whose
commutator with the operator is a linear combination of it and 1. -/
lemma g0ThueGeneralized {E : Type} [AddCommGroup E] [Module ℂ E]
    (D L : Module.End ℂ E) (a b : ℂ)
    (h : ∀ z, D (L z) = L (D z) + a • z + b • D z)
    (μ : ℂ) {x : E} (hx : x ∈ D.maxGenEigenspace μ) :
    L x ∈ D.maxGenEigenspace μ := by
  let T := D - μ • (1 : Module.End ℂ E)
  let U := D.maxGenEigenspace μ
  obtain ⟨n,hn⟩ := (D.mem_maxGenEigenspace μ x).mp hx
  change (T^n) x = 0 at hn
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hn
    rw [this,map_zero]
    exact U.zero_mem
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hn
    have htx : T x ∈ U := (D.mem_maxGenEigenspace μ _).mpr ⟨n,hn⟩
    have hd : D x ∈ U := by
      have ht := U.add_mem htx (U.smul_mem μ hx)
      simpa [T] using ht
    have he : T (L x) = L (T x) + a • x + b • D x := by
      simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
        map_sub,map_smul,h]
      abel
    have hm : T (L x) ∈ U := he.symm ▸ U.add_mem (U.add_mem (ih htx hn)
      (U.smul_mem a hx)) (U.smul_mem b hd)
    obtain ⟨k,hk⟩ := (D.mem_maxGenEigenspace μ _).mp hm
    apply (D.mem_maxGenEigenspace μ _).mpr
    exact ⟨k+1,by rw [pow_succ,Module.End.mul_apply]; exact hk⟩

/-- In an invariant subspace membership of a sum separates into
membership of its generalized eigencomponents. -/
lemma g0ThueInvariantSum {E : Type} [AddCommGroup E] [Module ℂ E]
    (D : Module.End ℂ E) (U : Submodule ℂ E) (hu : ∀ z ∈ U, D z ∈ U)
    (μ : ℕ → ℂ) (hi : Function.Injective μ) (x : ℕ → E)
    (hx : ∀ i, x i ∈ D.maxGenEigenspace (μ i)) (s : Finset ℕ)
    (hs : ∑ i ∈ s, x i ∈ U) : ∀ i ∈ s, x i ∈ U := by
  let F : Module.End ℂ (E ⧸ U) := U.mapQ U D (fun _ h => hu _ h)
  let W := F.maxGenEigenspace ∘ μ
  have hw (i) : U.mkQ (x i) ∈ W i := by
    obtain ⟨k,hk⟩ := (D.mem_maxGenEigenspace _ _).mp (hx i)
    have he (n : ℕ) (z) : ((F - μ i • 1)^n) (U.mkQ z) =
        U.mkQ (((D - μ i • 1)^n) z) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
        simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
          map_sub,map_smul]
        rfl
    exact (F.mem_maxGenEigenspace _ _).mpr ⟨k,by rw [he,hk,map_zero]⟩
  have h0 : ∑ i ∈ s, U.mkQ (x i) = 0 := by
    rw [← map_sum,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hs
  intro i hi'
  apply (Submodule.Quotient.mk_eq_zero U).mp
  have hh : i ∉ (↑(s.erase i) : Set ℕ) := Finset.notMem_erase _ _
  apply Submodule.disjoint_def.mp ((F.independent_maxGenEigenspace.comp hi).disjoint_biSup hh)
    _ (hw i)
  rw [← Finset.add_sum_erase _ _ hi'] at h0
  rw [eq_neg_of_add_eq_zero_left h0]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  exact fun j hj => (show W j ≤ ⨆ k ∈ (↑(s.erase i) : Set ℕ), W k from
    le_iSup_of_le j (le_iSup_of_le (show j ∈ (↑(s.erase i) : Set ℕ) from hj) le_rfl)) (hw j)

/-- Distinct eigenvalues on the powers of Y force an invariant prime
off Y = 0 to be extended from the additive polynomial ring. -/
lemma g0ThueInvariantPrime {J : Type} :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    ∀ (D : Module.End ℂ R) (μ : ℕ → ℂ), Function.Injective μ →
      (∀ n, D (X^n) = μ n • X^n) →
      (∀ i : Option J, ∃ a b : ℂ, ∀ z,
        D (z*C (MvPolynomial.X i)) =
          D z * C (MvPolynomial.X i) + a • z + b • D z) →
      ∀ P : Ideal R, P.IsPrime → X ∉ P → (∀ z ∈ P, D z ∈ P) →
        ∀ q ∈ P, ∀ i, C (q.coeff i) ∈ P := by
  intro R D μ hi hx h P hp hY hu q hq i
  have he (n : ℕ) (a : MvPolynomial (Option J) ℂ) :
      C a * X^n ∈ D.maxGenEigenspace (μ n) := by
    induction a using MvPolynomial.induction_on with
    | C c =>
      have he : X^n ∈ D.maxGenEigenspace (μ n) := by
        exact (D.mem_maxGenEigenspace _ _).mpr ⟨1,by simp [hx]⟩
      have hc : C (MvPolynomial.C c) * X^n = c • (X^n : R) := by
        rw [Algebra.smul_def]
        rfl
      rw [hc]
      exact (D.maxGenEigenspace _).smul_mem c he
    | add p q h₁ h₂ =>
      rw [map_add,add_mul]
      exact (D.maxGenEigenspace _).add_mem h₁ h₂
    | mul_X p j h₁ =>
      obtain ⟨a,b,ha⟩ := h j
      rw [map_mul,mul_right_comm]
      exact g0ThueGeneralized D (LinearMap.mulRight ℂ (C (MvPolynomial.X j))) a b ha _ h₁
  by_cases hle : q.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hle,map_zero]
    exact P.zero_mem
  let U := (P : Submodule R R).restrictScalars ℂ
  have h' := g0ThueInvariantSum D U hu μ hi (fun n => C (q.coeff n) * X^n)
    (fun n => he n _) (Finset.range (q.natDegree+1))
    (by rw [← as_sum_range_C_mul_X_pow]; exact hq) i (Finset.mem_range.mpr (by omega))
  exact (hp.mem_or_mem h').resolve_right (fun hy => hY (hp.mem_of_pow_mem i hy))

/-- A prime tangent to the mixed derivative is extended in the Y
direction. The eigenvalue on the nth power of Y is n. -/
lemma g0ThueTangentPrime {J : Type} :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    ∀ P : Ideal R, P.IsPrime → X ∉ P → (∀ z ∈ P, Δ z ∈ P) →
      ∀ q ∈ P, ∀ i, C (q.coeff i) ∈ P := by
  intro R Δ P hp hY hu
  obtain ⟨ha,hm,hc,hx⟩ := g0ThueJetProduct J
  change ∀ p q, Δ (p+q) = Δ p + Δ q at ha
  change ∀ p q, Δ (p*q) = Δ p * q + p * Δ q at hm
  change ∀ a, Δ (C a) = C (MvPolynomial.pderiv none a) at hc
  change Δ X = X at hx
  have hs (c : ℂ) (q : R) : Δ (c • q) = c • Δ q := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change Δ (C (MvPolynomial.C c) * q) = _
    rw [hm,hc,MvPolynomial.pderiv_C,map_zero,zero_mul,zero_add]
    rfl
  let D : Module.End ℂ R := { toFun := Δ, map_add' := ha, map_smul' := hs }
  apply g0ThueInvariantPrime (J := J) D (fun n => (n:ℂ)) Nat.cast_injective _ _ P hp hY hu
  · intro n
    change Δ (X^n) = (n:ℂ) • (X^n : R)
    simp only [Algebra.smul_def,map_natCast]
    induction n with
    | zero =>
      have h0 := hc 1
      simpa using h0
    | succ n ih =>
      rw [pow_succ,hm,ih,hx,Nat.cast_succ]
      ring
  · intro i
    refine ⟨if i = none then 1 else 0,0,fun z => ?_⟩
    change Δ (z*C (MvPolynomial.X i)) = Δ z * _ + _ + (0:ℂ) • Δ z
    rw [hm,hc,MvPolynomial.pderiv_X,zero_smul,add_zero]
    cases i <;> simp

/-- If the multiplicative factor has infinite order, invariance under
one mixed translation implies invariance under every Y dilation. -/
lemma g0ThueTranslationPrime {J : Type} (u : J → ℂ) (y : ℂ)
    (hy : Function.Injective fun n : ℕ => y^n) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    ∀ τ : R →+* R, τ X = C (MvPolynomial.C y) * X →
    (∀ p, τ (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 u)) p)) →
    ∀ P : Ideal R, P.IsPrime → X ∉ P → (∀ z ∈ P, τ z ∈ P) →
      ∀ q ∈ P, ∀ i, C (q.coeff i) ∈ P := by
  intro R τ hX hC P hp hY hu
  have hs (c : ℂ) (q : R) : τ (c • q) = c • τ q := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change τ (C (MvPolynomial.C c) * q) = _
    rw [map_mul,hC,MvPolynomial.eval₂Hom_C]
    rfl
  let D : Module.End ℂ R := { toFun := τ, map_add' := map_add τ, map_smul' := hs }
  apply g0ThueInvariantPrime (J := J) D (fun n => y^n) hy _ _ P hp hY hu
  · intro n
    change τ (X^n) = y^n • (X^n : R)
    rw [map_pow,hX,mul_pow,← map_pow,← map_pow,Algebra.smul_def]
    rfl
  · intro i
    refine ⟨0,Option.elim i 0 u,fun z => ?_⟩
    change τ (z*C (MvPolynomial.X i)) = τ z * _ + (0:ℂ) • z + _ • τ z
    rw [map_mul,hC,MvPolynomial.eval₂Hom_X',map_add,mul_add,zero_smul,add_zero,
      Algebra.smul_def,mul_comm _ (C (MvPolynomial.C _))]
    rfl

/-- Complex points with nonzero multiplicative coordinate determine
a prime avoiding Y, by the Nullstellensatz applied to Y times a test. -/
lemma g0ThueMixedLocus {I : Type} [Finite I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) (hp : P.IsPrime) (hY : X ∉ P) :
    let V (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    ∀ p, p ∈ P ↔ ∀ x y, y ≠ 0 → V x y → eval₂ (MvPolynomial.eval x) y p = 0 := by
  intro V p
  refine ⟨fun h _ _ _ hV => hV p h,fun h => ?_⟩
  let e := MvPolynomial.optionEquivLeft ℂ I
  let A := P.comap e.toRingEquiv.toRingHom
  have ha : A.IsPrime := Ideal.comap_isPrime _ _
  have he (z : Option I → ℂ) (q : MvPolynomial (Option I) ℂ) :
      MvPolynomial.aeval z q = eval₂ (MvPolynomial.eval (z ∘ some)) (z none) (e q) := by
    rw [MvPolynomial.aeval_eq_eval,← eval_map,
      ← MvPolynomial.optionEquivLeft_elim_eval]
    congr 2
    funext i
    cases i <;> rfl
  have ht : e.symm (X*p) ∈ A := by
    rw [← ha.radical,← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    rw [he,e.apply_symm_apply,eval₂_mul,eval₂_X]
    by_cases hn : z none = 0
    · rw [hn,zero_mul]
    apply mul_eq_zero_of_right
    apply h _ _ hn
    intro q hq
    have h' : e.symm q ∈ A := by
      change e (e.symm q) ∈ P
      rwa [e.apply_symm_apply]
    have hz' := MvPolynomial.mem_zeroLocus_iff.mp hz _ h'
    rwa [he,e.apply_symm_apply] at hz'
  change e (e.symm (X*p)) ∈ P at ht
  rw [e.apply_symm_apply] at ht
  exact (hp.mem_or_mem ht).resolve_left hY

/-- An additive translation preserving all points of a mixed locus
preserves them along the whole complex line by polynomial interpolation. -/
lemma g0ThueLocusLine {I : Type} (P : Ideal (Polynomial (MvPolynomial I ℂ))) :
    let V (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    ∀ u : I → ℂ, (∀ x y, y ≠ 0 → V x y → V (x+u) y) →
      ∀ c : ℂ, ∀ x y, y ≠ 0 → V x y → V (x+c • u) y := by
  intro V u h c x y hy hx p hp
  let f : MvPolynomial I ℂ →+* ℂ[X] := MvPolynomial.eval₂Hom C
    (fun i => C (x i) + X * C (u i))
  let g := eval₂RingHom f (C y)
  have he (t : ℂ) : (evalRingHom t).comp g =
      eval₂RingHom (MvPolynomial.eval (x+t • u)) y := by
    have ht : (evalRingHom t).comp f = MvPolynomial.eval (x+t • u) := by
      apply MvPolynomial.ringHom_ext
      · intro z
        simp [f]
      intro i
      simp [f]
      ring
    apply Polynomial.ringHom_ext
    · intro q
      simp only [g,RingHom.comp_apply,coe_eval₂RingHom,eval₂_C]
      exact DFunLike.congr_fun ht q
    · simp [g]
  have hn (n : ℕ) : V (x+(n:ℂ) • u) y := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
      exact h _ _ hy ih
  have hz : g p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective
      (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change eval _ _ = eval _ _
    rw [eval_zero]
    exact (DFunLike.congr_fun (he _) p).trans (hn n _ hp)
  rw [← coe_eval₂RingHom,← he,RingHom.comp_apply,hz,map_zero]

/-- The pure additive stabilizer is a vector subspace. If the prime
contains a nonzero additive equation this subspace is proper. -/
lemma g0ThueLocusSpace {I : Type} [Finite I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) (hp : P.IsPrime) (hY : X ∉ P) :
    let V (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    ∃ W : Submodule ℂ (I → ℂ),
      (∀ u, u ∈ W ↔ ∀ x y, y ≠ 0 → V x y → V (x+u) y) ∧
      ((∃ q ≠ 0, C q ∈ P) → W ≠ ⊤) := by
  intro V
  let W : Submodule ℂ (I → ℂ) :=
    { carrier := {u | ∀ x y, y ≠ 0 → V x y → V (x+u) y}
      zero_mem' := fun x y _ h => by rwa [add_zero]
      add_mem' := by
        intro a b ha hb x y hy hx
        rw [← add_assoc]
        exact hb _ _ hy (ha _ _ hy hx)
      smul_mem' := fun c a ha => g0ThueLocusLine P a ha c }
  refine ⟨W,fun _ => Iff.rfl,?_⟩
  rintro ⟨q,hq,hqp⟩ he
  have hex : ∃ x y, y ≠ 0 ∧ V x y := by
    by_contra! hn
    apply hY
    apply (g0ThueMixedLocus P hp hY _).mpr
    exact fun x y hy hx => (hn x y hy hx).elim
  obtain ⟨x,y,hy,hx⟩ := hex
  apply hq
  apply MvPolynomial.funext
  intro z
  have hw : z-x ∈ W := he.symm ▸ Submodule.mem_top
  have ht := hw x y hy hx _ hqp
  rwa [add_sub_cancel,eval₂_C,← map_zero (MvPolynomial.eval z)] at ht

/-- A stabilizing mixed translation splits into its additive and
multiplicative parts. Finite order gives a pure translation by a
multiple, and infinite order separates the coefficients. -/
lemma g0ThuePureDirections {J : Type}
    (P : Ideal (Polynomial (MvPolynomial (Option J) ℂ))) (hp : P.IsPrime) (hY : X ∉ P)
    (u : J → ℂ) (c : ℂ) (hc : c ≠ 0) :
    let V (x : Option J → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    let v (i : Option J) := Option.elim i 0 u
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    ∀ τ : R →+* R, τ X = C (MvPolynomial.C c) * X →
    (∀ p, τ (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) p)) →
    (∀ z ∈ P, τ z ∈ P) →
    (∀ x y, y ≠ 0 → V x y → V (x+v) y) ∧ (∀ x y, y ≠ 0 → V x y → V x (c*y)) := by
  intro V v R τ ht hC hs
  have hxy (x y) (hx : V x y) : V (x+v) (c*y) := by
    let g := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
    have he : (MvPolynomial.eval x).comp g = MvPolynomial.eval (x+v) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [g]
      intro i
      simp [g]
    have h : (eval₂RingHom (MvPolynomial.eval x) y).comp τ =
        eval₂RingHom (MvPolynomial.eval (x+v)) (c*y) := by
      apply Polynomial.ringHom_ext
      · intro p
        simp only [RingHom.comp_apply,hC,coe_eval₂RingHom,eval₂_C]
        exact DFunLike.congr_fun he p
      · rw [RingHom.comp_apply,ht,map_mul,coe_eval₂RingHom,eval₂_C,eval₂_X,
          MvPolynomial.eval_C,coe_eval₂RingHom,eval₂_X]
    intro q hq
    rw [← coe_eval₂RingHom,← h,RingHom.comp_apply]
    exact hx _ (hs _ hq)
  have hv : ∀ x y, y ≠ 0 → V x y → V (x+v) y := by
    by_cases hi : Function.Injective (fun n : ℕ => c^n)
    · intro x y _ hz q hq
      rw [eval₂_eq_sum_range]
      apply Finset.sum_eq_zero
      intro i _
      have h := hxy x y hz _ (g0ThueTranslationPrime u c hi τ ht hC P hp hY hs q hq i)
      rw [eval₂_C] at h
      rw [h,zero_mul]
    have ho : ∃ m : ℕ, 0 < m ∧ c^m = 1 := by
      by_contra! hn
      apply hi
      intro i j hij
      have hle (a b : ℕ) (h : c^a = c^b) : a ≤ b := by
        by_contra! hlt
        apply hn (a-b) (by omega)
        rw [pow_sub₀ c hc hlt.le,h,mul_inv_cancel₀ (pow_ne_zero _ hc)]
      exact le_antisymm (hle i j hij) (hle j i hij.symm)
    obtain ⟨m,hm,he⟩ := ho
    have hstep (x y) (_ : y ≠ 0) (hz : V x y) : V (x+(m:ℂ) • v) y := by
      have hh (n : ℕ) : V (x+(n:ℂ) • v) (c^n*y) := by
        induction n with
        | zero => simpa
        | succ n ih =>
          rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,pow_succ',mul_assoc]
          exact hxy _ _ ih
      simpa [he] using hh m
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simpa only [inv_smul_smul₀ hm'] using g0ThueLocusLine P _ hstep (m:ℂ)⁻¹
  refine ⟨hv,fun x y hy hz => ?_⟩
  simpa using g0ThueLocusLine P v hv (-1) _ _ (mul_ne_zero hc hy) (hxy _ _ hz)

/-- If the prime has an equation with a coefficient outside it,
its multiplicative stabilizer injects into one finite set of roots. -/
lemma g0ThueFiniteDilation {I : Type} [Finite I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) (hp : P.IsPrime) (hY : X ∉ P)
    (q : Polynomial (MvPolynomial I ℂ)) (hq : q ∈ P) (i : ℕ) (hi : C (q.coeff i) ∉ P) :
    let V (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    ∃ F : Finset ℂ, F.card ≤ q.natDegree ∧
      ∀ c : ℂ, (∀ x y, y ≠ 0 → V x y → V x (c*y)) → c ∈ F := by
  intro V
  rw [g0ThueMixedLocus P hp hY] at hi
  push Not at hi
  obtain ⟨x,y,hy,hx,h⟩ := hi
  rw [eval₂_C] at h
  let p := q.map (MvPolynomial.eval x)
  have hn : p ≠ 0 := by
    intro he
    apply h
    unfold p at he
    rw [← coeff_map,he,coeff_zero]
  refine ⟨p.roots.toFinset.image (fun z => z/y),
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans natDegree_map_le)),?_⟩
  intro c hc
  refine Finset.mem_image.mpr ⟨c*y,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ?_),
    mul_div_cancel_right₀ _ hy⟩
  exact (eval_map _ _).trans (hc _ _ hy hx q hq)

/-- Tangency forces the additive unit vector into the stabilizer.
All Taylor coefficients in that coordinate vanish at every point. -/
lemma g0ThueTangentLine {J : Type}
    (P : Ideal (Polynomial (MvPolynomial (Option J) ℂ))) (hp : P.IsPrime) (hY : X ∉ P) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let V (x : Option J → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    (∀ z ∈ P, Δ z ∈ P) → ∀ x y, V x y → V (x + Pi.single none 1) y := by
  intro R Δ V hu x y hx
  let e : Option J → ℂ := Pi.single none 1
  let f := MvPolynomial.eval₂Hom C (fun i => C (x i) + X*C (e i))
  have he (t : ℂ) : (evalRingHom t).comp f = MvPolynomial.eval (x+t • e) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [f]
    intro i
    simp [f]
    ring
  have hd (p) : derivative (f p) = f (MvPolynomial.pderiv none p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [f]
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | mul_X a i ha =>
      have hi : derivative (f (MvPolynomial.X i)) =
          f (MvPolynomial.pderiv none (MvPolynomial.X i)) := by
        cases i <;> simp [e,f,MvPolynomial.pderiv_X]
      rw [map_mul,derivative_mul,ha,hi,Derivation.leibniz]
      simp only [smul_eq_mul,map_add,map_mul]
      ring
  have hz (p) (hp' : C p ∈ P) : f p = 0 := by
    have h0 (n : ℕ) (q) (hq : C q ∈ P) : eval 0 (derivative^[n] (f q)) = 0 := by
      induction n generalizing q with
      | zero =>
        have h := hx _ hq
        rw [eval₂_C] at h
        have h' := DFunLike.congr_fun (he 0) q
        simpa [h] using h'
      | succ n ih =>
        rw [Function.iterate_succ_apply,hd]
        apply ih
        exact (g0ThueJetProduct J).2.2.1 q ▸ hu _ hq
    ext n
    have hh := h0 n p hp'
    rw [← coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,
      Nat.descFactorial_self,nsmul_eq_mul] at hh
    rw [coeff_zero]
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Nat.factorial_ne_zero _)
  intro q hq
  rw [eval₂_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i _
  have h := DFunLike.congr_fun (he 1) (q.coeff i)
  rw [RingHom.comp_apply,hz _ (g0ThueTangentPrime P hp hY hu q hq i),map_zero,one_smul] at h
  exact mul_eq_zero_of_left h.symm _

/-- Split the stabilizer of a nonzero component into its additive
subspace and the subgroup of dilations. Either the latter is finite
and the derivative is transverse, or every dilation preserves the
locus and the additive subspace is proper. -/
lemma g0ThueStabilizer {J : Type} [Finite J]
    (P : Ideal (Polynomial (MvPolynomial (Option J) ℂ))) (hp : P.IsPrime)
    (hY : X ∉ P) (hne : P ≠ ⊥) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let V (x : Option J → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → V x y → V x (c*y)}
    ∃ W : Submodule ℂ (Option J → ℂ),
      (∀ u, u ∈ W ↔ ∀ x y, y ≠ 0 → V x y → V (x+u) y) ∧
      ((∀ z ∈ P, Δ z ∈ P) → Pi.single none 1 ∈ W) ∧
      ((F.Finite ∧ ∃ z ∈ P, Δ z ∉ P) ∨ (W ≠ ⊤ ∧ ∀ c ≠ 0, c ∈ F)) ∧
      ∀ (u : J → ℂ) (c : ℂ), c ≠ 0 → ∀ τ : R →+* R, τ X = C (MvPolynomial.C c) * X →
        (∀ p, τ (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 u)) p)) →
        (∀ z ∈ P, τ z ∈ P) → (fun i : Option J => Option.elim i 0 u) ∈ W ∧ c ∈ F := by
  intro R Δ V F
  obtain ⟨W,hW,hproper⟩ := g0ThueLocusSpace P hp hY
  refine ⟨W,hW,fun h => (hW _).mpr fun x y _ => g0ThueTangentLine P hp hY h x y,?_,?_⟩
  · by_cases h : ∀ q ∈ P, ∀ i, C (q.coeff i) ∈ P
    · right
      constructor
      · apply hproper
        by_contra! hq
        apply hne
        apply bot_unique
        intro p hP
        apply Ideal.mem_bot.mpr
        ext i : 1
        rw [coeff_zero]
        exact Classical.byContradiction fun hi => hq (p.coeff i) hi (h _ hP i)
      · intro c hc
        refine ⟨hc,?_⟩
        intro x y _ hx q hq
        rw [eval₂_eq_sum_range]
        apply Finset.sum_eq_zero
        intro i _
        have h' := hx _ (h _ hq i)
        rw [eval₂_C] at h'
        rw [h',zero_mul]
    · left
      push Not at h
      obtain ⟨q,hq,i,hi⟩ := h
      obtain ⟨T,_,hT⟩ := g0ThueFiniteDilation P hp hY _ hq i hi
      refine ⟨T.finite_toSet.subset fun c hc => hT c hc.2,?_⟩
      by_contra! hn
      exact hi (g0ThueTangentPrime P hp hY hn _ hq i)
  · intro u c hc τ ht hC hs
    obtain ⟨ha,hm⟩ := g0ThuePureDirections P hp hY u c hc τ ht hC hs
    exact ⟨(hW _).mpr ha,hc,hm⟩

/-- The translated components give a quotient of the sampled box.
Only finitely many multiplicative values over each quotient point
are lost in the first case. In the other cases the additive subspace
is proper. All transverse cases carry the full local chain. -/
lemma g0ThueOrbit {I J : Type} [Finite J] (u : (I → ℤ) → J → ℂ)
    (y : (I → ℤ) → ℂ) (hu : ∀ a b, u (a+b) = u a + u b)
    (hy : ∀ a b, y (a+b) = y a * y b) (hy₀ : y 0 = 1)
    (V : AddSubgroup (I → ℤ)) (w : I → ℕ)
    (Q : Polynomial (MvPolynomial (Option J) ℂ)) (hne : Q ≠ 0) (t j : ℕ) :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R) := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let E (k : ℕ) := {a : I → ℤ // a ∈ V ∧ ∀ i, (a i).natAbs ≤ k*w i}
    ∀ τ : (I → ℤ) → R →+* R,
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) →
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) →
      (∀ a b p, τ a (τ b p) = τ (a+b) p) →
      let B (k : ℕ) := Ideal.span {p : R | ∃ a : E k, ∃ n ≤ k*t, p = τ a.val (Δ^[n] Q)}
      ∀ P : Ideal R, P.IsPrime → B (j+1) ≤ P → X ∉ P →
        let L (x : Option J → ℂ) (c : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) c q = 0
        let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
        let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
        let M (a : I → ℤ) := P.comap (τ a)
        let mult := ∀ a : E 1, ∀ [(M a.val).IsPrime],
          let f := algebraMap R (Localization.AtPrime (M a.val))
          ∃ A : ℕ → Ideal (Localization.AtPrime (M a.val)), StrictAnti A ∧ (B j).map f ≤ A (t+1)
        ∃ W : Submodule ℂ (Option J → ℂ),
          (∀ z, z ∈ W ↔ ∀ x y, y ≠ 0 → L x y → L (x+z) y) ∧
          (∀ a b, M a = M b → W.mkQ (v a) = W.mkQ (v b) ∧ y a / y b ∈ F) ∧
          ((F.Finite ∧ mult) ∨ (W ≠ ⊤ ∧ (∀ c ≠ 0, c ∈ F) ∧
            (Pi.single none 1 ∈ W ∨ mult))) := by
  intro R Δ E τ hX hC hτ B P hp hB hY L F v M mult
  have hu₀ : u 0 = 0 := by simpa using hu 0 0
  have ht : τ 0 = RingHom.id R := by
    apply Polynomial.ringHom_ext
    · intro p
      let g := MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u 0)))
      have he : g = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c
          exact MvPolynomial.eval₂Hom_C _ _ _
        intro i
        cases i <;> simp [g,hu₀]
      change τ 0 (C p) = C p
      exact (hC _ _).trans (congrArg C (DFunLike.congr_fun he _))
    · rw [hX,hy₀,map_one,map_one,one_mul]; rfl
  have ht' (a) (q : R) : τ a (τ (-a) q) = q := by
    rw [hτ,add_neg_cancel,ht]; rfl
  have hq : Q ∈ P := by
    apply hB
    apply Ideal.subset_span
    exact ⟨⟨0,V.zero_mem,by simp⟩,0,Nat.zero_le _,by rw [ht]; rfl⟩
  have hn : P ≠ ⊥ := fun h => hne (Ideal.mem_bot.mp (h ▸ hq))
  obtain ⟨W,hW,hd,hcase,hs⟩ := g0ThueStabilizer P hp hY hn
  have hm (h : ∃ p ∈ P, Δ p ∉ P) : mult := by
    obtain ⟨p,hp',hn'⟩ := h
    intro a ha
    apply g0ThueJetMultiplicity u y V w Q t j τ hX hC hτ P hB a
    have he : Δ (τ (-a.val) p) = τ (-a.val) (Δ p) :=
      g0ThueJetTranslate _ _ _ (hX _) (hC _) _
    refine ⟨τ (-a.val) p,Ideal.mem_comap.mpr ?_,?_⟩
    · rwa [ht']
    · change τ a.val (Δ (τ (-a.val) p)) ∉ P
      rw [he,ht']
      exact hn'
  refine ⟨W,hW,?_,?_⟩
  · intro a b he
    have h (z) (hz : z ∈ P) : τ (a-b) z ∈ P := by
      have h' : τ (-b) z ∈ M b := Ideal.mem_comap.mpr (by rwa [ht'])
      rw [← he] at h'
      rw [sub_eq_add_neg,← hτ]
      exact h'
    have hy' (i) : y i ≠ 0 := by
      have he' := hy i (-i)
      rw [add_neg_cancel,hy₀] at he'
      exact left_ne_zero_of_mul (he'.symm ▸ one_ne_zero : y i * y (-i) ≠ 0)
    obtain ⟨hw,hf⟩ := hs _ _ (hy' _) _ (hX (a-b)) (hC _) h
    have he' : v a - v b = v (a-b) := by
      have h' := hu (a-b) b
      rw [sub_add_cancel] at h'
      have hu' := sub_eq_of_eq_add h'
      funext i
      cases i <;> simp [v,← hu']
    refine ⟨(Submodule.Quotient.eq W).mpr (he' ▸ hw),?_⟩
    rw [show y a / y b = y (a-b) from (div_eq_iff (hy' _)).mpr
      (by rw [← hy,sub_add_cancel])]
    exact hf
  · rcases hcase with ⟨hf,h⟩|⟨h,hf⟩
    · exact .inl ⟨hf,hm h⟩
    refine .inr ⟨h,hf,or_iff_not_imp_left.mpr fun hn' => hm ?_⟩
    by_contra! h'
    exact hn' (hd h')

/-- Count sampled images using a representative of each translated
component. For a finite dilation group its order bounds each fiber. -/
lemma g0ThueOrbitCard {I A B : Type} (s : Finset I) (f : I → A)
    (u : I → B) (y : I → ℂ) (F : Set ℂ) (hy : ∀ a, y a ≠ 0)
    (h : ∀ a b, f a = f b → u a = u b ∧ y a / y b ∈ F) :
    (s.image u).card ≤ (s.image f).card ∧
    ∀ hF : F.Finite, (s.image fun a => (u a,y a)).card ≤
      (s.image f).card * hF.toFinset.card := by
  by_cases hs : s.Nonempty
  · let _ : Nonempty I := ⟨hs.choose⟩
    have hex (z : A) : ∃ a, z ∈ s.image f → f a = z := by
      by_cases hz : z ∈ s.image f
      · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hz
        exact ⟨a,fun _ => ha⟩
      exact ⟨hs.choose,fun h => (hz h).elim⟩
    choose r hr using hex
    have he (a) (ha : a ∈ s) := h a (r (f a)) (hr _ (Finset.mem_image_of_mem _ ha)).symm
    constructor
    · apply le_trans _ (Finset.card_image_le (f := u ∘ r) (s := s.image f))
      apply Finset.card_le_card
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨f a,Finset.mem_image_of_mem _ ha,(he a ha).1.symm⟩
    · intro hF
      let g (p : A × ℂ) := (u (r p.1),p.2 * y (r p.1))
      rw [← Finset.card_product]
      apply le_trans _ (Finset.card_image_le (f := g))
      apply Finset.card_le_card
      intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨(f a,y a/y (r (f a))),Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ ha,hF.mem_toFinset.mpr (he a ha).2⟩,?_⟩
      exact Prod.ext (he a ha).1.symm (div_mul_cancel₀ _ (hy _))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

end ThueStabilizers

section ThueLattice

open scoped Classical
open NumberField Module

/-- Uniform bounds for the projected integer and the corrected
linear form on every box, retaining the sign of the pivot in the identity. -/
lemma g0ThueSample {I : Type} [Fintype I] (ℓ : I → ℂ) (b : I → ℤ) (r : I)
    (hb : b r ≠ 0) (L : I → ℕ) (w : I → ℤ) (hw : ∀ i, (w i).natAbs ≤ L i) :
    let Λ := ∑ i, (b i:ℂ)*ℓ i
    (∀ i, |(↑(b r*w i-b i*w r):ℝ)| ≤ |(b r:ℝ)| * L i + |(b i:ℝ)| * L r) ∧
    ‖(∑ i, (w i:ℂ)*ℓ i) - (w r:ℂ)*Λ/b r‖ ≤
      (∑ i, (L i:ℝ)*‖ℓ i‖) + L r * ‖Λ‖ := by
  intro Λ
  have hw' (i) : |(w i:ℝ)| ≤ L i := by
    simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le (α := ℝ)).mpr (hw i)
  constructor
  · intro i
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hw' i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hw' r) (abs_nonneg _))
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_right (hw' i) (norm_nonneg _)
  · rw [norm_div,norm_mul,Complex.norm_intCast,Complex.norm_intCast]
    have hbr : 1 ≤ |(b r:ℝ)| := by exact_mod_cast Int.one_le_abs hb
    exact (div_le_self (by positivity) hbr).trans
      (mul_le_mul_of_nonneg_right (hw' r) (norm_nonneg _))

/-- Restrict the logarithmic functional to the free coordinates of
a subspace containing b. Project its coefficients back into the real
coefficient field. This preserves its values on the integer samples. -/
lemma g0ThueSubspaceChart {I J : Type} [Fintype I] [Fintype J]
    (L : I → ℂ) (r : I) (b : I → ℤ) (hb : b r ≠ 0) (V : Submodule ℂ (I → ℂ))
    (hV : (fun i => (b i:ℂ)) ∈ V) (f : J → I)
    (hfree : ∀ x ∈ V, x r = 0 → (∀ j, x (f j) = 0) → x = 0) :
    let W := IntermediateField.adjoin ℝ (Set.range L)
    ∃ θ : J → W, ∀ w : I → ℤ, (fun i => (w i:ℂ)) ∈ V →
      (∑ i, (w i:ℂ)*L i) - (w r:ℂ)*(∑ i, (b i:ℂ)*L i)/b r =
        ∑ j, W.val (θ j) * (↑(b r*w (f j)-b (f j)*w r):ℂ) := by
  intro W
  let U := V ⊓ LinearMap.ker (LinearMap.proj r : (I → ℂ) →ₗ[ℂ] ℂ)
  let p : U →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
    (LinearMap.proj (f j)).comp U.subtype
  have hp : p.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply Subtype.ext
    exact hfree _ x.property.1 x.property.2 (fun j => congrFun (LinearMap.mem_ker.mp hx) j)
  obtain ⟨q,hq⟩ := p.exists_leftInverse_of_injective hp
  let A : U →ₗ[ℂ] ℂ := ∑ i, (L i / b r) • ((LinearMap.proj i).comp U.subtype)
  let B := Pi.basisFun ℂ J
  let z (j) := A (q (B j))
  have hz (x : U) : (∑ j, z j * x.val (f j)) = ∑ i, L i / b r * x.val i := by
    have h := congrArg (A.comp q) (B.sum_repr (p x))
    have hx : q (p x) = x := DFunLike.congr_fun hq x
    simp only [B,map_sum,map_smul,Pi.basisFun_repr,LinearMap.comp_apply,hx,smul_eq_mul] at h
    apply Eq.trans _ (h.trans ?_)
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp only [A,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
      rfl
  let ι := Algebra.linearMap W ℂ
  have hι : ι.ker = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap W ℂ).injective
  obtain ⟨π,hπ⟩ := ι.exists_leftInverse_of_injective hι
  have hπ' (x : ℂ) (hx : x ∈ W) : W.val (π x) = x := by
    have h : π (ι ⟨x,hx⟩) = ⟨x,hx⟩ := DFunLike.congr_fun hπ _
    exact congrArg W.val h
  refine ⟨fun j => π (z j),?_⟩
  intro w hw
  let a : I → ℤ := fun i => b r*w i-b i*w r
  have ha : (fun i => (a i:ℂ)) ∈ U := by
    constructor
    · change (fun i => (a i:ℂ)) ∈ V
      convert V.sub_mem (V.smul_mem (b r:ℂ) hw) (V.smul_mem (w r:ℂ) hV) using 1
      funext i
      simp [a,mul_comm]
    · change (a r:ℂ) = 0
      simp [a]
  let t := ∑ i, L i / (b r:ℂ) * (a i:ℂ)
  have ht : t ∈ W := sum_mem fun i _ => W.mul_mem (W.div_mem
    (IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i)) (W.intCast_mem _)) (W.intCast_mem _)
  have ht' : (∑ j, (a (f j):W) • z j) = t := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (hz ⟨_,ha⟩)
    intro j _
    rw [Algebra.smul_def,map_intCast,mul_comm]
  apply Eq.trans _ ((hπ' t ht).symm.trans ?_)
  · unfold t
    rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hbr : (b r:ℂ) ≠ 0 := by exact_mod_cast hb
    unfold a
    push_cast
    field_simp
  · rw [← ht',map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,map_mul,map_intCast,mul_comm]

/-- Apply the simultaneous construction to the integer points in a
subspace in free coordinates. The polynomial yields a prime off Y = 0
with all small translates on the preceding jet locus. -/
lemma g0ThueSubspaceComponent {I K : Type} [Fintype I]
    [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (hg : finrank ℝ (IntermediateField.adjoin ℝ (Set.range ℓ)) =
      (InfinitePlace.mk σ.toRingHom).mult)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ a, ‖σ (ξ a)‖ ≤ M)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {V₁ : ℝ} (hΛ : ‖∑ i, (b i:ℂ)*ℓ i‖ ≤ Real.exp (-V₁))
    {J : Type} [Fintype J] (V' : Submodule ℂ (I → ℂ)) (hV' : (fun i => (b i:ℂ)) ∈ V')
    (f : J → I) (hfree : ∀ x ∈ V', x r = 0 → (∀ j, x (f j) = 0) → x = 0)
    {m k H S : ℕ} (hm : 0 < m) (hk : 0 < k) (hS : 0 < S)
    (L w : I → ℕ) (hw : ∀ i, (Fintype.card J+2)*w i ≤ L i)
    {P P₁ P₂ U V U₂ U₄ t T R Y : ℝ} :
    let D := finrank ℚ K
    let g := (InfinitePlace.mk σ.toRingHom).mult
    let N := (Finset.Icc 1 m).lcm id
    let B := (D:ℝ) * (S^(Fintype.card J+1) * (H+1))
    0 < T → (↑(m*k):ℝ)/T ≤ R →
    (∀ i, |(b r:ℝ)| * L i + |(b i:ℝ)| * L r ≤ R) →
    H * ((↑(m*k):ℝ)/T + ((∑ i, (L i:ℝ)*‖ℓ i‖) + L r * Real.exp (-V₁))) * Real.exp 1 ≤ Y →
    0 ≤ P → 0 ≤ U → 0 ≤ V → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U+V) →
    g * (Fintype.card J+1:ℝ) * t^2 ≤ (S+Fintype.card J:ℝ) * D * (H+1) * P →
    B * ((N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
      Real.exp Y) ≤ Real.exp U →
    B * (Real.exp P * (N:ℝ)^S) ≤ Real.exp P₁ →
    B * (Real.exp P * (N:ℝ)^S) * M ≤ Real.exp P₂ →
    0 ≤ P₁+U₂ →
    (Real.exp 1 * (1+Fintype.card J*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) ≤ Real.exp U₂ →
    ((D:ℝ)-g)*(P₁+U₂) + (∑ i, (↑(D+H*L i):ℝ)*(l i*D)) ≤ g*U₄ →
    H * (L r:ℝ) * Real.exp (-V₁) ≤ 1 →
    Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k) +
      Real.exp (P₂+U₂) * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U₄) →
    let V₀ : AddSubgroup (I → ℤ) :=
      { carrier := {a | (fun i => (a i:ℂ)) ∈ V'}
        zero_mem' := by
          change (fun _ => ((0:ℤ):ℂ)) ∈ V'
          simp only [Int.cast_zero]
          exact V'.zero_mem
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred,Pi.add_apply,Int.cast_add]
          exact V'.add_mem ha hb
        neg_mem' := by
          intro a ha
          simp only [Set.mem_ofPred,Pi.neg_apply,Int.cast_neg]
          exact V'.neg_mem ha }
    let u (a : I → ℤ) (j) := (↑(b r*a (f j)-b (f j)*a r):ℂ)
    let y (a : I → ℤ) := ∏ i, σ (x i) ^ a i
    ∃ Q : Polynomial (MvPolynomial (Option J) ℂ), Q ≠ 0 ∧ Q.natDegree ≤ H ∧
      (∀ n, (Q.coeff n).totalDegree < S) ∧
    let d := Fintype.card J+2
    let R' := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R') := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let E (j : ℕ) := {a : I → ℤ // a ∈ V₀ ∧ ∀ i, (a i).natAbs ≤ j * w i}
    ∃ τ : (I → ℤ) → R' →+* R',
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) ∧
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) ∧
      (∀ a b p, τ a (τ b p) = τ (a+b) p) ∧
      let B (j : ℕ) := Ideal.span {p : R' | ∃ a : E j, ∃ n ≤ j*((m*k)/d), p = τ a.val (Δ^[n] Q)}
      ∃ (j : ℕ) (P : Ideal R'), j < d ∧ P.IsPrime ∧ B (j+1) ≤ P ∧ X ∉ P ∧
        P.height = ↑(j+1) ∧ (∀ a : E 1, P.comap (τ a.val) ∈ (B j).minimalPrimes) ∧
        let L (x : Option J → ℂ) (c : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) c q = 0
        let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
        let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
        let M (a : I → ℤ) := P.comap (τ a)
        let mult := ∀ a : E 1, ∀ [(M a.val).IsPrime],
          let f := algebraMap R' (Localization.AtPrime (M a.val))
          ∃ A : ℕ → Ideal (Localization.AtPrime (M a.val)), StrictAnti A ∧ (B j).map f ≤ A ((m*k)/d+1)
        ∃ W : Submodule ℂ (Option J → ℂ),
          (∀ z, z ∈ W ↔ ∀ x y, y ≠ 0 → L x y → L (x+z) y) ∧
          (∀ a b, M a = M b → W.mkQ (v a) = W.mkQ (v b) ∧ y a / y b ∈ F) ∧
          ((F.Finite ∧ mult) ∨ (W ≠ ⊤ ∧ (∀ c ≠ 0, c ∈ F) ∧
            (Pi.single none 1 ∈ W ∨ mult))) := by
  intro D g N B hT hR hL hY hP hU hV hθ ht' hdim hB h₁ h₂ hpos hcost hv hsmall herr V₀ u y
  have := g0ThueMultiFinite (Option J) S
  let _ : Fintype {j : Option J → ℕ // ∑ i, j i < S} := Fintype.ofFinite _
  let A := {a : I → ℤ // a ∈ V₀ ∧ ∀ i, (a i).natAbs ≤ L i}
  let u' (a : A) (j) := b r*a.val (f j) - b (f j)*a.val r
  obtain ⟨θ,hlin⟩ := g0ThueSubspaceChart ℓ r b hb V' hV' f hfree
  have hs (a : A) := g0ThueSample ℓ b r hb L a.val a.property.2
  obtain ⟨_,Q,hQ,hH,hdegQ,hvan⟩ := g0ThueSimultaneous (H := H) σ x l hl hl' ℓ he r b hb hg
    ξ v hd hξ hM hnorm F h0 hf hdeg ht hm hk hS (fun a : A => a.val) L
    (fun a => a.property.2) u' θ (fun a => hlin a.val a.property.1) hT hR
    (fun a j => ((hs a).1 (f j)).trans (hL _))
    (fun a => le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((hs a).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hΛ
        (Nat.cast_nonneg _))))) (Nat.cast_nonneg H)) (Real.exp_pos _).le) hY)
    hP hU hV hθ ht' hdim hB h₁ h₂ hpos hcost hv hsmall herr hΛ
  have hu (a a' : I → ℤ) : u (a+a') = u a + u a' := by
    funext j
    simp only [u,Pi.add_apply,Int.cast_sub,Int.cast_add,Int.cast_mul]
    ring
  have hy (a a' : I → ℤ) : y (a+a') = y a * y a' := by
    have hn (i) : σ (x i) ≠ 0 := (he i) ▸ Complex.exp_ne_zero _
    simp only [y,Pi.add_apply,zpow_add₀ (hn _),Finset.prod_mul_distrib]
  obtain ⟨τ,hX,hC,hτ,j,P',hj,hp,hB',hY',hh,hmin⟩ :=
    g0ThueZeroComponent u y hu hy (by simp [y]) V₀ L w hw Q hQ (m*k)
      (fun a ha hL' n hn => hvan ⟨a,ha,hL'⟩ n hn)
  exact ⟨Q,hQ,hH,hdegQ,τ,hX,hC,hτ,j,P',hj,hp,hB',hY',hh,hmin,
    g0ThueOrbit u y hu hy (by simp [y]) V₀ w Q hQ ((m*k)/(Fintype.card J+2)) j
      τ hX hC hτ P' hp hB' hY'⟩

end ThueLattice

section ThueBezout

open scoped Classical
open Module

/-- A separator for one minimal prime vanishes modulo the localized ideal
at every other prime in the finite family. -/
lemma g0ThueSeparator {R ι : Type} [CommRing R] [Fintype ι]
    (B : Ideal R) (M : ι → Ideal R) [∀ i, (M i).IsPrime]
    (hm : ∀ i, M i ∈ B.minimalPrimes) (hi : Function.Injective M) (i : ι) :
    ∃ z ∉ M i, ∀ j, j ≠ i →
      let f := algebraMap R (Localization.AtPrime (M j))
      f z ∈ B.map f := by
  let f (j : ι) := algebraMap R (Localization.AtPrime (M j))
  have hex (j : ι) : ∃ z ∉ M i, j ≠ i → f j z ∈ B.map (f j) := by
    by_cases he : j = i
    · exact ⟨1,(M i).one_notMem,fun h => (h he).elim⟩
    obtain ⟨x,hx,hx'⟩ := SetLike.not_le_iff_exists.mp
      (show ¬ M j ≤ M i from fun h => he (hi (le_antisymm h ((hm i).2 (hm j).1 h))))
    have hr : f j x ∈ (B.map (f j)).radical := by
      rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ _ _ (hm j)]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n,hn⟩ := hr
    exact ⟨x^n,fun h => hx' (Ideal.IsPrime.mem_of_pow_mem inferInstance n h),
      fun _ => by rwa [map_pow]⟩
  choose z hz hz' using hex
  refine ⟨∏ j, z j,?_,fun j h => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    exact fun ⟨j,_,hj⟩ => hz j hj
  dsimp only
  rw [← Finset.mul_prod_erase _ z (Finset.mem_univ j),map_mul]
  exact Ideal.mul_mem_right _ _ (hz' j h)

/-- A unit factor can be removed without changing ideal membership. -/
lemma g0ThueUnitCancel {R : Type} [CommRing R] (I : Ideal R) {x y : R}
    (hy : IsUnit y) (h : x*y ∈ I) : x ∈ I := by
  obtain ⟨u,rfl⟩ := hy
  simpa [mul_assoc] using I.mul_mem_right (↑u⁻¹) h

/-- Clear denominators in successive differences of a local chain.
A sum with coefficients either zero or units detects its first nonzero layer. -/
lemma g0ThueLocalBasis {R : Type} [CommRing R] (B M : Ideal R)
    [hp : M.IsPrime] (hB : B ≤ M) (μ : ℕ) :
    let f := algebraMap R (Localization.AtPrime M)
    (μ = 1 ∨ ∃ A : ℕ → Ideal (Localization.AtPrime M), StrictAnti A ∧ B.map f ≤ A μ) →
    ∃ z : Fin μ → R, ∀ u : Fin μ → R, (∀ i, u i = 0 ∨ u i ∉ M) →
      f (∑ i, z i * u i) ∈ B.map f → ∀ i, u i = 0 := by
  intro f h
  rcases h with rfl | ⟨A,hA,hB'⟩
  · refine ⟨fun _ => 1,fun u hu he i => ?_⟩
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at he
    rw [Subsingleton.elim i default]
    refine (hu _).resolve_right fun hn => ?_
    have hh := Ideal.map_mono (f := f) hB he
    rw [Localization.AtPrime.map_eq_maximalIdeal] at hh
    exact hh ((IsLocalization.AtPrime.isUnit_to_map_iff _ M _).mpr hn)
  have hex (i : Fin μ) : ∃ z, f z ∈ A i.val ∧ f z ∉ A (i.val+1) := by
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt (hA (Nat.lt_succ_self i.val))
    obtain ⟨⟨z,s⟩,he⟩ := IsLocalization.surj M.primeCompl x
    change x * f s.val = f z at he
    refine ⟨z,he ▸ (A _).mul_mem_right _ hx,fun hz => hx' (g0ThueUnitCancel _
      ((IsLocalization.AtPrime.isUnit_to_map_iff _ M _).mpr s.property) ?_)⟩
    rwa [he]
  choose z hz hz' using hex
  refine ⟨z,fun u hu he i => ?_⟩
  by_contra hi
  let s := Finset.univ.filter fun k => u k ≠ 0
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.min' hs
  have hk : u k ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  have hh := hA.antitone k.isLt (hB' he)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),map_add,map_mul,map_sum] at hh
  apply hz' k
  apply g0ThueUnitCancel _ ((IsLocalization.AtPrime.isUnit_to_map_iff _ M _).mpr
    ((hu k).resolve_left hk))
  apply ((A _).add_mem_iff_left _).mp hh
  apply Ideal.sum_mem
  intro l hl
  by_cases h : u l = 0
  · simp [h]
  have hkl : k < l := lt_of_le_of_ne (s.min'_le l
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (Finset.mem_erase.mp hl).1.symm
  rw [map_mul]
  exact (A _).mul_mem_right _ (hA.antitone (show k.val+1 ≤ l.val from hkl) (hz l))

/-- Representatives of all the local layers are simultaneously independent
for coefficients that vanish or avoid the corresponding prime. -/
lemma g0ThueBranchBasis {R ι : Type} [CommRing R] [Fintype ι]
    (B : Ideal R) (M : ι → Ideal R) [∀ i, (M i).IsPrime]
    (hm : ∀ i, M i ∈ B.minimalPrimes) (hi : Function.Injective M) (μ : ℕ) :
    let f (i : ι) := algebraMap R (Localization.AtPrime (M i))
    (μ = 1 ∨ ∀ i, ∃ A : ℕ → Ideal (Localization.AtPrime (M i)),
      StrictAnti A ∧ B.map (f i) ≤ A μ) →
    ∃ z : ι × Fin μ → R, ∀ u : ι × Fin μ → R, (∀ a, u a = 0 ∨ u a ∉ M a.1) →
      (∀ i, f i (∑ a, z a * u a) ∈ B.map (f i)) → ∀ a, u a = 0 := by
  intro f h
  choose e he he' using g0ThueSeparator B M hm hi
  choose v hv using fun i => g0ThueLocalBasis B (M i) (hm i).1.2 μ
    (h.imp_right fun hh => hh i)
  refine ⟨fun a => v a.1 a.2 * e a.1,?_⟩
  rintro u hu ht ⟨i,k⟩
  have hh := ht i
  rw [Fintype.sum_prod_type,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    map_add,map_sum (f i) _ (Finset.univ.erase i)] at hh
  have hw (j : ι) (hj : j ≠ i) (l : Fin μ) :
      f i (v j l * e j * u (j,l)) ∈ B.map (f i) := by
    rw [map_mul,map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (he' j i hj.symm))
  have hh' := ((B.map (f i)).add_mem_iff_left (Ideal.sum_mem _ fun j hj => by
    rw [map_sum]
    exact Ideal.sum_mem _ (fun l _ => hw j (Finset.mem_erase.mp hj).1 l))).mp hh
  have hu' (l : Fin μ) : e i * u (i,l) = 0 ∨ e i * u (i,l) ∉ M i := by
    rcases hu (i,l) with h|h
    · exact Or.inl (by rw [h,mul_zero])
    exact Or.inr (Ideal.IsPrime.mul_notMem inferInstance (he i) h)
  simp only [mul_assoc] at hh'
  have heq := hv i _ hu' hh' k
  rcases hu (i,k) with h|h
  · exact h
  exact False.elim (Ideal.IsPrime.mul_notMem (I := M i) inferInstance (he i) h
    (heq.symm ▸ (M i).zero_mem))

/-- Translating the additive variables cannot raise total degree. -/
lemma g0ThueTranslateDegree {I : Type} (v : I → ℂ) (p : MvPolynomial I ℂ) :
    (MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i)) p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [MvPolynomial.eval₂Hom_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C,zero_add]
  apply le_trans _ (MvPolynomial.le_totalDegree hi)
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (MvPolynomial.totalDegree_pow _ _).trans
  apply (Nat.mul_le_mul_left _ (MvPolynomial.totalDegree_add _ _)).trans
  simp

/-- The mixed derivative acts coefficientwise and preserves the two bounds. -/
lemma g0ThueJetDegree {J : Type} {S H : ℕ} :
    let R := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (p : R) := ∑ i ∈ Finset.range (p.natDegree+1),
      C (MvPolynomial.pderiv none (p.coeff i) + i * p.coeff i) * X^i
    ∀ p : R, p.natDegree ≤ H → (∀ i, (p.coeff i).totalDegree ≤ S) →
      ∀ n, (Δ^[n] p).natDegree ≤ H ∧ ∀ i, ((Δ^[n] p).coeff i).totalDegree ≤ S := by
  intro R Δ p hH hS n
  have hc (q : R) (i) : (Δ q).coeff i =
      MvPolynomial.pderiv none (q.coeff i) + i * q.coeff i := by
    unfold Δ
    rw [finsetSum_coeff,Finset.sum_eq_single i,coeff_C_mul_X_pow,ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hj)]
    · intro hi
      have h : q.natDegree < i := by simp only [Finset.mem_range] at hi; omega
      simp [coeff_eq_zero_of_natDegree_lt h]
  induction n with
  | zero => exact ⟨hH,hS⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [hc,coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt hi)]
      simp
    intro i
    rw [hc]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le _ _
    · apply le_trans _ (ih.2 i)
      apply Finset.sup_le
      intro m hm
      rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at hm
      have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
        (left_ne_zero_of_mul hm))
      rw [Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl)] at hd
      exact le_trans (Nat.le_add_right _ _) hd
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      rw [← map_natCast (MvPolynomial.C (R := ℂ)),MvPolynomial.totalDegree_C,zero_add]
      exact ih.2 i

/-- Coefficient formula for the translation and dilation on the mixed ring. -/
lemma g0ThueTranslateCoeff {I : Type} (v : I → ℂ) (y : ℂ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let T := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
    ∀ τ : R →+* R, τ X = C (MvPolynomial.C y) * X → (∀ p, τ (C p) = C (T p)) →
      ∀ (p : R) (n : ℕ), (τ p).coeff n = T (p.coeff n) * MvPolynomial.C (y^n) := by
  intro R T τ hX hC p n
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,map_sum,finsetSum_coeff]
  have he (i : ℕ) : (τ (C (p.coeff i) * X^i)).coeff n =
      if n = i then T (p.coeff i) * MvPolynomial.C (y^i) else 0 := by
    rw [map_mul,hC,map_pow,hX,mul_pow,← map_pow,← map_pow,← mul_assoc,← map_mul,
      coeff_C_mul_X_pow]
  simp_rw [he]
  rw [Finset.sum_eq_single n,ite_eq_left rfl]
  · exact fun i _ hi => ite_eq_right (Ne.symm hi)
  intro hn
  have h : p.natDegree < n := by simp only [Finset.mem_range] at hn; omega
  simp [coeff_eq_zero_of_natDegree_lt h]

/-- Both degree bounds hold on the complex span of all the chosen equations. -/
lemma g0ThueSpanDegree {I : Type} {H S : ℕ}
    (G : Set (Polynomial (MvPolynomial I ℂ)))
    (hg : ∀ p ∈ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S) :
    ∀ p ∈ Submodule.span ℂ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem q h => exact hg q h
  | zero => simp
  | add q r _ _ hq hr =>
    refine ⟨(natDegree_add_le _ _).trans (max_le hq.1 hr.1),fun i => ?_⟩
    rw [coeff_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hq.2 i) (hr.2 i))
  | smul a q _ hq =>
    refine ⟨(natDegree_smul_le _ _).trans hq.1,fun i => ?_⟩
    rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (hq.2 i)

/-- The bounds of a product are the sums of the respective bounds. -/
lemma g0ThueMulDegree {I : Type} {H S H' S' : ℕ}
    {p q : Polynomial (MvPolynomial I ℂ)}
    (hp : p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S)
    (hq : q.natDegree ≤ H' ∧ ∀ i, (q.coeff i).totalDegree ≤ S') :
    (p*q).natDegree ≤ H+H' ∧ ∀ i, ((p*q).coeff i).totalDegree ≤ S+S' := by
  refine ⟨(natDegree_mul_le).trans (Nat.add_le_add hp.1 hq.1),fun i => ?_⟩
  rw [coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun j _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp.2 _) (hq.2 _))

open RingTheory.Sequence

/-- Split off the last nonzerodivisor in a weakly regular sequence. -/
lemma g0ThueRegularLast {R : Type} [CommRing R] (l : List R) (x : R) :
    IsWeaklyRegular R (l ++ [x]) ↔ IsWeaklyRegular R l ∧
      IsSMulRegular (R ⧸ Ideal.ofList l) x := by
  have he (I : Ideal R) : I • (⊤ : Submodule R R) = I := Ideal.mul_top _
  constructor
  · intro h
    constructor
    · refine ⟨fun i hi => ?_⟩
      have hs := h.regular_mod_prev i (by simp; omega)
      rwa [List.getElem_append_left hi,List.take_append_of_le_length hi.le] at hs
    have hs := h.regular_mod_prev l.length (by simp)
    rw [List.take_left,he,List.getElem_append_right le_rfl] at hs
    simpa using hs
  rintro ⟨h,hx⟩
  refine ⟨fun i hi => ?_⟩
  by_cases hl : i < l.length
  · rw [List.getElem_append_left hl,List.take_append_of_le_length hl.le]
    exact h.regular_mod_prev i hl
  have h' : i = l.length := by simp at hi; omega
  subst i
  rw [List.take_left,he,List.getElem_append_right le_rfl]
  simpa using hx

/-- Properness of the ideal generated by a weakly regular list inside a prime. -/
lemma g0ThueRegularInPrime {R : Type} [CommRing R] (M : Ideal R) [hp : M.IsPrime]
    {l : List R} (h : IsWeaklyRegular R l) (hl : ∀ x ∈ l, x ∈ M) :
    RingTheory.Sequence.IsRegular R l := by
  refine ⟨h,?_⟩
  rw [show Ideal.ofList l • (⊤ : Submodule R R) = Ideal.ofList l from Ideal.mul_top _]
  exact fun he => hp.ne_top (top_unique (he.symm ▸
    (show Ideal.ofList l ≤ M from Ideal.span_le.mpr fun x hx => hl x hx)))

/-- Avoid all associated primes of the local quotients with a single
complex linear combination of the generators of the jet ideal. -/
lemma g0ThueAvoid {R ι : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    [Finite ι] (G : Set R) (M : ι → Ideal R) [∀ i, (M i).IsPrime]
    (hm : ∀ i, M i ∈ (Ideal.span G).minimalPrimes) :
    let A (i) := Localization.AtPrime (M i)
    let f (i) := algebraMap R (A i)
    ∀ (I : ∀ i, Ideal (A i)), (∀ i, ∃ g ∈ M i, IsSMulRegular (A i ⧸ I i) (f i g)) →
    ∃ x ∈ Submodule.span ℂ G, ∀ i, IsSMulRegular (A i ⧸ I i) (f i x) := by
  intro A f I hg
  let D (i) := A i ⧸ I i
  let T (i) := associatedPrimes (A i) (D i)
  let _ (i) : Finite (T i) := (associatedPrimes.finite (A i) (D i)).to_subtype
  let V := Submodule.span ℂ G
  let W (a : Σ i, T i) : Submodule ℂ V :=
    Submodule.comap V.subtype (Submodule.restrictScalars ℂ (a.2.val.comap (f a.1)))
  have mem (i) (x : A i) : ¬ IsSMulRegular (D i) x ↔ ∃ P ∈ T i, x ∈ P := by
    change x ∈ {r | IsSMulRegular (D i) r}ᶜ ↔ _
    rw [← biUnion_associatedPrimes_eq_compl_regular]
    simp only [Set.mem_iUnion,SetLike.mem_coe,T,exists_prop]
  have hn (a) : W a ≠ ⊤ := by
    rintro h
    obtain ⟨i,P,hp⟩ := a
    have hP : P.IsPrime := IsAssociatedPrime.isPrime hp
    have hle : (Ideal.span G).map (f i) ≤ P := by
      apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.span_le.mpr
      intro x hx
      exact show (⟨x,Submodule.subset_span hx⟩ : V) ∈ W ⟨i,P,hp⟩ from
        by rw [h]; exact Submodule.mem_top
    have ht := Ideal.radical_mono hle
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ _ _ (hm i),
      hP.radical] at ht
    obtain ⟨g,hg',hr⟩ := hg i
    exact ((mem i _).mpr ⟨P,hp,ht (Ideal.mem_map_of_mem _ hg')⟩) hr
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top W hn
  refine ⟨x,x.property,fun i => ?_⟩
  by_contra h
  obtain ⟨P,hp,he⟩ := (mem i _).mp h
  exact hx ⟨i,P,hp⟩ he

/-- Replace the varying initial parts of local regular sequences by a
common list from the bounded span, one element at a time. -/
lemma g0ThueCommonRegular {R ι : Type} [CommRing R] [IsNoetherianRing R]
    [Algebra ℂ R] [Finite ι] (G : Set R) (M : ι → Ideal R) [∀ i, (M i).IsPrime]
    (hm : ∀ i, M i ∈ (Ideal.span G).minimalPrimes) (n : ℕ) :
    let A (i) := Localization.AtPrime (M i)
    let f (i) := algebraMap R (A i)
    let V := Submodule.span ℂ G
    ∀ l : List R, (∀ x ∈ l, x ∈ V) →
      (∀ i, ∃ t : List R, t.length = n ∧ (∀ x ∈ t, x ∈ M i) ∧
        RingTheory.Sequence.IsRegular (A i) ((t ++ l).map (f i))) →
      ∃ t : List R, t.length = n+l.length ∧ (∀ x ∈ t, x ∈ V) ∧
        ∀ i, IsWeaklyRegular (A i) (t.map (f i)) := by
  intro A f V
  have hv (i) : V ≤ Submodule.restrictScalars ℂ (M i) :=
    Submodule.span_le.mpr fun _ hx => (hm i).1.2 (Ideal.subset_span hx)
  induction n with
  | zero =>
    intro l hl h
    refine ⟨l,(zero_add _).symm,hl,fun i => ?_⟩
    obtain ⟨t,ht,_,hr⟩ := h i
    rw [List.length_eq_zero_iff.mp ht,List.nil_append] at hr
    exact hr.toIsWeaklyRegular
  | succ n ih =>
    intro l hl h
    have hex (i) : ∃ (g : R) (t : List R), t.length = n ∧ g ∈ M i ∧
        (∀ x ∈ t, x ∈ M i) ∧ IsWeaklyRegular (A i) ((t ++ l).map (f i)) ∧
        IsSMulRegular (A i ⧸ Ideal.ofList ((t ++ l).map (f i))) (f i g) := by
      obtain ⟨_|⟨g,t⟩,ht,hm',hr⟩ := h i
      · simp at ht
      have hw := IsLocalRing.isRegular_of_perm hr
        (List.perm_append_singleton (f i g) ((t ++ l).map (f i))).symm
      exact ⟨g,t,Nat.succ.inj ht,hm' _ List.mem_cons_self,
        fun x hx => hm' x (List.mem_cons_of_mem _ hx),
        (g0ThueRegularLast _ _).mp hw.toIsWeaklyRegular⟩
    choose g t ht hg ht' hr hr' using hex
    obtain ⟨x,hx,hx'⟩ := g0ThueAvoid G M hm
      (fun i => Ideal.ofList ((t i ++ l).map (f i))) (fun i => ⟨_,hg i,hr' i⟩)
    have hx'' : ∀ y ∈ l ++ [x], y ∈ V := by
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact hl _ h
      rwa [List.mem_singleton.mp h]
    obtain ⟨t',ht'',hy,hr''⟩ := ih (l ++ [x]) hx'' (by
      intro i
      refine ⟨t i,ht i,ht' i,g0ThueRegularInPrime (IsLocalRing.maximalIdeal (A i)) ?_ ?_⟩
      · rw [← List.append_assoc,List.map_append,List.map_singleton]
        exact (g0ThueRegularLast _ _).mpr ⟨hr i,hx' i⟩
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M i)]
      apply Ideal.mem_map_of_mem
      exact (List.mem_append.mp hz).elim (ht' i z) fun h => hv i (hx'' z h))
    exact ⟨t',by simp at ht''; omega,hy,hr''⟩

/-- Substituting a fresh variable proves regularity after localization.
Earlier equations stay constant and the leading coefficient becomes a unit. -/
lemma g0ThueFreshRegular {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]
    (l : List R) (hl : ∀ x ∈ l, x ∈ M) (g u : R) (T : R →+* R[X])
    (ht : ∀ x, eval u (T x) = x) (hc : ∀ x ∈ l, T x = C x)
    (hg : (T g).leadingCoeff ∉ M) :
    let A := Localization.AtPrime M
    let f := algebraMap R A
    IsSMulRegular (A ⧸ Ideal.ofList (l.map f)) (f g) := by
  intro A f
  let I := Ideal.ofList l
  let J := I.map f
  have hle : I ≤ M := Ideal.span_le.mpr fun x hx => hl x hx
  have hj : J ≠ ⊤ := by
    have h : J ≤ IsLocalRing.maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
      exact Ideal.map_mono hle
    exact fun he => (IsLocalRing.maximalIdeal A).one_notMem (h (he.symm ▸ Submodule.mem_top))
  let _ : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hj
  let r := (Ideal.Quotient.mk J).comp f
  have hr (x) : r x = 0 ↔ f x ∈ J := Ideal.Quotient.eq_zero_iff_mem
  let t := (mapRingHom r).comp T
  have hz : I ≤ RingHom.ker t := by
    apply Ideal.span_le.mpr
    intro x hx
    change (T x).map r = 0
    rw [hc x hx,map_C,(hr x).mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span hx)),map_zero]
  have hu : IsUnit (r (T g).leadingCoeff) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff A M _).mpr hg).map (Ideal.Quotient.mk J)
  have hu' : IsUnit (t g).leadingCoeff := by
    change IsUnit ((T g).map r).leadingCoeff
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero r hu.ne_zero]
  rw [← Ideal.map_ofList,isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj M.primeCompl x
  change x * f s.val = f b at hb
  change f g * x ∈ J at hx
  apply g0ThueUnitCancel _ ((IsLocalization.AtPrime.isUnit_to_map_iff A M _).mpr s.property)
  rw [hb]
  have hh := J.mul_mem_right (f s.val) hx
  rw [mul_assoc,hb,← map_mul] at hh
  obtain ⟨a,ha,he⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M.primeCompl A I _).mp hh
  rw [← mul_assoc,mul_comm a,mul_assoc] at he
  have he' : t (g * (a*b)) = 0 := hz he
  rw [map_mul,isUnit_leadingCoeff_mul_right_eq_zero_iff hu'] at he'
  have he'' := congrArg (eval (r u)) (show (T (a*b)).map r = 0 from he')
  rw [eval_map,eval₂_at_apply,ht,eval_zero,hr,map_mul,mul_comm] at he''
  exact g0ThueUnitCancel _ ((IsLocalization.AtPrime.isUnit_to_map_iff A M _).mpr ha) he''

/-- Maximal independent additive coordinates give a nonzero relation
over those coordinates for each omitted variable. -/
lemma g0ThueFreeSet {I : Type} [Fintype I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) [hp : P.IsPrime] :
    let free (D : Finset I) := ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ P → p = 0
    ∃ D, free D ∧ ∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ P ∧ p ≠ 0 := by
  intro free
  have h0 : free ∅ := by
    intro p h hp'
    have h' : ∃ z : ℂ, MvPolynomial.C z = p := by
      unfold MvPolynomial.supported at h
      simp only [Finset.coe_empty,Set.image_empty,Algebra.adjoin_empty] at h
      exact h
    obtain ⟨z,rfl⟩ := h'
    by_cases hz : z = 0
    · simp [hz]
    exact (hp.ne_top (P.eq_top_of_isUnit_mem hp'
      (((isUnit_iff_ne_zero.mpr hz).map MvPolynomial.C).map C))).elim
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image (Finset.univ.filter free) Finset.card
    ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  refine ⟨D,(Finset.mem_filter.mp hD).2,fun i hi => ?_⟩
  have h : ¬ free (insert i D) := fun he =>
    (Finset.card_lt_card (Finset.ssubset_insert hi)).not_ge
      (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  unfold free at h
  rw [Finset.coe_insert] at h
  push Not at h
  exact h

/-- Maps agreeing on the selected coordinates agree on every supported polynomial. -/
lemma g0ThueSupportedEq {I A : Type} [CommRing A] {D : Set I}
    (f g : MvPolynomial I ℂ →+* A) (h : ∀ z, f (MvPolynomial.C z) = g (MvPolynomial.C z))
    (h' : ∀ i ∈ D, f (MvPolynomial.X i) = g (MvPolynomial.X i))
    (p) (hp : p ∈ MvPolynomial.supported ℂ D) : f p = g p := by
  unfold MvPolynomial.supported at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,hi,rfl⟩ := hx; exact h' i hi
  | algebraMap z => exact h z
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]

/-- Regard a polynomial on one enlarged coordinate set as univariate.
Reinserting the variable recovers the polynomial. -/
lemma g0ThueSplitVariable {I : Type} (i : I) :
    let A := MvPolynomial I ℂ
    ∃ T : A →+* A[X], (∀ p, eval (MvPolynomial.X i) (T p) = p) ∧
      (∀ D : Set I, i ∉ D → ∀ p ∈ MvPolynomial.supported ℂ D, T p = C p) ∧
      (∀ D : Set I, ∀ p ∈ MvPolynomial.supported ℂ (insert i D),
        ∀ n, (T p).coeff n ∈ MvPolynomial.supported ℂ D) ∧
      ∀ (x : I → ℂ) (z : ℂ) p,
        eval₂ (MvPolynomial.eval x) z (T p) = MvPolynomial.eval (Function.update x i z) p := by
  intro A
  let T : MvPolynomial I ℂ →+* (MvPolynomial I ℂ)[X] := MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun j => if j = i then X else C (MvPolynomial.X j))
  refine ⟨T,?_,?_,?_,?_⟩
  · have he : (evalRingHom (MvPolynomial.X i)).comp T = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [T]
      intro j
      by_cases h : j = i <;> simp [T,h]
    exact DFunLike.congr_fun he
  · intro D hi p hp
    apply g0ThueSupportedEq T C (fun _ => by simp [T]) _ _ hp
    intro j hj
    have h : j ≠ i := by rintro rfl; contradiction
    simp [T,h]
  · intro D p hp
    let B := MvPolynomial.supported ℂ D
    have hc (x : A) (hx : x ∈ B) (n) : (C x).coeff n ∈ B := by
      rw [coeff_C]
      split
      · exact hx
      exact B.zero_mem
    unfold MvPolynomial.supported at hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      by_cases h : j = i
      · subst j
        intro n
        rw [show T (MvPolynomial.X i) = X by simp [T],coeff_X]
        split
        · exact B.one_mem
        exact B.zero_mem
      rw [show T (MvPolynomial.X j) = C (MvPolynomial.X j) by simp [T,h]]
      exact hc _ (MvPolynomial.X_mem_supported.mpr ((Set.mem_insert_iff.mp hj).resolve_left h))
    | algebraMap c =>
      rw [MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
      exact hc _ (B.algebraMap_mem c)
    | add x y _ _ hx hy =>
      intro n
      rw [map_add,coeff_add]
      exact B.add_mem (hx _) (hy _)
    | mul x y _ _ hx hy =>
      intro n
      rw [map_mul,coeff_mul]
      exact B.sum_mem fun _ _ => B.mul_mem (hx _) (hy _)
  intro x z
  have he : (eval₂RingHom (MvPolynomial.eval x) z).comp T =
      MvPolynomial.eval (Function.update x i z) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [T]
    intro j
    by_cases h : j = i <;> simp [T,h]
  exact DFunLike.congr_fun he

/-- Triangular relations on the complementary additive coordinates form
a regular sequence locally at the component. -/
lemma g0ThueAdditiveRegular {I : Type}
    (M : Ideal (Polynomial (MvPolynomial I ℂ))) [M.IsPrime] (D : Finset I)
    (hf : ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ M → p = 0)
    (hr : ∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ M ∧ p ≠ 0) (s : Finset I) (hs : Disjoint s D) :
    let A := MvPolynomial I ℂ
    let R := Polynomial A
    let L := Localization.AtPrime M
    let f := algebraMap R L
    ∃ l : List R, l.length = s.card ∧ (∀ x ∈ l, x ∈ M) ∧
      (∀ x ∈ l, ∃ p ∈ MvPolynomial.supported ℂ ((s : Set I) ∪ D), x = C p) ∧
      IsWeaklyRegular L (l.map f) := by
  intro A R L f
  induction s using Finset.induction_on with
  | empty => exact ⟨[],rfl,by simp,by simp,IsWeaklyRegular.nil _ _⟩
  | @insert i s hi ih =>
    obtain ⟨hi',hs'⟩ := Finset.disjoint_insert_left.mp hs
    obtain ⟨l,hl,hmem,hprev,hreg⟩ := ih hs'
    obtain ⟨p,hp,hM,hne⟩ := hr i hi'
    obtain ⟨T,ht,hc,hd,_⟩ := g0ThueSplitVariable i
    have hn : T p ≠ 0 := fun h => hne (by rw [← ht p,h,eval_zero])
    have hu : C (T p).leadingCoeff ∉ M :=
      fun h => leadingCoeff_ne_zero.mpr hn (hf _ (hd _ p hp _) h)
    refine ⟨l ++ [C p],by simp [hl,hi],?_,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact hmem x h
      rwa [List.mem_singleton.mp h]
    · intro x hx
      rw [Finset.coe_insert,Set.insert_union]
      rcases List.mem_append.mp hx with h|h
      · obtain ⟨q,hq,rfl⟩ := hprev x h
        exact ⟨q,MvPolynomial.supported_mono (Set.subset_insert _ _) hq,rfl⟩
      exact ⟨p,MvPolynomial.supported_mono (Set.insert_subset_insert Set.subset_union_right)
        hp,List.mem_singleton.mp h⟩
    rw [List.map_append,List.map_singleton,g0ThueRegularLast]
    refine ⟨hreg,?_⟩
    let U : R →+* R[X] := eval₂RingHom (S := R[X]) ((mapRingHom (C : A →+* R)).comp T) (C X)
    have he (q : A) : U (C q) = (T q).map C := eval₂_C _ _
    apply g0ThueFreshRegular M l hmem _ (C (MvPolynomial.X i)) U
    · have h : (evalRingHom (C (MvPolynomial.X i))).comp U = RingHom.id R := by
        apply Polynomial.ringHom_ext
        · intro q
          change eval (C (MvPolynomial.X i)) (U (C q)) = C q
          rw [he,eval_map,eval₂_at_apply,ht]
        change eval (C (MvPolynomial.X i)) (U X) = X
        rw [show U X = C X from eval₂_X _ _,eval_C]
      exact DFunLike.congr_fun h
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := hprev x hx
      rw [he,hc _ (by simp [hi,hi']) _ hq,map_C]
    rw [he,leadingCoeff_map_of_leadingCoeff_ne_zero C
      (fun h => hu (h.symm ▸ M.zero_mem))]
    exact hu

/-- Every stabilizer direction is determined by its free coordinates.
Otherwise a nonzero univariate relation would vanish on a whole line. -/
lemma g0ThueFreeRank {I : Type} [Fintype I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) [hp : P.IsPrime] (hY : X ∉ P)
    (D : Finset I) (hf : ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ P → p = 0)
    (hr : ∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ P ∧ p ≠ 0) (W : Submodule ℂ (I → ℂ)) :
    let L (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    (∀ z ∈ W, ∀ x y, y ≠ 0 → L x y → L (x+z) y) → finrank ℂ W ≤ D.card := by
  intro L hW
  let f : W →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun w i => w.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices h : Function.Injective f by
    simpa using LinearMap.finrank_le_finrank_of_injective h
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro w hw
  apply Subtype.ext
  funext i
  change w.val i = 0
  have hz (j) (hj : j ∈ D) : w.val j = 0 := congrFun hw ⟨j,hj⟩
  by_cases hi : i ∈ D
  · exact hz i hi
  by_contra hn
  obtain ⟨p,hd,hm,hp'⟩ := hr i hi
  obtain ⟨T,ht,_,hc,he⟩ := g0ThueSplitVariable i
  have hne : T p ≠ 0 := fun h => hp' (by rw [← ht p,h,eval_zero])
  apply leadingCoeff_ne_zero.mpr hne
  apply hf _ (hc _ _ hd _)
  apply (g0ThueMixedLocus P hp hY _).mpr
  intro x y hy hx
  rw [eval₂_C]
  have hzero : (T p).map (MvPolynomial.eval x) = 0 := by
    apply Polynomial.funext
    intro z
    let c := (z-x i)/w.val i
    let x' := x + c • w.val
    have hxi : x' i = z := by
      change x i + c * w.val i = z
      rw [show c * w.val i = z-x i from div_mul_cancel₀ _ hn]
      ring
    have hx' := hW _ (W.smul_mem c w.property) _ _ hy hx _ hm
    rw [eval₂_C] at hx'
    rw [eval_zero,eval_map,he]
    refine Eq.trans (g0ThueSupportedEq _ (MvPolynomial.eval x') (by intro; simp) ?_ _ hd) hx'
    intro j hj
    rw [MvPolynomial.eval_X,MvPolynomial.eval_X]
    by_cases h : j = i
    · simp [h,hxi]
    have hj' := (Set.mem_insert_iff.mp hj).resolve_left h
    simp [x',h,hz j hj']
  have hh := congrArg (fun q : ℂ[X] => q.coeff (T p).natDegree) hzero
  simpa only [coeff_map,coeff_natDegree,coeff_zero] using hh

/-- If every leading coefficient belongs to the prime then every dilation
preserves the locus, by successively stripping off leading terms. -/
lemma g0ThueDilationRelation {I : Type}
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) :
    let L (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
    F.Finite → ∃ q ∈ P, C q.leadingCoeff ∉ P := by
  intro L F hF
  by_contra! h
  obtain ⟨c,hc⟩ := (hF.union (Set.finite_singleton 0)).exists_notMem
  apply hc
  apply Or.inl
  refine ⟨fun he => hc (Or.inr he),?_⟩
  intro x y _ hx q hq
  have hz (p) (hp : p ∈ P) : MvPolynomial.eval x p.leadingCoeff = 0 := by
    simpa only [eval₂_C] using hx _ (h p hp)
  induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases hn : q.natDegree = 0
    · obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hn
      rw [eval₂_C]
      simpa only [leadingCoeff_C] using hz _ hq
    have he : q.eraseLead ∈ P := (P.add_mem_iff_left (P.mul_mem_right (X^q.natDegree)
      (h q hq))).mp (by rwa [eraseLead_add_C_mul_X_pow])
    have hh := ih _ (show q.eraseLead.natDegree < n from q.eraseLead_natDegree_le.trans_lt
      (by omega)) _ he rfl
    conv_lhs => rw [← q.eraseLead_add_C_mul_X_pow]
    rw [eval₂_add,eval₂_mul,eval₂_C,hz q hq,zero_mul,add_zero,hh]

/-- Complete the additive sequence by the outer equation precisely
when the component has a relation with invertible leading coefficient. -/
lemma g0ThueLocalRegular {I : Type} [Fintype I]
    (M : Ideal (Polynomial (MvPolynomial I ℂ))) [M.IsPrime] (D : Finset I)
    (hf : ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ M → p = 0)
    (hr : ∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ M ∧ p ≠ 0) (δ : ℕ) (hδ : δ = 0 ∨ δ = 1 ∧ ∃ q ∈ M, C q.leadingCoeff ∉ M) :
    let R := Polynomial (MvPolynomial I ℂ)
    let L := Localization.AtPrime M
    let f := algebraMap R L
    ∃ l : List R, l.length = Fintype.card I - D.card + δ ∧ (∀ x ∈ l, x ∈ M) ∧
      RingTheory.Sequence.IsRegular L (l.map f) := by
  intro R L f
  obtain ⟨l,hl,hmem,hprev,hreg⟩ := g0ThueAdditiveRegular M D hf hr
    (Finset.univ \ D) Finset.sdiff_disjoint
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ] at hl
  suffices ∃ t : List R, t.length = Fintype.card I - D.card + δ ∧
      (∀ x ∈ t, x ∈ M) ∧ IsWeaklyRegular L (t.map f) by
    obtain ⟨t,ht,ht',hw⟩ := this
    refine ⟨t,ht,ht',g0ThueRegularInPrime (IsLocalRing.maximalIdeal L) hw ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := M)]
    exact Ideal.mem_map_of_mem _ (ht' x hx)
  rcases hδ with rfl | ⟨rfl,q,hq,hn⟩
  · exact ⟨l,hl,hmem,hreg⟩
  refine ⟨l ++ [q],by simp [hl],?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact hmem x h
    rwa [List.mem_singleton.mp h]
  rw [List.map_append,List.map_singleton,g0ThueRegularLast]
  refine ⟨hreg,g0ThueFreshRegular M l hmem q X (mapRingHom C) ?_ ?_ ?_⟩
  · intro p
    change eval X (p.map C) = _
    rw [eval_map,eval₂_C_X]
  · intro x hx
    obtain ⟨p,_,rfl⟩ := hprev x hx
    change (C p).map C = _
    rw [map_C]
  change (q.map C).leadingCoeff ∉ M
  rwa [leadingCoeff_map_of_leadingCoeff_ne_zero _ (fun h => hn (h.symm ▸ M.zero_mem))]

/-- A substitution preserves support in the additive coordinates and
cannot increase the outer degree. -/
lemma g0ThueTranslateSupport {I : Type} (v : I → ℂ) (y : ℂ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let T := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (v i))
    ∀ τ : R →+* R, τ X = C (MvPolynomial.C y) * X → (∀ p, τ (C p) = C (T p)) →
    (∀ D : Set I, ∀ p ∈ MvPolynomial.supported ℂ D, T p ∈ MvPolynomial.supported ℂ D) ∧
    (∀ p, (τ p).natDegree ≤ p.natDegree) ∧
    ∀ D : Set I, ∀ p : R, (∀ i, p.coeff i ∈ MvPolynomial.supported ℂ D) →
      ∀ i, (τ p).coeff i ∈ MvPolynomial.supported ℂ D := by
  intro R T τ hX hC
  have hc := g0ThueTranslateCoeff v y τ hX hC
  have hs (D : Set I) (p) (hp : p ∈ MvPolynomial.supported ℂ D) :
      T p ∈ MvPolynomial.supported ℂ D := by
    let B := MvPolynomial.supported ℂ D
    unfold MvPolynomial.supported at hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      rw [MvPolynomial.eval₂Hom_X']
      exact B.add_mem (MvPolynomial.X_mem_supported.mpr hi) (B.algebraMap_mem _)
    | algebraMap z =>
      rw [MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact B.mul_mem hx hy
  refine ⟨hs,?_,?_⟩
  · intro p
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [hc,coeff_eq_zero_of_natDegree_lt hn,map_zero,zero_mul]
  intro D p hp i
  rw [hc]
  exact (MvPolynomial.supported ℂ D).mul_mem (hs _ _ (hp i))
    ((MvPolynomial.supported ℂ D).algebraMap_mem _)

/-- Distinct dilations separate the outer powers below their cardinality
over the algebra of free additive coordinates. -/
lemma g0ThueDilationIndependent {I : Type} [Fintype I]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) [hp : P.IsPrime] (hY : X ∉ P)
    (D : Finset I) (hf : ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ P → p = 0) :
    let L (x : I → ℂ) (y : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) y q = 0
    let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
    ∀ s : Finset ℂ, ↑s ⊆ F → ∀ p ∈ P, p.natDegree < s.card →
      (∀ i, p.coeff i ∈ MvPolynomial.supported ℂ (D : Set I)) → p = 0 := by
  intro L F s hs p h hp' hd
  ext i : 1
  rw [coeff_zero]
  apply hf _ (hd i)
  apply (g0ThueMixedLocus P hp hY _).mpr
  intro x y hy hx
  let f (c : s) := c.val*y
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (mul_right_cancel₀ hy h)
  have hz : p.map (MvPolynomial.eval x) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    · intro c
      rw [eval_map]
      exact (hs c.property).2 _ _ hy hx p h
    simpa using (natDegree_map_le (f := MvPolynomial.eval x) (p := p)).trans_lt hp'
  rw [eval₂_C,← coeff_map,hz,coeff_zero]

/-- Pull back the free set, the omitted-coordinate relations and a possible
outer leading coefficient along an invertible translation. -/
lemma g0ThueTranslateRelations {I : Type}
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) (D : Finset I)
    (hf : ∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ P → p = 0)
    (hr : ∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ P ∧ p ≠ 0) (v w : I → ℂ) (y z : ℂ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let T (u : I → ℂ) := MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => MvPolynomial.X i + MvPolynomial.C (u i))
    ∀ τ ρ : R →+* R, τ X = C (MvPolynomial.C y) * X → (∀ p, τ (C p) = C (T v p)) →
      ρ X = C (MvPolynomial.C z) * X → (∀ p, ρ (C p) = C (T w p)) →
      (∀ p, τ (ρ p) = p) → (∀ p, ρ (τ p) = p) →
    let M := P.comap τ
    (∀ p ∈ MvPolynomial.supported ℂ (D : Set I), C p ∈ M → p = 0) ∧
    (∀ i ∉ D, ∃ p ∈ MvPolynomial.supported ℂ (insert i (D : Set I)),
      C p ∈ M ∧ p ≠ 0) ∧
    ((∃ q ∈ P, C q.leadingCoeff ∉ P) → ∃ q ∈ M, C q.leadingCoeff ∉ M) := by
  intro R T τ ρ hX hC hX' hC' hτ hρ M
  obtain ⟨hs,hd,_⟩ := g0ThueTranslateSupport v y τ hX hC
  obtain ⟨hs',hd',_⟩ := g0ThueTranslateSupport w z ρ hX' hC'
  refine ⟨?_,?_,?_⟩
  · intro p hp hm
    change τ (C p) ∈ P at hm
    rw [hC] at hm
    have h := hρ (C p)
    rw [hC,hf _ (hs _ _ hp) hm,map_zero,map_zero] at h
    exact C_injective (h.symm.trans (map_zero _).symm)
  · intro i hi
    obtain ⟨p,hp,hm,hn⟩ := hr i hi
    have h := hτ (C p)
    rw [hC'] at h
    refine ⟨T w p,hs' _ _ hp,Ideal.mem_comap.mpr (h.symm ▸ hm),fun he => hn ?_⟩
    rw [he,map_zero,map_zero] at h
    exact C_injective (h.symm.trans (map_zero _).symm)
  rintro ⟨q,hq,hn⟩
  refine ⟨ρ q,Ideal.mem_comap.mpr (by rwa [hτ]),fun he => hn ?_⟩
  have heq : (ρ q).natDegree = q.natDegree :=
    le_antisymm (hd' q) (by simpa only [hτ] using hd (ρ q))
  have h := g0ThueTranslateCoeff v y τ hX hC (ρ q) q.natDegree
  rw [hτ,coeff_natDegree,← heq,coeff_natDegree] at h
  change τ (C (ρ q).leadingCoeff) ∈ P at he
  rw [hC] at he
  rw [h,map_mul]
  exact P.mul_mem_right _ he

/-- Count additive monomials by adjoining one variable at a time. -/
lemma g0ThueMonomialCount (I : Type) [hI : Fintype I] (n : ℕ)
    [h : Fintype {b : I → ℕ // ∑ i, b i < n+1}] :
    Fintype.card {b : I → ℕ // ∑ i, b i < n+1} =
      (n+Fintype.card I).choose (Fintype.card I) := by
  revert h
  refine @Fintype.induction_empty_option (fun I _ =>
    ∀ [Fintype {b : I → ℕ // ∑ i, b i < n+1}], Fintype.card {b : I → ℕ // ∑ i, b i < n+1} =
      (n+Fintype.card I).choose (Fintype.card I)) ?_ ?_ ?_ I hI
  · intro I J _ e ih
    let _ := Fintype.ofEquiv J e.symm
    intro h
    have := g0ThueMultiFinite I (n+1)
    let _ : Fintype {b : I → ℕ // ∑ i, b i < n+1} := Fintype.ofFinite _
    rw [← Fintype.card_congr e,← ih]
    apply Fintype.card_congr
    apply Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl ℕ))
    intro b
    change (∑ i, b i) < n+1 ↔ (∑ i, b (e i)) < n+1
    rw [Equiv.sum_comp]
  · intro h
    rw [Fintype.card_pempty,Nat.choose_zero_right]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0,by simp⟩,fun _ => Subsingleton.elim _ _⟩
  · intro I _ ih h
    have := g0ThueMultiFinite I (n+1)
    let _ : Fintype {b : I → ℕ // ∑ i, b i < n+1} := Fintype.ofFinite _
    rw [Fintype.card_option]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _)
    rw [g0ThueMultiCount I (Nat.succ_pos n),ih,show n+1+Fintype.card I =
      n+Fintype.card I+1 by omega,Nat.add_one_mul_choose_eq,add_assoc,mul_comm]

/-- The quotient exponents have bounded total degree and each free variable
has S independent residue choices. -/
lemma g0ThueFreeMonomials {I : Type} (D : Finset I) {S : ℕ} (hS : 0 < S) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (v : B → MvPolynomial I ℂ),
      Fintype.card B = S^D.card * (n+D.card).choose D.card ∧
      (∀ b, v b ∈ MvPolynomial.supported ℂ (D : Set I)) ∧
      (∀ b, (v b).totalDegree ≤ D.card*S + n*S) ∧ LinearIndependent ℂ v := by
  have := g0ThueMultiFinite D (n+1)
  let A := {b : D → ℕ // ∑ i, b i < n+1}
  let _ : Fintype A := Fintype.ofFinite _
  let B := (D → Fin S) × A
  let m (b : B) (i : D) := S*b.2.val i + (b.1 i).val
  let e (b : B) : D →₀ ℕ := Finsupp.equivFunOnFinite.symm (m b)
  have hi : Function.Injective e := by
    intro b b' h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    have hf (i) := congrFun he i
    apply Prod.ext
    · funext i
      apply Fin.ext
      simpa only [m,Nat.mul_add_mod,Nat.mod_eq_of_lt (b.1 i).isLt,
        Nat.mod_eq_of_lt (b'.1 i).isLt] using congrArg (· % S) (hf i)
    apply Subtype.ext
    funext i
    simpa only [m,Nat.mul_add_div hS,Nat.div_eq_of_lt (b.1 i).isLt,
      Nat.div_eq_of_lt (b'.1 i).isLt,add_zero] using congrArg (· / S) (hf i)
  let u (b : B) := MvPolynomial.monomial (e b) (1:ℂ)
  let r : MvPolynomial D ℂ →ₐ[ℂ] MvPolynomial I ℂ := MvPolynomial.rename Subtype.val
  refine ⟨B,inferInstance,fun b => r (u b),?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,g0ThueMonomialCount]
    simp
  · intro b
    rw [MvPolynomial.supported_eq_range_rename]
    exact ⟨_,rfl⟩
  · intro b
    apply (MvPolynomial.totalDegree_rename_le _ _).trans
    rw [MvPolynomial.totalDegree_monomial _ one_ne_zero,Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, Finsupp.equivFunOnFinite (e b) i) ≤ _
    simp only [e,Equiv.apply_symm_apply,m,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [add_comm,mul_comm S]
    apply Nat.add_le_add _ (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b.2.property))
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (b.1 i).val) S
      (fun i _ => (b.1 i).isLt.le)
  have hli : LinearIndependent ℂ u :=
    (MvPolynomial.basisMonomials D ℂ).linearIndependent.comp e hi
  exact hli.map' r.toLinearMap (LinearMap.ker_eq_bot.mpr
    (MvPolynomial.rename_injective _ Subtype.val_injective))

/-- Attach all outer powers below q to the free monomials. -/
lemma g0ThueMixedMonomials {I : Type} (D : Finset I) {S q : ℕ}
    (hS : 0 < S) (hq : 0 < q) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (v : B → Polynomial (MvPolynomial I ℂ)),
      Fintype.card B = q * (S^D.card * (n+D.card).choose D.card) ∧
      (∀ b, (v b).natDegree < q ∧
        ∀ i, ((v b).coeff i).totalDegree ≤ D.card*S + n*S) ∧
      (∀ g : B → ℂ, let p := ∑ b, g b • v b
        p.natDegree < q ∧ ∀ i, p.coeff i ∈ MvPolynomial.supported ℂ (D : Set I)) ∧
      LinearIndependent ℂ v := by
  obtain ⟨B,_,u,hu,hs,hd,hi⟩ := g0ThueFreeMonomials D hS n
  let v (b : Fin q × B) := C (u b.2) * X^b.1.val
  have he (g : Fin q × B → ℂ) (i : Fin q) :
      (∑ b, g b • v b).coeff i.val = ∑ b, g (i,b) • u b := by
    rw [Fintype.sum_prod_type,finsetSum_coeff,Finset.sum_eq_single i]
    · simp [v,finsetSum_coeff]
    · intro j _ hj
      simp [v,finsetSum_coeff,show i.val ≠ j.val from
        fun h => hj (Fin.ext h).symm]
    simp
  have hdeg (b) : (v b).natDegree < q := by
    unfold v
    exact ((natDegree_mul_le).trans (by rw [natDegree_C,natDegree_X_pow,zero_add] : _ ≤ b.1.val)).trans_lt b.1.isLt
  refine ⟨Fin q × B,inferInstance,v,by rw [Fintype.card_prod,Fintype.card_fin,hu],
    fun b => ⟨hdeg b,fun i => ?_⟩,?_,?_⟩
  · unfold v
    rw [coeff_C_mul_X_pow]
    split
    · exact hd _
    simp
  · intro g p
    have hh : p.natDegree < q := Nat.lt_of_le_pred hq
      (natDegree_sum_le_of_forall_le _ _ fun b _ =>
        (natDegree_smul_le _ _).trans (Nat.le_pred_of_lt (hdeg b)))
    refine ⟨hh,fun i => ?_⟩
    by_cases h : i < q
    · rw [show p.coeff i = _ from he g ⟨i,h⟩]
      exact (MvPolynomial.supported ℂ (D : Set I)).sum_mem fun _ _ =>
        (MvPolynomial.supported ℂ (D : Set I)).toSubmodule.smul_mem _ (hs _)
    rw [coeff_eq_zero_of_natDegree_lt (hh.trans_le (not_lt.mp h))]
    exact Subalgebra.zero_mem _
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨i,b⟩
  apply (Fintype.linearIndependent_iff.mp hi (fun j => g (i,j)) _ b)
  rw [← he,hg,coeff_zero]

/-- A finite mixed polynomial space embeds into its coefficient array. -/
lemma g0ThueSpaceCard {I B : Type} [Fintype I] [Fintype B] {H S : ℕ}
    (v : B → Polynomial (MvPolynomial I ℂ))
    (hd : ∀ b, (v b).natDegree < H ∧ ∀ i, ((v b).coeff i).totalDegree ≤ S)
    (hi : LinearIndependent ℂ v) :
    Fintype.card B ≤ H * (S+Fintype.card I).choose (Fintype.card I) := by
  have := g0ThueMultiFinite I (S+1)
  let A := {b : I → ℕ // ∑ i, b i < S+1}
  let _ : Fintype A := Fintype.ofFinite _
  let f (b : B) (a : Fin H × A) :=
    ((v b).coeff a.1.val).coeff (Finsupp.equivFunOnFinite.symm a.2.val)
  suffices h : LinearIndependent ℂ f by
    simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin,A,g0ThueMonomialCount]
      using h.fintype_card_le_finrank
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply Fintype.linearIndependent_iff.mp hi
  ext n m
  rw [coeff_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  by_cases hn : n < H
  · by_cases hm : ∑ i, m i < S+1
    · have h := congrFun hg (⟨n,hn⟩,⟨Finsupp.equivFunOnFinite m,hm⟩)
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,f,Equiv.symm_apply_apply,
        finsetSum_coeff,coeff_smul,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul] using h
    rw [finsetSum_coeff,MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_smul,MvPolynomial.coeff_smul]
    suffices h : ((v b).coeff n).coeff m = 0 by rw [h,smul_zero]
    by_contra h
    have hh := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)).trans
      ((hd b).2 n)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hh
    exact hm (Nat.lt_succ_of_le hh)
  rw [finsetSum_coeff]
  have h (b) : (v b).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt ((hd b).1.trans_le (not_lt.mp hn))
  simp [h]

/-- Cancellation on the last quotient of a weakly regular list. -/
lemma g0ThueRegularCancel {R : Type} [CommRing R] (l : List R) (x : R)
    (h : IsWeaklyRegular R (l ++ [x])) (p : R) (hp : x*p ∈ Ideal.ofList l) :
    p ∈ Ideal.ofList l :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem (Ideal.ofList l) x).mp
    ((g0ThueRegularLast _ _).mp h).2 p hp

/-- Lift a filtered independent family through a common regular list.
Removing one equation adds one binomial index by Pascal's identity. -/
lemma g0ThueLiftCount {I ι : Type} [Fintype I]
    (M : ι → Ideal (Polynomial (MvPolynomial I ℂ))) [∀ i, (M i).IsPrime]
    (S H U V L : ℕ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let A (i) := Localization.AtPrime (M i)
    let f (i) := algebraMap R (A i)
    let J (l : List R) := ⨅ i, (Ideal.ofList (l.map (f i))).comap (f i)
    let Indep (l : List R) (a : ℕ) := ∀ n : ℕ,
      ∃ (B : Type) (_ : Fintype B) (v : B → R),
        Fintype.card B = L * (n+a).choose a ∧
        (∀ b, (v b).natDegree < U+n*H ∧ ∀ i, ((v b).coeff i).totalDegree ≤ V+n*S) ∧
        ∀ g : B → ℂ, (∑ b, g b • v b) ∈ J l → ∀ b, g b = 0
    ∀ l : List R, (∀ x ∈ l, x.natDegree ≤ H ∧ ∀ i, (x.coeff i).totalDegree ≤ S) →
      (∀ i, IsWeaklyRegular (A i) (l.map (f i))) →
      ∀ a, Indep l a → ∀ n, L * (n+(a+l.length)).choose (a+l.length) ≤
        (U+n*H) * (V+n*S+Fintype.card I).choose (Fintype.card I) := by
  intro R A f J Indep l
  induction l using List.reverseRecOn with
  | nil =>
    intro _ _ a h n
    obtain ⟨B,_,v,hv,hd,hi⟩ := h n
    rw [List.length_nil,add_zero,← hv]
    apply g0ThueSpaceCard v hd
    rw [Fintype.linearIndependent_iff]
    intro g hg
    exact hi _ (by rw [hg]; exact Ideal.zero_mem _)
  | append_singleton l x ih =>
    intro hd hr a h
    have hx := hd x (by simp)
    have hw (i) : IsWeaklyRegular (A i) (l.map (f i) ++ [f i x]) := by
      simpa only [List.map_append,List.map_singleton] using hr i
    have hle : J l ≤ J (l ++ [x]) := by
      intro p hp
      apply Ideal.mem_iInf.mpr
      intro i
      apply Ideal.mem_comap.mpr
      rw [List.map_append,Ideal.ofList_append]
      apply (show Ideal.ofList (l.map (f i)) ≤ _ from le_sup_left)
      exact Ideal.mem_comap.mp (Ideal.mem_iInf.mp hp i)
    have hm : x ∈ J (l ++ [x]) := by
      apply Ideal.mem_iInf.mpr
      intro i
      apply Ideal.mem_comap.mpr
      exact Ideal.subset_span (show f i x ∈ (l ++ [x]).map (f i) by simp)
    have hc (p : R) (hp : x*p ∈ J l) : p ∈ J l := by
      apply Ideal.mem_iInf.mpr
      intro i
      apply Ideal.mem_comap.mpr
      apply g0ThueRegularCancel _ _ (hw i)
      rw [← map_mul]
      exact Ideal.mem_comap.mp (Ideal.mem_iInf.mp hp i)
    have hh : Indep l (a+1) := by
      intro n
      induction n with
      | zero =>
        obtain ⟨B,_,v,hv,hv',hi⟩ := h 0
        exact ⟨B,_,v,by simpa using hv,hv',fun g hg => hi g (hle hg)⟩
      | succ n hn =>
        obtain ⟨B,_,v,hv,hv',hi⟩ := h (n+1)
        obtain ⟨C,_,w,hw,hw',hj⟩ := hn
        refine ⟨B ⊕ C,inferInstance,Sum.elim v (fun c => x*w c),?_,?_,?_⟩
        · rw [Fintype.card_sum,hv,hw,← mul_add,show n+1+a = n+(a+1) by omega,
            show n.succ+(a+1) = (n+(a+1)).succ by omega,Nat.choose_succ_succ]
        · rintro (b|c)
          · exact hv' b
          obtain ⟨_,h₂⟩ := g0ThueMulDegree hx ⟨(hw' c).1.le,(hw' c).2⟩
          simp only [Sum.elim_inr,Nat.succ_mul]
          refine ⟨(natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hx.1
            (hw' c).1)).trans_le (by omega),fun i => (h₂ i).trans (by omega)⟩
        intro g hg
        rw [Fintype.sum_sum_type] at hg
        simp only [Sum.elim_inl,Sum.elim_inr,← mul_smul_comm,← Finset.mul_sum] at hg
        have h₁ := hi (fun b => g (.inl b))
          (((J _).add_mem_iff_left (Ideal.mul_mem_right _ _ hm)).mp (hle hg))
        simp only [h₁,zero_smul,Finset.sum_const_zero,zero_add] at hg
        exact Sum.rec h₁ (hj (fun c => g (.inr c)) (hc _ hg))
    rw [List.length_append,List.length_singleton,show a+(l.length+1) = a+1+l.length by omega]
    exact ih (fun y hy => hd y (List.mem_append_left _ hy)) (fun i => ((g0ThueRegularLast _ _).mp (hw i)).1) _ hh

/-- Compare the lifted branch families with the ambient coefficient space.
The two fixed degree offsets are chosen before the dilation cutoff q. -/
lemma g0ThueBezoutCount {I ι : Type} [Fintype I] [Fintype ι]
    (G : Set (Polynomial (MvPolynomial I ℂ)))
    (M : ι → Ideal (Polynomial (MvPolynomial I ℂ))) [∀ i, (M i).IsPrime]
    (hi : Function.Injective M) (hm : ∀ i, M i ∈ (Ideal.span G).minimalPrimes)
    (D : Finset I) {S H : ℕ} (hS : 0 < S)
    (hg : ∀ p ∈ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S) (μ r : ℕ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let A (i) := Localization.AtPrime (M i)
    let f (i) := algebraMap R (A i)
    (μ = 1 ∨ ∀ i, ∃ E : ℕ → Ideal (A i),
      StrictAnti E ∧ (Ideal.span G).map (f i) ≤ E μ) →
    (∀ i, ∃ l : List R, l.length = r ∧ (∀ x ∈ l, x ∈ M i) ∧
      RingTheory.Sequence.IsRegular (A i) (l.map (f i))) →
    ∃ U V : ℕ, ∀ q : ℕ, 0 < q →
      (∀ i, ∀ p ∈ M i, p.natDegree < q →
        (∀ k, p.coeff k ∈ MvPolynomial.supported ℂ (D : Set I)) → p = 0) →
      ∀ n : ℕ, Fintype.card ι * μ * S^D.card * q * (n+(D.card+r)).choose (D.card+r) ≤
        (U+q+n*H) * (V+n*S+Fintype.card I).choose (Fintype.card I) := by
  intro R A f hμ hreg
  obtain ⟨z,hz⟩ := g0ThueBranchBasis (Ideal.span G) M hm hi μ hμ
  obtain ⟨l,hl,hl',hw⟩ := g0ThueCommonRegular G M hm r [] (by simp) (by simpa using hreg)
  rw [List.length_nil,add_zero] at hl
  let U := Finset.univ.sup fun a => (z a).natDegree
  let V := Finset.univ.sup fun a => (Finset.range (U+1)).sup fun k =>
    ((z a).coeff k).totalDegree
  have hd (a) : (z a).natDegree ≤ U ∧ ∀ k, ((z a).coeff k).totalDegree ≤ V := by
    have ha : (z a).natDegree ≤ U := Finset.le_sup (f := fun b => (z b).natDegree)
      (Finset.mem_univ a)
    refine ⟨ha,fun k => ?_⟩
    by_cases hk : k < U+1
    · exact le_trans (Finset.le_sup (f := fun i => ((z a).coeff i).totalDegree)
        (Finset.mem_range.mpr hk)) (Finset.le_sup (f := fun b =>
          (Finset.range (U+1)).sup fun i => ((z b).coeff i).totalDegree) (Finset.mem_univ a))
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
  have hle (i) : Ideal.ofList (l.map (f i)) ≤ (Ideal.span G).map (f i) := by
    rw [← Ideal.map_ofList]
    apply Ideal.map_mono
    apply Ideal.span_le.mpr
    intro x hx
    exact (show Submodule.span ℂ G ≤ Submodule.restrictScalars ℂ (Ideal.span G) from
      Submodule.span_le.mpr fun _ h => Ideal.subset_span h) (hl' x hx)
  refine ⟨U,V+D.card*S,fun q hq hs => ?_⟩
  rw [← hl]
  apply g0ThueLiftCount M S H _ _ _ l
    (fun x hx => g0ThueSpanDegree G hg x (hl' x hx)) hw D.card
  intro n
  obtain ⟨B,_,v,hv,hdeg,hmem,hlin⟩ := g0ThueMixedMonomials D hS hq n
  refine ⟨(ι × Fin μ) × B,inferInstance,fun b => z b.1 * v b.2,?_,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,hv]
    ring
  · rintro ⟨a,b⟩
    obtain ⟨_,h₂⟩ := g0ThueMulDegree (hd a) ⟨(hdeg b).1.le,(hdeg b).2⟩
    exact ⟨(natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt (hd a).1
      (hdeg b).1)).trans_le (Nat.le_add_right _ _),fun i => (h₂ i).trans (by omega)⟩
  intro g hsum
  let u (a : ι × Fin μ) := ∑ b, g (a,b) • v b
  have hcoeff (a) : u a = 0 ∨ u a ∉ M a.1 := by
    by_cases h : u a ∈ M a.1
    · have h' := hmem (fun b => g (a,b))
      exact Or.inl (hs _ _ h h'.1 h'.2)
    exact Or.inr h
  have hu : ∀ a, u a = 0 := by
    apply hz u hcoeff
    intro i
    apply hle
    rw [Fintype.sum_prod_type] at hsum
    simp only [← mul_smul_comm,← Finset.mul_sum] at hsum
    exact Ideal.mem_comap.mp (Ideal.mem_iInf.mp hsum i)
  rintro ⟨a,b⟩
  exact Fintype.linearIndependent_iff.mp hlin (fun j => g (a,j)) (hu a) b

/-- Compare the leading coefficients of the two filtered dimension bounds.
The exponent e records whether an outer equation was used. -/
lemma g0ThueChooseLimit {L d e S H U V : ℕ}
    (h : ∀ n : ℕ, L * (n+(d+e)).choose (d+e) ≤
      (U+n*H)^e * (V+n*S+d).choose d) :
    L * d.factorial ≤ H^e * S^d * (d+e).factorial := by
  have ht (x y : ℝ) :
      Filter.Tendsto (fun n : ℕ => x / (n:ℝ) + y) Filter.atTop (nhds y) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat x).add_const y
  have hh := (((ht U H).pow e).mul ((ht ((V:ℝ)+d) S).pow d)).mul_const
    ((d+e).factorial : ℝ)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply ge_of_tendsto hh
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h₁ : (n:ℝ)^(d+e) / (d+e).factorial ≤ ((n+(d+e)).choose (d+e):ℝ) := by
    apply le_trans _ (Nat.pow_le_choose _ _)
    gcongr
    omega
  have h₂ := Nat.choose_le_pow_div (α := ℝ) d (V+n*S+d)
  have he := (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg L)).trans
    ((show (L:ℝ) * ((n+(d+e)).choose (d+e)) ≤
      ((↑(U+n*H):ℝ)^e) * ((V+n*S+d).choose d) by exact_mod_cast h n).trans
        (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  push_cast at he
  have hd : 0 < (d.factorial : ℝ) := by positivity
  have he' : 0 < ((d+e).factorial : ℝ) := by positivity
  rw [← mul_div_assoc,← mul_div_assoc] at he
  have hx := (div_le_div_iff₀ he' hd).mp he
  rw [div_add' _ _ _ hn'.ne',div_add' _ _ _ hn'.ne',div_pow,div_pow,div_mul_div_comm,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  convert hx using 1 <;> ring

/-- In the finite branch retain the cardinality of the dilation group.
In the full branch eliminate the arbitrary outer cutoff by integrality. -/
lemma g0ThueBezoutLimit {N μ a d S H e U V : ℕ} (hS : 0 < S) (ha : a ≤ d)
    (F : Set ℂ) (he : (e = 1 ∧ F.Finite) ∨ (e = 0 ∧ F.Infinite))
    (h : ∀ s : Finset ℂ, s.Nonempty → ↑s ⊆ F →
      ∀ n : ℕ, N * μ * S^a * s.card * (n+(d+e)).choose (d+e) ≤
        (U+s.card+n*H) * (V+n*S+d).choose d) :
    (∀ hf : F.Finite, N * μ * hf.toFinset.card ≤ (d+1) * S^(d-a) * H) ∧
      (F.Infinite → N * μ ≤ S^(d-a)) := by
  have hpow : S^(d-a) * S^a = S^d := by rw [← pow_add,Nat.sub_add_cancel ha]
  rcases he with ⟨rfl,hf⟩|⟨rfl,hi⟩
  · refine ⟨fun hf => ?_,fun hi => (hi hf).elim⟩
    let s := hf.toFinset
    by_cases hs : s.Nonempty
    · have h' := g0ThueChooseLimit (L := N*μ*S^a*s.card) (e := 1) (d := d)
        (U := U+s.card) (H := H) (S := S) (V := V)
        (fun n => by rw [pow_one]; exact h s hs (by simp [s]) n)
      rw [pow_one,Nat.factorial_succ] at h'
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hS a)
      apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos d)
      rw [show (d+1)*S^(d-a)*H*S^a = H*S^d*(d+1) by rw [← hpow]; ring]
      change N*μ*s.card*S^a*_ ≤ _
      convert h' using 1 <;> ring
    change N*μ*s.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  refine ⟨fun hf => (hi hf).elim,fun _ => ?_⟩
  have h' (n : ℕ) : N*μ*S^a * (n+(d+0)).choose (d+0) ≤
      (U+n*H)^0 * (V+n*S+d).choose d := by
    rw [pow_zero,one_mul]
    let k := (V+n*S+d).choose d
    obtain ⟨s,hs,hc⟩ := hi.exists_subset_card_eq ((U+n*H)*k+1)
    have ht := h s (Finset.card_pos.mp (by omega)) hs n
    by_contra! hn
    have hh := Nat.mul_le_mul_left s.card hn
    change s.card*(k+1) ≤ _ at hh
    rw [mul_add,mul_one,← mul_assoc,mul_comm s.card (N*μ*S^a)] at hh
    rw [show U+s.card+n*H = s.card+(U+n*H) by omega,add_mul] at ht
    change _ ≤ s.card*k+(U+n*H)*k at ht
    omega
  have hh := g0ThueChooseLimit h'
  rw [pow_zero,one_mul,add_zero] at hh
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hS a)
  rw [hpow]
  exact Nat.le_of_mul_le_mul_right hh (Nat.factorial_pos _)

/-- Mixed Bézout bound for the distinct translated components. The
dilation orbit contributes to the independent family before taking degrees. -/
lemma g0ThueMixedBezout {I ι Γ : Type} [Fintype I] [Fintype ι] [AddGroup Γ]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) [hp : P.IsPrime] (hY : X ∉ P)
    (G : Set (Polynomial (MvPolynomial I ℂ))) {S H : ℕ} (hS : 0 < S)
    (hg : ∀ p ∈ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S)
    (v : Γ → I → ℂ) (y : Γ → ℂ) (a : ι → Γ) (μ : ℕ) :
    let R := Polynomial (MvPolynomial I ℂ)
    ∀ τ : Γ → R →+* R,
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) →
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (v a i)) p)) →
      (∀ a p, τ a (τ (-a) p) = p) →
    let M (i) := P.comap (τ (a i))
    Function.Injective M → (∀ i, M i ∈ (Ideal.span G).minimalPrimes) →
    (μ = 1 ∨ ∀ i, ∀ [(M i).IsPrime],
      ∃ E : ℕ → Ideal (Localization.AtPrime (M i)), StrictAnti E ∧
        (Ideal.span G).map (algebraMap R (Localization.AtPrime (M i))) ≤ E μ) →
    let L (x : I → ℂ) (c : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) c q = 0
    let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
    ∀ W : Submodule ℂ (I → ℂ), (∀ z ∈ W, ∀ x y, y ≠ 0 → L x y → L (x+z) y) →
    let d := Fintype.card I
    let ν := finrank ℂ W
    (∀ hf : F.Finite, Fintype.card ι * μ * hf.toFinset.card ≤ (d+1)*S^(d-ν)*H) ∧
      (F.Infinite → Fintype.card ι * μ ≤ S^(d-ν)) := by
  intro R τ hX hC hτ M hi hm hμ L F W hW d ν
  let _ (i) : (M i).IsPrime := (hm i).1.1
  obtain ⟨D,hf,hr⟩ := g0ThueFreeSet P
  have hν := g0ThueFreeRank P hY D hf hr W hW
  have ha : D.card ≤ d := Finset.card_le_univ _
  have ht (b : Γ) (p : R) : τ (-b) (τ b p) = p := by simpa using hτ (-b) p
  have he : ∃ e : ℕ, (e = 1 ∧ F.Finite) ∨ (e = 0 ∧ F.Infinite) := by
    rcases F.finite_or_infinite with h|h
    · exact ⟨1,Or.inl ⟨rfl,h⟩⟩
    exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  obtain ⟨e,he⟩ := he
  have hreg (i) :=
    g0ThueTranslateRelations P D hf hr (v (a i)) (v (-a i)) (y (a i)) (y (-a i))
      _ _ (hX _) (hC _) (hX _) (hC _) (hτ _) (ht _)
  obtain ⟨U,V,hcount⟩ := g0ThueBezoutCount G M hi hm D hS hg μ (d-D.card+e)
    (hμ.imp_right fun h i => h i) (fun i =>
      g0ThueLocalRegular (M i) D (hreg i).1 (hreg i).2.1 e (by
        rcases he with ⟨h,h'⟩|⟨h,_⟩
        · exact Or.inr ⟨h,(hreg i).2.2 (g0ThueDilationRelation P h')⟩
        exact Or.inl h))
  have hpow : S^(d-D.card) ≤ S^(d-ν) := Nat.pow_le_pow_right hS (Nat.sub_le_sub_left hν d)
  suffices h : (∀ h : F.Finite, Fintype.card ι * μ * h.toFinset.card ≤
      (d+1) * S^(d-D.card) * H) ∧ (F.Infinite → Fintype.card ι * μ ≤ S^(d-D.card)) from
    ⟨fun hf => (h.1 hf).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)),
      fun hi => (h.2 hi).trans hpow⟩
  apply g0ThueBezoutLimit (U := U) (V := V) hS ha F he
  intro s hs hs'
  rw [show d+e = D.card+(d-D.card+e) by omega]
  apply hcount s.card (Finset.card_pos.mpr hs)
  intro i p hp' hd hc
  obtain ⟨_,hle,hmem⟩ := g0ThueTranslateSupport (v (a i)) (y (a i)) _ (hX _) (hC _)
  have hz := g0ThueDilationIndependent P hY D hf s hs' (τ (a i) p) hp'
    ((hle p).trans_lt hd) (hmem _ _ hc)
  rw [← ht (a i) p,hz,map_zero]

/-- Count the quotient images of a finite sample by choosing one translate
per distinct minimal prime and applying the mixed bound with its jet length. -/
lemma g0ThueProjectionCount {I Γ : Type} [Fintype I] [AddGroup Γ]
    (P : Ideal (Polynomial (MvPolynomial I ℂ))) [P.IsPrime] (hY : X ∉ P)
    (G : Set (Polynomial (MvPolynomial I ℂ))) {S H : ℕ} (hS : 0 < S)
    (hg : ∀ p ∈ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S)
    (v : Γ → I → ℂ) (y : Γ → ℂ) (hy : ∀ a, y a ≠ 0) (s : Finset Γ) (T : ℕ) (u : I → ℂ) :
    let R := Polynomial (MvPolynomial I ℂ)
    let d := Fintype.card I
    ∀ τ : Γ → R →+* R,
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) →
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (v a i)) p)) →
      (∀ a p, τ a (τ (-a) p) = p) →
    let M (a) := P.comap (τ a)
    (∀ a ∈ s, M a ∈ (Ideal.span G).minimalPrimes) →
    let mult := ∀ a ∈ s, ∀ [(M a).IsPrime],
      ∃ E : ℕ → Ideal (Localization.AtPrime (M a)), StrictAnti E ∧
        (Ideal.span G).map (algebraMap R (Localization.AtPrime (M a))) ≤ E (T/(d+1)+1)
    let L (x : I → ℂ) (c : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) c q = 0
    let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
    ∀ W : Submodule ℂ (I → ℂ), (∀ z ∈ W, ∀ x y, y ≠ 0 → L x y → L (x+z) y) →
      (∀ a b, M a = M b → W.mkQ (v a) = W.mkQ (v b) ∧ y a / y b ∈ F) →
      ((F.Finite ∧ mult) ∨ (W ≠ ⊤ ∧ (∀ c ≠ 0, c ∈ F) ∧ (u ∈ W ∨ mult))) →
    let ν := finrank ℂ W
    let C := (s.image fun a => W.mkQ (v a)).card
    T * (s.image fun a => (W.mkQ (v a),y a)).card ≤ (d+1)^2*S^(d-ν)*H ∨
      ν < d ∧ ((u ∉ W ∧ (ν+1)*(T*C) ≤ (d+1)^2*S^(d-ν)) ∨
        (u ∈ W ∧ (ν+1)*C ≤ (d+1)*S^(d-ν))) := by
  intro R d τ hX hC hτ M hm mult L F W hW he hc ν C
  let B := s.image M
  have hrep (i : B) : ∃ a ∈ s, M a = i.val := Finset.mem_image.mp i.property
  choose a ha ha' using hrep
  have hi : Function.Injective (fun i => M (a i)) :=
    fun i j h => Subtype.ext ((ha' i).symm.trans (h.trans (ha' j)))
  have hb (μ : ℕ) (h : μ = 1 ∨ μ = T/(d+1)+1 ∧ mult) :=
    g0ThueMixedBezout P hY G hS hg v y a μ τ hX hC hτ hi
      (fun i => hm _ (ha i)) (by
        rcases h with h|⟨rfl,h⟩
        · exact Or.inl h
        exact Or.inr fun i _ => h _ (ha i)) W hW
  obtain ⟨hcard,hcard'⟩ := g0ThueOrbitCard s M (fun a => W.mkQ (v a)) y F hy he
  have ht : T ≤ (d+1) * (T/(d+1)+1) := (Nat.lt_mul_div_succ T (Nat.succ_pos d)).le
  have hB : Fintype.card B = (s.image M).card := Fintype.card_coe _
  rcases hc with ⟨hf,h⟩|⟨hw,hf,h⟩
  · left
    have hh := (hb _ (Or.inr ⟨rfl,h⟩)).1 hf
    apply (Nat.mul_le_mul ht ((hcard' hf).trans (Nat.mul_le_mul_right _ hB.ge))).trans
    convert Nat.mul_le_mul_left (d+1) hh using 1 <;> simp only [d,ν] <;> ring
  have hinf : F.Infinite := by
    intro hfin
    obtain ⟨c,hc⟩ := (hfin.union (Set.finite_singleton 0)).exists_notMem
    exact hc (Or.inl (hf c (fun h => hc (Or.inr h))))
  have hν : ν < d := by
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hw)
    rwa [finrank_top,finrank_pi] at hh
  right
  refine ⟨hν,?_⟩
  have hcard : C ≤ Fintype.card B := hcard.trans hB.ge
  by_cases hu : u ∈ W
  · have hh := (hb 1 (Or.inl rfl)).2 hinf
    rw [mul_one] at hh
    exact Or.inr ⟨hu,Nat.mul_le_mul (by omega) (hcard.trans hh)⟩
  have hh := (hb _ (Or.inr ⟨rfl,h.resolve_left hu⟩)).2 hinf
  refine Or.inl ⟨hu,?_⟩
  apply (Nat.mul_le_mul (show ν+1 ≤ d+1 by omega) (Nat.mul_le_mul ht hcard)).trans
  convert Nat.mul_le_mul_left ((d+1)^2) hh using 1
  ring

/-- Apply the projection estimate to the actual translated jets of the grid,
with all derivative orders from zero through T. -/
lemma g0ThueGridProjection {I J : Type} [Fintype J]
    (u : (I → ℤ) → J → ℂ) (y : (I → ℤ) → ℂ) (hu : u 0 = 0)
    (hy : y 0 = 1) (hn : ∀ a, y a ≠ 0) (V₀ : AddSubgroup (I → ℤ)) (w : I → ℕ)
    (s : Finset (I → ℤ)) (hs : ∀ a ∈ s, a ∈ V₀ ∧ ∀ i, (a i).natAbs ≤ w i)
    {T S H : ℕ} (hS : 0 < S) :
    (∃ Q : Polynomial (MvPolynomial (Option J) ℂ), Q ≠ 0 ∧ Q.natDegree ≤ H ∧
      (∀ n, (Q.coeff n).totalDegree < S) ∧
    let d := Fintype.card J+2
    let R' := Polynomial (MvPolynomial (Option J) ℂ)
    let Δ (P : R') := ∑ i ∈ Finset.range (P.natDegree+1),
      C (MvPolynomial.pderiv none (P.coeff i) + i * P.coeff i) * X^i
    let E (j : ℕ) := {a : I → ℤ // a ∈ V₀ ∧ ∀ i, (a i).natAbs ≤ j * w i}
    ∃ τ : (I → ℤ) → R' →+* R',
      (∀ a, τ a X = C (MvPolynomial.C (y a)) * X) ∧
      (∀ a p, τ a (C p) = C (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.X i + MvPolynomial.C (Option.elim i 0 (u a))) p)) ∧
      (∀ a b p, τ a (τ b p) = τ (a+b) p) ∧
      let B (j : ℕ) := Ideal.span {p : R' | ∃ a : E j, ∃ n ≤ j*(T/d), p = τ a.val (Δ^[n] Q)}
      ∃ (j : ℕ) (P : Ideal R'), j < d ∧ P.IsPrime ∧ B (j+1) ≤ P ∧ X ∉ P ∧
        P.height = ↑(j+1) ∧ (∀ a : E 1, P.comap (τ a.val) ∈ (B j).minimalPrimes) ∧
        let L (x : Option J → ℂ) (c : ℂ) := ∀ q ∈ P, eval₂ (MvPolynomial.eval x) c q = 0
        let F := {c : ℂ | c ≠ 0 ∧ ∀ x y, y ≠ 0 → L x y → L x (c*y)}
        let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
        let M (a : I → ℤ) := P.comap (τ a)
        let mult := ∀ a : E 1, ∀ [(M a.val).IsPrime],
          let f := algebraMap R' (Localization.AtPrime (M a.val))
          ∃ A : ℕ → Ideal (Localization.AtPrime (M a.val)), StrictAnti A ∧ (B j).map f ≤ A (T/d+1)
        ∃ W : Submodule ℂ (Option J → ℂ),
          (∀ z, z ∈ W ↔ ∀ x y, y ≠ 0 → L x y → L (x+z) y) ∧
          (∀ a b, M a = M b → W.mkQ (v a) = W.mkQ (v b) ∧ y a / y b ∈ F) ∧
          ((F.Finite ∧ mult) ∨ (W ≠ ⊤ ∧ (∀ c ≠ 0, c ∈ F) ∧
            (Pi.single none 1 ∈ W ∨ mult)))) →
    let d := Fintype.card J+1
    let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
    ∃ W : Submodule ℂ (Option J → ℂ),
      let ν := finrank ℂ W
      let C := (s.image fun a => W.mkQ (v a)).card
      T * (s.image fun a => (W.mkQ (v a),y a)).card ≤ (d+1)^2*S^(d-ν)*H ∨
        ν < d ∧ ((Pi.single none 1 ∉ W ∧ (ν+1)*(T*C) ≤ (d+1)^2*S^(d-ν)) ∨
          (Pi.single none 1 ∈ W ∧ (ν+1)*C ≤ (d+1)*S^(d-ν))) := by
  rintro ⟨Q,_,hH,hd,τ,hX,hC,hτ,j,P,_,hp,_,hY,_,hm,W,hW,he,hcases⟩ d v
  let R := Polynomial (MvPolynomial (Option J) ℂ)
  let Δ (p : R) := ∑ i ∈ Finset.range (p.natDegree+1),
    C (MvPolynomial.pderiv none (p.coeff i) + i * p.coeff i) * X^i
  let E (j : ℕ) := {a : I → ℤ // a ∈ V₀ ∧ ∀ i, (a i).natAbs ≤ j * w i}
  let G := {p : R | ∃ a : E j, ∃ n ≤ j*(T/(Fintype.card J+2)), p = τ a.val (Δ^[n] Q)}
  have hg : ∀ p ∈ G, p.natDegree ≤ H ∧ ∀ i, (p.coeff i).totalDegree ≤ S := by
    rintro _ ⟨a,n,_,rfl⟩
    have h := g0ThueJetDegree Q hH (fun i => (hd i).le) n
    refine ⟨(g0ThueTranslateSupport (v a.val) (y a.val) _ (hX _) (hC _)).2.1
      (Δ^[n] Q) |>.trans h.1,fun i => ?_⟩
    rw [g0ThueTranslateCoeff (v a.val) (y a.val) _ (hX _) (hC _)]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    rw [MvPolynomial.totalDegree_C,add_zero]
    exact (g0ThueTranslateDegree _ _).trans (h.2 _)
  have ht : τ 0 = RingHom.id R := by
    apply Polynomial.ringHom_ext
    · intro p
      have hh : MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.X i + MvPolynomial.C (v 0 i)) = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro c; exact MvPolynomial.eval₂Hom_C _ _ _
        intro i
        cases i <;> simp [v,hu]
      exact (hC _ _).trans (congrArg C (DFunLike.congr_fun hh _))
    rw [hX,hy,map_one,map_one,one_mul]; rfl
  have ht' (a) (p : R) : τ a (τ (-a) p) = p := by
    rw [hτ,add_neg_cancel,ht]; rfl
  let b (a) (ha : a ∈ s) : E 1 :=
    ⟨a,(hs a ha).1,fun i => by simpa only [one_mul] using (hs a ha).2 i⟩
  have hh := g0ThueProjectionCount P hY G hS hg v y hn s T (Pi.single none 1) τ hX hC ht'
    (fun a ha => hm (b a ha)) W (fun z hz => (hW z).mp hz) he
  simp only [Fintype.card_option] at hh
  refine ⟨W,hh ?_⟩
  rcases hcases with ⟨hf,h⟩|⟨hw,hf,h⟩
  · exact Or.inl ⟨hf,fun a ha _ => h (b a ha)⟩
  exact Or.inr ⟨hw,hf,h.imp_right fun h a ha _ => h (b a ha)⟩

/-- The pivot projection has kernel the coefficient line and is onto
modulo the differential axis. Its quotient separates the sampled box. -/
lemma g0ThuePivotMap {I J : Type} [Fintype I] [Fintype J]
    (b : I → ℤ) (hgcd : Finset.univ.gcd b = 1) (r : I) (hr : b r ≠ 0)
    (V : Submodule ℂ (I → ℂ)) (hb : (fun i => (b i:ℂ)) ∈ V)
    (hd : finrank ℂ V = Fintype.card J+1)
    (j : J → I) (hfree : ∀ x ∈ V, x r = 0 → (∀ i, x (j i) = 0) → x = 0)
    (s : Finset (I → ℤ)) (hs : ∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V)
    (hbox : ∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) :
    let B : V := ⟨fun i => (b i:ℂ),hb⟩
    let A := Submodule.span ℂ {(Pi.single none 1 : Option J → ℂ)}
    let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (fun k =>
      (↑(b r*a (j k)-b (j k)*a r):ℂ))
    ∃ (f : V →ₗ[ℂ] (Option J → ℂ)) (x : (I → ℤ) → V),
      f.ker = Submodule.span ℂ {B} ∧ finrank ℂ A = 1 ∧ Function.Surjective (A.mkQ ∘ f) ∧
      (∀ a ∈ s, (x a).val = fun i => (a i:ℂ)) ∧ (∀ a ∈ s, f (x a) = v a) ∧
      Set.InjOn (A.mkQ ∘ f ∘ x) s := by
  intro B A v
  let f : V →ₗ[ℂ] (Option J → ℂ) :=
    { toFun := fun z i => Option.elim i 0 (fun k =>
        (b r:ℂ)*z.val (j k) - (b (j k):ℂ)*z.val r)
      map_add' := by
        intro z z'
        funext i
        cases i <;> simp
        ring
      map_smul' := by
        intro c z
        funext i
        cases i <;> simp
        ring }
  let x (a : I → ℤ) : V :=
    if h : (fun i => (a i:ℂ)) ∈ V then ⟨_,h⟩ else 0
  have hx (a) (ha : a ∈ s) : (x a).val = fun i => (a i:ℂ) := by simp [x,hs _ ha]
  have hfx (a) (ha : a ∈ s) : f (x a) = v a := by
    funext i
    cases i <;> simp [f,hx a ha,v]
  let e : Option J → ℂ := Pi.single none 1
  have he : e ≠ 0 := fun h => by simpa [e] using congrFun h none
  have hA : finrank ℂ A = 1 := finrank_span_singleton he
  have hbr : (b r:ℂ) ≠ 0 := by exact_mod_cast hr
  have hB : B ≠ 0 := fun h => hbr (congrArg (fun z : V => z.val r) h)
  have hz (z : V) (h : f z ∈ A) :
      (fun i => (b r:ℂ)*z.val i - (b i:ℂ)*z.val r) = 0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    apply hfree
    · have hmem := V.sub_mem (V.smul_mem (b r:ℂ) z.property) (V.smul_mem (z.val r) hb)
      simpa only [Pi.smul_def,Pi.sub_def,smul_eq_mul,mul_comm (z.val r)] using hmem
    · ring
    intro k
    have h := congrFun hc (some k)
    simpa [f] using h.symm
  let g := A.mkQ.comp f
  have hle : Submodule.span ℂ {B} ≤ f.ker := by
    rw [Submodule.span_singleton_le_iff_mem,LinearMap.mem_ker]
    funext i
    cases i <;> simp [f,B]
    ring
  have hle' : f.ker ≤ g.ker := by
    intro z h
    rw [LinearMap.mem_ker,show g z = A.mkQ (f z) from rfl,LinearMap.mem_ker.mp h,map_zero]
  have hle'' : g.ker ≤ Submodule.span ℂ {B} := by
    intro z h
    have hh := hz z ((Submodule.Quotient.mk_eq_zero A).mp (LinearMap.mem_ker.mp h))
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z.val r / b r,Subtype.ext (funext fun i => ?_)⟩
    change z.val r / b r * (b i:ℂ) = z.val i
    rw [div_mul_eq_mul_div,div_eq_iff hbr,mul_comm,mul_comm (z.val i)]
    exact (sub_eq_zero.mp (congrFun hh i)).symm
  refine ⟨f,x,le_antisymm (hle'.trans hle'') hle,hA,?_,hx,hfx,?_⟩
  · apply (LinearMap.range_eq_top (f := g)).mp
    apply Submodule.eq_top_of_finrank_eq
    have hk := g.finrank_range_add_finrank_ker
    rw [le_antisymm hle'' (hle.trans hle'),finrank_span_singleton hB,hd] at hk
    have hq := A.finrank_quotient_add_finrank
    rw [hA,finrank_pi,Fintype.card_option] at hq
    omega
  intro a ha a' ha' h
  have hh : f (x a - x a') ∈ A := by
    rw [map_sub]
    exact (Submodule.Quotient.eq A).mp h
  apply g0ThueProjectionInjective b hgcd r hr s hbox ha ha'
  funext i
  apply Int.cast_injective (α := ℂ)
  have hi := congrFun (hz _ hh) i
  simp only [Submodule.coe_sub,Pi.sub_apply,hx _ ha,hx _ ha',Pi.zero_apply] at hi
  push_cast
  linear_combination hi

/-- Passing from a subspace of V to its ambient image preserves the
dimension and the quotient equivalence relation on the sample. -/
lemma g0ThueAmbientQuotient {I : Type} [Fintype I] (V : Submodule ℂ (I → ℂ))
    (s : Finset (I → ℤ)) (x : (I → ℤ) → V)
    (hx : ∀ a ∈ s, (x a).val = fun i => (a i:ℂ)) (U : Submodule ℂ V) :
    let U' := U.map V.subtype
    finrank ℂ U' = finrank ℂ U ∧
      (s.image (fun a => U'.mkQ (fun i => (a i:ℂ)))).card =
        (s.image (U.mkQ ∘ x)).card := by
  intro U'
  let f := U.mapQ U' V.subtype (show U ≤ U'.comap V.subtype from
    fun z hz => Submodule.mem_map.mpr ⟨z,hz,rfl⟩)
  have hi : Function.Injective f := by
    intro y z
    obtain ⟨a,rfl⟩ := U.mkQ_surjective y
    obtain ⟨b,rfl⟩ := U.mkQ_surjective z
    intro h
    apply (Submodule.Quotient.eq U).mpr
    have hh : V.subtype (a-b) ∈ U' := by
      rw [map_sub]
      exact (Submodule.Quotient.eq U').mp h
    obtain ⟨c,hc,he⟩ := Submodule.mem_map.mp hh
    rwa [← V.subtype_injective he]
  refine ⟨(Submodule.equivMapOfInjective V.subtype V.subtype_injective U).finrank_eq.symm,?_⟩
  have he : s.image (fun a => U'.mkQ (fun i => (a i:ℂ))) =
      s.image (f ∘ U.mkQ ∘ x) := by
    apply Finset.image_congr
    intro a ha
    dsimp only [Function.comp_apply]
    rw [← hx a ha]
    rfl
  rw [he,← Finset.image_image,Finset.card_image_of_injective _ hi]

/-- Eliminate the finite-dilation case and pull the two additive cases
back to a proper ambient subspace containing the coefficient vector. -/
lemma g0ThueProjectedDrop {I J : Type} [Fintype I] [Fintype J]
    (b : I → ℤ) (hgcd : Finset.univ.gcd b = 1) (r : I) (hr : b r ≠ 0)
    (V : Submodule ℂ (I → ℂ)) (hb : (fun i => (b i:ℂ)) ∈ V)
    (hd : finrank ℂ V = Fintype.card J+1)
    (j : J → I) (hfree : ∀ x ∈ V, x r = 0 → (∀ i, x (j i) = 0) → x = 0)
    (s : Finset (I → ℤ)) (hs : ∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V)
    (hbox : ∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) (y : (I → ℤ) → ℂ)
    {S T H : ℕ} (hH : 1 ≤ H)
    (ht : (finrank ℂ V+1)^2*S < finrank ℂ V*T)
    (ht' : T ≤ 2*(finrank ℂ V+1)*S*H)
    (hn : (finrank ℂ V+1)^2*S^(finrank ℂ V)*H < T*s.card)
    (hfirst : ∀ {M : Type} {ν : ℕ}, ν ≤ finrank ℂ V →
      ∀ q : (I → ℤ) → M, (ν = 0 → Function.Injective q) →
        (finrank ℂ V+1)^2*S^(finrank ℂ V-ν)*H <
          T * (s.image fun a => (q (fun i => b r*a i - b i*a r),y a)).card) :
    let u (a : I → ℤ) (k) := (↑(b r*a (j k)-b (j k)*a r):ℂ)
    (let d := Fintype.card J+1
    let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
    ∃ W : Submodule ℂ (Option J → ℂ),
      let ν := finrank ℂ W
      let C := (s.image fun a => W.mkQ (v a)).card
      T * (s.image fun a => (W.mkQ (v a),y a)).card ≤ (d+1)^2*S^(d-ν)*H ∨
        ν < d ∧ ((Pi.single none 1 ∉ W ∧ (ν+1)*(T*C) ≤ (d+1)^2*S^(d-ν)) ∨
          (Pi.single none 1 ∈ W ∧ (ν+1)*C ≤ (d+1)*S^(d-ν)))) →
    ∃ U : Submodule ℂ (I → ℂ), U ≤ V ∧ (fun i => (b i:ℂ)) ∈ U ∧
      2 ≤ finrank ℂ U ∧ finrank ℂ U < finrank ℂ V ∧
      finrank ℂ U * (s.image fun a => U.mkQ (fun i => (a i:ℂ))).card ≤
        finrank ℂ V * S^(finrank ℂ V-finrank ℂ U) := by
  intro u h
  let A := Submodule.span ℂ {(Pi.single none 1 : Option J → ℂ)}
  let v (a : I → ℤ) (i : Option J) := Option.elim i 0 (u a)
  obtain ⟨f,x,hk,hA,hf,hx,hfx,hi⟩ := g0ThuePivotMap b hgcd r hr V hb hd j hfree s hs hbox
  obtain ⟨W,hw⟩ := h
  let ν := finrank ℂ W
  have he : finrank ℂ V = finrank ℂ (Option J → ℂ) := by
    rw [finrank_pi,Fintype.card_option,hd]
  have hν : ν ≤ finrank ℂ V := by
    rw [he]
    exact W.finrank_le
  dsimp only at hw
  rw [← hd] at hw
  rcases hw with h|⟨hν',h⟩
  · exfalso
    by_cases hz : ν = 0
    · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hz
      have hj : Set.InjOn (fun a => (W.mkQ (v a), y a)) s := by
        intro a ha b hb h
        apply hi ha hb
        have h' := (Submodule.Quotient.eq W).mp (congrArg Prod.fst h)
        rw [hbot,Submodule.mem_bot,sub_eq_zero] at h'
        simp only [Function.comp_apply,hfx a ha,hfx b hb]
        exact congrArg A.mkQ h'
      have heq := Finset.card_image_iff.mpr hj
      change T * (s.image fun a => (W.mkQ (v a),y a)).card ≤
        (finrank ℂ V+1)^2*S^(finrank ℂ V-ν)*H at h
      rw [heq,hz,Nat.sub_zero] at h
      exact hn.not_ge h
    let q (a : I → ℤ) := W.mkQ (fun i => Option.elim i 0 (fun k => (a (j k):ℂ)))
    exact (hfirst hν q (fun h => (hz h).elim)).not_ge h
  have heq : s.image (W.mkQ ∘ f ∘ x) = s.image (fun a => W.mkQ (v a)) := by
    apply Finset.image_congr
    intro a ha
    simp only [Function.comp_apply,hfx a ha]
    rfl
  have ha : A ≤ W ↔ Pi.single none 1 ∈ W := Submodule.span_singleton_le_iff_mem _ _
  obtain ⟨U,hU,h₂,hu,hc⟩ := g0ThueZeroAdditive f A W he hA hf s x hi hH ht ht' hn hν'
    (by rw [heq,ha]; exact h)
  have hBU : (⟨_,hb⟩ : V) ∈ U := by
    apply hU
    rw [hk]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨hD,hcard⟩ := g0ThueAmbientQuotient V s x hx U
  refine ⟨U.map V.subtype,V.map_subtype_le U,Submodule.mem_map.mpr ⟨_,hBU,rfl⟩,
    hD.symm ▸ h₂,?_,?_⟩
  · rwa [hD]
  rwa [hD,hcard]

open NumberField in
/-- The simultaneous polynomial and mixed projection bound yield the
dimension drop under the scalar hypotheses of the auxiliary construction. -/
lemma g0ThueSubspaceDrop {I K : Type} [Fintype I]
    [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (hg : finrank ℝ (IntermediateField.adjoin ℝ (Set.range ℓ)) =
      (InfinitePlace.mk σ.toRingHom).mult)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ a, ‖σ (ξ a)‖ ≤ M)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {V₁ : ℝ} (hΛ : ‖∑ i, (b i:ℂ)*ℓ i‖ ≤ Real.exp (-V₁))
    (hgcd : Finset.univ.gcd b = 1)
    (hbox : ∀ w : I → ℕ, ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (w i:ℝ) * (l i * finrank ℚ K)) ≤ V₁ →
      ∃ i, 2 * (w i:ℤ) < |b i|)
    (hzero : ∀ {A : Type} (s : Finset (I → ℤ)),
      (∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) →
      ∀ {R S T H d ν : ℕ}, (∀ a ∈ s, ∀ i, (a i).natAbs ≤ R) → 2*R+1 ≤ S → ν ≤ d →
      (d+1)^2 * S^d * H < T*s.card → ∀ q : (I → ℤ) → A, (ν = 0 → Function.Injective q) →
      (d+1)^2 * S^(d-ν) * H < T * (s.image fun a =>
        (q (fun i => b r*a i-b i*a r), ∏ i, σ (x i) ^ a i)).card)
    {J : Type} [Fintype J] (V' : Submodule ℂ (I → ℂ)) (hV' : (fun i => (b i:ℂ)) ∈ V')
    (f : J → I) (hfree : ∀ x ∈ V', x r = 0 → (∀ j, x (f j) = 0) → x = 0)
    {m k H S : ℕ} (hm : 0 < m) (hk : 0 < k) (hS : 0 < S)
    (L w : I → ℕ) (hw : ∀ i, (Fintype.card J+2)*w i ≤ L i)
    (hdim : finrank ℂ V' = Fintype.card J+1)
    (s : Finset (I → ℤ)) (hs : ∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V' ∧ ∀ i, (a i).natAbs ≤ w i)
    {R₀ : ℕ} (hw' : ∀ i, w i ≤ R₀) (hS' : 2*R₀+1 ≤ S)
    (hweight : ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (w i:ℝ) * (l i * finrank ℚ K)) ≤ V₁)
    (hH : 1 ≤ H) (ht₀ : (finrank ℂ V'+1)^2*S < finrank ℂ V'*(m*k))
    (ht₁ : m*k ≤ 2*(finrank ℂ V'+1)*S*H)
    (hsize : (finrank ℂ V'+1)^2*S^(finrank ℂ V')*H < m*k*s.card)
    {P P₁ P₂ U V U₂ U₄ t T R Y : ℝ} :
    let D := finrank ℚ K
    let g := (InfinitePlace.mk σ.toRingHom).mult
    let N := (Finset.Icc 1 m).lcm id
    let B := (D:ℝ) * (S^(Fintype.card J+1) * (H+1))
    0 < T → (↑(m*k):ℝ)/T ≤ R →
    (∀ i, |(b r:ℝ)| * L i + |(b i:ℝ)| * L r ≤ R) →
    H * ((↑(m*k):ℝ)/T + ((∑ i, (L i:ℝ)*‖ℓ i‖) + L r * Real.exp (-V₁))) * Real.exp 1 ≤ Y →
    0 ≤ P → 0 ≤ U → 0 ≤ V → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U+V) →
    g * (Fintype.card J+1:ℝ) * t^2 ≤ (S+Fintype.card J:ℝ) * D * (H+1) * P →
    B * ((N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card J+1:ℝ)*(Real.exp 1*R)/S))^S *
      Real.exp Y) ≤ Real.exp U →
    B * (Real.exp P * (N:ℝ)^S) ≤ Real.exp P₁ →
    B * (Real.exp P * (N:ℝ)^S) * M ≤ Real.exp P₂ →
    0 ≤ P₁+U₂ →
    (Real.exp 1 * (1+Fintype.card J*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) ≤ Real.exp U₂ →
    ((D:ℝ)-g)*(P₁+U₂) + (∑ i, (↑(D+H*L i):ℝ)*(l i*D)) ≤ g*U₄ →
    H * (L r:ℝ) * Real.exp (-V₁) ≤ 1 →
    Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k) +
      Real.exp (P₂+U₂) * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U₄) →
    ∃ U : Submodule ℂ (I → ℂ), U ≤ V' ∧ (fun i => (b i:ℂ)) ∈ U ∧
      2 ≤ finrank ℂ U ∧ finrank ℂ U < finrank ℂ V' ∧
      finrank ℂ U * (s.image fun a => U.mkQ (fun i => (a i:ℂ))).card ≤
        finrank ℂ V' * S^(finrank ℂ V'-finrank ℂ U) := by
  intro D g N B hT hR hL hY hP hU hV hθ ht' hdim' hB h₁ h₂ hpos hcost hv hsmall herr
  let V₀ : AddSubgroup (I → ℤ) :=
    { carrier := {a | (fun i => (a i:ℂ)) ∈ V'}
      zero_mem' := by
        change (fun _ => ((0:ℤ):ℂ)) ∈ V'
        simp only [Int.cast_zero]
        exact V'.zero_mem
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred,Pi.add_apply,Int.cast_add]
        exact V'.add_mem ha hb
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred,Pi.neg_apply,Int.cast_neg]
        exact V'.neg_mem ha }
  let u (a : I → ℤ) (j) := (↑(b r*a (f j)-b (f j)*a r):ℂ)
  let y (a : I → ℤ) := ∏ i, σ (x i) ^ a i
  have hsep := g0ThueBoxSeparation b w (hbox w hweight) s (fun a ha => (hs a ha).2)
  apply g0ThueProjectedDrop b hgcd r hb V' hV' hdim f hfree s (fun a ha => (hs a ha).1)
    hsep y hH ht₀ ht₁ hsize (fun {_ _} hν q hq =>
      hzero s hsep (fun a ha i => ((hs a ha).2 i).trans (hw' i)) hS' hν hsize q hq)
  have hn (i) : σ (x i) ≠ 0 := (he i) ▸ Complex.exp_ne_zero _
  apply g0ThueGridProjection u y (by ext; simp [u]) (by simp [y])
    (fun a => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn i)) V₀ w s hs hS
  exact g0ThueSubspaceComponent σ x l hl hl' ℓ he r b hb hg ξ v hd hξ hM hnorm F h0 hf
    hdeg ht hΛ V' hV' f hfree hm hk hS L w hw hT hR hL hY hP hU hV hθ ht' hdim' hB h₁
    h₂ hpos hcost hv hsmall herr

/-- Choose enough coordinates to separate a subspace. Each nonzero
coordinate functional decreases the dimension of the remaining kernel. -/
lemma g0ThueSeparateSubspace {I : Type} [Fintype I] (r : I)
    (V : Submodule ℂ (I → ℂ)) (d : ℕ) (hd : finrank ℂ V ≤ d) :
    ∃ j : Fin d → I, ∀ x ∈ V, (∀ k, x (j k) = 0) → x = 0 := by
  induction d generalizing V with
  | zero =>
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)]
    exact ⟨fun _ => r,fun _ h _ => h⟩
  | succ d ih =>
    by_cases h : V = ⊥
    · rw [h]
      exact ⟨fun _ => r,fun _ h _ => h⟩
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr h)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x ≠ 0 from hx')
    let U := V ⊓ (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ).ker
    have hlt : U < V := lt_of_le_not_ge inf_le_left fun he => hi (he hx).2
    obtain ⟨j,hj⟩ := ih U (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
    refine ⟨Fin.cons i j,fun z hz h => hj z ⟨hz,?_⟩ ?_⟩
    · change z i = 0
      simpa using h 0
    intro k
    simpa using h k.succ

/-- Include the fixed nonzero pivot among the independent coordinates. -/
lemma g0ThuePivotCoordinates {I : Type} [Fintype I] (b : I → ℤ) (r : I)
    (hr : b r ≠ 0) (V : Submodule ℂ (I → ℂ)) (hb : (fun i => (b i:ℂ)) ∈ V) :
    ∃ j : Fin (finrank ℂ V-1) → I,
      ∀ x ∈ V, x r = 0 → (∀ k, x (j k) = 0) → x = 0 := by
  let U := V ⊓ (LinearMap.proj r : (I → ℂ) →ₗ[ℂ] ℂ).ker
  have hlt : U < V := by
    refine lt_of_le_not_ge inf_le_left fun h => ?_
    exact (show (b r:ℂ) ≠ 0 by exact_mod_cast hr) (h hb).2
  obtain ⟨j,hj⟩ := g0ThueSeparateSubspace r U (finrank ℂ V-1)
    (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  exact ⟨j,fun z hz h => hj z ⟨hz,h⟩⟩

/-- Choose one representative per quotient class. Differences with the
representatives bound both the original size and every further quotient. -/
lemma g0ThueDifferenceCount {I : Type}
    (V : Submodule ℂ (I → ℂ)) (C s : Finset (I → ℤ)) (hC : C.Nonempty)
    (hs : ∀ a ∈ C, ∀ b ∈ C, (fun i => ((a-b) i:ℂ)) ∈ V → a-b ∈ s) :
    let p (U : Submodule ℂ (I → ℂ)) (a : I → ℤ) := U.mkQ (fun i => (a i:ℂ))
    C.card ≤ (C.image (p V)).card * s.card ∧
      ∀ U, (C.image (p U)).card ≤ (C.image (p V)).card * (s.image (p U)).card := by
  intro p
  have hex (v) : ∃ a ∈ C, v ∈ C.image (p V) → p V a = v := by
    by_cases h : v ∈ C.image (p V)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact ⟨a,ha,fun _ => rfl⟩
    exact ⟨_,hC.choose_spec,fun he => (h he).elim⟩
  choose r hr hr' using hex
  have hm (a) (ha : a ∈ C) : a - r (p V a) ∈ s := by
    apply hs a ha _ (hr _)
    simp only [Pi.sub_apply,Int.cast_sub]
    exact (Submodule.Quotient.eq V).mp (hr' _ (Finset.mem_image_of_mem _ ha)).symm
  constructor
  · let f (a) := (p V a,a-r (p V a))
    apply Finset.card_le_card_of_injOn f _ _ |>.trans (Finset.card_product _ _).le
    · exact fun a ha => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,hm a ha⟩
    intro a _ b _ h
    have h₁ : p V a = p V b := congrArg Prod.fst h
    have h₂ : a-r (p V a) = b-r (p V b) := congrArg Prod.snd h
    rw [h₁] at h₂
    exact sub_left_injective h₂
  intro U
  let g (z : ((I → ℂ) ⧸ V) × ((I → ℂ) ⧸ U)) := z.2 + p U (r z.1)
  rw [← Finset.card_product]
  apply le_trans _ (Finset.card_image_le (f := g))
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  refine Finset.mem_image.mpr ⟨(p V a,p U (a-r (p V a))),Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ (hm a ha)⟩,?_⟩
  change p U (a-r (p V a)) + p U (r (p V a)) = _
  rw [← map_add]
  congr 1
  funext i
  simp

/-- The ratio (d+1)²/d increases with positive integral dimension. -/
lemma g0ThueDimensionRatio {d n : ℕ} (hd : 1 ≤ d) (hn : d ≤ n) :
    n*(d+1)^2 ≤ d*(n+1)^2 := by
  have h : 1 ≤ n*d := Nat.mul_pos (show 0 < n by omega) hd
  nlinarith only [Nat.mul_le_mul_left (n-d) h,Nat.sub_add_cancel hn,
    congrArg (· * (n*d)) (Nat.sub_add_cancel hn)]

/-- Transfer the strict size condition to a fiber difference box. -/
lemma g0ThueDifferenceSize {d n S H T C P N : ℕ} (hd : 1 ≤ d) (hn : d ≤ n)
    (hC : (n+1)^2*S^n*H < T*C) (hp : d*P ≤ n*S^(n-d)) (hs : C ≤ P*N) :
    (d+1)^2*S^d*H < T*N := by
  have h : n*S^(n-d)*((d+1)^2*S^d*H) < n*S^(n-d)*(T*N) := by
    calc
      _ = n*(d+1)^2*S^n*H := by
        rw [show S^n = S^(n-d)*S^d by rw [← pow_add,Nat.sub_add_cancel hn]]
        ring
      _ ≤ d*(n+1)^2*S^n*H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (g0ThueDimensionRatio hd hn))
      _ = d*((n+1)^2*S^n*H) := by ring
      _ < d*(T*C) := Nat.mul_lt_mul_of_pos_left hC hd
      _ ≤ d*(T*(P*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
      _ = d*P*(T*N) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  exact lt_of_mul_lt_mul_left h (Nat.zero_le _)

/-- Propagate the projected cardinality inequality through the smaller
subspace obtained from a box of differences. -/
lemma g0ThueDifferenceBound {u d n S P Q R : ℕ} (hu : u ≤ d)
    (hd : 1 ≤ d) (hn : d ≤ n) (hp : d*P ≤ n*S^(n-d)) (hq : u*Q ≤ d*S^(d-u))
    (hr : R ≤ P*Q) : u*R ≤ n*S^(n-u) := by
  apply Nat.le_of_mul_le_mul_left _ hd
  calc
    _ ≤ d*(u*(P*Q)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
    _ = d*P*(u*Q) := by ring
    _ ≤ n*S^(n-d)*(d*S^(d-u)) := Nat.mul_le_mul hp hq
    _ = d*(n*S^(n-d+(d-u))) := by rw [pow_add]; ring
    _ = _ := by rw [show n-d+(d-u) = n-u by omega]

/-- At the top dimension take the given box. At smaller dimensions,
take differences in a common fiber, which fit in the enlarged box. -/
lemma g0ThueDescentSample {I : Type} [Fintype I] (L : I → ℕ)
    (C : Finset (I → ℤ)) (hC : C.Nonempty)
    (hc : ∀ a ∈ C, ∀ i, (if Fintype.card I = 2 then 3 else 2*Fintype.card I) *
      (a i).natAbs ≤ L i)
    (V : Submodule ℂ (I → ℂ)) (hd : 2 ≤ finrank ℂ V) :
    let p (U : Submodule ℂ (I → ℂ)) (a : I → ℤ) := U.mkQ (fun i => (a i:ℂ))
    ∃ s : Finset (I → ℤ),
      (∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V ∧
        ∀ i, (a i).natAbs ≤ L i / (finrank ℂ V+1)) ∧
      C.card ≤ (C.image (p V)).card * s.card ∧
      ∀ U, (C.image (p U)).card ≤ (C.image (p V)).card * (s.image (p U)).card := by
  intro p
  have hdn := V.finrank_le
  rw [finrank_pi] at hdn
  by_cases he : finrank ℂ V = Fintype.card I
  · have ht : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rwa [finrank_pi])
    have hp := Finset.card_pos.mpr (hC.image (p V))
    refine ⟨C,?_,Nat.le_mul_of_pos_left _ hp,fun _ => Nat.le_mul_of_pos_left _ hp⟩
    intro a ha
    refine ⟨ht.symm ▸ Submodule.mem_top,fun i => ?_⟩
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (by split <;> omega)).trans (hc a ha i)
  let s := ((C ×ˢ C).image fun z => z.1 - z.2).filter fun a => (fun i => (a i:ℂ)) ∈ V
  refine ⟨s,?_,g0ThueDifferenceCount V C s hC ?_⟩
  · intro z hz
    obtain ⟨hz',hv⟩ := Finset.mem_filter.mp hz
    refine ⟨hv,fun i => ?_⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hz'
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    have hh := Nat.add_le_add (hc a ha i) (hc b hb i)
    rw [ite_eq_right (by omega : Fintype.card I ≠ 2),← mul_add,mul_assoc,← two_mul] at hh
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul (show finrank ℂ V+1 ≤ Fintype.card I by omega)
      (Int.natAbs_sub_le (a i) (b i))).trans (Nat.le_of_mul_le_mul_left hh (by decide))
  exact fun a ha b hb h => Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,h⟩

/-- Waldschmidt's minimal-dimension argument. A drop at each admissible
dimension contradicts the least projected box satisfying the size bound. -/
lemma g0ThueDescent {I : Type} [Fintype I] (hn : 2 ≤ Fintype.card I)
    (b : I → ℤ) (L : I → ℕ) (C : Finset (I → ℤ))
    (hc : ∀ a ∈ C, ∀ i, (if Fintype.card I = 2 then 3 else 2*Fintype.card I) *
      (a i).natAbs ≤ L i)
    {S H T : ℕ} (hsize : (Fintype.card I+1)^2*S^(Fintype.card I)*H < T*C.card)
    (hdrop : ∀ V : Submodule ℂ (I → ℂ), (fun i => (b i:ℂ)) ∈ V → 2 ≤ finrank ℂ V →
      ∀ s : Finset (I → ℤ), (∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V ∧
          ∀ i, (a i).natAbs ≤ L i / (finrank ℂ V+1)) →
        (finrank ℂ V+1)^2*S^(finrank ℂ V)*H < T*s.card →
      ∃ U : Submodule ℂ (I → ℂ), U ≤ V ∧ (fun i => (b i:ℂ)) ∈ U ∧
        2 ≤ finrank ℂ U ∧ finrank ℂ U < finrank ℂ V ∧
        finrank ℂ U * (s.image fun a => U.mkQ (fun i => (a i:ℂ))).card ≤
          finrank ℂ V * S^(finrank ℂ V-finrank ℂ U)) : False := by
  let n := Fintype.card I
  let p (U : Submodule ℂ (I → ℂ)) (a : I → ℤ) := U.mkQ (fun i => (a i:ℂ))
  let good (d : ℕ) := ∃ V : Submodule ℂ (I → ℂ), finrank ℂ V = d ∧
    (fun i => (b i:ℂ)) ∈ V ∧ 2 ≤ d ∧ d * (C.image (p V)).card ≤ n * S^(n-d)
  have hex : ∃ d, good d := by
    refine ⟨n,⊤,by rw [finrank_top,finrank_pi],Submodule.mem_top,hn,?_⟩
    rw [Nat.sub_self,pow_zero]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    exact (Submodule.Quotient.eq _).mpr Submodule.mem_top
  obtain ⟨V,hV,hb,hd,hp⟩ := Nat.find_spec hex
  rw [← hV] at hd hp
  have hdn := V.finrank_le
  rw [finrank_pi] at hdn
  have hC : C.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => by simp [h] at hsize)
  obtain ⟨s,hs,hs',hU⟩ := g0ThueDescentSample L C hC hc V hd
  obtain ⟨U,_,hb',hu,hlt,hq⟩ := hdrop V hb hd s hs
    (g0ThueDifferenceSize (by omega) hdn hsize hp hs')
  apply hlt.not_ge
  rw [hV]
  exact Nat.find_min' hex ⟨U,rfl,hb',hu,
    g0ThueDifferenceBound hlt.le (by omega) hdn hp hq (hU U)⟩

/-- The real box at scale a is the integer box with divided widths.
Its cardinality includes both endpoints in every coordinate. -/
lemma g0ThueBoxCard {I : Type} [Fintype I] (L : I → ℕ) {a : ℕ} (ha : 0 < a) :
    ∃ C : Finset (I → ℤ), C.card = ∏ i, (2*(L i / a)+1) ∧
      (∀ z, z ∈ C ↔ ∀ i, a*(z i).natAbs ≤ L i) ∧
      ∀ z, z ∈ C ↔ ∀ i, |(z i:ℝ)| ≤ (L i:ℝ)/a := by
  let w (i) := L i/a
  let s (i) := Finset.Icc (-(w i:ℤ)) (w i:ℤ)
  let C := Fintype.piFinset (δ := fun _ => ℤ) s
  have hc (z) : z ∈ C ↔ ∀ i, a*(z i).natAbs ≤ L i := by
    rw [Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    rw [mul_comm,← Nat.le_div_iff_mul_le ha]
    change z i ∈ Finset.Icc (-(w i:ℤ)) (w i:ℤ) ↔ (z i).natAbs ≤ w i
    rw [Finset.mem_Icc]
    omega
  refine ⟨C,?_,hc,?_⟩
  · rw [Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro i _
    rw [Int.card_Icc]
    change _ = 2*w i+1
    omega
  intro z
  rw [hc]
  apply forall_congr'
  intro i
  rw [le_div_iff₀ (by positivity),← Int.cast_abs,← Nat.cast_natAbs,mul_comm]
  exact_mod_cast Iff.rfl

/-- Supply the divided widths and both dimension-dependent scalar
inequalities to the descent, starting from a single full box estimate. -/
lemma g0ThueBoxDescent {I : Type} [Fintype I] (hn : 2 ≤ Fintype.card I)
    (b : I → ℤ) (r : I) (hr : b r ≠ 0) (L : I → ℕ) {S H T : ℕ}
    (ht : (Fintype.card I+1)^2*S < Fintype.card I*T)
    (ht' : T ≤ S*H)
    (hsize : (Fintype.card I+1)^2*S^(Fintype.card I)*H <
      T*∏ i, (2*(L i/(if Fintype.card I = 2 then 3 else 2*Fintype.card I))+1))
    (hdrop : ∀ V : Submodule ℂ (I → ℂ), (fun i => (b i:ℂ)) ∈ V → 2 ≤ finrank ℂ V →
      ∀ j : Fin (finrank ℂ V-1) → I,
      (∀ x ∈ V, x r = 0 → (∀ k, x (j k) = 0) → x = 0) →
      ∀ s : Finset (I → ℤ), (∀ a ∈ s, (fun i => (a i:ℂ)) ∈ V ∧
          ∀ i, (a i).natAbs ≤ L i / (finrank ℂ V+1)) →
        (finrank ℂ V+1)^2*S < finrank ℂ V*T → T ≤ 2*(finrank ℂ V+1)*S*H →
        (finrank ℂ V+1)^2*S^(finrank ℂ V)*H < T*s.card →
      ∃ U : Submodule ℂ (I → ℂ), U ≤ V ∧ (fun i => (b i:ℂ)) ∈ U ∧
        2 ≤ finrank ℂ U ∧ finrank ℂ U < finrank ℂ V ∧
        finrank ℂ U * (s.image fun a => U.mkQ (fun i => (a i:ℂ))).card ≤
          finrank ℂ V * S^(finrank ℂ V-finrank ℂ U)) : False := by
  obtain ⟨C,hc,hc',_⟩ := g0ThueBoxCard L (a := if Fintype.card I = 2 then 3
    else 2*Fintype.card I) (by split <;> omega)
  rw [← hc] at hsize
  apply g0ThueDescent hn b L C (fun a => (hc' a).mp) hsize
  intro V hb hd s hs
  obtain ⟨j,hj⟩ := g0ThuePivotCoordinates b r hr V hb
  have hdn := V.finrank_le
  rw [finrank_pi] at hdn
  apply hdrop V hb hd j hj s hs
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card I))
    rw [← mul_assoc]
    apply (Nat.mul_le_mul_right S (g0ThueDimensionRatio (by omega) hdn)).trans_lt
    rw [mul_assoc,mul_left_comm (Fintype.card I)]
    exact Nat.mul_lt_mul_of_pos_left ht (by omega)
  apply ht'.trans
  rw [mul_assoc (2*_) S H]
  exact Nat.le_mul_of_pos_left _ (by positivity)

open NumberField in
/-- Use one set of auxiliary parameters in every dimension. Only the
widths in the descent sample are divided by the current dimension plus one. -/
lemma g0ThueGridContradiction {I K : Type} [Fintype I]
    [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (hg : finrank ℝ (IntermediateField.adjoin ℝ (Set.range ℓ)) =
      (InfinitePlace.mk σ.toRingHom).mult)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ a, ‖σ (ξ a)‖ ≤ M)
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {V₁ : ℝ} (hΛ : ‖∑ i, (b i:ℂ)*ℓ i‖ ≤ Real.exp (-V₁))
    (hgcd : Finset.univ.gcd b = 1)
    (hbox : ∀ w : I → ℕ, ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (w i:ℝ) * (l i * finrank ℚ K)) ≤ V₁ →
      ∃ i, 2 * (w i:ℤ) < |b i|)
    (hzero : ∀ {A : Type} (s : Finset (I → ℤ)),
      (∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) →
      ∀ {R S T H d ν : ℕ}, (∀ a ∈ s, ∀ i, (a i).natAbs ≤ R) → 2*R+1 ≤ S → ν ≤ d →
      (d+1)^2 * S^d * H < T*s.card → ∀ q : (I → ℤ) → A, (ν = 0 → Function.Injective q) →
      (d+1)^2 * S^(d-ν) * H < T * (s.image fun a =>
        (q (fun i => b r*a i-b i*a r), ∏ i, σ (x i) ^ a i)).card)
    (hn : 2 ≤ Fintype.card I)
    {m k H S : ℕ} (hm : 0 < m) (hk : 0 < k) (hH : 1 ≤ H)
    (L : I → ℕ) (hw : ∀ i, 2*L i+1 ≤ S)
    (ht₀ : (Fintype.card I+1)^2*S < Fintype.card I*(m*k)) (ht₁ : m*k ≤ S*H)
    (hsize : (Fintype.card I+1)^2*S^(Fintype.card I)*H <
      m*k*∏ i, (2*(L i/(if Fintype.card I = 2 then 3 else 2*Fintype.card I))+1))
    (hweight : ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (L i:ℝ) * (l i * finrank ℚ K)) ≤ V₁)
    {P P₁ P₂ U V U₂ U₄ t T R Y : ℝ} :
    let D := finrank ℚ K
    let g := (InfinitePlace.mk σ.toRingHom).mult
    let N := (Finset.Icc 1 m).lcm id
    let B := (D:ℝ) * (S^(Fintype.card I) * (H+1))
    0 < T → (↑(m*k):ℝ)/T ≤ R →
    (∀ i, |(b r:ℝ)| * L i + |(b i:ℝ)| * L r ≤ R) →
    H * ((↑(m*k):ℝ)/T + ((∑ i, (L i:ℝ)*‖ℓ i‖) + L r * Real.exp (-V₁))) * Real.exp 1 ≤ Y →
    0 ≤ R → 0 ≤ P → 0 ≤ U → 0 ≤ V → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U+V) →
    g * (Fintype.card I:ℝ) * t^2 ≤ (S+1:ℝ) * D * (H+1) * P →
    B * ((N:ℝ)^S * M * (Real.exp 1 * (1+(Fintype.card I:ℝ)*(Real.exp 1*R)/S))^S *
      Real.exp Y) ≤ Real.exp U →
    B * (Real.exp P * (N:ℝ)^S) ≤ Real.exp P₁ →
    B * (Real.exp P * (N:ℝ)^S) * M ≤ Real.exp P₂ →
    0 ≤ P₁+U₂ →
    (Real.exp 1 * (1+Fintype.card I*R/S))^S *
      (Real.exp 1 * (((H:ℝ)+1)/m+2))^(m*k) ≤ Real.exp U₂ →
    ((D:ℝ)-g)*(P₁+U₂) + (∑ i, (↑(D+H*L i):ℝ)*(l i*D)) ≤ g*U₄ →
    H * (L r:ℝ) * Real.exp (-V₁) ≤ 1 →
    Real.exp (-V) * (Real.exp 1 * (T/m+2))^(m*k) +
      Real.exp (P₂+U₂) * (Real.exp (H * ∑ i, (L i:ℝ)*‖ℓ i‖) *
      (2 * (H * (L r:ℝ) * Real.exp (-V₁)))) < Real.exp (-U₄) →
    False := by
  intro D g N B hT hR hL hY hr hP hU hV hθ ht' hdim hB h₁ h₂ hpos hcost hv hsmall herr
  have hS : 0 < S := by have := hw r; omega
  apply g0ThueBoxDescent hn b r hb L ht₀ ht₁ hsize
  intro V' hV' hd' f hfree s hs ht₂ ht₃ hsize'
  let J := Fin (finrank ℂ V'-1)
  let w (i) := L i / (finrank ℂ V'+1)
  have hj : Fintype.card J+1 = finrank ℂ V' := by
    rw [Fintype.card_fin]; omega
  have hj' : 1 ≤ Fintype.card J := by omega
  have hj'' : Fintype.card J+1 ≤ Fintype.card I := by
    rw [hj,← finrank_pi ℂ]; exact V'.finrank_le
  have hw' (i) : w i ≤ L i := Nat.div_le_self _ _
  have hw₀ (i) : w i ≤ (S-1)/2 := by have := hw i; have := hw' i; omega
  have hww (i) : (Fintype.card J+2)*w i ≤ L i := by
    rw [show Fintype.card J+2 = finrank ℂ V'+1 by omega]
    exact Nat.mul_div_le _ _
  have hweight' : ((D:ℝ)+1)*Real.log 2 + (∑ i, 2 * (w i:ℝ) * (l i * D)) ≤ V₁ := by
    apply le_trans _ hweight
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hw' i)) (by norm_num)) (mul_nonneg (hl' i) (Nat.cast_nonneg _))
  have hB' : (D:ℝ) * ((S:ℝ)^(Fintype.card J+1) * (H+1)) ≤ B := by
    unfold B
    gcongr
    exact Nat.one_le_cast.mpr hS
  have hjr : (Fintype.card J:ℝ)+1 ≤ Fintype.card I := by exact_mod_cast hj''
  have hjr' : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast hj'
  apply g0ThueSubspaceDrop σ x l hl hl' ℓ he r b hb hg ξ v hd hξ hM hnorm F h0 hf hdeg ht
    hΛ hgcd hbox @hzero V' hV' f hfree hm hk hS L w hww hj.symm s hs hw₀ (by omega)
    hweight' hH ht₂ ht₃ hsize' hT hR hL hY hP hU hV hθ ht'
    (P₁ := P₁) (P₂ := P₂) (U₂ := U₂) (U₄ := U₄)
  · apply le_trans _ (hdim.trans _)
    · gcongr
    gcongr
  · apply le_trans _ hB
    gcongr
  · exact le_trans (mul_le_mul_of_nonneg_right hB' (by positivity)) h₁
  · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB'
      (by positivity)) hM) h₂
  · exact hpos
  · apply le_trans _ hcost
    have : (Fintype.card J:ℝ) ≤ Fintype.card I := by linarith only [hjr]
    gcongr
  · exact hv
  · exact hsmall
  · exact herr

/-- Rounding the two derivative parameters preserves the strict lower
bound for their product and the logarithmic lcm allowance. -/
lemma g0ThueRoundedJets {D G Z U c₁ c₅ : ℝ} (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (hG : 0 < G) (hU : D^2*G*Z ≤ U) (hc : 0 < c₅)
    (hx : 9/2 ≤ G/c₅) (hc₁ : 1/c₅ < c₁) :
    let m := ⌊5*(G/c₅)/7⌋₊
    let k := ⌊c₁*U/(D*Z*m)⌋₊
    0 < m ∧ 0 < k ∧ G/c₅/2 ≤ m ∧ (m:ℝ) ≤ G/c₅ ∧
      Real.log (↑((Finset.Icc 1 m).lcm id):ℝ) ≤ 107*(G/c₅)/103 ∧
      (c₁-1/c₅)*U/(D*Z) < (↑(m*k):ℝ) ∧ (↑(m*k):ℝ) ≤ c₁*U/(D*Z) := by
  intro m k
  have hd : 0 < D := by linarith
  have hz : 0 < Z := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨hm,hm',hl⟩ := g0ThueLcmBudget hx
  have hm₀ : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hU' : D*G*Z ≤ U := le_trans (by gcongr; nlinarith) hU
  have h₁ : (m:ℝ) ≤ 1/c₅*U/(D*Z) := by
    apply le_trans hm'
    field_simp
    nlinarith only [hU']
  have h₂ : c₁*U/(D*Z) < (m:ℝ)*(k+1) := by
    have hh : c₁*U/(D*Z*m) < (k:ℝ)+1 := Nat.lt_floor_add_one _
    rw [← div_div] at hh
    exact (div_lt_iff₀' hm₀).mp hh
  have h₃ : (c₁-1/c₅)*U/(D*Z) < (↑(m*k):ℝ) := by
    rw [sub_mul,sub_div,Nat.cast_mul]
    linarith only [h₁,h₂]
  have h₄ : 0 < (↑(m*k):ℝ) := lt_trans (by have := sub_pos.mpr hc₁; positivity) h₃
  refine ⟨Nat.cast_pos.mp hm₀,Nat.pos_of_ne_zero fun h => by simp [h] at h₄,hm,hm',hl,h₃,?_⟩
  have hc₁' : 0 < c₁ := lt_trans (by positivity) hc₁
  have hh : (k:ℝ) ≤ c₁*U/(D*Z*m) := Nat.floor_le (by positivity)
  rw [← div_div] at hh
  rw [Nat.cast_mul]
  exact (le_div_iff₀' hm₀).mp hh

/-- Bounds for the rounded outer degree and additive degree.
Their product controls the jet order in every dimension. -/
lemma g0ThueRoundedDegrees {D G Z U c₁ c₃ c₄ : ℝ} (hD : 1 ≤ D) (hZ : 1 ≤ Z)
    (hG : 1 ≤ G) (hU : D^2*G*Z ≤ U) (hc₃ : 2 ≤ c₃) (hc₄ : 2 ≤ c₄)
    (hc : c₁ ≤ (c₃-1)*(c₄-1)*(D*Z)) :
    let H := ⌊c₃*D*G⌋₊
    let S := ⌊c₄*U/(D*G)⌋₊
    1 ≤ H ∧ 1 ≤ S ∧ (c₃-1)*D*G ≤ H ∧ (H:ℝ) ≤ c₃*D*G ∧
      (c₄-1)*U/(D*G) ≤ S ∧ (S:ℝ) ≤ c₄*U/(D*G) ∧ c₁*U/(D*Z) ≤ (S:ℝ)*H := by
  intro H S
  have hd : 0 < D := by linarith
  have hz : 0 < Z := by linarith
  have hg : 0 < G := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hg' : 1 ≤ D*G := one_le_mul_of_one_le_of_one_le hD hG
  have hu' : 1 ≤ U/(D*G) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    apply le_trans _ hU
    nlinarith only [le_mul_of_one_le_right (show 0 ≤ D*G by positivity)
      (one_le_mul_of_one_le_of_one_le hD hZ)]
  have hh : (c₃-1)*D*G ≤ H := by
    have : c₃*D*G < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [this,hg']
  have hs : (c₄-1)*U/(D*G) ≤ S := by
    have h : c₄*U/(D*G) < (S:ℝ)+1 := Nat.lt_floor_add_one _
    rw [sub_mul,one_mul,sub_div]
    linarith only [hu',h]
  have hh' : (1:ℝ) ≤ H := by
    apply le_trans _ hh
    rw [mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hg'
  have hs' : (1:ℝ) ≤ S := by
    apply le_trans _ hs
    rw [mul_div_assoc]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hu'
  have h₃ : 0 < c₃ := by linarith
  have h₄ : 0 < c₄ := by linarith
  refine ⟨Nat.one_le_cast.mp hh',Nat.one_le_cast.mp hs',hh,Nat.floor_le (by positivity),
    hs,Nat.floor_le (by positivity),?_⟩
  calc
    _ ≤ (c₃-1)*(c₄-1)*(D*Z)*U/(D*Z) := by gcongr
    _ = (c₄-1)*U/(D*G)*((c₃-1)*D*G) := by field_simp
    _ ≤ _ := mul_le_mul hs hh (by have : 0 ≤ c₃-1 := (by linarith); positivity)
      (Nat.cast_nonneg _)

/-- The integer widths meet the degree budget and give the required
two-sided count even after division by the sample scale. -/
lemma g0ThueRoundedWidth {D G U l c₂ c₃ c₄ : ℝ} {H S a : ℕ}
    (hd : 0 < D) (hg : 0 < G) (hu : 0 < U) (hl : 1 ≤ l*D) (hul : D^2*G*l ≤ U)
    (ha : 0 < a) (hH : 0 < H) (h₂ : 0 < c₂) (h₃ : 2 ≤ c₃)
    (h₄ : 2*c₂ ≤ (c₄-2)*(c₃-1))
    (hh : (c₃-1)*D*G ≤ H) (hh' : (H:ℝ) ≤ c₃*D*G)
    (hs : (c₄-1)*U/(D*G) ≤ S) :
    let L := ⌊c₂*U/(D*H*l)⌋₊
    2*L+1 ≤ S ∧ (H:ℝ)*L*(l*D) ≤ c₂*U ∧
      ((2*c₂/c₃-2-a)/a)*(U/(D^2*G*l)) ≤ (↑(2*(L/a)+1):ℝ) := by
  intro L
  have hl' : 0 < l := pos_of_mul_pos_left (by linarith : 0 < l*D) hd.le
  have hc : 0 < c₃ := by linarith
  have hc' : 0 < c₃-1 := by linarith
  have hL : (L:ℝ) ≤ c₂*U/(D*H*l) := Nat.floor_le (by positivity)
  have hb : (H:ℝ)*L*(l*D) ≤ c₂*U := by
    convert (le_div_iff₀ (by positivity)).mp hL using 1
    ring
  have hU : 1 ≤ U/(D^2*G*l) := (one_le_div (by positivity)).mpr hul
  have hU' : D*G ≤ U := by
    apply le_trans _ hul
    nlinarith only [le_mul_of_one_le_right (mul_pos hd hg).le hl]
  refine ⟨?_,hb,?_⟩
  · have he : (2:ℝ)*L ≤ (c₄-2)*U/(D*G) := by
      apply le_of_mul_le_mul_right _ hc'
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      calc
        _ = 2*L*((c₃-1)*D*G) := by ring
        _ ≤ 2*L*H := by gcongr
        _ ≤ 2*((H:ℝ)*L*(l*D)) := by
          nlinarith only [le_mul_of_one_le_right
            (show 0 ≤ (H:ℝ)*L by positivity) hl]
        _ ≤ 2*(c₂*U) := by gcongr
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h₄ hu.le]
    have hh : (2:ℝ)*L+1 ≤ S := by
      apply le_trans _ hs
      have h := (one_le_div (mul_pos hd hg)).mpr hU'
      rw [sub_mul,sub_div,one_mul]
      rw [sub_mul,sub_div,mul_div_assoc 2] at he
      linarith only [he,h]
    exact_mod_cast hh
  have hL' : (c₂/c₃)*(U/(D^2*G*l)) < (L:ℝ)+1 := by
    apply lt_of_le_of_lt _ (Nat.lt_floor_add_one (c₂*U/(D*H*l)))
    calc
      _ = c₂*U/(D*(c₃*D*G)*l) := by field_simp
      _ ≤ _ := by gcongr
  have hdiv : (L:ℝ) < (a:ℝ)*((L/a:ℕ)+1:ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ L ha
  push_cast
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),sub_mul,sub_mul,mul_div_assoc]
  have ha' := mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg a)
  linarith only [ha',hL',hdiv,hU]

/-- Compare the rounded derivative order with the additive degree in
the full dimension before passing to subspaces. -/
lemma g0ThueOrderLower {n S T : ℕ} (hn : 0 < n)
    {c c₄ U D G Z : ℝ} (hd : 0 < D) (hg : 0 < G) (hz : 0 < Z) (hu : 0 < U)
    (hc : ((n:ℝ)+1)^2*c₄*Z ≤ n*c*G)
    (hs : (S:ℝ) ≤ c₄*U/(D*G)) (ht : c*U/(D*Z) < T) :
    (n+1)^2*S < n*T := by
  have h : ((n:ℝ)+1)^2*S < n*(T:ℝ) := by
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left ht (by positivity))
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((n:ℝ)+1)^2)).trans
    field_simp
    convert hc using 1
    ring
  exact_mod_cast h

/-- Multiply the one-coordinate lower bounds and use the product of
the logarithmic heights. The strict inequality comes from the jet order. -/
lemma g0ThueOrderVolume {I : Type} [Fintype I] (l : I → ℝ) (N : I → ℕ)
    {S H T : ℕ} {D G Z U c c₃ c₄ E : ℝ} (hd : 0 < D) (hg : 0 < G)
    (hz : 0 < Z) (hu : 0 < U) (hl : ∀ i, 0 < l i) (hc : 0 < c)
    (h₄ : 0 < c₄) (he : 0 < E) :
    let n := Fintype.card I
    D^(n+2)*G*Z*(∏ i, l i) ≤ U →
    ((n:ℝ)+1)^2*c₄^n*c₃ ≤ c*E^n →
    (∀ i, E*(U/(D^2*G*l i)) ≤ N i) →
    (S:ℝ) ≤ c₄*U/(D*G) → (H:ℝ) ≤ c₃*D*G → c*U/(D*Z) < T →
    (n+1)^2*S^n*H < T*∏ i, N i := by
  intro n hU hE hN hS hH hT
  have hprod : 0 < ∏ i, l i := Finset.prod_pos fun i _ => hl i
  have hh : 0 < (E*(U/(D^2*G)))^n / ∏ i, l i := by positivity
  have hn : (E*(U/(D^2*G)))^n / (∏ i, l i) ≤ ∏ i, (N i:ℝ) := by
    apply le_trans _ (Finset.prod_le_prod₀ (fun i _ => by have := hl i; positivity)
      (fun i _ => hN i))
    simp_rw [← div_div U (D^2*G),← mul_div_assoc,Finset.prod_div_distrib]
    simp only [Finset.prod_const,Finset.card_univ,div_pow,n,le_refl]
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  apply lt_of_le_of_lt _ (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hT hn
    (by positivity) (hh.trans_le hn))
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg S) hS n) (by positivity : 0 ≤ ((n:ℝ)+1)^2)) hH
      (Nat.cast_nonneg H) (by positivity))
  have heq := mul_le_mul_of_nonneg_left hU (show 0 ≤ c*E^n by positivity)
  have ht := (mul_le_mul_of_nonneg_right hE
    (show 0 ≤ D^(n+2)*G*Z*(∏ i, l i) by positivity)).trans heq
  rw [pow_add] at ht
  simp only [div_pow,mul_pow,← pow_mul,show 2*n = n+n by omega,pow_add D n n]
  field_simp
  convert ht using 1 <;> ring

/-- The rounded parameters of Section 6 satisfy the integer hypotheses
for the descent, including the stronger upper bound uniform in d. -/
lemma g0ThueRoundedBox {I : Type} [Fintype I] (hn : 2 ≤ Fintype.card I)
    (l : I → ℝ) {D G Z U c₁ c₂ c₃ c₄ c₅ : ℝ}
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hG : 1 ≤ G) (hU : D^2*G*Z ≤ U)
    (hl : ∀ i, 1 ≤ l i * D) (hul : ∀ i, D^2*G*l i ≤ U)
    (hprod : D^(Fintype.card I+2)*G*Z*(∏ i, l i) ≤ U)
    (hc₅ : 0 < c₅) (hx : 9/2 ≤ G/c₅) (hc₁ : 1/c₅ < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 2 ≤ c₃) (hc₄ : 2 ≤ c₄)
    (hwidth : 2*c₂ ≤ (c₄-2)*(c₃-1)) (horder : c₁ ≤ (c₃-1)*(c₄-1)*(D*Z)) :
    let n := Fintype.card I
    let a := if n = 2 then 3 else 2*n
    let E := (2*c₂/c₃-2-a)/a
    let m := ⌊5*(G/c₅)/7⌋₊
    let k := ⌊c₁*U/(D*Z*m)⌋₊
    let H := ⌊c₃*D*G⌋₊
    let S := ⌊c₄*U/(D*G)⌋₊
    let L (i) := ⌊c₂*U/(D*H*l i)⌋₊
    ((n:ℝ)+1)^2*c₄*Z ≤ n*(c₁-1/c₅)*G →
    0 < E → ((n:ℝ)+1)^2*c₄^n*c₃ ≤ (c₁-1/c₅)*E^n →
    0 < m ∧ 0 < k ∧ 1 ≤ H ∧ 1 ≤ S ∧ (∀ i, 2*L i+1 ≤ S) ∧
    (n+1)^2*S < n*(m*k) ∧ m*k ≤ S*H ∧
    (n+1)^2*S^n*H < m*k*∏ i, (2*(L i/a)+1) ∧
    (∀ i, (H:ℝ)*L i*(l i*D) ≤ c₂*U) ∧
    (S:ℝ)*Real.log (↑((Finset.Icc 1 m).lcm id):ℝ) ≤ 107*c₄*U/(103*c₅*D) := by
  intro n a E m k H S L ht he he'
  have hd : 0 < D := by linarith
  have hg : 0 < G := by linarith
  have hz : 0 < Z := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have ha : 0 < a := by unfold a n; split <;> omega
  have hl' (i) : 0 < l i := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hl i)) hd.le
  obtain ⟨hm,hk,_,_,hlcm,ht₁,ht₂⟩ := g0ThueRoundedJets hD hZ hg hU hc₅ hx hc₁
  obtain ⟨hh,hs,hh₁,hh₂,hs₁,hs₂,ht₃⟩ := g0ThueRoundedDegrees hD hZ hG hU hc₃ hc₄ horder
  have hw (i) := g0ThueRoundedWidth hd hg hu (hl i) (hul i) ha hh hc₂ hc₃ hwidth hh₁ hh₂ hs₁
  refine ⟨hm,hk,hh,hs,fun i => (hw i).1,
    g0ThueOrderLower (by unfold n; omega) hd hg hz hu ht hs₂ ht₁,
    by exact_mod_cast ht₂.trans ht₃,?_,fun i => (hw i).2.1,?_⟩
  · exact g0ThueOrderVolume l (fun i => 2*(L i/a)+1) hd hg hz hu hl'
      (sub_pos.mpr hc₁) (by linarith : 0 < c₄) he hprod he' (fun i => (hw i).2.2)
      hs₂ hh₂ ht₁
  apply (mul_le_mul_of_nonneg_left hlcm (Nat.cast_nonneg S)).trans
  apply (mul_le_mul_of_nonneg_right hs₂ (by positivity : 0 ≤ 107*(G/c₅)/103)).trans
  exact le_of_eq (by field_simp)

/-- Width estimates for the additive radius, total weighted width and
complex radius. The first estimate also includes the pivot itself. -/
lemma g0ThueWidthRadii {I : Type} [Fintype I]
    (b : I → ℤ) (r : I) (l : I → ℝ) (ℓ : I → ℂ) (L : I → ℕ)
    {D H : ℕ} {f M C : ℝ} (hd : 0 < D) (hh : 0 < H) (hc : 0 < C)
    (hl : ∀ i, 1 ≤ l i * D) (hw : ∀ i, (H:ℝ)*L i*(l i*D) ≤ C)
    (hm : ∀ i, |(b r:ℝ)| / l i + |(b i:ℝ)| / l r ≤ M)
    (hn : (∑ i, ‖ℓ i‖ / l i) ≤ Fintype.card I * (D:ℝ) / (f*Real.exp 1)) :
    (∀ i, |(b r:ℝ)| * L i + |(b i:ℝ)| * L r ≤ C/(D*H)*M) ∧
    (∑ i, 2 * (L i:ℝ) * (l i * D)) ≤ 2*Fintype.card I*C/H ∧
    (H:ℝ)*L r ≤ C ∧
    (H:ℝ) * (∑ i, (L i:ℝ)*‖ℓ i‖) ≤ Fintype.card I*C/(f*Real.exp 1) := by
  have hd' : (0:ℝ) < D := by positivity
  have hh' : (0:ℝ) < H := by positivity
  have hl' (i) : 0 < l i := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hl i)) hd'.le
  have hw' (i) : (L i:ℝ) ≤ C/(D*H)/l i := by
    rw [div_div,le_div_iff₀ (by have := hl' i; positivity)]
    convert hw i using 1
    ring
  refine ⟨?_,?_,(le_mul_of_one_le_right (by positivity) (hl r)).trans (hw r),?_⟩
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_left (hm i)
      (by positivity : 0 ≤ C/((D:ℝ)*H)))
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hw' i) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hw' r) (abs_nonneg _)))
    rw [mul_add]
    exact le_of_eq (by ring)
  · calc
      _ ≤ ∑ _i : I, 2*C/H := by
        apply Finset.sum_le_sum
        intro i _
        rw [le_div_iff₀ hh']
        nlinarith only [hw i]
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, C/D * (‖ℓ i‖ / l i) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hw' i) (norm_nonneg _)) hh'.le)
      have := hl' i
      exact le_of_eq (by field_simp)
    _ ≤ C/D * (Fintype.card I * (D:ℝ) / (f*Real.exp 1)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by
      rw [← mul_div_assoc,show C / D * (Fintype.card I * (D:ℝ)) =
        Fintype.card I * C by field_simp]

/-- A logarithmic bound on the two errors gives the strict inequality
after replacing exponentials by algebraic products on the grid. -/
lemma g0ThueStrictErrors {n : ℕ} {X Y V V₁ P₂ U₂ U₄ C B A : ℝ}
    (hX : 0 ≤ X) (hY : Y ≤ B) (hc : 0 < C) (hx : X ≤ C) (ha : 0 < A)
    (hs : Real.log C ≤ V₁)
    (hv : U₄ + Real.log 2 + n*Real.log A ≤ V)
    (hw : P₂+U₂+B+Real.log (4*C)+U₄ < V₁) :
    X*Real.exp (-V₁) ≤ 1 ∧
    Real.exp (-V) * A^n +
      Real.exp (P₂+U₂) * (Real.exp Y * (2 * (X * Real.exp (-V₁)))) < Real.exp (-U₄) := by
  have hh : X ≤ Real.exp V₁ := hx.trans ((Real.log_le_iff_le_exp hc).mp hs)
  constructor
  · rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact hh
  have h₁ : Real.exp (-V) * A^n ≤ Real.exp (-U₄)/2 := by
    rw [← Real.exp_log (pow_pos ha n),Real.log_pow,← Real.exp_add,← Real.exp_log
      (by norm_num : (0:ℝ) < 2),← Real.exp_sub,Real.exp_le_exp]
    linarith only [hv]
  have h₂ : Real.exp (P₂+U₂) * (Real.exp Y * (2 * (X * Real.exp (-V₁)))) <
      Real.exp (-U₄)/2 := by
    rw [lt_div_iff₀ (by norm_num)]
    calc
      _ ≤ Real.exp (P₂+U₂) * Real.exp B * (4*C) * Real.exp (-V₁) := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le)
          (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)) (by positivity)
          (by positivity)) (Real.exp_pos _).le)
        exact le_of_eq (by ring)
      _ < _ := by
        rw [← Real.exp_log (by positivity : 0 < 4*C),← Real.exp_add,← Real.exp_add,
          ← Real.exp_add,Real.exp_lt_exp]
        linarith only [hw]
  exact (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (by ring)

/-- Logarithmic size allowances for the coefficient count, the
denominators and both products of the auxiliary estimate. -/
lemma g0ThueGridCosts {m k S : ℕ} {B N R W Y P P₁ P₂ U U₂ Z A J : ℝ}
    (hB : 0 < B) (hN : 0 < N) (hR : 0 < R) (hA : 0 < A) (hJ : 0 < J)
    (hz : Real.log B + S*Real.log N ≤ Z)
    (hu : Z + W + S*Real.log R + Y ≤ U)
    (hp : Z + P ≤ P₁) (hp' : Z + P + W ≤ P₂)
    (ha : S*Real.log A + (↑(m*k):ℝ)*Real.log J ≤ U₂) :
    B * (N^S * Real.exp W * R^S * Real.exp Y) ≤ Real.exp U ∧
      B * (Real.exp P * N^S) ≤ Real.exp P₁ ∧
      B * (Real.exp P * N^S) * Real.exp W ≤ Real.exp P₂ ∧
      A^S * J^(m*k) ≤ Real.exp U₂ := by
  have h₁ : B * N^S ≤ Real.exp Z := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul hB.ne' (by positivity),
      Real.log_pow]
    exact hz
  have h₂ : B * (Real.exp P * N^S) ≤ Real.exp (Z+P) := by
    rw [Real.exp_add,mul_comm (Real.exp P),← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
  refine ⟨?_,h₂.trans (Real.exp_le_exp.mpr hp),?_,?_⟩
  · apply le_trans _ (Real.exp_le_exp.mpr hu)
    rw [Real.exp_add,Real.exp_add,Real.exp_add,← Real.log_pow,Real.exp_log (pow_pos hR _)]
    simp only [← mul_assoc]
    gcongr
  · apply le_trans _ (Real.exp_le_exp.mpr hp')
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow]
  exact ha

open NumberField in
/-- Reduce the independent logarithm bound to scalar inequalities in the
real parameters. The rounded integers and lattice bounds are internal. -/
lemma g0ThueScaledGrid {I K : Type} [Fintype I]
    [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (x : I → K) (l : I → ℝ)
    (hl : ∀ i, Height.logHeight₁ (x i) / finrank ℚ K ≤ l i)
    (hl' : ∀ i, 0 ≤ l i) (ℓ : I → ℂ) (he : ∀ i, Complex.exp (ℓ i) = σ (x i))
    (r : I) (b : I → ℤ) (hb : b r ≠ 0)
    (hg : finrank ℝ (IntermediateField.adjoin ℝ (Set.range ℓ)) =
      (InfinitePlace.mk σ.toRingHom).mult)
    (ξ : Basis (Fin (finrank ℚ K)) ℚ K)
    (v : Fin (finrank ℚ K) → I → ℕ) (hd : ∀ a, ∑ i, v a i < finrank ℚ K)
    (hξ : ∀ a, ξ a = ∏ i, x i ^ v a i)
    (A : ℝ) (hA : ∀ i, l i ≤ A)
    (hnorm : ∀ a, ‖σ (ξ a)‖ ≤ Real.exp ((finrank ℚ K:ℝ)^2*A))
    (F : ℕ → ℂ[X]) (h0 : F 0 = 1)
    (hf : ∀ j : ℕ, F (j+1) = C (((j:ℂ)+1)⁻¹) * (X + C ((j:ℂ)+1)) * F j)
    (hdeg : ∀ j, (F j).natDegree = j)
    (ht : ∀ j, taylor (-1) (F (j+1)) = F (j+1) - F j)
    {V₁ : ℝ} (hΛ : ‖∑ i, (b i:ℂ)*ℓ i‖ ≤ Real.exp (-V₁))
    (hgcd : Finset.univ.gcd b = 1)
    (hbox : ∀ w : I → ℕ, ((finrank ℚ K:ℝ)+1)*Real.log 2 +
      (∑ i, 2 * (w i:ℝ) * (l i * finrank ℚ K)) ≤ V₁ →
      ∃ i, 2 * (w i:ℤ) < |b i|)
    (hzero : ∀ {A : Type} (s : Finset (I → ℤ)),
      (∀ x ∈ s, ∀ y ∈ s, ∃ j, |x j - y j| < |b j|) →
      ∀ {R S T H d ν : ℕ}, (∀ a ∈ s, ∀ i, (a i).natAbs ≤ R) → 2*R+1 ≤ S → ν ≤ d →
      (d+1)^2 * S^d * H < T*s.card → ∀ q : (I → ℤ) → A, (ν = 0 → Function.Injective q) →
      (d+1)^2 * S^(d-ν) * H < T * (s.image fun a =>
        (q (fun i => b r*a i-b i*a r), ∏ i, σ (x i) ^ a i)).card)
    (hn : 2 ≤ Fintype.card I)
    (hlD : ∀ i, 1/(finrank ℚ K:ℝ) ≤ l i)
    {M f : ℝ} (hm : ∀ i, |(b r:ℝ)| / l i + |(b i:ℝ)| / l r ≤ M)
    (hsum : (∑ i, ‖ℓ i‖ / l i) ≤ Fintype.card I * (finrank ℚ K:ℝ) / (f*Real.exp 1))
    {G Z U c₁ c₂ c₃ c₄ c₅ P P₁ P₂ U₀ V₀ U₂ U₄ t : ℝ} :
    let D := (finrank ℚ K:ℝ)
    let g := ((InfinitePlace.mk σ.toRingHom).mult:ℝ)
    let n := Fintype.card I
    let a := if n = 2 then 3 else 2*n
    let E := (2*c₂/c₃-2-a)/a
    let m := ⌊5*(G/c₅)/7⌋₊
    let k := ⌊c₁*U/(D*Z*m)⌋₊
    let H := ⌊c₃*D*G⌋₊
    let S := ⌊c₄*U/(D*G)⌋₊
    let T := Real.exp 1 * H
    let R := max ((↑(m*k):ℝ)/T) (c₂*U/(D*H)*M)
    let W := D^2*A
    let B := Real.log (D*(S^n*(H+1))) + 107*c₄*U/(103*c₅*D)
    let X := n*c₂*U/(f*Real.exp 1)
    let Y := (↑(m*k):ℝ) + (X+1)*Real.exp 1
    1 ≤ Z → 1 ≤ G → D^2*G*Z ≤ U → D^2*G*A ≤ U →
    D^(n+2)*G*Z*(∏ i, l i) ≤ U →
    0 < c₅ → 9/2 ≤ G/c₅ → 1/c₅ < c₁ → 0 < c₂ → 2 ≤ c₃ → 2 ≤ c₄ →
    2*c₂ ≤ (c₄-2)*(c₃-1) → c₁ ≤ (c₃-1)*(c₄-1)*(D*Z) →
    ((n:ℝ)+1)^2*c₄*Z ≤ n*(c₁-1/c₅)*G →
    0 < E → ((n:ℝ)+1)^2*c₄^n*c₃ ≤ (c₁-1/c₅)*E^n →
    (D+1)*Real.log 2 + 2*n*(c₂*U)/H ≤ V₁ →
    0 ≤ P → 0 ≤ U₀ → 0 ≤ V₀ → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U₀+V₀) →
    g * n * t^2 ≤ (S+1:ℝ) * D * (H+1) * P →
    B + W + S*Real.log (Real.exp 1 * (1+n*(Real.exp 1*R)/S)) + Y ≤ U₀ →
    B + P ≤ P₁ → B + P + W ≤ P₂ → 0 ≤ P₁+U₂ →
    S*Real.log (Real.exp 1 * (1+n*R/S)) +
      (↑(m*k):ℝ)*Real.log (Real.exp 1 * (((H:ℝ)+1)/m+2)) ≤ U₂ →
    (D-g)*(P₁+U₂) + n*(c₂+1)*U ≤ g*U₄ →
    Real.log (c₂*U) ≤ V₁ →
    U₄ + Real.log 2 + (↑(m*k):ℝ)*Real.log (Real.exp 1 * (T/m+2)) ≤ V₀ →
    P₂+U₂+X+Real.log (4*(c₂*U))+U₄ < V₁ → False := by
  intro D g n a E m k H S T R W B X Y hZ hG hU huA hprod hc₅ hx hc₁ hc₂ hc₃ hc₄
    hwidth horder ht₀ he₀ he' hweight hP hU₀ hV₀ ht' hlog hdim hu hp hp' hpos hcost hlat
    hsmall hv hw
  let L (i) := ⌊c₂*U/(D*H*l i)⌋₊
  have hD : 1 ≤ D := Nat.one_le_cast.mpr finrank_pos
  have hd' : 0 < D := by linarith
  have hg' : 0 < G := by linarith
  have hz' : 0 < Z := by linarith
  have hU' : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hlD' (i) : 1 ≤ l i*D := (div_le_iff₀ hd').mp (hlD i)
  have hul (i) : D^2*G*l i ≤ U := le_trans
    (mul_le_mul_of_nonneg_left (hA i) (by positivity)) huA
  obtain ⟨hm',hk,hH,hS,hL,ht₁,ht₂,hsize,hbox',hN⟩ :=
    g0ThueRoundedBox hn l hD hZ hG hU hlD' hul hprod hc₅ hx hc₁ hc₂ hc₃ hc₄
      hwidth horder ht₀ he₀ he'
  have hh : 0 < H := hH
  have hs : 0 < S := hS
  have hT : 0 < T := by unfold T; positivity
  have hR : 0 ≤ R := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨hr,hweight',hr',hX⟩ := g0ThueWidthRadii b r l ℓ L finrank_pos hh
    (mul_pos hc₂ hU') hlD' hbox' hm hsum
  rw [← mul_assoc (Fintype.card I:ℝ) c₂ U] at hX
  obtain ⟨hsm,herr⟩ := g0ThueStrictErrors (n := m*k)
    (show 0 ≤ (H:ℝ)*L r by positivity) hX (mul_pos hc₂ hU') hr'
    (show 0 < Real.exp 1 * (T/m+2) by positivity) hsmall hv hw
  have hW : W ≤ U := by
    have ha : 0 ≤ A := (hl' r).trans (hA r)
    apply le_trans _ huA
    unfold W
    nlinarith only [le_mul_of_one_le_right (show 0 ≤ D^2*A by positivity) hG]
  have hh' := g0ThueLatticeHeight L l hA hW hbox' hlat
  let N := (Finset.Icc 1 m).lcm id
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun i hi => Nat.ne_of_gt (Finset.mem_Icc.mp hi).1))
  have hB : Real.log (D*((S:ℝ)^n*(H+1))) + S*Real.log N ≤ B := add_le_add le_rfl hN
  obtain ⟨hB',h₁,h₂,hcost'⟩ := g0ThueGridCosts (m := m) (k := k)
    (by positivity : 0 < D*((S:ℝ)^n*(H+1))) hN'
    (by positivity : 0 < Real.exp 1 * (1+n*(Real.exp 1*R)/S))
    (by positivity : 0 < Real.exp 1 * (1+n*R/S))
    (by positivity : 0 < Real.exp 1 * (((H:ℝ)+1)/m+2)) hB hu hp hp' hcost
  have hy : H * ((↑(m*k):ℝ)/T + ((∑ i, (L i:ℝ)*‖ℓ i‖) + L r * Real.exp (-V₁))) *
      Real.exp 1 ≤ Y := by
    rw [mul_add,mul_add,add_mul,← mul_assoc (H:ℝ) _ (Real.exp _),
      show (H:ℝ)*((↑(m*k):ℝ)/T)*Real.exp 1 = (↑(m*k):ℝ) by unfold T; field_simp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hX hsm)
      (Real.exp_pos _).le)
  exact g0ThueGridContradiction σ x l hl hl' ℓ he r b hb hg ξ v hd hξ (Real.exp_pos _).le
    hnorm F h0 hf hdeg ht hΛ hgcd hbox @hzero hn hm' hk hH L hL ht₁ ht₂ hsize
    ((add_le_add le_rfl hweight').trans hweight) hT (le_max_left _ _)
    (fun i => (hr i).trans (le_max_right _ _)) hy hR hP hU₀ hV₀ ht' hlog hdim hB' h₁ h₂
    hpos hcost' hh' hsm herr

/-- Waldschmidt's rescaling of G and Z. The product of the normalized
heights dominates every factor, including the largest one. -/
lemma g0ThueWaldScale {I : Type} [Fintype I] (l : I → ℝ)
    {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card I = n)
    {D g A G₀ Z₀ : ℝ} (hd : 1 ≤ D) (hg : 0 < g) (hg' : g ≤ 2)
    (hA : ∃ i, A = l i) (hl : ∀ i, 1 / D ≤ l i)
    (hz : 7+3*Real.log n ≤ Z₀) (hG : 4*n*Z₀ ≤ G₀) :
    let p := (1+1/(n:ℝ))^2
    let G := p*G₀
    let Z := 2*Z₀
    let U := D^(n+2)*G*Z*∏ i, l i
    let c₅ := 4*g*((n:ℝ)+1)^2/n
    1 ≤ Z ∧ 1 ≤ G ∧ D^2*G*Z ≤ U ∧ D^2*G*A ≤ U ∧ 0 < c₅ ∧
    9/2 ≤ G/c₅ ∧ U = 2*p*(D^(n+2)*(∏ i, l i)*G₀*Z₀) ∧
    ((n:ℝ)+1)^2*Z ≤ 2⁻¹*n*G := by
  intro p G Z U c₅
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hd' : 0 < D := by linarith
  have hz' : 9 ≤ Z₀ := by
    linarith only [hz,Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn']
  have hz₀ : 0 < Z₀ := by linarith
  have hZ : 1 ≤ Z := by unfold Z; linarith
  have hG₀ : 1 ≤ G₀ := (one_le_mul_of_one_le_of_one_le
    (by linarith : (1:ℝ) ≤ 4*n) (by linarith : 1 ≤ Z₀)).trans hG
  have hp : 1 ≤ p := one_le_pow₀ (by simp)
  have hG' : 1 ≤ G := one_le_mul_of_one_le_of_one_le hp hG₀
  have hg₀ : 0 < G := by linarith
  have hc : 0 < c₅ := by unfold c₅; positivity
  have hprod : U = D^2*G*Z * ∏ i, (l i*D) := by
    unfold U
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hcard,pow_add]
    ring
  have hli (i) : 1 ≤ l i*D := (div_le_iff₀ hd').mp (hl i)
  refine ⟨hZ,hG',?_,?_,hc,?_,?_,?_⟩
  · rw [hprod]
    exact le_mul_of_one_le_right (by have : 0 ≤ Z := (by linarith); positivity) (Finset.one_le_prod₀ fun i _ => hli i)
  · obtain ⟨i,rfl⟩ := hA
    have hli' : 0 ≤ l i := (by positivity : 0 ≤ 1/D).trans (hl i)
    rw [hprod,← Finset.mul_prod_erase _ (fun j => l j * D) (Finset.mem_univ i)]
    have h : 1 ≤ ∏ j ∈ Finset.univ.erase i, l j*D := Finset.one_le_prod₀ fun j _ => hli j
    rw [mul_assoc (D^2*G)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (le_mul_of_one_le_right hli' hd)
      ((le_mul_of_one_le_right (by positivity) h).trans
        (le_mul_of_one_le_left (by positivity) hZ))
  · calc
      _ ≤ Z₀/g := (le_div_iff₀ hg).mpr (by linarith)
      _ = p*(4*n*Z₀)/c₅ := by unfold p c₅; field_simp
      _ ≤ _ := by unfold G; gcongr
  · unfold U G Z; ring
  unfold G Z
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG
    (zero_le_one.trans hp)) (by positivity : 0 ≤ (2:ℝ)⁻¹*n))
  exact le_of_eq (by unfold p; field_simp; ring)

/-- The additive radius costs at most G per degree. The jet radius
uses the uniform product bound, and the pivot is covered by M. -/
lemma g0ThueRadiusLog {n S H T : ℕ} {M G c₂ U D : ℝ}
    (hs : 0 < S) (hh : 0 < H) (hd : 0 < D) (hu : 0 < U) (hc : 0 < c₂)
    (hM : 0 < M) (hm : Real.exp 1 + M ≤ Real.exp G)
    (hg : Real.exp 1 * (1+(n:ℝ)) ≤ Real.exp G)
    (ht : T ≤ S*H)
    (hr : (Real.exp 1)^2*n*c₂*U ≤ D*H*S) :
    let R := max ((T:ℝ)/(Real.exp 1*H)) (c₂*U/(D*H)*M)
    Real.log (Real.exp 1 * (1+n*(Real.exp 1*R)/S)) ≤ G ∧
    Real.log (Real.exp 1 * (1+n*R/S)) ≤ G := by
  intro R
  have hR : 0 ≤ R := by unfold R; positivity
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  suffices h : Real.exp 1 * (1+n*(Real.exp 1*R)/S) ≤ Real.exp G by
    refine ⟨(Real.log_le_iff_le_exp (by positivity)).mpr h,
      (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans ?_ h)⟩
    have hR' := le_mul_of_one_le_left hR he
    gcongr
  unfold R
  rcases le_total (c₂*U/(D*H)*M) ((T:ℝ)/(Real.exp 1*H)) with h|h
  · rw [max_eq_left h]
    apply le_trans _ hg
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply add_le_add le_rfl
    rw [div_le_iff₀ (by positivity)]
    have h' : Real.exp 1 * ((T:ℝ)/(Real.exp 1*H)) ≤ S := by
      have ht' : (T:ℝ) ≤ S*(H:ℝ) := by exact_mod_cast ht
      field_simp
      nlinarith only [ht']
    exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
  rw [max_eq_right h,mul_add,mul_one]
  apply le_trans _ hm
  apply add_le_add le_rfl
  field_simp
  exact hr

/-- The ratio H/m controls both the algebraic tests and the analytic
derivative loss, with one extra logarithmic unit for the latter. -/
lemma g0ThueDerivativeLog {m H : ℕ} {G D Z c₃ c₅ : ℝ}
    (hm : 0 < m) (hd : 0 < D) (hg : 0 < G) (hc : 0 < c₅) (hc' : 0 < c₃)
    (hm' : G/c₅/2 ≤ m) (hh : (H:ℝ) ≤ c₃*D*G)
    (he : Real.exp 1*(2*c₃*c₅*D+3) ≤ Real.exp Z) :
    Real.log (Real.exp 1 * (((H:ℝ)+1)/m+2)) ≤ Z ∧
    Real.log (Real.exp 1 * (Real.exp 1*H/m+2)) ≤ Z+1 := by
  have hh' : (H:ℝ)/m ≤ 2*c₃*c₅*D := by
    apply (div_le_div₀ (by positivity) hh (by positivity) hm').trans
    exact le_of_eq (by field_simp)
  have hm₁ : 1/(m:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (Nat.one_le_cast.mpr hm) |>.trans (by norm_num)
  have h : Real.exp 1 * (((H:ℝ)+1)/m+2) ≤ Real.exp Z := by
    rw [add_div]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hh',hm₁])
      (Real.exp_pos _).le) he
  refine ⟨(Real.log_le_iff_le_exp (by positivity)).mpr h,
    (Real.log_le_iff_le_exp (by positivity)).mpr ?_⟩
  rw [Real.exp_add,mul_comm (Real.exp Z)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply le_trans _ h
  rw [mul_add,add_div,mul_add,mul_div_assoc]
  have h₀ := Real.one_le_exp_iff.mpr (show (0:ℝ) ≤ 1 by norm_num)
  linarith only [h₀,show 0 ≤ Real.exp 1*(1/(m:ℝ)) by positivity]

/-- A single logarithmic allowance handles the coefficient count,
the auxiliary dimension and the exponential correction. -/
lemma g0ThueSmallLogs {n : ℕ} {D U β : ℝ} (hn : 2 ≤ n)
    (hd : 1 ≤ D) (hu : D^2 ≤ U) (hb : 10000*(n:ℝ)^2 ≤ β) :
    D * Real.log (10*n*β*U) ≤ β*U/(500*n) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hD : 0 < D := by linarith
  have hU : 0 < U := by nlinarith
  have hDU : D ≤ U := by nlinarith
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hb
  have h₁ : D*Real.log U ≤ 2*U := by
    have hh := Real.log_le_self (by positivity : 0 ≤ U/D)
    rw [Real.log_div hU.ne' hD.ne'] at hh
    have hh' := (le_div_iff₀ hD).mp hh
    nlinarith only [hh',mul_le_mul_of_nonneg_left (Real.log_le_self hD.le) hD.le,hu]
  have h₂ : Real.log 10000 ≤ 14 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 10000)
      (by norm_num : (10000:ℝ) ≤ 2^14)
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h,Real.log_two_lt_d9]
  have h₃ : Real.log (10*n*β) + 2 ≤ β/(500*n) := by
    have hh := Real.log_le_self (by positivity : 0 ≤ β/(1000*n))
    have hl := Real.log_le_self hn'.le
    rw [show (10:ℝ)*n*β = β/(1000*n)*(10000*n^2) by field_simp; ring,
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast
    have he : 10*(n:ℝ) ≤ β/(1000*n) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hb]
    rw [show β/(500*n) = 2*(β/(1000*n)) by ring]
    linarith only [hh,hl,h₂,h,he]
  rw [Real.log_mul (by positivity) hU.ne',mul_add]
  have h₄ : 0 ≤ Real.log (10*n*β) := Real.log_nonneg (by nlinarith)
  calc
    _ ≤ U * Real.log (10*n*β) + 2*U := add_le_add
      (mul_le_mul_of_nonneg_right hDU h₄) h₁
    _ = U * (Real.log (10*n*β) + 2) := by ring
    _ ≤ U * (β/(500*n)) := mul_le_mul_of_nonneg_left h₃ hU.le
    _ = _ := by ring

/-- Logarithms of quantities polynomial in the rounded degrees are small
relative to the linear height budget. -/
lemma g0ThueLogCount {n S H : ℕ} {D U β : ℝ} (hn : 2 ≤ n)
    (hd : 1 ≤ D) (hu : D^2 ≤ U) (hb : 10000*(n:ℝ)^2 ≤ β)
    (hs : 1 ≤ S) (hs' : (S:ℝ) ≤ β*U) (hh : (H:ℝ) ≤ β*U) :
    Real.log (D*((S:ℝ)^n*(H+1))) ≤ β*U/(100*D) ∧
    ∀ x : ℝ, 0 < x → x ≤ 10*n*β*U → Real.log x ≤ β*U/(1000*D) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hD : 0 < D := by linarith
  have hU : 0 < U := by nlinarith
  have hDU : D ≤ U := by nlinarith
  have hβ : 1 ≤ β := by nlinarith
  have hβ' : 0 < β := by linarith
  have hS : (0:ℝ) < S := Nat.cast_pos.mpr hs
  let X := 10*n*β*U
  have hx : D ≤ β*U := hDU.trans (le_mul_of_one_le_left hU.le hβ)
  have hx' : β*U + 1 ≤ X := by
    unfold X
    nlinarith only [mul_le_mul_of_nonneg_right h (mul_pos hβ' hU).le,hx,hd]
  have hlog (x : ℝ) (h : 0 < x) (h' : x ≤ X) :
      Real.log x ≤ β*U/(500*n*D) := by
    rw [← div_div,le_div_iff₀' hD]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log h h') hD.le).trans
      (g0ThueSmallLogs hn hd hu hb)
  refine ⟨?_,fun x hx h' => (hlog x hx h').trans (by gcongr; linarith)⟩
  rw [Real.log_mul hD.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  apply (add_le_add (hlog D hD (by linarith))
    (add_le_add (mul_le_mul_of_nonneg_left (hlog S hS (by linarith)) hn'.le)
      (hlog (H+1) (by positivity) (by linarith)))).trans
  field_simp
  linarith

/-- Normalize the auxiliary budgets by β U/g, where β includes the
archimedean factor. This keeps the contribution from the other places
in the sum of the two bounds, also at a complex place. -/
lemma g0ThueBudgetSplit {n g D f U β c y z α δ V₁ : ℝ}
    (hn : 2 ≤ n) (hg : 1 ≤ g) (hg' : g ≤ 2) (hd : g ≤ D)
    (hf : 0 < f) (hu : 1 ≤ U) (hc : 0 < c) (hb : β = (1+g/f)*c)
    (hb' : 10000*n^2 ≤ β) (hy : 0 < y) (hz : 0 < z) (hδ : 0 < δ)
    (hα : δ*n+n+1.2*y+1.06*z+0.02 ≤ α*n)
    (hv : (δ*n+n+y+1.06*z+0.02)*(β*U/g) < V₁) :
    let q := β*U/g
    let r := g/D
    let p := δ*n+y+1.06*z+0.01
    let B := (0.01+0.06*z)*q*r
    let P := δ*n*q*r
    let P₁ := P+B
    let P₂ := P₁+U
    let U₀ := B+U+z*q*r+0.1*y*q*r+n*c*U/f+3
    let U₂ := (y+z)*q*r
    let U₄ := p*q-(P₁+U₂)+n*(c+1)*U/g
    let V₀ := U₄+1+1.1*y*q*r
    let t := α*n*q
    0 ≤ P ∧ 0 ≤ U₀ ∧ 0 ≤ V₀ ∧ 2 ≤ t ∧ 0 ≤ P₁+U₂ ∧
    P + 2*(q/1000) + 3 ≤ t - (U₀+V₀) ∧
    (D-g)*(P₁+U₂)+n*(c+1)*U ≤ g*U₄ ∧
    P₂+U₂+n*c*U/f+q/1000+U₄ < V₁ ∧ n*c*U/g+2*U ≤ V₁ ∧ q/1000 ≤ V₁ := by
  intro q r p B P P₁ P₂ U₀ U₂ U₄ V₀ t
  have hn' : 0 < n := by linarith
  have hg₀ : 0 < g := by linarith
  have hd' : 0 < D := by linarith
  have hu' : 0 < U := by linarith
  have hb₀ : 0 < β := by rw [hb]; positivity
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < r := div_pos hg₀ hd'
  have hr' : r ≤ 1 := (div_le_one hd').mpr hd
  have hbig : 5000*n*U ≤ q := by
    unfold q
    rw [le_div_iff₀ hg₀]
    nlinarith only [show 0 ≤ n*U by positivity, mul_le_mul_of_nonneg_right hb' hu'.le,
      mul_le_mul_of_nonneg_left hg' (show 0 ≤ n*U by positivity),
      mul_le_mul_of_nonneg_right hn (show 0 ≤ n*U by positivity)]
  have hbig' : 10000*U ≤ q := by nlinarith only [hbig,hu',hn]
  have hp : 0 < p := by unfold p; positivity
  have hp' : P₁+U₂ = p*q*r := by unfold P₁ U₂ P B p; ring
  have he : n*c*U/g + n*c*U/f = n*q := by unfold q; rw [hb]; field_simp
  have heu : n*(c+1)*U/g+n*c*U/f ≤ n*q+q/5000 := by
    rw [show n*(c+1)*U/g = n*c*U/g+n*U/g by ring]
    have h : n*U/g ≤ n*U := div_le_self (by positivity) hg
    linarith only [he,hbig,h]
  have hU₄ : 0 ≤ U₄ := by
    unfold U₄
    rw [hp']
    exact add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) hr'))
      (by positivity)
  have hpq : (p+n+0.01)*q < V₁ := by unfold p; linarith only [hv]
  have hnq : n*q+0.01*q < V₁ := by nlinarith only [hpq,mul_pos hp hq]
  have hα' : p+n+0.2*y+0.01 ≤ α*n := by unfold p; linarith only [hα]
  refine ⟨by unfold P; positivity,by unfold U₀ B; positivity,
    by unfold V₀; positivity,?_,by rw [hp']; positivity,?_,?_,?_,?_,?_⟩
  · unfold t
    nlinarith only [mul_le_mul_of_nonneg_right hα' hq.le, mul_pos hy hq,
      mul_pos hp hq, mul_le_mul_of_nonneg_right hn hq.le,hbig',hu]
  · have hys := mul_le_of_le_one_right (show 0 ≤ y*q by positivity) hr'
    unfold t U₀ V₀ U₄ P₁ U₂ P
    linarith only [mul_le_mul_of_nonneg_right hα' hq.le,hys,heu,hbig',hu,hq]
  · unfold U₄
    rw [hp']
    unfold r
    exact le_of_eq (by field_simp)
  · unfold U₄ P₂
    linarith only [hpq,heu,hbig',hq]
  · have h : 0 ≤ n*c*U/f := by positivity
    linarith only [he,h,hnq,hbig',hq]
  nlinarith only [hnq,mul_le_mul_of_nonneg_right hn hq.le,hq]

/-- The two floor errors in the auxiliary dimension have the favorable
sign when the coefficient count uses S+1 and H+1. -/
lemma g0ThueGridDimension {D g G U β z α δ c₃ n : ℝ}
    (hd : 0 < D) (hg : 0 < g) (hG : 0 < G) (hu : 0 < U)
    (hb : 0 < β) (hδ : 0 < δ) (hc : 0 < c₃) (hn : 0 < n)
    (h : α^2*n^2 ≤ δ*z*c₃*g) :
    let S := ⌊z*β*U/(D*G)⌋₊
    let H := ⌊c₃*D*G⌋₊
    let q := β*U/g
    g*n*(α*n*q)^2 ≤ (S+1:ℝ)*D*(H+1)*(δ*n*q*(g/D)) := by
  intro S H q
  have hs : z*β*U/(D*G) ≤ (S:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hh : c₃*D*G ≤ (H:ℝ)+1 := (Nat.lt_floor_add_one _).le
  unfold q
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right hs hd.le) hh (by positivity) (by positivity))
    (by positivity : 0 ≤ δ*n*(β*U/g)*(g/D)))
  field_simp
  convert h using 1 <;> ring

/-- Bound the coefficient count including the lcm allowance and the
logarithmic overheads in the dimension and precision tests. -/
lemma g0ThueBudgetLogs {n S H : ℕ} {D g U β c₅ z α c : ℝ}
    (hn : 2 ≤ n) (hg : 1 ≤ g) (hd : g ≤ D) (hu : D^2 ≤ U)
    (hb : 10000*(n:ℝ)^2 ≤ β) (hz : 0 < z) (ha : 0 < α) (ha' : α ≤ 5)
    (hc : 0 < c) (hc' : c ≤ β) (h₅ : 18 ≤ c₅)
    (hs : 1 ≤ S) (hs' : (S:ℝ) ≤ β*U) (hh : (H:ℝ) ≤ β*U) :
    let q := β*U/g
    let B := Real.log (D*((S:ℝ)^n*(H+1))) + 107*(z*β)*U/(103*c₅*D)
    B ≤ (0.01+0.06*z)*q*(g/D) ∧ Real.log (α*n*q) ≤ q/1000 ∧
      Real.log (4*(c*U)) ≤ q/1000 := by
  intro q B
  have hD := hg.trans hd
  have hd' : 0 < D := by linarith
  have hg' : 0 < g := by linarith
  have hu' : 0 < U := by nlinarith
  have hb' := hc.trans_le hc'
  have h₅' : 0 < c₅ := by linarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨hl,ht⟩ := g0ThueLogCount hn hD hu hb hs hs' hh
  have hq' : β*U/(1000*D) ≤ q/1000 := by
    unfold q
    rw [div_div,mul_comm g]
    gcongr
  refine ⟨?_,(ht _ (by positivity) ?_).trans hq',(ht _ (by positivity) ?_).trans hq'⟩
  · have h : 107*(z*β)*U/(103*c₅*D) ≤ 0.06*z*(β*U)/D := by
      field_simp
      linarith
    unfold B q
    apply (add_le_add hl h).trans
    exact le_of_eq (by field_simp; ring)
  · apply le_trans (mul_le_mul_of_nonneg_left (div_le_self (show 0 ≤ β*U by positivity)
      hg) (by positivity : 0 ≤ α*n))
    rw [← mul_assoc]
    gcongr
    linarith
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hu'.le
  exact mul_le_mul (by linarith) hc' hc.le (by positivity)

/-- The two radius estimates bound the three product costs uniformly
in the rounded orders. -/
lemma g0ThueBudgetProducts {n m k H S : ℕ} {β g D G Z U c₃ c₅ M y z c : ℝ}
    (hg : 0 < g) (hd : 1 ≤ D) (hG : 1 ≤ G) (hZ : 10 ≤ Z)
    (hU : D^2*G*Z ≤ U) (hm : 0 < M) (hc : 0 < c) (hb : 0 < β)
    (hy : 0 < y) (h₅ : 0 < c₅) (h₃ : 2 ≤ c₃) (h₄ : 2 ≤ z*β)
    (hjet : (↑(m*k):ℝ) ≤ y*β*U/(D*Z))
    (hH : (c₃-1)*D*G ≤ H) (hH' : (H:ℝ) ≤ c₃*D*G)
    (hS : (z*β-1)*U/(D*G) ≤ S) (hS' : (S:ℝ) ≤ z*β*U/(D*G))
    (hm' : 0 < m) (hm'' : G/c₅/2 ≤ m) (ht : m*k ≤ S*H)
    (h₁ : Real.exp 1 + M ≤ Real.exp G)
    (h₂ : Real.exp 1 * (1+(n:ℝ)) ≤ Real.exp G)
    (h₄' : (Real.exp 1)^2*n*c ≤ (c₃-1)*(z*β-1)*D)
    (h₅' : Real.exp 1*(2*c₃*c₅*D+3) ≤ Real.exp Z) :
    let q := β*U/g
    let r := g/D
    let T := Real.exp 1 * H
    let R := max ((↑(m*k):ℝ)/T) (c*U/(D*H)*M)
    (S:ℝ)*Real.log (Real.exp 1 * (1+n*(Real.exp 1*R)/S)) ≤ z*q*r ∧
    (↑(m*k):ℝ) ≤ 0.1*y*q*r ∧
    S*Real.log (Real.exp 1 * (1+n*R/S)) +
      (↑(m*k):ℝ)*Real.log (Real.exp 1 * (((H:ℝ)+1)/m+2)) ≤ (y+z)*q*r ∧
    (↑(m*k):ℝ)*Real.log (Real.exp 1 * (T/m+2)) ≤ 1.1*y*q*r := by
  intro q r T R
  have hd' : 0 < D := by linarith
  have hg' : 0 < G := by linarith
  have hz' : 0 < Z := by linarith
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  have hc' : 0 < c₃-1 := by linarith
  have hz : 0 < z*β-1 := by linarith
  have hh : (0:ℝ) < H := lt_of_lt_of_le (by positivity) hH
  have hs : (0:ℝ) < S := lt_of_lt_of_le (by positivity) hS
  have hrad : Real.exp 1 ^ 2*n*c*U ≤ D*H*S := by
    apply le_trans (mul_le_mul_of_nonneg_right h₄' hu.le)
    apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hH hd'.le) hS
      (by positivity) (by positivity))
    exact le_of_eq (by field_simp)
  obtain ⟨h₆,h₇⟩ := g0ThueRadiusLog (Nat.cast_pos.mp hs) (Nat.cast_pos.mp hh) hd' hu hc
    hm h₁ h₂ ht hrad
  obtain ⟨h₈,h₉⟩ := g0ThueDerivativeLog hm' hd' hg' h₅ (by linarith) hm'' hH' h₅'
  have hsg : (S:ℝ)*G ≤ z*q*r := by
    apply (mul_le_mul_of_nonneg_right hS' hg'.le).trans
    unfold q r
    exact le_of_eq (by field_simp)
  have hkz : (↑(m*k):ℝ)*Z ≤ y*q*r := by
    apply (mul_le_mul_of_nonneg_right hjet hz'.le).trans
    unfold q r
    exact le_of_eq (by field_simp)
  have hk : (↑(m*k):ℝ) ≤ 0.1*y*q*r := by
    nlinarith only [hkz,mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α := ℝ) (m*k))]
  refine ⟨(mul_le_mul_of_nonneg_left h₆ hs.le).trans hsg,hk,?_,?_⟩
  · apply le_trans (add_le_add ((mul_le_mul_of_nonneg_left h₇ hs.le).trans hsg)
      ((mul_le_mul_of_nonneg_left h₈ (Nat.cast_nonneg (m*k))).trans hkz))
    exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_left h₉ (Nat.cast_nonneg (m*k))).trans
  linarith only [hkz,hk]

/-- Uniform exponential bound used in the large dimension volume test. -/
lemma g0ThueExpPower {n : ℕ} (hn : 5 ≤ n) :
    (1+2.25/(n:ℝ))^n ≤ 9.6 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : Real.exp 2.25 ≤ 9.6 := by
    apply le_of_pow_le_pow_left₀ (show 4 ≠ 0 by decide) (by norm_num)
    rw [← Real.exp_nat_mul, show (↑(4:ℕ):ℝ)*2.25 = ↑(9:ℕ)*1 by norm_num,
      Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9).trans (by norm_num)
  apply le_trans _ h
  have he := Real.add_one_le_exp (2.25/(n:ℝ))
  rw [add_comm] at he
  apply (pow_le_pow_left₀ (by positivity) he n).trans
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn'.ne']

/-- Rational witnesses for the auxiliary dimension, interpolation budget,
strict precision and zero estimate. The small dimensions are checked directly. -/
lemma g0ThueParameters {n : ℕ} (hn : 2 ≤ n) :
    let a := if n = 2 then 3 else 2*n
    ∃ y z α δ w γ : ℝ, 0.501 ≤ y ∧ y ≤ 1 ∧ 0.87 ≤ z ∧ z ≤ 1 ∧
      0 < α ∧ α ≤ 5 ∧ 0 < δ ∧ 4 ≤ w ∧ w ≤ 10 ∧ 16 ≤ w*n ∧ 100 ≤ γ ∧
      δ*n+n+1.2*y+1.06*z+0.02 ≤ α*n ∧ α^2 ≤ δ*z*w ∧
      2*(1+1/(n:ℝ))^2*γ*(δ*n+n+y+1.06*z+0.02) < 1500*n ∧
      (1+1/(n:ℝ))^2*(a/(2*(n:ℝ)))^n*z^n*w^(n+1) ≤ 0.99*γ*4^n*y := by
  intro a
  by_cases hn' : n < 5
  · unfold a
    interval_cases n
    · exact ⟨0.54,0.87,3.54996,1.49796,9.68,102,by norm_num⟩
    · exact ⟨0.53,0.88,3.043,1.343,7.9,143,by norm_num⟩
    · exact ⟨0.53,0.90,2.8182,1.2782,7,140,by norm_num⟩
  have hn₅ : 5 ≤ n := by omega
  have h : (5:ℝ) ≤ n := by exact_mod_cast hn₅
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : 1+1/(n:ℝ) ≤ 1.2 := by field_simp; linarith
  have h₂ : 1+2.25/(n:ℝ) ≤ 1.45 := by field_simp; linarith
  have h₃ : (1+2.2/(n:ℝ))*n = n+2.2 := by field_simp
  refine ⟨0.501,1,2*(1+2.2/n),1+2.2/n,4*(1+2.25/n),170,
    by norm_num,by norm_num,by norm_num,le_rfl,by positivity,?_,by positivity,
    ?_,by linarith,?_,by norm_num,?_,?_,?_,?_⟩
  · field_simp
    linarith
  · have : 0 ≤ 2.25/(n:ℝ) := by positivity
    linarith
  · field_simp
    linarith
  · linarith
  · field_simp
    nlinarith
  · rw [h₃]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num : (0:ℝ) ≤ 2))
          (by norm_num : (0:ℝ) ≤ 170)) (by positivity))
    linarith
  have ha : (a:ℝ) = 2*n := by
    unfold a
    simp [show n ≠ 2 by omega]
  rw [ha,div_self (by positivity),one_pow,mul_one,mul_one,pow_succ _ n,mul_pow]
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2)
    (mul_le_mul (mul_le_mul_of_nonneg_left (g0ThueExpPower hn₅) (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4))
      (by positivity) (by positivity)) (by positivity) (by positivity))
  linarith only [show (0:ℝ) ≤ 4^n by positivity]

/-- The coefficient scale dominates the two absolute rounding losses
even at the smallest dimension and the largest place multiplicity. -/
lemma g0ThueBigCoefficient {n : ℕ} {b g γ : ℝ}
    (hn : 2 ≤ n) (hb : 1 ≤ b) (hg : 0 < g) (hg' : g ≤ 2) (hγ : 100 ≤ γ) :
    let c := γ*4^n*(n:ℝ)^(3*n+4)*b^(n-1)/g^(n+1)
    3000*(n:ℝ)^4 ≤ c ∧ 10000*(n:ℝ)^2 ≤ c ∧
    b*c = γ*4^n*(n:ℝ)^(3*n+4)*b^n/g^(n+1) := by
  intro c
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have hh : 3000*(n:ℝ)^4 ≤ c := by
    unfold c
    rw [le_div_iff₀ (by positivity),pow_add _ (3*n)]
    have hd : g^(n+1) ≤ 4^n := by
      apply le_trans (pow_le_pow_left₀ hg.le hg' _)
      rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
      apply pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : (30:ℝ) ≤ (n:ℝ)^(3*n) := by
      apply le_trans (b := (2:ℝ)^5) (by norm_num)
      exact (pow_le_pow_left₀ (by norm_num) h _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    calc
      _ ≤ 3000*(n:ℝ)^4*4^n := by gcongr
      _ = 100*4^n*(30*(n:ℝ)^4)*1 := by ring
      _ ≤ _ := by gcongr; exact one_le_pow₀ hb
  refine ⟨hh,le_trans ?_ hh,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right
      (show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith) (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  unfold c
  have hh' : b^n = b^(n-1)*b := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hh']
  ring

/-- Remove the common coefficient powers in the volume inequality. -/
lemma g0ThueVolumeScale {n : ℕ} {a y z b g γ w β c : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (hg : 0 < g) (hb' : 0 < b) (hw : 0 < w) (hc : 0 < c)
    (hb : β = b*c)
    (he : β = γ*4^n*(n:ℝ)^(3*n+4)*b^n/g^(n+1))
    (hv : (1+1/(n:ℝ))^2*(a/(2*(n:ℝ)))^n*z^n*w^(n+1) ≤ 0.99*γ*4^n*y) :
    let c₃ := w*(n:ℝ)^2/g
    ((n:ℝ)+1)^2*(z*β)^n*c₃ ≤ 0.99*(y*β)*(2*c/(a*c₃))^n := by
  intro c₃
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [mul_pow z, show β^n = b^n*c^n by rw [hb, mul_pow], he]
  unfold c₃
  rw [div_pow, mul_pow (2:ℝ), mul_pow a, div_pow, mul_pow w]
  rw [div_pow a, mul_pow (2:ℝ)] at hv
  field_simp at hv ⊢
  convert mul_le_mul_of_nonneg_right hv (show 0 ≤ (n:ℝ)^2*((n:ℝ)^2)^n*g^(n+1) by positivity) using 1 <;> ring

/-- Bernoulli's inequality absorbs both subtractions in the box volume.
The total relative loss is at most one percent. -/
lemma g0ThueVolumeLoss {n : ℕ} {a y β c c₃ c₅ : ℝ}
    (hn : 2 ≤ n) (ha : 0 < a) (ha' : a ≤ 2*n) (hy : 0.501 ≤ y)
    (hc : 3000*(n:ℝ)^4 ≤ c) (hβ : 10000*(n:ℝ)^2 ≤ β)
    (h₃ : 0 < c₃) (h₃' : c₃ ≤ 10*(n:ℝ)^2) (h₅ : 18 ≤ c₅) :
    let E := (2*c/c₃-2-a)/a
    1/c₅ < y*β ∧ 0.5*β ≤ y*β-1/c₅ ∧ 0 < E ∧
      0.99*(y*β)*(2*c/(a*c₃))^n ≤ (y*β-1/c₅)*E^n := by
  intro E
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : 10000 ≤ β := by nlinarith
  have hβ' : 0 < β := by linarith
  have hs := mul_le_mul_of_nonneg_right hy hβ'.le
  have h₅' : 1/c₅ ≤ 1 := (div_le_iff₀ (by linarith : 0 < c₅)).mpr (by linarith)
  have h₆ : 0.995*(y*β) ≤ y*β-1/c₅ := by linarith
  have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hm : 100*(n:ℝ)*(a+2)*c₃ ≤ c := by
    calc
      _ ≤ 100*(n:ℝ)*(3*n)*(10*(n:ℝ)^2) := by gcongr; linarith
      _ = 3000*(n:ℝ)^4 := by ring
      _ ≤ _ := hc
  let x := 1/(200*(n:ℝ))
  let e := 2*c/(a*c₃)
  have hx : x < 1 := (div_lt_iff₀ (by positivity : 0 < 200*(n:ℝ))).mpr (by linarith)
  have he : 0 < e := by unfold e; positivity
  have hx' : 0 < 1 + -x := by linarith
  have hE : (1 + -x)*e ≤ E := by
    unfold x e E
    field_simp
    linarith only [hm]
  have hE' : 0 < E := (mul_pos hx' he).trans_le hE
  have hp : 0.995*e^n ≤ E^n := by
    calc
      _ = (1+(n:ℝ)*(-x))*e^n := by unfold x; field_simp; ring
      _ ≤ (1 + -x)^n*e^n :=
        mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith) n) (by positivity)
      _ ≤ _ := by rw [← mul_pow]; gcongr
  refine ⟨by linarith,by linarith,hE',le_trans ?_
    (mul_le_mul h₆ hp (by positivity) (by linarith))⟩
  change 0.99*(y*β)*e^n ≤ _
  have : 0 < y := by linarith
  nlinarith only [show 0 ≤ y*β*e^n by positivity]

/-- Relate the degree cutoffs to the multiplicity of the archimedean
place. This also pays for the larger of the two radii. -/
lemma g0ThueDegreeCosts {n D g Z β c y z w : ℝ}
    (hn : 2 ≤ n) (hg : 1 ≤ g) (hg' : g ≤ 2) (hd : g ≤ D)
    (hz : 0.87 ≤ z) (hy : y ≤ 1)
    (hw : 16 ≤ w*n) (hw' : w ≤ 10)
    (hb : 10000*n^2 ≤ β) (hc : c ≤ β) (hZ : 10 ≤ Z) :
    let c₃ := w*n^2/g
    5 ≤ c₃ ∧ c₃ ≤ 10*n^2 ∧ 2 ≤ z*β ∧ 2*c ≤ (z*β-2)*(c₃-1) ∧
      y*β ≤ (c₃-1)*(z*β-1)*(D*Z) ∧
      (Real.exp 1)^2*n*c ≤ (c₃-1)*(z*β-1)*D := by
  intro c₃
  have hn' : 0 < n := by linarith
  have hg₀ : 0 < g := by linarith
  have hd₀ : 1 ≤ D := hg.trans hd
  have hb' : 10000 ≤ β := by nlinarith
  have hb₀ : 0 < β := by linarith
  have h : 16 ≤ c₃ := by
    unfold c₃
    rw [le_div_iff₀ hg₀]
    nlinarith only [mul_le_mul_of_nonneg_right hw hn'.le, hn, hg']
  have hh : 14*n ≤ (c₃-1)*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ c₃-1))
    unfold c₃
    rw [sub_mul, div_mul_cancel₀ _ hg₀.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hw hn'.le,hn,hg']
  have hz₁ := mul_le_mul_of_nonneg_right hz hb₀.le
  have h₂ : 2*β ≤ (z*β-2)*(c₃-1) := by
    nlinarith only [mul_le_mul (show 0.8*β ≤ z*β-2 by linarith)
      (show 3 ≤ c₃-1 by linarith) (by norm_num) (by linarith), hb₀]
  refine ⟨by linarith,?_,by linarith,by linarith,?_,?_⟩
  · unfold c₃
    rw [div_le_iff₀ hg₀]
    exact (mul_le_mul_of_nonneg_right hw' (sq_nonneg n)).trans
      (le_mul_of_one_le_right (by positivity) hg)
  · have h₁ : 1 ≤ D*Z := one_le_mul_of_one_le_of_one_le hd₀ (by linarith)
    apply le_trans (mul_le_of_le_one_left hb₀.le hy)
    apply le_trans _ (le_mul_of_one_le_right (by nlinarith : 0 ≤ (c₃-1)*(z*β-1)) h₁)
    nlinarith
  have he : (Real.exp 1)^2 ≤ 9 := by
    apply le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2)
    norm_num
  rw [mul_right_comm (c₃-1)]
  apply le_trans _ (mul_le_mul hh (show 0.8*β ≤ z*β-1 by linarith)
    (by positivity) (by linarith))
  have h₁ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (Real.exp 1)^2*n)
  nlinarith only [h₁,mul_le_mul_of_nonneg_right he (show 0 ≤ n*β by positivity),
    mul_pos hn' hb₀]

/-- The weighted box contribution is covered with room for the constant term. -/
lemma g0ThueBoxCost {n c U H g D : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : D^2 ≤ U) (hd : 1 ≤ D)
    (hg : 0 < g) (hh : 2*g ≤ H) :
    (D+1)*Real.log 2 + 2*n*(c*U)/H ≤ n*c*U/g+2*U := by
  have h₂ : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hu' : 0 < U := by nlinarith
  rw [add_comm]
  apply add_le_add
  · calc
      _ ≤ 2*n*(c*U)/(2*g) := by gcongr
      _ = _ := by field_simp
  nlinarith

/-- The logarithmic allowances, product estimates and interpolation
dimension combine into the strict scalar hypotheses of the grid argument. -/
lemma g0ThueAnalyticBudgets {n : ℕ} {D g G Z U A M f β y z c c₃ c₅ α δ V₁ : ℝ}
    (hn : 2 ≤ n) (hg : 1 ≤ g) (hg' : g ≤ 2) (hd : g ≤ D)
    (hf : 0 < f) (hm : 0 < M) (hZ : 10 ≤ Z) (hG : 1 ≤ G)
    (hU : D^2*G*Z ≤ U) (hA : D^2*G*A ≤ U)
    (hβ : β = (1+g/f)*c) (hb : 10000*(n:ℝ)^2 ≤ β)
    (hy : 0 < y) (hz : 0 < z) (hz' : z ≤ 1) (hc : 0 < c) (hc' : c ≤ β)
    (h₃ : 5 ≤ c₃) (h₃' : c₃ ≤ 10*(n:ℝ)^2) (h₄ : 2 ≤ z*β)
    (h₅ : 18 ≤ c₅) (hx : 9/2 ≤ G/c₅) (hy' : 1/c₅ < y*β)
    (ht : y*β ≤ (c₃-1)*(z*β-1)*(D*Z))
    (h₁ : Real.exp 1 + M ≤ Real.exp G)
    (h₂ : Real.exp 1 * (1+(n:ℝ)) ≤ Real.exp G)
    (h₄' : (Real.exp 1)^2*n*c ≤ (c₃-1)*(z*β-1)*D)
    (h₅' : Real.exp 1*(2*c₃*c₅*D+3) ≤ Real.exp Z)
    (ha : 0 < α) (ha' : α ≤ 5) (hδ : 0 < δ)
    (hα : δ*n+n+1.2*y+1.06*z+0.02 ≤ α*n)
    (hdim : α^2*(n:ℝ)^2 ≤ δ*z*c₃*g)
    (hv : (δ*n+n+y+1.06*z+0.02)*(β*U/g) < V₁)
    (hgrid : ∀ {P P₁ P₂ U₀ V₀ U₂ U₄ t : ℝ},
    let m := ⌊5*(G/c₅)/7⌋₊
    let k := ⌊(y*β)*U/(D*Z*m)⌋₊
    let H := ⌊c₃*D*G⌋₊
    let S := ⌊(z*β)*U/(D*G)⌋₊
    let T := Real.exp 1 * H
    let R := max ((↑(m*k):ℝ)/T) (c*U/(D*H)*M)
    let W := D^2*A
    let B := Real.log (D*(S^n*(H+1))) + 107*(z*β)*U/(103*c₅*D)
    let X := n*c*U/(f*Real.exp 1)
    let Y := (↑(m*k):ℝ) + (X+1)*Real.exp 1
    (D+1)*Real.log 2 + 2*n*(c*U)/H ≤ V₁ →
    0 ≤ P → 0 ≤ U₀ → 0 ≤ V₀ → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U₀+V₀) →
    g * n * t^2 ≤ (S+1:ℝ) * D * (H+1) * P →
    B + W + S*Real.log (Real.exp 1 * (1+n*(Real.exp 1*R)/S)) + Y ≤ U₀ →
    B + P ≤ P₁ → B + P + W ≤ P₂ → 0 ≤ P₁+U₂ →
    S*Real.log (Real.exp 1 * (1+n*R/S)) +
      (↑(m*k):ℝ)*Real.log (Real.exp 1 * (((H:ℝ)+1)/m+2)) ≤ U₂ →
    (D-g)*(P₁+U₂) + n*(c+1)*U ≤ g*U₄ →
    Real.log (c*U) ≤ V₁ →
    U₄ + Real.log 2 + (↑(m*k):ℝ)*Real.log (Real.exp 1 * (T/m+2)) ≤ V₀ →
    P₂+U₂+X+Real.log (4*(c*U))+U₄ < V₁ → False) : False := by
  have hD := hg.trans hd
  have hd' : 0 < D := by linarith only [hD]
  have hg₀ : 0 < g := by linarith only [hg]
  have hG₀ : 0 < G := by linarith only [hG]
  have hZ₁ : 1 ≤ Z := by linarith only [hZ]
  have h₅₀ : 0 < c₅ := by linarith only [h₅]
  have h₃₀ : 2 ≤ c₃ := by linarith only [h₃]
  have hβ' := hc.trans_le hc'
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith only [hn']
  have hDG : D^2*G ≤ U := (le_mul_of_one_le_right (by positivity) hZ₁).trans hU
  have hu : D^2 ≤ U := (le_mul_of_one_le_right (by positivity) hG).trans hDG
  have hu₁ : 1 ≤ U := by nlinarith only [hD,hu]
  have hu' : 0 < U := by linarith only [hu₁]
  let m := ⌊5*(G/c₅)/7⌋₊
  let k := ⌊y*β*U/(D*Z*m)⌋₊
  let H := ⌊c₃*D*G⌋₊
  let S := ⌊z*β*U/(D*G)⌋₊
  obtain ⟨hm₀,_,hm₁,_,_,_,hjet⟩ := g0ThueRoundedJets hD hZ₁ hG₀ hU h₅₀ hx hy'
  obtain ⟨_,hs,hH,hH',hS,hS',hSH⟩ := g0ThueRoundedDegrees hD hZ₁ hG hU h₃₀ h₄ ht
  have hmk : m*k ≤ S*H := by exact_mod_cast hjet.trans hSH
  have hh : 2*g ≤ (H:ℝ) := by
    apply le_trans _ hH
    apply le_trans _ (le_mul_of_one_le_right (by nlinarith only [h₃,hD] : 0 ≤ (c₃-1)*D) hG)
    nlinarith only [h₃,hD,hg']
  have hbox := g0ThueBoxCost hn₀ hc hu hD hg₀ hh
  have hSup : (S:ℝ) ≤ β*U := hS'.trans ((div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le hD hG)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hβ'.le hz') hu'.le))
  have hHup : (H:ℝ) ≤ β*U := by
    apply le_trans hH'
    rw [mul_assoc]
    apply mul_le_mul (h₃'.trans (by linarith only [hb,sq_nonneg (n:ℝ)])) _ (by positivity) hβ'.le
    exact le_trans (by gcongr; nlinarith only [hD]) hDG
  obtain ⟨hB,hlog,hlog'⟩ := g0ThueBudgetLogs hn hg hd hu hb hz ha ha' hc hc' h₅ hs hSup hHup
  obtain ⟨hr,hk,hR,hT⟩ := g0ThueBudgetProducts hg₀ hD hG hZ hU hm hc hβ' hy h₅₀ h₃₀ h₄
    hjet hH hH' hS hS' hm₀ hm₁ hmk h₁ h₂ h₄' h₅'
  have hdim' := g0ThueGridDimension hd' hg₀ hG₀ hu' hβ' hδ (by linarith only [h₃] : 0 < c₃) hn₀ hdim
  obtain ⟨hP,hU₀,hV₀,ht',hPU,hδ',h₆,h₇,h₈,h₉⟩ :=
    g0ThueBudgetSplit hn' hg hg' hd hf hu₁ hc hβ hb hy hz hδ hα hv
  have hW : D^2*A ≤ U := by
    by_cases h : 0 ≤ A
    · exact le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (sq_nonneg D) hG) h) hA
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) (le_of_not_ge h)).trans hu'.le
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₂' : Real.log 2 ≤ 1 := (Real.log_le_iff_le_exp (by norm_num)).mpr he
  have h₉' : Real.log 9 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num),show (3:ℝ) = ↑(3:ℕ)*1 by norm_num,
      Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
  have hY : (n*c*U/(f*Real.exp 1)+1)*Real.exp 1 ≤ n*c*U/f+3 := by
    rw [add_mul,← div_div,div_mul_cancel₀ _ (Real.exp_pos _).ne',one_mul]
    linarith only [Real.exp_one_lt_d9]
  have hX : n*c*U/(f*Real.exp 1) ≤ n*c*U/f := by
    rw [← div_div]
    apply div_le_self (by positivity) (by linarith only [he])
  refine hgrid (P₂ := δ*n*(β*U/g)*(g/D)+(0.01+0.06*z)*(β*U/g)*(g/D)+U)
    (hbox.trans h₈) hP hU₀ hV₀ ht' ?_ hdim' ?_ ?_ ?_ hPU hR h₆ ?_ ?_ ?_
  · exact le_trans (by gcongr) hδ'
  · apply (add_le_add (add_le_add (add_le_add hB hW) hr) (add_le_add hk hY)).trans
    exact le_of_eq (by ring)
  · rw [add_comm]
    exact add_le_add le_rfl hB
  · exact add_le_add (by rw [add_comm]; exact add_le_add le_rfl hB) hW
  · exact (Real.log_le_log (by positivity) (by linarith only [mul_pos hc hu'] : c*U ≤ 4*(c*U))).trans
      (hlog'.trans h₉)
  · exact add_le_add (add_le_add le_rfl h₂') hT
  exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add le_rfl hX) hlog') le_rfl) h₇

/-- Raising the G parameter pays for both the maximum coefficient
ratio and the dimension term in the radius estimate. -/
lemma g0ThueExpG {n Z₀ G₀ G M : ℝ} (hn : 2 ≤ n)
    (hz : 7+3*Real.log n ≤ Z₀) (hG : 4*n*Z₀ ≤ G₀)
    (hG' : G = (1+1/n)^2*G₀) (hm : 0 < M) (hm' : Real.log M ≤ G₀) :
    10 ≤ 2*Z₀ ∧ Real.exp 1 + M ≤ Real.exp G ∧ Real.exp 1 * (1+n) ≤ Real.exp G := by
  have hn' : 0 < n := by linarith
  have hz' : 7 ≤ Z₀ := by linarith [Real.log_nonneg (show 1 ≤ n by linarith)]
  have h₀ : n ≤ G₀ := by nlinarith
  have h₁ : 1+G₀ ≤ G := by
    rw [hG']
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h₀ hn'.le]
  have he : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have ht : Real.exp 1 * Real.exp G₀ ≤ Real.exp G := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr h₁
  refine ⟨by linarith,le_trans ?_ ht,le_trans ?_ ht⟩
  · have he' : Real.exp 1 ≤ Real.exp G₀ := Real.exp_le_exp.mpr (by linarith)
    have hm'' := (Real.log_le_iff_le_exp hm).mp hm'
    nlinarith [Real.exp_pos G₀]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
  linarith [Real.add_one_le_exp G₀]

/-- The choice of Z accounts for the cubic dimension factor and the field degree
in the factorial estimate. The two factors of the place multiplicity cancel. -/
lemma g0ThueExpZ {n D g Z₀ w : ℝ} (hn : 2 ≤ n) (hd : 1 ≤ D) (hg : 1 ≤ g)
    (hz : 7+3*Real.log n ≤ Z₀) (hz' : Real.log D ≤ Z₀) (hw : w ≤ 10) :
    let c₃ := w*n^2/g
    let c₅ := 4*g*(n+1)^2/n
    18 ≤ c₅ ∧ Real.exp 1 * (2*c₃*c₅*D+3) ≤ Real.exp (2*Z₀) := by
  intro c₃ c₅
  have hn' : 0 < n := by linarith
  have hd' : 0 < D := by linarith
  have hg' : 0 < g := by linarith
  constructor
  · unfold c₅
    rw [le_div_iff₀ hn']
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 4 ≤ 4*g by linarith) (sq_nonneg (n+1)))
    nlinarith
  have hh : 2*c₃*c₅ ≤ 180*n^3 := by
    calc
      _ = 8*w*n*(n+1)^2 := by unfold c₃ c₅; field_simp; ring
      _ ≤ 8*10*n*(1.5*n)^2 := by
        apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
        · gcongr
        gcongr
        linarith
      _ = _ := by ring
  have h₁ : 1 ≤ n^3*D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hd
  have h₂ : 183 ≤ Real.exp 6 := by
    rw [show (6:ℝ) = ↑(6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6)
  calc
    _ ≤ Real.exp 1 * (Real.exp 6*n^3*D) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
      linarith only [mul_le_mul_of_nonneg_right hh hd'.le,h₁,
        mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ n^3*D)]
    _ = Real.exp (1+(6+3*Real.log n+Real.log D)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hd',
        show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hn']
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- Restore the constant in the independent logarithm bound after the
two changes of scale. The final inequality remains strict. -/
lemma g0ThuePrecision {n : ℕ} {g b γ β U U₀ V₁ x : ℝ} (hn : 2 ≤ n)
    (hg : 0 < g) (hγ : 0 < γ) (hb : 0 < β) (hu : 0 < U)
    (hβ : β = γ*4^n*(n:ℝ)^(3*n+4)*b^n/g^(n+1))
    (hU : U = 2*(1+1/(n:ℝ))^2*U₀)
    (hv : V₁ = 1500*(g^(n+2))⁻¹*2^(2*n)*(n:ℝ)^(3*n+5)*b^n*U₀)
    (hx : 2*(1+1/(n:ℝ))^2*γ*x < 1500*n) :
    x*(β*U/g) < V₁ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(1+1/(n:ℝ))^2*γ by positivity)
  rw [← mul_assoc]
  apply (mul_lt_mul_of_pos_right hx (show 0 < β*U/g by positivity)).trans_eq
  rw [hβ,hU,hv,pow_mul (2:ℝ) 2 n,show (2:ℝ)^2 = 4 by norm_num,
      show 3*n+5 = 3*n+4+1 by omega,pow_succ _ (3*n+4),
      show n+2 = n+1+1 by omega,pow_succ g (n+1)]
  field_simp

/-- The order inequality only uses half the normalized width, even
after subtracting the integral rounding allowance. -/
lemma g0ThueOrderScale {n G Z y z β c₅ : ℝ}
    (hn : 0 < n) (hg : 0 < G) (hz : 0 < Z) (hb : 0 < β) (hz' : z ≤ 1)
    (ht : (n+1)^2*Z ≤ 2⁻¹*n*G) (hy : 0.5*β ≤ y*β-1/c₅) :
    (n+1)^2*(z*β)*Z ≤ n*(y*β-1/c₅)*G := by
  calc
    _ ≤ (n+1)^2*β*Z := by gcongr; exact mul_le_of_le_one_left hb.le hz'
    _ = (n+1)^2*Z*β := by ring
    _ ≤ 2⁻¹*n*G*β := by gcongr
    _ = n*(0.5*β)*G := by ring
    _ ≤ _ := by gcongr

/-- Supply all scalar and integral parameters to the grid contradiction
at the original precision of the independent logarithm estimate. -/
lemma g0ThueScalarContradiction {n : ℕ} {D g G₀ Z₀ U A M f U₀ V₁ : ℝ}
    (hn : 2 ≤ n) (hg : 1 ≤ g) (hg' : g ≤ 2) (hd : g ≤ D)
    (hf : 0 < f) (hm : 0 < M)
    (hz : 7+3*Real.log n ≤ Z₀) (hz' : Real.log D ≤ Z₀)
    (hG₀ : 4*n*Z₀ ≤ G₀) (hm' : Real.log M ≤ G₀)
    (hU₀ : U = 2*(1+1/(n:ℝ))^2*U₀)
    (hv : V₁ = 1500*(g^(n+2))⁻¹*2^(2*n)*(n:ℝ)^(3*n+5)*(1+g/f)^n*U₀) :
    let G := (1+1/(n:ℝ))^2*G₀
    let Z := 2*Z₀
    let c₅ := 4*g*((n:ℝ)+1)^2/n
    1 ≤ G → D^2*G*Z ≤ U → D^2*G*A ≤ U → 9/2 ≤ G/c₅ →
    ((n:ℝ)+1)^2*Z ≤ 2⁻¹*n*G →
    (∀ {c₁ c₂ c₃ c₄ P P₁ P₂ U₀ V₀ U₂ U₄ t : ℝ},
    let a := if n = 2 then 3 else 2*n
    let E := (2*c₂/c₃-2-a)/a
    let m := ⌊5*(G/c₅)/7⌋₊
    let k := ⌊c₁*U/(D*Z*m)⌋₊
    let H := ⌊c₃*D*G⌋₊
    let S := ⌊c₄*U/(D*G)⌋₊
    let T := Real.exp 1 * H
    let R := max ((↑(m*k):ℝ)/T) (c₂*U/(D*H)*M)
    let W := D^2*A
    let B := Real.log (D*(S^n*(H+1))) + 107*c₄*U/(103*c₅*D)
    let X := n*c₂*U/(f*Real.exp 1)
    let Y := (↑(m*k):ℝ) + (X+1)*Real.exp 1
    1/c₅ < c₁ → 0 < c₂ → 2 ≤ c₃ → 2 ≤ c₄ →
    2*c₂ ≤ (c₄-2)*(c₃-1) → c₁ ≤ (c₃-1)*(c₄-1)*(D*Z) →
    ((n:ℝ)+1)^2*c₄*Z ≤ n*(c₁-1/c₅)*G →
    0 < E → ((n:ℝ)+1)^2*c₄^n*c₃ ≤ (c₁-1/c₅)*E^n →
    (D+1)*Real.log 2 + 2*n*(c₂*U)/H ≤ V₁ →
    0 ≤ P → 0 ≤ U₀ → 0 ≤ V₀ → 2 ≤ t →
    P + 2*Real.log t + Real.log 9 ≤ t - (U₀+V₀) →
    g * n * t^2 ≤ (S+1:ℝ) * D * (H+1) * P →
    B + W + S*Real.log (Real.exp 1 * (1+n*(Real.exp 1*R)/S)) + Y ≤ U₀ →
    B + P ≤ P₁ → B + P + W ≤ P₂ → 0 ≤ P₁+U₂ →
    S*Real.log (Real.exp 1 * (1+n*R/S)) +
      (↑(m*k):ℝ)*Real.log (Real.exp 1 * (((H:ℝ)+1)/m+2)) ≤ U₂ →
    (D-g)*(P₁+U₂) + n*(c₂+1)*U ≤ g*U₄ →
    Real.log (c₂*U) ≤ V₁ →
    U₄ + Real.log 2 + (↑(m*k):ℝ)*Real.log (Real.exp 1 * (T/m+2)) ≤ V₀ →
    P₂+U₂+X+Real.log (4*(c₂*U))+U₄ < V₁ → False) → False := by
  intro G Z c₅ hG hU hA hx ht hgrid
  have hD := hg.trans hd
  have hd' : 0 < D := by linarith only [hD]
  have hg₀ : 0 < g := by linarith only [hg]
  have hG' : 0 < G := by linarith only [hG]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith only [hn']
  obtain ⟨hZ,h₁,h₂⟩ := g0ThueExpG hn' hz hG₀ (G := G) rfl hm hm'
  have hZ' : 0 < Z := by unfold Z; linarith only [hZ]
  have hu : 0 < U := lt_of_lt_of_le (by positivity) hU
  obtain ⟨y,z,α,δ,w,γ,hy,hy',hz₁,hz₂,ha,ha',hδ,hw,hw',hwn,hγ,hα,hdim,hv',hvol⟩ :=
    g0ThueParameters hn
  have hy₀ : 0 < y := by linarith only [hy]
  have hz₀ : 0 < z := by linarith only [hz₁]
  have hw₀ : 0 < w := by linarith only [hw]
  have hγ₀ : 0 < γ := by linarith only [hγ]
  let b := 1+g/f
  let c := γ*4^n*(n:ℝ)^(3*n+4)*b^(n-1)/g^(n+1)
  let β := b*c
  let c₃ := w*(n:ℝ)^2/g
  let a := if n = 2 then 3 else 2*n
  have hb₁ : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb₀ : 0 < b := by linarith only [hb₁]
  have hc₀ : 0 < c := by unfold c; positivity
  have hc' : c ≤ β := le_mul_of_one_le_left hc₀.le hb₁
  have hb' : 0 < β := hc₀.trans_le hc'
  have h₃₀ : 0 < c₃ := by unfold c₃; positivity
  have ha₀ : (0:ℝ) < a := by
    exact_mod_cast (show 0 < a by unfold a; split <;> omega)
  have ha₂ : (a:ℝ) ≤ 2*n := by
    exact_mod_cast (show a ≤ 2*n by unfold a; split <;> omega)
  obtain ⟨hc,hc₂,hβ⟩ := g0ThueBigCoefficient hn hb₁ hg₀ hg' hγ
  have hb : 10000*(n:ℝ)^2 ≤ β := hc₂.trans hc'
  obtain ⟨h₃,h₃',h₄,hc₄,ht',h₄'⟩ :=
    g0ThueDegreeCosts hn' hg hg' hd hz₁ hy' hwn hw' hb hc' hZ
  obtain ⟨h₅,h₅'⟩ := g0ThueExpZ hn' hD hg hz hz' hw'
  obtain ⟨hy₂,hy₃,hE,hE'⟩ := g0ThueVolumeLoss hn ha₀ ha₂ hy hc hb h₃₀ h₃' h₅
  have hvol' := g0ThueVolumeScale hn ha₀ hg₀ hb₀ hw₀ hc₀ (β := β) rfl hβ hvol
  have ht₀ := g0ThueOrderScale hn₀ hG' hZ' hb' hz₂ ht hy₃
  have hdim' : α^2*(n:ℝ)^2 ≤ δ*z*c₃*g := by
    apply (mul_le_mul_of_nonneg_right hdim (sq_nonneg (n:ℝ))).trans
    unfold c₃
    exact le_of_eq (by field_simp)
  have hv₁ := g0ThuePrecision hn hg₀ hγ₀ hb' hu hβ hU₀ hv hv'
  apply g0ThueAnalyticBudgets hn hg hg' hd hf hm hZ hG hU hA rfl hb hy₀ hz₀ hz₂
    hc₀ hc' h₃ h₃' h₄ h₅ hx hy₂ ht' h₁ h₂ h₄' h₅' ha ha' hδ hα hdim' hv₁
  intro P P₁ P₂ U₀' V₀ U₂ U₄ t
  exact hgrid (c₁ := y*β) (c₂ := c) (c₃ := c₃) (c₄ := z*β) (P := P) (P₁ := P₁)
    (P₂ := P₂) (U₀ := U₀') (V₀ := V₀) (U₂ := U₂) (U₄ := U₄) (t := t)
    hy₂ hc₀ (by linarith only [h₃]) h₄ hc₄ ht' ht₀ hE (hvol'.trans hE')

end ThueBezout

end SmaleB.Paper.Decision.HeightTools
