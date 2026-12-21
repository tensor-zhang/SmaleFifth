import SmaleB.PriceInput
import OAI.NumberTheory.ABC.Cost.Switch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws

/-! Joint variant of the one-tensor sampling argument of OAI ABC.Cost.UpperRecovery.
The conclusion is over the number field, before descent to the residue field. -/
noncomputable section
namespace SmaleBReuse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open Filter

variable {K : Type} [Field K] [NumberField K]
    {H : ColdPrice K} {t ε : ℝ}

theorem single_sample (pf : H.ProductFormulaAt (RingHom.id K))
    (ht : 0 < t) (he : 0 < ε) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → K) (hne : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v,
      H.real L T - P.price.real L T ≤ ε := by
  classical
  let c := (Module.finrank ℚ K : ℝ)⁻¹ * ε
  have hc : 0 < c := mul_pos (inv_pos.mpr (by exact_mod_cast Module.finrank_pos)) he
  obtain ⟨N,hn⟩ := exists_nat_gt (t * Price.arch T / c)
  rw [eventually_cofinite]
  by_contra h
  obtain ⟨s,hs,hsize⟩ := Set.Infinite.exists_subset_card_eq h N
  obtain ⟨P,hP⟩ := pf L hne hi s ht
  have pointwise (v : s) :
      v.val.place.weight * ((P v).price.real L T - H.real L T) ≤ -c := by
    have hbad : ε < H.real L T - (P v).price.real L T :=
      lt_of_not_ge (fun hle => hs v.property ⟨P v,hle⟩)
    have hmul := mul_le_mul v.val.place.inv_finrank_le_weight hbad.le
      he.le v.val.place.weight_pos.le
    unfold c
    linarith only [hmul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => pointwise v)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hsize, nsmul_eq_mul] at hsum
  change 0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L T - H.real L T)) +
    t * Price.arch T at hP
  linarith only [hP,hsum,(div_lt_iff₀ hc).mp hn]

theorem joint_sample (pf : H.ProductFormulaAt (RingHom.id K))
    (ht : 0 < t) (he : 0 < ε) {I : Type} [Fintype I]
    {X : I → Type} [∀ i, Finite (X i)]
    (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → K)
    (hne : ∀ i, T i ≠ 0) (hi : ∀ i x, IsIntegral ℤ (T i x)) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.real (L i) (T i) - P.price.real (L i) (T i) ∈ Set.Icc 0 ε := by
  have hint : ∀ x, IsIntegral ℤ (tpi T x) := fun x =>
    IsIntegral.prod _ (fun i _ => hi i (x i))
  filter_upwards [single_sample pf ht he (Layout.pi L) (tpi T) (tpi_ne_zero hne) hint]
    with v hv
  obtain ⟨P,hP⟩ := hv
  rw [H.real_tpi L hne, P.price.real_tpi L hne, ← Finset.sum_sub_distrib] at hP
  have low (i : I) : 0 ≤ H.real (L i) (T i) - P.price.real (L i) (T i) := by
    have hab (x : X i) : P.av (T i x) ≤ 1 := by
      rw [show P.av (T i x) = v.abv (T i x) ^ t from P.av_map _]
      exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_le_one ⟨_,hi i x⟩) ht.le
    have h := P.upper (L i) hab
    rw [P.price.val_eq_real _ (hne i), H.val_eq_real _ (hne i), WithBot.coe_le_coe] at h
    exact sub_nonneg.mpr h
  exact ⟨P,fun i => ⟨low i, (Finset.single_le_sum (fun j _ => low j)
    (Finset.mem_univ i)).trans hP⟩⟩

open NumberField
open scoped nonZeroDivisors

/-- The same sample serves an arbitrary finite family over a number field.
One common denominator is a unit away from finitely many finite places. -/
theorem joint_field (pf : H.ProductFormulaAt (RingHom.id K))
    (ht : 0 < t) (he : 0 < ε) {I : Type} [Fintype I]
    {X : I → Type} [∀ i, Finite (X i)]
    (L : ∀ i, Layout Plane (X i)) (T : ∀ i, X i → K)
    (hne : ∀ i, T i ≠ 0) :
    ∀ᶠ v in cofinite, ∃ P : H.Sample (RingHom.id K) t v, ∀ i,
      H.real (L i) (T i) - P.price.real (L i) (T i) ∈ Set.Icc 0 ε := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰
    (fun z : Σ i, X i => T z.1 z.2)
  let c := algebraMap (𝓞 K) K b.val
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hint (i) (x) : IsIntegral ℤ ((c • T i) x) := by
    obtain ⟨a,ha⟩ := hb ⟨i,x⟩
    change algebraMap (𝓞 K) K a = b.val • T i x at ha
    rw [Algebra.smul_def] at ha
    change IsIntegral ℤ (c * T i x)
    rw [← ha]
    exact a.property
  have hscaled (i) : c • T i ≠ 0 := smul_ne_zero hc (hne i)
  filter_upwards [joint_sample pf ht he L (fun i => c • T i) hscaled hint,
    Place.eventually_iff_fin.mp (Place.eventually_one hc)] with v hv hu
  obtain ⟨P,hP⟩ := hv
  have hpc : P.av c = 1 := by
    change v.abv c = 1 at hu
    rw [show P.av c = v.abv c ^ t from P.av_map c,hu,Real.one_rpow]
  refine ⟨P,fun i => ?_⟩
  have h := hP i
  unfold FlexPrice.real at h
  rw [H.val_smul, P.price.val_smul, trivAV_eq_one hc, hpc, logBot_one,
    zero_add, zero_add] at h
  exact h

end SmaleBReuse
end

noncomputable section
namespace SmaleBReuse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open NumberField Real Filter

variable {K : Type} [Field K] {X : Type} [Finite X]
  {v : AbsoluteValue K ℝ} {L : Layout Plane X} {s : Finset Plane}

lemma add_error (P : PlanePrice v) (hs : s.Nonempty) (hl : L.supp ⊆ s)
    {x y : X → K} (hx : x ≠ 0) (hy : y ≠ 0) {c : ℝ} (he : P.val L (x-y) ≤ (c : WithBot ℝ)) :
    (Flat.width s = 0 → P.real L x ≤ max (P.real L y) c) ∧
    (0 < Flat.width s → exp (P.real L x / Flat.width s) ≤
      exp (P.real L y / Flat.width s) + exp (c / Flat.width s)) := by
  constructor
  · intro hw
    have h := P.val_add_le hs hl y (x-y)
    rw [add_sub_cancel,hw,zero_mul,WithBot.coe_zero,add_zero] at h
    have h' := h.trans (max_le_max le_rfl he)
    rw [P.val_eq_real _ hx,P.val_eq_real _ hy,← WithBot.coe_max,WithBot.coe_le_coe] at h'
    exact h'
  · intro hw
    have h := P.val_sum_le_soft hs hl ![y,x-y]
    rw [Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_cancel] at h
    have h' := expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw.le) h)
    rw [expBot_soft hw.ne',Fin.sum_univ_two] at h'
    change expBot (scaleBot _ (P.val L x)) ≤
      expBot (scaleBot _ (P.val L y)) + expBot (scaleBot _ (P.val L (x-y))) at h'
    have h'' := h'.trans (add_le_add le_rfl
      (expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw.le) he)))
    rw [P.val_eq_real _ hx,P.val_eq_real _ hy] at h''
    simpa only [scaleBot_coe,expBot_coe,div_eq_inv_mul] using h''

end SmaleBReuse
end

noncomputable section
namespace SmaleBReuse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ABC.HeightPrice
open NumberField Real Filter
open scoped nonZeroDivisors

/-- ABC's all-place obstruction works over the field itself. Scale every local
correction by the same denominator power. The extra logarithmic rate has mean
zero, and the cold price is invariant under this nonzero scalar. -/
theorem height_field {K X : Type} [Field K] [NumberField K] [Finite X]
    {H : ColdPrice K} (ho : Price.Height.ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} (hn : T ≠ 0)
    {a : Place K → ℝ} {μ δ : ℝ} (ha : Gauge.HasMean a μ) (hμ : μ < 0) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v, ∃ Y,
      H.val (L.pow n) Y ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
      Bound v (tpow T n - Y) (n * a v) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ T
  let c := algebraMap (𝓞 K) K b.val
  have hc : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hint (x) : IsIntegral ℤ ((c • T) x) := by
    obtain ⟨z,hz⟩ := hb x
    change algebraMap (𝓞 K) K z = b.val • T x at hz
    rw [Algebra.smul_def] at hz
    change IsIntegral ℤ (c * T x)
    rw [← hz]
    exact z.property
  have hv : H.val L (c • T) = ↑(H.real L T) := by
    rw [H.val_smul,trivAV_eq_one hc,logBot_one,zero_add,H.val_eq_real L hn]
  have hr : Gauge.HasMean (fun v : Place K => log (v.abv c) + a v) μ := by
    have hm := (Gauge.hasMean_log (P := Place K) c).add ha
    rw [zero_add] at hm
    exact hm
  filter_upwards [height ho hs hL hint hv hr hμ hδ] with n h
  intro bad
  apply h
  intro v
  obtain ⟨Y,hy,hbound⟩ := bad v
  refine ⟨c^n • Y, ?_, ?_⟩
  · rw [H.val_smul,trivAV_eq_one (pow_ne_zero n hc),logBot_one,zero_add,← mul_sub]
    exact hy
  · have eq : tpow (c • T) n = c^n • tpow T n := by
      funext x
      simp [Finset.prod_mul_distrib]
    rw [eq,← smul_sub,mul_add]
    apply hbound.smul
    rw [map_pow, Real.exp_nat_mul, Real.exp_log (v.abv.pos hc)]

end SmaleBReuse
end
