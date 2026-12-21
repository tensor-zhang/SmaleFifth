import SmaleB.PriceComparison

/-! A finite set of places suffices to test the all-place height obstruction. -/

noncomputable section
namespace SmaleBReuse
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ABC.HeightPrice
open NumberField Filter

/-- Outside the test set the original tensor already has norm at most one.
Extend the rate by zero there and use zero as the low-price summand. -/
theorem height_finite {K X : Type} [Field K] [NumberField K] [Finite X]
    {H : ColdPrice K} (ho : Price.Height.ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} (hn : T ≠ 0)
    {F : Finset (Place K)} (hout : ∀ v ∉ F, Bound v T 0)
    {a : Place K → ℝ} {δ : ℝ} (ha : ∑ v ∈ F, v.weight * a v < 0) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v ∈ F, ∃ Y,
      H.val (L.pow n) Y ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
      Bound v (tpow T n - Y) (n * a v) := by
  classical
  let b := fun v => if v ∈ F then a v else 0
  have mean : Gauge.HasMean b (∑ v ∈ F, v.weight * a v) := by
    constructor
    · rw [Gauge.light_place]
      exact F.finite_toSet.subset (fun v hv => by
        by_contra h
        exact hv (ite_eq_right h))
    · rw [Gauge.mean_place, finsum_eq_sum_of_support_subset _ (s := F)]
      · exact Finset.sum_congr rfl (fun v hv => by simp only [b, ite_eq_left hv])
      · intro v hv
        by_contra h
        exact hv (by simp [b,show v ∉ F from h])
  filter_upwards [height_field ho hs hL hn mean ha hδ] with n h
  intro bad
  apply h
  intro v
  by_cases hv : v ∈ F
  · simpa only [b, ite_eq_left hv] using bad v hv
  · refine ⟨0, by rw [H.val_zero]; exact bot_le, ?_⟩
    rw [sub_zero, show b v = 0 from ite_eq_right hv]
    exact (hout v hv).pow n

/-- Version indexed by the project's sites, with the quantifiers of
`probeFailureIff`. The identification of the places and weights is explicit. -/
theorem height_sites {K X V : Type} [Field K] [NumberField K] [Finite X]
    {H : ColdPrice K} (ho : Price.Height.ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} (hn : T ≠ 0) (e : V ≃ Place K)
    {w : V → ℝ} (hw : ∀ v, (e v).weight = w v)
    {F : Finset V} (hout : ∀ v ∉ F, Bound (e v) T 0)
    {a : V → ℝ} {δ : ℝ} (ha : ∑ v ∈ F, w v * a v < 0) (hδ : 0 < δ) :
    ¬ ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ v ∈ F, ∃ Y,
      H.val (L.pow n) Y ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
      Bound (e v) (tpow T n - Y) (n * a v) := by
  have ho' : ∀ v ∉ F.map e.toEmbedding, Bound v T 0 := by
    intro v hv
    obtain ⟨u,rfl⟩ := e.surjective v
    exact hout u (fun h => hv (Finset.mem_map.mpr ⟨u,h,rfl⟩))
  have ha' : ∑ v ∈ F.map e.toEmbedding, v.weight * a (e.symm v) < 0 := by
    simpa only [Finset.sum_map, Equiv.toEmbedding_apply, e.symm_apply_apply, hw] using ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (height_finite ho hs hL hn ho' ha' hδ)
  intro bad
  obtain ⟨n,hNn,h⟩ := bad N
  apply hN n hNn.le
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  simpa only [Equiv.toEmbedding_apply, e.symm_apply_apply] using h u hu

end SmaleBReuse
end
