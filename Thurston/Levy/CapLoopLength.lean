module

public import Thurston.Levy.CapEntryFrontier
public import Thurston.Levy.CapExitLength
public import Thurston.Levy.CapIntersectionExit
public import Thurston.Levy.CapBandChart
public import TauCeti.Topology.Circle.Loop

@[expose] public section

/-! # Positive intersection with a regular cap forces positive flat length -/

open Set Function Filter Metric Topology LiZhongQC TauCeti
open scoped Manifold ContDiff ENNReal NNReal unitInterval

noncomputable section

namespace Thurston

/-- A path that meets the central circle and also leaves the collar
has the same positive length cost if the outside point is earlier
in the parametrisation. -/
theorem ofReal_min_radial_gap_le_phiLengthPath_of_centre_and_exterior
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ} {a b : X} (γ : Path a b)
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2) {s t r mid R δ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {V : Set X} (hV : IsOpen V) (hsV : γ.extend s ∈ V) (htV : γ.extend t ∉ V)
    (hVchart : closure V ⊆ e.source)
    (hδ : 0 ≤ δ) (hρ : ∀ y ∈ closure V, δ ≤ Real.sqrt ‖p (e y)‖)
    (hmid : ‖e (γ.extend s)‖ = mid) (hrm : r ≤ mid) (hmR : mid ≤ R)
    (hfront : ∀ y ∈ frontier V, ‖e y‖ = r ∨ ‖e y‖ = R)
    (hK : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ w ∈ Icc u v, γ.extend w ∈ closure V) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun w => e (γ.extend w)) (Icc u v)) :
    ENNReal.ofReal (δ * min (mid - r) (R - mid)) ≤ phiLengthPath q γ := by
  by_cases hst : s ≤ t
  · exact ofReal_min_radial_gap_le_phiLengthPath_of_exit_in_chart γ e he p hcov hs.1 hst ht.2 hV hsV htV
      hVchart hδ hρ hmid hrm hmR hfront (fun u hu h => hK s u hs.1 hu.1 (hu.2.trans ht.2) h)
  · obtain ⟨u, htu, hus, huV, hafter⟩ :=
      exists_last_entry_frontier γ.continuous_extend hV (le_of_not_ge hst) htV hsV
    have hseg : ∀ v ∈ Icc u s, γ.extend v ∈ closure V := by
      intro v hv
      rcases hv.1.eq_or_lt with hvu | hvu
      · exact hvu ▸ frontier_subset_closure huV
      · exact subset_closure (hafter ⟨hvu, hv.2⟩)
    obtain ⟨K, hKu⟩ := hK u s (ht.1.trans htu) hus.le hs.2 hseg
    have hgap := ofReal_abs_radial_gap_le_phiLengthPath_in_chart γ e he p hcov (ht.1.trans htu) hus.le hs.2 hδ
      (fun v hv => hVchart (hseg v hv)) (fun v hv => hρ _ (hseg v hv)) rfl hmid hKu
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hδ)).trans hgap
    rcases hfront _ huV with hlow | hhigh
    · rw [hlow, abs_of_nonneg (sub_nonneg.2 hrm)]
      exact min_le_left _ _
    · rw [hhigh, abs_of_nonpos (sub_nonpos.2 hmR)]
      linarith [min_le_right (mid - r) (R - mid)]

/-- Every locally Lipschitz representative of a class with positive
intersection with the middle circle of a regular cap annulus has
a fixed positive flat crossing length. -/
theorem ofReal_radial_gap_le_phiLength_of_intersecting_cap
    {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {q : X → ℂ → ℂ}
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (p : ℂ → ℂ)
    (hcov : ∀ y z, z ∈ e.target → e.symm z ∈ (chartAt ℂ y).source →
      p z = q y (chartAt ℂ y (e.symm z)) * deriv (chartAt ℂ y ∘ e.symm) z ^ 2)
    (α β : C(Circle, X)) {r mid R δ : ℝ} (hr : 0 ≤ r) (hrm : r < mid) (hmR : mid < R)
    (hK : closedBall (0 : ℂ) R \ ball 0 r ⊆ e.target)
    (hα : range α = e.symm '' sphere 0 mid) (hδ : 0 ≤ δ)
    (hρ : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, δ ≤ Real.sqrt ‖p z‖)
    (hβ : loopInt β α ≠ 0)
    (hLip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ w ∈ Icc u v, β.toBasedLoop.extend w ∈
        closure (e.symm '' (ball (0 : ℂ) R \ closedBall 0 r))) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun w => e (β.toBasedLoop.extend w)) (Icc u v)) :
    ENNReal.ofReal (δ * min (mid - r) (R - mid)) ≤ phiLengthPath q β.toBasedLoop := by
  let K := closedBall (0 : ℂ) R \ ball 0 r
  let V := e.symm '' (ball (0 : ℂ) R \ closedBall 0 r)
  have hVsub : ball (0 : ℂ) R \ closedBall 0 r ⊆ K := fun _ ⟨hR, hr⟩ =>
    ⟨ball_subset_closedBall hR, fun h => hr (ball_subset_closedBall h)⟩
  have hsrc : ball (0 : ℂ) R \ closedBall 0 r ⊆ e.symm.source := hVsub.trans hK
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    exists_core_hit_and_annulus_exit_of_ne_zero_intersection e.symm hr hrm hmR hsrc α β hα hβ
  obtain ⟨s, hs⟩ := unitToCircle_surjective a
  obtain ⟨t, ht⟩ := unitToCircle_surjective b
  let γ := β.toBasedLoop
  have hsa : γ.extend s = β a := by rw [Path.extend_extends', ContinuousMap.toBasedLoop_apply, hs]
  have htb : γ.extend t = β b := by rw [Path.extend_extends', ContinuousMap.toBasedLoop_apply, ht]
  obtain ⟨z, hz, hza⟩ := hα ▸ ha
  have hzV : z ∈ ball (0 : ℂ) R \ closedBall 0 r :=
    ⟨sphere_subset_ball hmR hz, fun h => hrm.not_ge
      ((mem_sphere_zero_iff_norm.1 hz) ▸ mem_closedBall_zero_iff.1 h)⟩
  have hsV : γ.extend s ∈ V := hsa.symm ▸ hza ▸ mem_image_of_mem _ hzV
  have hmid : ‖e (γ.extend s)‖ = mid := by
    rw [hsa, ← hza, e.right_inv (hK (hVsub hzV))]
    exact mem_sphere_zero_iff_norm.1 hz
  obtain ⟨hVo, hComp, hVchart, hFront⟩ := cap_band_geometry_in_chart e hK
  have hρ' (y : X) (hy : y ∈ closure V) : δ ≤ Real.sqrt ‖p (e y)‖ := by
    obtain ⟨w, hw, rfl⟩ := hComp hy
    rw [e.right_inv (hK hw)]
    exact hρ _ hw
  exact ofReal_min_radial_gap_le_phiLengthPath_of_centre_and_exterior γ e he p hcov s.2 t.2
    hVo hsV (htb.symm ▸ hb) hVchart hδ hρ' hmid hrm.le hmR.le hFront hLip

/-- A loop is regular on a cap collar if every segment contained in the
closed collar has a Lipschitz coordinate expression. -/
def IsRegularOnCapCollar {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X ℂ) (r R : ℝ) (β : C(Circle, X)) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
    (∀ w ∈ Icc u v, β.toBasedLoop.extend w ∈
      closure (e.symm '' (ball (0 : ℂ) R \ closedBall 0 r))) →
    ∃ K : ℝ≥0, LipschitzOnWith K (fun w => e (β.toBasedLoop.extend w)) (Icc u v)

/-- A nonvanishing limiting coefficient gives a uniform positive
flat length bound for every regular loop intersecting the cap class. -/
theorem eventually_uniform_length_bound_of_cap_intersection
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {q : ∀ n, X n → ℂ → ℂ} (e : ∀ n, OpenPartialHomeomorph (X n) ℂ)
    (he : ∀ n, e n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (X n))
    (p : ℕ → ℂ → ℂ)
    (hcov : ∀ n y z, z ∈ (e n).target → (e n).symm z ∈ (chartAt ℂ y).source →
      p n z = q n y (chartAt ℂ y ((e n).symm z)) * deriv (chartAt ℂ y ∘ (e n).symm) z ^ 2)
    (α : ∀ n, C(Circle, X n)) {r mid R : ℝ} (hr : 0 ≤ r) (hrm : r < mid) (hmR : mid < R)
    {U : Set ℂ} (hU : IsOpen U)
    (hKU : closedBall (0 : ℂ) R \ ball 0 r ⊆ U)
    (hK : ∀ n, closedBall (0 : ℂ) R \ ball 0 r ⊆ (e n).target)
    (hα : ∀ n, range (α n) = (e n).symm '' sphere 0 mid)
    {a : ℂ → ℂ} (ha : ContinuousOn a U)
    (hane : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, a z ≠ 0)
    (hqLim : TendstoLocallyUniformlyOn p a atTop U)
    : ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop, ∀ β : C(Circle, X n),
      IsRegularOnCapCollar (e n) r R β → loopInt β (α n) ≠ 0 →
      δ ≤ phiLengthPath (q n) β.toBasedLoop := by
  have hC : IsCompact (closedBall (0 : ℂ) R \ ball 0 r) :=
    (isCompact_closedBall 0 R).diff isOpen_ball
  have hne : (closedBall (0 : ℂ) R \ ball 0 r).Nonempty := by
    refine ⟨(mid : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr.trans hrm.le)]
      exact hmR.le
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr.trans hrm.le)]
      exact hrm.not_gt
  obtain ⟨δ, hδ, hF⟩ := eventually_sqrt_norm_ge_on_compact_of_locallyUniform hU hC hKU hne
    ha hane hqLim
  have hgap : 0 < ENNReal.ofReal (δ * min (mid - r) (R - mid)) :=
    ENNReal.ofReal_pos.2 (mul_pos hδ (lt_min (sub_pos.2 hrm) (sub_pos.2 hmR)))
  refine ⟨_, hgap, hF.mono fun n hn β hLip h => ?_⟩
  exact ofReal_radial_gap_le_phiLength_of_intersecting_cap
    (e n) (he n) (p n) (hcov n) (α n) β hr hrm hmR (hK n) (hα n) hδ.le hn h hLip

/-- When the limiting coefficient is nonzero on the cap collar, loops
whose flat lengths tend to zero eventually have zero geometric intersection
with the cap. The surfaces and their holomorphic cap charts may vary. -/
theorem eventually_loopInt_eq_zero_of_locallyUniform_cap
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {q : ∀ n, X n → ℂ → ℂ} (e : ∀ n, OpenPartialHomeomorph (X n) ℂ)
    (he : ∀ n, e n ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (X n))
    (p : ℕ → ℂ → ℂ)
    (hcov : ∀ n y z, z ∈ (e n).target → (e n).symm z ∈ (chartAt ℂ y).source →
      p n z = q n y (chartAt ℂ y ((e n).symm z)) * deriv (chartAt ℂ y ∘ (e n).symm) z ^ 2)
    (α β : ∀ n, C(Circle, X n)) {r mid R : ℝ} (hr : 0 ≤ r) (hrm : r < mid) (hmR : mid < R)
    {U : Set ℂ} (hU : IsOpen U)
    (hKU : closedBall (0 : ℂ) R \ ball 0 r ⊆ U)
    (hK : ∀ n, closedBall (0 : ℂ) R \ ball 0 r ⊆ (e n).target)
    (hα : ∀ n, range (α n) = (e n).symm '' sphere 0 mid)
    {a : ℂ → ℂ} (ha : ContinuousOn a U)
    (hane : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, a z ≠ 0)
    (hqLim : TendstoLocallyUniformlyOn p a atTop U)
    (hLip : ∀ n (u v : ℝ), 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ w ∈ Icc u v, (β n).toBasedLoop.extend w ∈
        closure ((e n).symm '' (ball (0 : ℂ) R \ closedBall 0 r))) →
      ∃ K : ℝ≥0, LipschitzOnWith K (fun w => e n ((β n).toBasedLoop.extend w))
        (Icc u v))
    (hshort : Tendsto (fun n => phiLengthPath (q n) (β n).toBasedLoop) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, loopInt (β n) (α n) = 0 := by
  obtain ⟨δ, hδ, hbound⟩ := eventually_uniform_length_bound_of_cap_intersection
    e he p hcov α hr hrm hmR hU hKU hK hα ha hane hqLim
  filter_upwards [hbound, (tendsto_order.1 hshort).2 _ hδ] with n hn hlt
  by_contra h
  exact hlt.not_ge (hn _ (hLip n) h)

end Thurston
