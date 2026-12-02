module

public import Thurston.Cylinder.BoundedLift

@[expose] public section

/-! # Bi-infinite trajectories run through trajectory segments they meet

Input for the concrete trajectory costs of case (e): a point `F (x + y I)` of a natural rectangle
lies on a bi-infinite trajectory `c`; then `c` also passes through the transversal point `F (y I)`
(the horizontal segment `s ↦ F (s + y I)` is a trajectory, hence a leaf path, and `leaf_lift_Icc`
lifts it through `c`).

* `isLeafPath_projIcc`: local leaf data at each point of `[a, b]` give a clamped leaf path.
* `traj_leafAt`: a trajectory near `s` is locally on one plaque of a convex flow box.
* `exists_time_of_traj_segment`, `exists_time_of_traj_segment'`.
* `isLeafPath_of_im_const`: the input `hleaf` of case (e) from constancy of `Im Z` in flow boxes.
-/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace ℂ S₀]

/-- Leaf data at each point of `[a, b]` give a leaf path after clamping. -/
theorem isLeafPath_projIcc {q : S₀ → ℂ → ℂ} {η : ℝ → S₀} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, ∃ (B : Set S₀) (Z : S₀ → ℂ), s26v_IsFlowBox q B Z ∧ Convex ℝ (Z '' B) ∧
      ∀ᶠ s' in 𝓝 s, η s' ∈ B ∧ (Z (η s')).im = (Z (η s)).im) :
    IsLeafPath q (fun s => η (projIcc a b hab s)) := fun s => by
  obtain ⟨B, Z, hB, hc, hev⟩ := h _ (projIcc a b hab s).2
  refine ⟨B, Z, hB, hc, ?_⟩
  have ht : Tendsto (fun s' => (projIcc a b hab s' : ℝ)) (𝓝 s) (𝓝 (projIcc a b hab s : ℝ)) :=
    (continuous_subtype_val.comp continuous_projIcc).tendsto s
  exact ht.eventually hev

/-- **A trajectory is locally on one plaque** of a convex flow box. -/
theorem traj_leafAt [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {ℓ : ℝ → S₀} {s : ℝ} (hℓ : ∀ᶠ s' in 𝓝 s, s26v_IsTrajAt q ℓ s') :
    ∃ (B : Set S₀) (Z : S₀ → ℂ), s26v_IsFlowBox q B Z ∧ Convex ℝ (Z '' B) ∧
      ∀ᶠ s' in 𝓝 s, ℓ s' ∈ B ∧ (Z (ℓ s')).im = (Z (ℓ s)).im := by
  have hs := hℓ.self_of_nhds
  have hp : q (ℓ s) (chartAt ℂ (ℓ s) (ℓ s)) ≠ 0 := by
    obtain ⟨-, v, -, hqv⟩ := hs
    intro h
    rw [h, zero_mul] at hqv
    exact zero_ne_one hqv
  obtain ⟨B, Z, r, hpB, -, -, hB, himg⟩ := exists_ball_flowBox hq hp univ_mem
  refine ⟨B, Z, hB, himg ▸ convex_ball _ _, ?_⟩
  have hB' : ∀ᶠ s' in 𝓝 s, ℓ s' ∈ B := hs.1.preimage_mem_nhds (hB.1.mem_nhds hpB)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hB'.and hℓ)
  have hd : ∀ x ∈ Metric.ball s ε, HasDerivAt (fun u => (Z (ℓ u)).im) 0 x := by
    intro x hx
    rcases s26v_flowBox_deriv hB (hball x hx).2 (hball x hx).1 with h | h
    · have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
      simp only [Complex.imCLM_apply, Complex.one_im, Complex.neg_im, neg_zero] at h'
      exact h'
    · have h' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
      simp only [Complex.imCLM_apply, Complex.one_im, Complex.neg_im, neg_zero] at h'
      exact h'
  filter_upwards [Metric.ball_mem_nhds s hε] with s' hs'
  refine ⟨(hball s' hs').1, ?_⟩
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s ε).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hs' (Metric.mem_ball_self hε)

/-- **A bi-infinite trajectory through one end of a trajectory segment reaches the other end.** -/
theorem exists_time_of_traj_segment [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {c : ℝ → S₀} (hc : ∀ t, s26v_IsTrajAt q c t) {ℓ : ℝ → S₀}
    {a b : ℝ} (hab : a ≤ b) (hℓ : ∀ s ∈ Icc a b, ∀ᶠ s' in 𝓝 s, s26v_IsTrajAt q ℓ s')
    {t₀ : ℝ} (h0 : c t₀ = ℓ a) : ∃ τ, c τ = ℓ b := by
  have hcont : ContinuousOn ℓ (Icc a b) := fun s hs =>
    (hℓ s hs).self_of_nhds.1.continuousWithinAt
  obtain ⟨θ, -, -, hθ⟩ := leaf_lift_Icc hq hab hcont
    (isLeafPath_projIcc hab fun s hs => traj_leafAt hq (hℓ s hs)) hc h0
  exact ⟨θ b, hθ b (right_mem_Icc.2 hab)⟩

/-- Unordered form of `exists_time_of_traj_segment`. -/
theorem exists_time_of_traj_segment' [T2Space S₀] [IsManifold 𝓘(ℂ) ω S₀] {q : S₀ → ℂ → ℂ}
    (hq : IsHolQuadDiff q) {c : ℝ → S₀} (hc : ∀ t, s26v_IsTrajAt q c t) {ℓ : ℝ → S₀}
    {a b : ℝ} (hℓ : ∀ s ∈ uIcc a b, ∀ᶠ s' in 𝓝 s, s26v_IsTrajAt q ℓ s')
    {t₀ : ℝ} (h0 : c t₀ = ℓ a) : ∃ τ, c τ = ℓ b := by
  rcases le_total a b with hab | hba
  · exact exists_time_of_traj_segment hq hc hab (fun s hs => hℓ s (Icc_subset_uIcc hs)) h0
  · have hℓ' : ∀ s ∈ Icc (-a) (-b), ∀ᶠ s' in 𝓝 s, s26v_IsTrajAt q (fun u => ℓ (-u)) s' := by
      intro s hs
      have hm : -s ∈ uIcc a b := Icc_subset_uIcc' ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := (continuous_neg.tendsto s).eventually (hℓ (-s) hm)
      filter_upwards [this] with s' hs'
      exact s26v_trajAt_neg hs'
    obtain ⟨τ, hτ⟩ := exists_time_of_traj_segment hq hc (ℓ := fun u => ℓ (-u))
      (neg_le_neg hba) hℓ' (by show c t₀ = ℓ (- -a); rw [neg_neg]; exact h0)
    exact ⟨τ, by rw [hτ, neg_neg]⟩


/-- **Leaf paths from local constancy of `Im Z`** (input `hleaf` of case (e)): if `γ` maps `[s, r]`
into an open set `Vc` over the nonzero locus of `q`, `G` is continuous on `Vc`, and near every point
of the arc `Im Z ∘ G ∘ γ` is constant on every subinterval of `[s, r]` mapped into a neighbourhood
`O` and a flow box `(B, Z)` (as given by `im_eq_of_tendsto` for the limit circle, with transverse
bounds that hold on compact pieces), then `G ∘ γ` clamped to `[s, r]` is a leaf path. -/
theorem isLeafPath_of_im_const {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {Vc : Set Y} (hVco : IsOpen Vc) (hGc : ContinuousOn G Vc)
    (hreg : ∀ y ∈ Vc, q (G y) (chartAt ℂ (G y) (G y)) ≠ 0) {γ : ℝ → Y} (hγ : Continuous γ)
    {s r : ℝ} (hsr : s ≤ r) (hsub : ∀ v ∈ Icc s r, γ v ∈ Vc)
    (him : ∀ v₀ ∈ Icc s r, ∃ O : Set Y, IsOpen O ∧ γ v₀ ∈ O ∧
      ∀ (B : Set X) (Z : X → ℂ), s26v_IsFlowBox q B Z → ∀ a b, s ≤ a → a ≤ b → b ≤ r →
        (∀ v ∈ Icc a b, γ v ∈ O ∧ G (γ v) ∈ B) → (Z (G (γ b))).im = (Z (G (γ a))).im) :
    IsLeafPath q (fun v => (G ∘ γ) (projIcc s r hsr v)) := by
  intro v
  set p : ℝ := (projIcc s r hsr v : ℝ) with hpdef
  have hp : p ∈ Icc s r := (projIcc s r hsr v).2
  obtain ⟨O, hOo, hpO, himO⟩ := him p hp
  obtain ⟨B, Z, ρ, hxB, -, -, hB, himg⟩ := exists_ball_flowBox hq (hreg _ (hsub p hp)) univ_mem
  refine ⟨B, Z, hB, himg ▸ convex_ball _ _, ?_⟩
  have hO : IsOpen (γ ⁻¹' ((Vc ∩ G ⁻¹' B) ∩ O)) :=
    ((hGc.isOpen_inter_preimage hVco hB.1).inter hOo).preimage hγ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p ⟨⟨hsub p hp, hxB⟩, hpO⟩
  have ht : Tendsto (fun v' => (projIcc s r hsr v' : ℝ)) (𝓝 v) (𝓝 p) :=
    (continuous_subtype_val.comp continuous_projIcc).tendsto v
  filter_upwards [ht (Metric.ball_mem_nhds p hε)] with v' hv'
  set p' : ℝ := (projIcc s r hsr v' : ℝ) with hp'def
  have hp' : p' ∈ Icc s r := (projIcc s r hsr v').2
  refine ⟨(hball hv').1.2, ?_⟩
  have hseg : ∀ w ∈ uIcc p p', γ w ∈ O ∧ G (γ w) ∈ B := fun w hw => by
    have hw' : w ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hw) (by
        have := Metric.mem_ball.1 hv'
        rwa [Real.dist_eq] at this)
    exact ⟨(hball hw').2, (hball hw').1.2⟩
  show (Z (G (γ p'))).im = (Z (G (γ p))).im
  rcases le_total p p' with h | h
  · exact himO B Z hB p p' hp.1 h hp'.2 fun w hw => hseg w (Icc_subset_uIcc hw)
  · exact (himO B Z hB p' p hp'.1 h hp.2 fun w hw => hseg w (Icc_subset_uIcc' hw)).symm

end Thurston
