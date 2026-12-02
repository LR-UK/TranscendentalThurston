module

public import Thurston.Topology.SinglePoleMeromorphic
public import Thurston.Topology.SurfaceInvarianceOfDomain
public import TauCeti.Topology.ClusterSet
public import TauCeti.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Separation.Connected

@[expose] public section

/-! # Removability of an embedded analytic end in a compact surface -/

open Set Function Filter Metric Topology Jacobians TauCeti
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

/-- An injective holomorphic map of a punctured disc into a compact
Riemann surface has a limit at its puncture. A tail omits an open
piece of the image. Read the tail through a meromorphic function
with its only pole in that piece, then use the connected cluster set. -/
theorem exists_limit_of_injective_punctured_disc
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {F : ℂ → X}
    (hF : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F z)
    (hInj : InjOn F (ball (0 : ℂ) 1 \ {0})) :
    ∃ p : X, Tendsto F (𝓝[≠] (0 : ℂ)) (𝓝 p) := by
  let U := ball (0 : ℂ) 1 \ {0}
  let r : ℝ := 1 / 4
  have hr : 0 < r := by norm_num [r]
  let V := ball (0 : ℂ) r \ {0}
  let W := U \ closedBall (0 : ℂ) r
  have hVU : V ⊆ U := fun _ hz => ⟨ball_subset_ball (by norm_num [r]) hz.1, hz.2⟩
  have hWO : IsOpen W := (isOpen_ball.sdiff isClosed_singleton).sdiff isClosed_closedBall
  let z₀ : ℂ := ((1 / 2 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ W := by
    simp only [W, U, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      mem_singleton_iff, z₀, Complex.norm_real, r]
    constructor
    · exact ⟨by norm_num, by norm_num⟩
    · norm_num
  let P := F z₀
  let K := (F '' W)ᶜ
  have hK : IsCompact K := by
    refine (isOpen_image_of_continuousOn_injOn_surface hWO ?_ (hInj.mono sdiff_subset)).isClosed_compl.isCompact
    exact fun z hz => (hF z hz.1).continuousAt.continuousWithinAt
  have hFK : MapsTo F V K := by
    intro z hz h
    obtain ⟨w, hw, he⟩ := h
    have hEq := hInj hw.1 (hVU hz) he
    exact hw.2 (hEq.symm ▸ ball_subset_closedBall hz.1)
  have hKP : ∀ x ∈ K, x ≠ P := by
    intro x hx he
    exact hx (he.symm ▸ mem_image_of_mem F hz₀)
  obtain ⟨f, hfP, hf⟩ := exists_meromorphic_with_only_pole P
  let s : ℂ → ℂ := f.holoRepr ∘ F
  have hHol (x : X) (hx : x ≠ P) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f.holoRepr x := by
    have ha := f.analyticAt_holoRepr_chartPullback_of_orderNonneg (hf x hx)
    refine (mdifferentiableWithinAt_univ ..).mp ?_
    apply DifferentiableWithinAt.mdifferentiableWithinAt_of_comp_extChartAt_symm
    simpa only [mfld_simps, preimage_univ, inter_univ] using ha.differentiableWithinAt
  have hC (x : X) (hx : x ∈ K) : ContinuousAt f.holoRepr x :=
    (hHol x (hKP x hx)).continuousAt
  have hNear : 𝓝[V] (0 : ℂ) = 𝓝[≠] (0 : ℂ) := by
    rw [show V = ball (0 : ℂ) r ∩ {0}ᶜ from rfl, nhdsWithin_inter_of_mem]
    exact nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  have hDs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ s z := by
    rw [← hNear]
    exact Filter.mem_of_superset self_mem_nhdsWithin fun z hz =>
      mdifferentiableAt_iff_differentiableAt.1 ((hHol _ (hKP _ (hFK hz))).comp z (hF z (hVU hz)))
  have hB : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun z => ‖s z - s 0‖ := by
    have hNorm : ContinuousOn (fun x => ‖f.holoRepr x - s 0‖) K :=
      (show ContinuousOn f.holoRepr K from fun x hx => (hC x hx).continuousWithinAt).sub
        continuousOn_const |>.norm
    obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hNorm).bddAbove
    refine ⟨M, eventually_map.2 ?_⟩
    rw [← hNear]
    exact Filter.mem_of_superset self_mem_nhdsWithin fun z hz => hM (mem_image_of_mem _ (hFK hz))
  let L := limUnder (𝓝[≠] (0 : ℂ)) s
  have hs : Tendsto s (𝓝[V] (0 : ℂ)) (𝓝 L) :=
    hNear.symm ▸ Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hDs hB
  let G := f.toRiemannSphere
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G :=
    f.contMDiff_toRiemannSphere.mdifferentiable (by simp)
  have hNon := f.toRiemannSphere_not_isConstant_of_exists_pole ⟨P, hfP⟩
  have hVal : ∃ x y, G x ≠ G y := by
    by_contra! he
    exact hNon ⟨G P, fun x => he x P⟩
  let g := TauCeti.RiemannSurface.FiniteHolomorphicMap.ofMDifferentiable hG hVal
  have hge : (g : X → RiemannSphere) = G :=
    TauCeti.RiemannSurface.FiniteHolomorphicMap.coe_ofMDifferentiable hG hVal
  have hLim : Tendsto (G ∘ F) (𝓝[V] (0 : ℂ)) (𝓝 (L : RiemannSphere)) := by
    have ht := OnePoint.continuous_coe.continuousAt.tendsto.comp hs
    refine ht.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    exact (f.toRiemannSphere_of_nonneg (hf _ (hKP _ (hFK hz)))).symm
  have hCl : clusterSetOn F V (0 : ℂ) ⊆ g ⁻¹' {(L : RiemannSphere)} := by
    intro x hx
    have hc : MapClusterPt (G x) (𝓝[V] (0 : ℂ)) (G ∘ F) :=
      (mem_clusterSetOn_iff.1 hx).continuousAt_comp (hG x).continuousAt
    have he : G x = (L : RiemannSphere) := by
      have : (𝓝 (G x) ⊓ Filter.map (G ∘ F) (𝓝[V] (0 : ℂ))).NeBot := hc.clusterPt
      exact tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left)
        (tendsto_id.mono_left (inf_le_right.trans hLim))
    simpa only [mem_preimage, mem_singleton_iff, hge] using he
  have hApproach : IsPreconnectedApproachAt V (0 : ℂ) := by
    apply isPreconnectedApproachAt_of_isPreconnected_inter_ball hr
    intro δ hδ hδr
    have he : V ∩ ball (0 : ℂ) δ = ball 0 δ \ {0} := by
      ext w
      exact ⟨fun hw => ⟨hw.2, hw.1.2⟩,
        fun hw => ⟨⟨ball_subset_ball hδr hw.1, hw.2⟩, hw.1⟩⟩
    rw [he]
    exact (TauCeti.isPathConnected_ball_sdiff_singleton (by simp [Complex.rank_real_complex])
      (0 : ℂ) hδ).isConnected.isPreconnected
  have hCPre := isPreconnected_clusterSetOn hK hFK
    (fun z hz => (hF z (hVU hz)).continuousAt.continuousWithinAt) hApproach
  have hSub : (clusterSetOn F V (0 : ℂ)).Subsingleton := by
    by_contra! hn
    exact (hCPre.infinite_of_nontrivial hn) ((g.finite_fiber _).subset hCl)
  have hc : (0 : ℂ) ∈ closure V := by
    rw [mem_closure_iff_nhdsWithin_neBot, hNear]
    infer_instance
  rw [← hNear]
  exact exists_tendsto_of_clusterSetOn_subsingleton hK hFK hc hSub

end Thurston