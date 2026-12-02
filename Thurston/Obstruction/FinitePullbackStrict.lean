module

public import Thurston.Teichmuller.BoundedOrbit
public import Thurston.Obstruction.AdmissibleSpherePoles
public import Thurston.Obstruction.ProportionalPullbackPole

@[expose] public section

/-! # Four marked points imply strict decrease for a suitable finite pullback -/

open Set Filter Function Topology LiZhongQC SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

open MarkedStructure LZBridge

private theorem pullbackQD_toLZ_at_self (hg : HasGenus S 0) (m : MarkedStructure S)
    (Q : m.carrier → ℂ → ℂ) (x : (m.toLZ A hg).X.carrier) :
    pullbackQD (m.toLZ A hg).X.structure' Q x (chartAt ℂ x x) =
      Q (m.toLZVal A hg x) (chartAt ℂ (m.toLZVal A hg x) (m.toLZVal A hg x)) := by
  change ↥(puncturedOpens (m.markImage A)) at x
  let z := chartAt ℂ x x
  have hz : z ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
  have hder : deriv (fun w => chartAt ℂ (x : m.carrier)
      (((chartAt ℂ x).symm w : puncturedOpens (m.markImage A)) : m.carrier)) z = 1 := by
    have he : (fun w => chartAt ℂ (x : m.carrier)
        (((chartAt ℂ x).symm w : puncturedOpens (m.markImage A)) : m.carrier)) =ᶠ[𝓝 z] id := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz] with w hw
      rw [← chart_subtype_apply, (chartAt ℂ x).right_inv hw, id_eq]
    simpa using he.deriv_eq
  unfold pullbackQD
  change (chartAt ℂ x).target.indicator _ z = _
  rw [indicator_of_mem hz]
  let y : puncturedOpens (m.markImage A) := (chartAt ℂ x).symm z
  have hy : y = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  change Q (y : m.carrier) (chartAt ℂ (y : m.carrier) (y : m.carrier)) *
    deriv (fun w => chartAt ℂ (y : m.carrier)
      (((chartAt ℂ x).symm w : puncturedOpens (m.markImage A)) : m.carrier)) z ^ 2 =
      Q (x : m.carrier) (chartAt ℂ (x : m.carrier) (x : m.carrier))
  rw [hy, hder, one_pow, mul_one]

/-- For a total map of a marked sphere, a finite inverse image of the
marking and an unmarked unramified preimage over at least one point of
each four-point subset of the marking imply strict decrease. -/
theorem TeichM.strictlyDecreasesDist_pullback_of_four_mark_preimages
    (hg : HasGenus S 0) (hex : ¬ IsExceptionalType 0 A.card 0)
    (h : PullbackHyp (A : Set S) f) (hfull : (f.source : Set S) = univ)
    (hfin : (f.totalize ⁻¹' (A : Set S)).Finite)
    (hfour : ∀ B : Finset S, B ⊆ A → B.card = 4 →
      ∃ a ∈ B, ∃ x : S, x ∉ A ∧ f.totalize x = a ∧
        ∃ N ∈ 𝓝 x, InjOn f.totalize N) :
    StrictlyDecreasesDist (pullbackM hg hex h) := by
  classical
  let V₀ := regDomain f (A : Set S)
  have hV₀ : IsOpen V₀ := isOpen_regDomain h.continuous A.finite_toSet.isClosed
  have hV₀eq : V₀ = (↑hfin.toFinset : Set S)ᶜ := by
    change (f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)ᶜ = _
    rw [hfull, univ_inter, preimage_compl, hfin.coe_toFinset]
  have hV₀con : IsConnected V₀ := by
    rw [hV₀eq, isConnected_iff_connectedSpace]
    exact LZBridge.connectedSpace_puncturedOpens hfin.toFinset
  intro X Y hXY
  induction X using Quotient.inductionOn with
  | h m₁ =>
  induction Y using Quotient.inductionOn with
  | h m₂ =>
  obtain ⟨K₀, hK₀, hfqc⟩ := h.qc
  have hd : 0 < MarkedStructure.teichDist (A : Set S) m₁ m₂ := by
    refine lt_of_le_of_ne (MarkedStructure.teichDist_nonneg m₁ m₂) fun h0 => hXY ?_
    exact Teich.eq_of_dist_eq_zero hg hex h0.symm
  refine teichDist_lt_of_isMarkedPullback_of_no_proportional_differentials hg hex f
    h.continuous h.singularValues h.forward h.isOpenMap hK₀ hfqc h.isolated h.descent
    hV₀ hV₀con.isPreconnected Subset.rfl hV₀con.nonempty (h.isMarkedPullback_pb m₁)
    (h.isMarkedPullback_pb m₂) ?_ hd
  intro D G V hpb hVeq hGval hVo _ _ q r hqA _ hqNe hr _ c hc hrc
  obtain ⟨Q, hQ, hQeq, hQfour⟩ := exists_extension_with_four_simple_poles _ hqA hqNe
  let P : Finset m₁.carrier := (m₁.markImage A).filter fun y =>
    meromorphicOrderAt (Q y) (chartAt ℂ y y) = ((-1 : ℤ) : WithTop ℤ)
  have hP : 4 ≤ P.card := hQfour
  obtain ⟨T, hTP, hT⟩ := Finset.exists_subset_card_eq hP
  let B := T.image m₁.marking.symm
  have hBA : B ⊆ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    have hyP : y ∈ P := hTP hy
    have hymn : y ∈ m₁.markImage A := (Finset.mem_filter.1 hyP).1
    apply (m₁.mem_markImage A _).1
    rw [m₁.marking.apply_symm_apply]
    exact hymn
  have hB : B.card = 4 := (Finset.card_image_of_injective _ m₁.marking.symm.injective).trans hT
  obtain ⟨a, haB, x, hx, hxa, N, hN, hNI⟩ := hfour B hBA hB
  have haP : m₁.marking a ∈ P := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 haB
    rw [m₁.marking.apply_symm_apply]
    exact hTP hy
  let F := pbMap f m₁ D
  have hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
    have he : D.marking '' (f.source : Set S) = univ := by
      rw [hfull, Set.image_univ_of_surjective D.marking.surjective]
    have h' := hpb.1
    rw [he, mdifferentiableOn_univ] at h'
    exact h'
  have hxD : D.marking x ∈ puncturedOpens (D.markImage A) :=
    (mem_puncturedOpens_iff _ _).2 (fun hh => hx ((D.mem_markImage A _).1 hh))
  let p : (D.toLZ A hg).X.carrier := ⟨D.marking x, hxD⟩
  have hp : D.marking.symm (D.toLZVal A hg p) = x := D.marking.symm_apply_apply x
  have hFa : F (D.toLZVal A hg p) = m₁.marking a := by
    change m₁.marking (f.totalize (D.marking.symm (D.toLZVal A hg p))) = _
    rw [hp, hxa]
  have hFInj : ∃ W ∈ 𝓝 (D.toLZVal A hg p), InjOn F W := by
    refine ⟨D.marking.symm ⁻¹' N, D.marking.symm.continuous.continuousAt.preimage_mem_nhds
      (by rwa [hp]), ?_⟩
    intro y hy z hz hyz
    exact D.marking.symm.injective (hNI hy hz (m₁.marking.injective hyz))
  have hxnear := h.isolated x (by rw [hfull]; exact mem_univ x) (hxa ▸ hBA haB)
  have hpnear : ∀ᶠ y in 𝓝[≠] p, y ∈ V := by
    let v : (D.toLZ A hg).X.carrier → S := D.marking.symm ∘ D.toLZVal A hg
    have hv : Continuous v := D.marking.symm.continuous.comp continuous_subtype_val
    have hvi : Injective v := D.marking.symm.injective.comp Subtype.val_injective
    have hvt : Tendsto v (𝓝[≠] p) (𝓝[≠] x) := by
      have ht : Tendsto v (𝓝[≠] p) (𝓝 x) := by
        have h₀ := (hv.continuousAt (x := p)).tendsto
        change Tendsto v (𝓝 p) (𝓝 (v p)) at h₀
        have hvp : v p = x := hp
        rw [hvp] at h₀
        exact h₀.mono_left nhdsWithin_le_nhds
      refine tendsto_inf.2 ⟨ht, tendsto_principal.2 ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy hxy
      apply hy
      exact hvi (hxy.trans hp.symm)
    exact (hvt.eventually hxnear).mono fun y hy => (hVeq y).2 hy
  have hPole : meromorphicOrderAt (Q (F (D.toLZVal A hg p)))
      (chartAt ℂ (F (D.toLZVal A hg p)) (F (D.toLZVal A hg p))) = ((-1 : ℤ) : WithTop ℤ) := by
    rw [hFa]
    exact (Finset.mem_filter.1 haP).2
  have hcoeff (y : (m₁.toLZ A hg).X.carrier) :
      q y (chartAt ℂ y y) = Q (m₁.toLZVal A hg y)
        (chartAt ℂ (m₁.toLZVal A hg y) (m₁.toLZVal A hg y)) := by
    rw [← hQeq]
    exact pullbackQD_toLZ_at_self hg m₁ Q y
  have hself (y : (D.toLZ A hg).X.carrier) (hy : y ∈ V) :
      chartAt ℂ y y ∈ pbDom G V y :=
    chart_mem_pbDom (mem_chart_source ℂ y) hy (mem_chart_source ℂ (G y))
  exact false_of_proportional_near_unramified_pole (OX := puncturedOpens (m₁.markImage A))
    (OY := puncturedOpens (D.markImage A)) (p := p) hF hFInj hVo hGval hpnear hQ.1 hPole
    hcoeff hr (by exact_mod_cast hc.ne') (fun y hy => hrc y hy _ (hself y hy))

end Thurston
