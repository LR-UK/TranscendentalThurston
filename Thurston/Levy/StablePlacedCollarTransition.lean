module

public import Thurston.Levy.StableChartCoversReference
public import Thurston.MS.LocalInverse

@[expose] public section

/-! # Moving transitions from a placed conformal collar -/

open Set Filter Function Metric Topology
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- Recover holomorphy of the chart transition from its exact
parametrisation and the holomorphic inverse of the target chart. -/
theorem differentiableOn_of_comp_holomorphic_chart_eq
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {U V K : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    {e f : ℂ → X} {τ : ℂ → ℂ}
    (he : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) (hei : InjOn e U)
    (hf : ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z)
    (hτ : MapsTo τ V K) (h : EqOn (e ∘ τ) f V) :
    DifferentiableOn ℂ τ V := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let eK : K → X := fun z => e z
  let T : V → K := fun z => ⟨τ z, hτ z.2⟩
  have heK : Continuous eK := continuousOn_iff_continuous_domRestrict.1
    (fun z hz => (he z (hKU hz)).continuousAt.continuousWithinAt)
  have hi : Injective eK := fun x y h => Subtype.ext (hei (hKU x.2) (hKU y.2) h)
  have hEmb := (heK.isClosedEmbedding hi).isEmbedding
  have hTc : Continuous T := hEmb.isInducing.continuous_iff.2 (by
    have hf' : ContinuousOn f V := fun z hz => (hf z hz).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.1 hf').congr fun z => (h z.2).symm)
  have hτc : ContinuousOn τ V := continuousOn_iff_continuous_domRestrict.2
    (continuous_subtype_val.comp hTc)
  intro z hz
  have ht := hKU (hτ hz)
  obtain ⟨s, hs, hse, -⟩ := MS.exists_holomorphic_localInverse
    ((show ∀ᶠ w in 𝓝 (τ z), w ∈ U from hU.mem_nhds ht).mono fun w hw => he w hw) ⟨U, hU.mem_nhds ht, hei⟩
  have hs' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (f z) := h hz ▸ hs.self_of_nhds
  have hEq : s ∘ f =ᶠ[𝓝 z] τ := by
    filter_upwards [hV.mem_nhds hz, (hτc.continuousAt (hV.mem_nhds hz)).eventually hse]
      with w hw hsw
    exact (congrArg s (h hw).symm).trans hsw
  exact (mdifferentiableAt_iff_differentiableAt.1
    ((hs'.comp z (hf z hz)).congr_of_eventuallyEq hEq.symm)).differentiableWithinAt

/-- A conformal collar placed by the same marking has holomorphic
coordinate transitions to the normalized stable chart. The
transitions converge uniformly on every smaller chart part. -/
theorem StableConformalPlacements.exists_transition_from_placed_collar
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    {b : B} (E : StableConformalPlacements (X := X) b) (a : B)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R < E.radius a)
    {V : Set ℂ} (hV : IsOpen V) (f : ℂ → B) (g : (n : ℕ) → ℂ → X n)
    (hfS : MapsTo f V (chartAt ℂ a).source)
    (hf : MapsTo (chartAt ℂ a ∘ f) V (closedBall (chartAt ℂ a a) r))
    (hHol : ∀ᶠ n in atTop, ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g n) z)
    (hPlace : ∀ᶠ n in atTop, ∃ h : MapsTo f V (E.core n),
      ∀ z (hz : z ∈ V), g n z = E.place n ⟨f z, h hz⟩) :
    ∃ τ : ℕ → ℂ → ℂ, TendstoUniformlyOn τ (chartAt ℂ a ∘ f) atTop V ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (τ n) V ∧
        MapsTo (τ n) V (closedBall (chartAt ℂ a a) R) ∧ EqOn (E.chart n a ∘ τ n) (g n) V := by
  classical
  let e := chartAt ℂ a
  let K := closedBall (e a) R
  let U := ball (e a) (E.radius a)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := closedBall_subset_ball hR
  let IsTransition (n : ℕ) (τ : ℂ → ℂ) : Prop :=
    MapsTo τ V K ∧ EqOn (E.chart n a ∘ τ) (g n) V
  have h : ∀ᶠ n in atTop, ∃ τ, IsTransition n τ := by
    filter_upwards [E.eventually_chart_covers_reference_disc a hr hrR hR, hPlace] with n hCover hn
    obtain ⟨hSmall, hc⟩ := hCover
    obtain ⟨hVcore, hEq⟩ := hn
    have hImage (z : V) : g n z ∈ E.chart n a '' K := by
      have hx := hc (e (f z)) (hf z.2)
      have hInv := e.left_inv (hfS z.2)
      have hSub : (⟨e.symm (e (f z)), hSmall (hf z.2)⟩ : E.core n) =
          ⟨f z, hVcore z.2⟩ := Subtype.ext hInv
      rw [hEq z z.2]
      exact congrArg (E.place n) hSub ▸ hx
    choose w hw heq using hImage
    let τ (z : ℂ) := if hz : z ∈ V then w ⟨z, hz⟩ else 0
    refine ⟨τ, fun z hz => ?_, fun z hz => ?_⟩
    · simpa [τ, hz] using hw ⟨z, hz⟩
    · simpa [τ, hz] using heq ⟨z, hz⟩
  let τ (n : ℕ) : ℂ → ℂ :=
    if h : ∃ τ, IsTransition n τ then Classical.choose h else fun _ => 0
  have hτ : ∀ᶠ n in atTop, IsTransition n (τ n) := by
    filter_upwards [h] with n hn
    simpa only [τ, dite_eq_left hn] using Classical.choose_spec hn
  have hConv := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1
    (E.coordinate_limit a) K hKU hK
  refine ⟨τ, ?_, ?_⟩
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hτ, hPlace, E.injective, E.coordinate_eq a K hK hKU,
      Metric.tendstoUniformlyOn_iff.1 hConv ε hε] with n htn hpn hi he hu z hz
    obtain ⟨hMap, hEq⟩ := hpn
    obtain ⟨hKcore, he⟩ := he
    have hk := htn.1 hz
    have hp : E.place n ⟨E.coordinate n a (τ n z), hKcore hk⟩ =
        E.place n ⟨f z, hMap hz⟩ :=
      (he _ hk).trans ((htn.2 hz).trans (hEq z hz))
    have hsame : E.coordinate n a (τ n z) = f z := congrArg Subtype.val (hi hp)
    have hh := hu (τ n z) hk
    change dist (τ n z) (e (E.coordinate n a (τ n z))) < ε at hh
    rw [hsame, dist_comm] at hh
    exact hh
  · filter_upwards [hτ, hHol, E.holomorphic a, E.chart_injective a] with n htn hg he hi
    exact ⟨differentiableOn_of_comp_holomorphic_chart_eq isOpen_ball hV hK hKU he hi hg htn.1 htn.2,
      htn.1, htn.2⟩

end Thurston
