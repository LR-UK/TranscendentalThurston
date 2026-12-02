module

public import Thurston.Teichmuller.ExactRayMarking
public import Thurston.Teichmuller.GeodesicRayCoordinates
public import LiZhongQC.Lemmas.UniformizedTeichmuller

@[expose] public section

/-! # The Teichmüller stretch of actual compact marked representatives -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

open LZBridge MarkedStructure
universe u

/-- The identity has zero stretch with the same differential. A Teichmüller
map with this initial differential supplies the regular natural parameters. -/
theorem isTeichmullerMap_refl_of_isTeichmullerMap
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω X]
    {f : X ≃ₜ Y} {q : X → ℂ → ℂ} {r : Y → ℂ → ℂ} {k : ℝ}
    (hf : IsTeichmullerMap f q r k) : IsTeichmullerMap (Homeomorph.refl X) q q 0 := by
  refine ⟨isQCRS_refl, hf.initial, hf.initial_ne, hf.initial, le_rfl, zero_lt_one, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, ζ, -, hζ, -, -⟩ := hf.regular p hp
    refine ⟨hp, ζ, ζ, hζ, hζ, ?_⟩
    have hD := (chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
    filter_upwards [hD] with z hz
    change ζ (chartAt ℂ p ((chartAt ℂ p).symm z)) = teichStretch 0 (ζ z)
    simp [(chartAt ℂ p).right_inv hz, teichStretch]
  · exact fun _ _ hn => hn

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}

/-- Finite-type deformations with homotopic markings give representatives
whose restricted marking is exactly the Teichmüller map. -/
theorem exists_exact_marked_teichmuller_ray
    (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    (ray : ℝ → TeichM S A hg hex) {q : puncturedOpens A → ℂ → ℂ}
    (hbase : toLZTeich hg (ray 0) = TeichM.finiteTypeBaseClass hg A)
    (hrep : ∀ t, 0 < t → ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
      (T : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ),
      Quot.mk _ B = toLZTeich hg (ray t) ∧
      (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic T ∧
      IsTeichmullerMap T q r (teichRayParameter t)) :
    ∃ m : ℝ → MarkedStructure S, ∀ t ≥ 0,
      (Quotient.mk (MarkedStructure.setoid S (A : Set S)) (m t) : TeichM S A hg hex) = ray t ∧
      ∃ r : puncturedOpens ((m t).markImage A) → ℂ → ℂ,
        IsTeichmullerMap ((m t).puncturedMarking A) q r (teichRayParameter t) := by
  have hreps (t : ℝ) (ht : 0 ≤ t) :
      ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
        (T : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ),
        Quot.mk _ B = toLZTeich hg (ray t) ∧
        (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic T ∧
        IsTeichmullerMap T q r (teichRayParameter t) := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      obtain ⟨C, T, r, -, -, hf⟩ := hrep 1 zero_lt_one
      let B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0 :=
        ⟨⟨puncturedOpens A, baseStructure S A hg⟩, Homeomorph.refl _, isQCRS_refl⟩
      refine ⟨B, Homeomorph.refl _, q, hbase.symm, ContinuousMap.Homotopic.refl _, ?_⟩
      simpa only [teichRayParameter_zero] using isTeichmullerMap_refl_of_isTeichmullerMap hf
    · exact hrep t hp
  have hc (t : ℝ) (ht : 0 ≤ t) : ∃ m : MarkedStructure S,
      (Quotient.mk (MarkedStructure.setoid S (A : Set S)) m : TeichM S A hg hex) = ray t ∧
      ∃ r : puncturedOpens (m.markImage A) → ℂ → ℂ,
        IsTeichmullerMap (m.puncturedMarking A) q r (teichRayParameter t) := by
    obtain ⟨B, T, r, hB, hT, hq⟩ := hreps t ht
    obtain ⟨m, e, hm, he, hmark⟩ :=
      exists_exact_compact_marked_representative_of_homotopic_marking hg hex (ray t) B hB T hq.qc hT
    obtain ⟨r', hr'⟩ := utm_x_teichmullerMap_trans hq he
    have heq : T.trans e = m.puncturedMarking A := Homeomorph.ext hmark
    exact ⟨m, hm, r', heq ▸ hr'⟩
  classical
  let m (t : ℝ) : MarkedStructure S := if ht : 0 ≤ t then (hc t ht).choose else MarkedStructure.base S
  refine ⟨m, fun t ht => ?_⟩
  have he : m t = (hc t ht).choose := dif_pos ht
  exact he.symm ▸ (hc t ht).choose_spec

end Thurston
