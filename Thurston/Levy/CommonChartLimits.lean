module

public import Thurston.Levy.HolomorphicAreaCompactness

@[expose] public section

/-! # One locally uniform subsequence on all countably many chart patches -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Thurston

/-- The compact-open closures of the coefficient sequences are compact on
each patch. Taking their countable product selects a single subsequence
suitable for every patch and every chosen pullback level. -/
theorem exists_common_subseq_holomorphic_coefficients {I : Type*} [Countable I]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (F : ℕ → I → ℂ → ℂ) (hF : ∀ n i, DifferentiableOn ℂ (F n i) (U i))
    (C : I → ℝ≥0∞) (hCf : ∀ i, C i ≠ ⊤)
    (hC : ∀ n i, ∫⁻ z in U i, ‖F n i z‖ₑ ≤ C i) :
    ∃ (σ : ℕ → ℕ) (Q : I → ℂ → ℂ), StrictMono σ ∧
      ∀ i, DifferentiableOn ℂ (Q i) (U i) ∧
        TendstoLocallyUniformlyOn (fun n => F (σ n) i) (Q i) atTop (U i) := by
  classical
  let f (i : I) (n : ℕ) : C(U i, ℂ) :=
    ⟨(U i).domRestrict (F n i), (hF n i).continuousOn.domRestrict⟩
  let K (i : I) := closure (range (f i))
  have hK (i : I) : IsCompact (K i) := by
    have hB := isLocallyBoundedOn_of_holomorphic_area_bound (hU i)
      (fun n => hF n i) (hCf i) (fun n => hC n i)
    exact TauCeti.isCompact_closure_range_of_isLocallyBoundedOn (hU i)
      (fun n => hF n i) hB (fun _ => rfl)
  haveI (i : I) : LocallyCompactSpace (U i) := (hU i).locallyCompactSpace
  haveI (i : I) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hK i)
  let x (n : ℕ) : (i : I) → K i := fun i => ⟨f i n, subset_closure (mem_range_self n)⟩
  obtain ⟨b, σ, hσ, hb⟩ := CompactSpace.tendsto_subseq x
  let Q (i : I) (z : ℂ) := if hz : z ∈ U i then (b i).1 ⟨z, hz⟩ else 0
  refine ⟨σ, Q, hσ, fun i => ?_⟩
  have hbi : Tendsto (fun n => x (σ n) i) atTop (𝓝 (b i)) := tendsto_pi_nhds.1 hb i
  have hf : Tendsto (fun n => f i (σ n)) atTop (𝓝 (b i).1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hbi
  have hQi : TendstoLocallyUniformlyOn (fun n => F (σ n) i) (Q i) atTop (U i) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have hq : Q i ∘ (Subtype.val : U i → ℂ) = fun z : U i => (b i).1 z := by
      funext z
      simp [Q, z.2]
    rw [hq]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hf
  exact ⟨hQi.differentiableOn (Eventually.of_forall fun n => hF (σ n) i) (hU i), hQi⟩

end Thurston
