module

public import LiZhongQC.Ch07.S25_QuadraticDifferentials
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

/-! # Gluing holomorphic quadratic coefficients on a cover of a limiting surface -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Thurston

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The two transitions compose as germs on the triple chart overlap. -/
theorem quadratic_chartTransition_cocycle (a b c : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ c).target)
    (ha : (chartAt ℂ c).symm z ∈ (chartAt ℂ a).source)
    (hb : (chartAt ℂ c).symm z ∈ (chartAt ℂ b).source) :
    chartTransition a c z = chartTransition a b (chartTransition b c z) ∧
    deriv (chartTransition a c) z =
      deriv (chartTransition a b) (chartTransition b c z) * deriv (chartTransition b c) z := by
  have he : chartTransition a c =ᶠ[𝓝 z] chartTransition a b ∘ chartTransition b c := by
    filter_upwards [((chartAt ℂ c).continuousAt_symm hz).eventually
      ((chartAt ℂ b).open_source.mem_nhds hb)] with w hw
    change chartAt ℂ a ((chartAt ℂ c).symm w) =
      chartAt ℂ a ((chartAt ℂ b).symm (chartAt ℂ b ((chartAt ℂ c).symm w)))
    rw [(chartAt ℂ b).left_inv hw]
  refine ⟨he.eq_of_nhds, he.deriv_eq.trans (deriv_comp z ?_ ?_)⟩
  · apply s23_transition_differentiableAt a b ((chartAt ℂ b).map_source hb)
    change (chartAt ℂ b).symm (chartAt ℂ b ((chartAt ℂ c).symm z)) ∈ _
    rwa [(chartAt ℂ b).left_inv hb]
  · exact s23_transition_differentiableAt b c hz hb

/-- Compatible coefficients on a chart cover give a global differential
family with the prescribed local expressions. -/
theorem exists_isDiffFamily_of_compatible_chart_patches {I : Type*}
    (a : I → X) (W : I → Set X)
    (hsub : ∀ i, W i ⊆ (chartAt ℂ (a i)).source)
    (hcover : ∀ x, ∃ i, x ∈ W i) (F : I → ℂ → ℂ)
    (hc : ∀ i j x, x ∈ W i → x ∈ W j →
      F j (chartAt ℂ (a j) x) =
        F i (chartAt ℂ (a i) x) * deriv (chartTransition (a i) (a j)) (chartAt ℂ (a j) x) ^ 2) :
    ∃ q : X → ℂ → ℂ, IsDiffFamily 2 0 q ∧
      (∀ i, EqOn (q (a i)) (F i) (chartAt ℂ (a i) '' W i)) ∧
      ∀ i b z, z ∈ (chartAt ℂ b).target → (chartAt ℂ b).symm z ∈ W i →
        q b z = F i (chartTransition (a i) b z) * deriv (chartTransition (a i) b) z ^ 2 := by
  classical
  let i (x : X) := (hcover x).choose
  have hi (x : X) : x ∈ W (i x) := (hcover x).choose_spec
  let L (j : I) (b : X) (z : ℂ) :=
    F j (chartTransition (a j) b z) * deriv (chartTransition (a j) b) z ^ 2
  let q (b : X) (z : ℂ) :=
    if z ∈ (chartAt ℂ b).target then L (i ((chartAt ℂ b).symm z)) b z else 0
  have hq (j : I) (b : X) {z : ℂ} (hz : z ∈ (chartAt ℂ b).target)
      (hj : (chartAt ℂ b).symm z ∈ W j) : q b z = L j b z := by
    let x := (chartAt ℂ b).symm z
    let k := i x
    have hk := hsub k (hi x)
    have hc' := hc j k x hj (hi x)
    have hd := (quadratic_chartTransition_cocycle (a j) (a k) b hz (hsub j hj) hk).2
    change (if z ∈ (chartAt ℂ b).target then L k b z else 0) = L j b z
    rw [if_pos hz]
    change F k (chartAt ℂ (a k) x) * deriv (chartTransition (a k) b) z ^ 2 =
      F j (chartAt ℂ (a j) x) * deriv (chartTransition (a j) b) z ^ 2
    rw [hc', hd]
    change _ * deriv (chartTransition (a j) (a k)) (chartAt ℂ (a k) x) ^ 2 *
      deriv (chartTransition (a k) b) z ^ 2 = F j (chartAt ℂ (a j) x) *
      (deriv (chartTransition (a j) (a k)) (chartAt ℂ (a k) x) *
        deriv (chartTransition (a k) b) z) ^ 2
    ring
  refine ⟨q, ⟨fun _ _ hz => ite_eq_right hz, ?_⟩, ?_, fun j b _ hz hj => hq j b hz hj⟩
  · intro b c z hz hb
    let x := (chartAt ℂ c).symm z
    let j := i x
    have hj : x ∈ W j := hi x
    have ht : chartTransition b c z ∈ (chartAt ℂ b).target := (chartAt ℂ b).map_source hb
    have hx : (chartAt ℂ b).symm (chartTransition b c z) = x := (chartAt ℂ b).left_inv hb
    rw [hq j c hz hj, hq j b ht (hx.symm ▸ hj)]
    simp only [zpow_ofNat, zpow_zero, mul_one, L]
    obtain ⟨hv, hd⟩ := quadratic_chartTransition_cocycle (a j) b c hz (hsub j hj) hb
    rw [hv, hd]
    ring
  · rintro j _ ⟨x, hx, rfl⟩
    have hs := hsub j hx
    have hz := (chartAt ℂ (a j)).map_source hs
    have hInv := (chartAt ℂ (a j)).left_inv hs
    rw [hq j (a j) hz (hInv.symm ▸ hx)]
    have he : chartTransition (a j) (a j) =ᶠ[𝓝 (chartAt ℂ (a j) x)] id := by
      filter_upwards [(chartAt ℂ (a j)).open_target.mem_nhds hz] with w hw
      exact (chartAt ℂ (a j)).right_inv hw
    change F j (chartTransition (a j) (a j) (chartAt ℂ (a j) x)) *
      deriv (chartTransition (a j) (a j)) (chartAt ℂ (a j) x) ^ 2 = _
    rw [he.eq_of_nhds, he.deriv_eq]
    simp

/-- Compatible holomorphic coefficients on open patches of preferred charts
determine a global quadratic differential on the limiting surface. -/
theorem exists_holQuadDiff_of_compatible_chart_patches {I : Type*}
    (a : I → X) (W : I → Set X) (hW : ∀ i, IsOpen (W i))
    (hsub : ∀ i, W i ⊆ (chartAt ℂ (a i)).source)
    (hcover : ∀ x, ∃ i, x ∈ W i) (F : I → ℂ → ℂ)
    (hF : ∀ i, DifferentiableOn ℂ (F i) (chartAt ℂ (a i) '' W i))
    (hc : ∀ i j x, x ∈ W i → x ∈ W j →
      F j (chartAt ℂ (a j) x) =
        F i (chartAt ℂ (a i) x) * deriv (chartTransition (a i) (a j)) (chartAt ℂ (a j) x) ^ 2) :
    ∃ q : X → ℂ → ℂ, IsHolQuadDiff q ∧ ∀ i,
      EqOn (q (a i)) (F i) (chartAt ℂ (a i) '' W i) := by
  obtain ⟨q, hqfamily, hqeq, hq⟩ := exists_isDiffFamily_of_compatible_chart_patches a W hsub hcover F hc
  refine ⟨q, ⟨hqfamily, ?_⟩, hqeq⟩
  intro b z hz
  obtain ⟨j, hj⟩ := hcover ((chartAt ℂ b).symm z)
  let V := (chartAt ℂ b).target ∩ (chartAt ℂ b).symm ⁻¹' W j
  have hV : IsOpen V := (chartAt ℂ b).continuousOn_symm.isOpen_inter_preimage
    (chartAt ℂ b).open_target (hW j)
  have hzV : z ∈ V := ⟨hz, hj⟩
  have htr : DifferentiableOn ℂ (chartTransition (a j) b) V :=
    fun w hw => (s23_transition_differentiableAt _ _ hw.1 (hsub j hw.2)).differentiableWithinAt
  have hmap : MapsTo (chartTransition (a j) b) V (chartAt ℂ (a j) '' W j) :=
    fun w hw => ⟨(chartAt ℂ b).symm w, hw.2, rfl⟩
  let L (w : ℂ) := F j (chartTransition (a j) b w) * deriv (chartTransition (a j) b) w ^ 2
  have hL : DifferentiableOn ℂ L V :=
    ((hF j).comp htr hmap).mul ((htr.deriv hV).pow 2)
  have he : q b =ᶠ[𝓝 z] L := by
    filter_upwards [hV.mem_nhds hzV] with w hw
    exact hq j b w hw.1 hw.2
  exact ((hL.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq he).differentiableWithinAt

/-- Meromorphic local coefficients glue as well. At each point the global
germ is the local one composed with the analytic chart change and multiplied
by its squared derivative. -/
theorem exists_meroQuadDiff_of_compatible_chart_patches {I : Type*}
    (a : I → X) (W : I → Set X) (hW : ∀ i, IsOpen (W i))
    (hsub : ∀ i, W i ⊆ (chartAt ℂ (a i)).source)
    (hcover : ∀ x, ∃ i, x ∈ W i) (F : I → ℂ → ℂ)
    (hF : ∀ i, MeromorphicOn (F i) (chartAt ℂ (a i) '' W i))
    (hc : ∀ i j x, x ∈ W i → x ∈ W j →
      F j (chartAt ℂ (a j) x) =
        F i (chartAt ℂ (a i) x) * deriv (chartTransition (a i) (a j)) (chartAt ℂ (a j) x) ^ 2) :
    ∃ q : X → ℂ → ℂ, IsMeroQuadDiff q ∧ ∀ i,
      EqOn (q (a i)) (F i) (chartAt ℂ (a i) '' W i) := by
  obtain ⟨q, hqfamily, hqeq, hq⟩ := exists_isDiffFamily_of_compatible_chart_patches a W hsub hcover F hc
  refine ⟨q, ⟨hqfamily, ?_⟩, hqeq⟩
  intro b z hz
  obtain ⟨j, hj⟩ := hcover ((chartAt ℂ b).symm z)
  let V := (chartAt ℂ b).target ∩ (chartAt ℂ b).symm ⁻¹' W j
  let τ := chartTransition (a j) b
  have hV : IsOpen V := (chartAt ℂ b).continuousOn_symm.isOpen_inter_preimage
    (chartAt ℂ b).open_target (hW j)
  have hzV : z ∈ V := ⟨hz, hj⟩
  have htr : DifferentiableOn ℂ τ V :=
    fun w hw => (s23_transition_differentiableAt _ _ hw.1 (hsub j hw.2)).differentiableWithinAt
  have hz' : τ z ∈ chartAt ℂ (a j) '' W j := ⟨(chartAt ℂ b).symm z, hj, rfl⟩
  have hτ : AnalyticAt ℂ τ z := htr.analyticAt (hV.mem_nhds hzV)
  have hτ' : AnalyticAt ℂ (fun w => deriv τ w ^ 2) z := hτ.deriv.pow 2
  have hm : MeromorphicAt (fun w => F j (τ w) * deriv τ w ^ 2) z :=
    ((hF j (τ z) hz').comp_analyticAt hτ).mul hτ'.meromorphicAt
  apply hm.congr
  refine (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z) ?_
  filter_upwards [hV.mem_nhds hzV] with w hw
  exact (hq j b w hw.1 hw.2).symm

end Thurston
