module

public import Thurston.Levy.PuncturedEndTower
public import Thurston.Levy.AlignedCapCoefficients
public import Thurston.Levy.MarkedCapModels

@[expose] public section

/-! # Exact order change in the aligned stable cap tower -/

open Set Filter Function Topology LiZhongQC TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

universe u v

local notation "𝔻*" => Set.Elem (Metric.ball (0 : ℂ) 1 \ {0})

/-- In compatible end charts of two aligned limiting covers, the
cap orders plus two are related by the degree of the actual power
projection. -/
theorem cap_order_add_two_eq_of_aligned_end_atlas
    {B : Type v} {X Y : Type u} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (D : PuncturedEndAtlas X) {p : Y → X} (E : PuncturedEndAtlasStep D p)
    {G : X → B} {H : Y → B} (hGH : G ∘ p = H)
    (hG : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G x)
    (hH : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H y)
    {q : B → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {r : X → ℂ → ℂ} (hr : IsHolQuadDiff r) {s : Y → ℂ → ℂ} (hs : IsHolQuadDiff s)
    {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hrAlign : ∀ x, ∀ w ∈ pbDom G univ x, r x w = c * pbQD q G x w)
    (hsAlign : ∀ x, ∀ w ∈ pbDom H univ x, s x w = d * pbQD q H x w)
    (i : E.upper.Index) {m m' : ℤ} :
    let a : ℂ → X := (puncturedEndChart D.cap D.embedding (E.indexProjection i)).symm
    let b : ℂ → Y := (puncturedEndChart E.upper.cap E.upper.embedding i).symm
    let R (z : ℂ) := pbQD r a z z
    let S (z : ℂ) := pbQD s b z z
    MeromorphicAt R 0 → meromorphicOrderAt R 0 = (m : WithTop ℤ) →
    meromorphicOrderAt S 0 = (m' : WithTop ℤ) →
    m' + 2 = (E.degree i : ℤ) * (m + 2) := by
  intro a b R S hM hR hS
  let k := E.degree i
  have hk : 0 < k := E.degree_pos i
  let U := unitDiscPuncturedOpen
  have hPower (z : 𝔻*) : H (b (z : ℂ)) =
      G (a ((z : ℂ) ^ k)) := by
    let w := puncturedDiscPow hk.ne' z
    have hw : (w : ℂ) = (z : ℂ) ^ k := coe_puncturedDiscPow_apply hk.ne' z
    rw [← hw, show b (z : ℂ) = E.upper.cap i z from
      puncturedEndChart_symm _ _ _ z, show a (w : ℂ) = D.cap (E.indexProjection i) w from
      puncturedEndChart_symm _ _ _ w, ← E.power i z]
    exact (congrFun hGH (E.upper.cap i z)).symm
  have hU : ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ∈ (U : Set ℂ) := by
    apply eventually_nhdsWithin_iff.2
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz hz'
    exact ⟨hz, hz'⟩
  apply cap_order_add_two_eq_of_power_model hM hR hS hk (div_ne_zero hd hc)
  filter_upwards [hU] with z hz
  let e₁ := puncturedEndChart D.cap D.embedding (E.indexProjection i)
  let e₂ := puncturedEndChart E.upper.cap E.upper.embedding i
  have hz₂ : z ∈ e₂.target := by
    rw [puncturedEndChart_target]
    exact hz
  have hz₁ : z ^ k ∈ e₁.target := by
    rw [puncturedEndChart_target]
    exact (coe_puncturedDiscPow_apply hk.ne' ⟨z, hz⟩) ▸ (puncturedDiscPow hk.ne' ⟨z, hz⟩).2
  have ha : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) a (z ^ k) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp) (D.holomorphic _)) hz₁
  have hb : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) b z :=
    mdifferentiableAt_symm_of_mem_maximalAtlas (IsManifold.maximalAtlas_subset_of_le (by simp) (E.upper.holomorphic _)) hz₂
  have hProj : H ∘ b =ᶠ[𝓝 z] (G ∘ a) ∘ (fun w : ℂ => w ^ k) := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    exact hPower ⟨w, hw⟩
  exact cap_coefficients_eq_power_of_cover_alignment hq hr hs hG hH hc hrAlign hsAlign ha hb hProj

end Thurston

