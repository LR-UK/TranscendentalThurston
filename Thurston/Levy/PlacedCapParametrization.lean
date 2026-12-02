module

public import Thurston.Levy.StableCompactComponents
public import Thurston.Topology.HolomorphicCoverLift

@[expose] public section

/-! # Parametrizing a cap by its actual marked placement -/

open Set Filter Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

/-- A power cap in a limiting cover is holomorphic in the actual
regular covering surface once its projection lies in the conformally
placed base collar. The parametrization uses the same compact core
embedding and the same pointwise marking as the covering atlas. -/
theorem exists_holomorphic_placed_cap_parametrization
    {B Z : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    [TopologicalSpace Z]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)]
    [∀ n, TopologicalSpace (Y n)] [∀ n, ChartedSpace ℂ (Y n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (Y n)] {b : B}
    {P : StableConformalPlacements (X := X) b} {D : PuncturedEndAtlas B}
    (E : StableComponentEnds P D) (i : D.Index)
    {K : Set Z} (F : Z → B)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (hpd : ∀ n y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n) y)
    (e : ∀ n, Y n) (J : ∀ n, C(K, Y n))
    (hProj : ∀ᶠ n in atTop, ∃ h : MapsTo F K (P.core n),
      ∀ x : K, p n (J n x) = P.place n ⟨F x, h x.2⟩)
    {V L : Set ℂ} (hV : IsOpen V) (hL : IsCompact L) (hSmall : L ⊆ unitDiscPuncturedOpen)
    (f : ℂ → Z) (hf : ContinuousOn f V) (hK : MapsTo f V K)
    (d : ℕ) (hd : MapsTo (fun z : ℂ => z ^ d) V (interior L))
    (hPow : EqOn (F ∘ f) ((puncturedEndChart D.cap D.embedding i).symm ∘ (fun z : ℂ => z ^ d)) V) :
    ∃ g : ∀ n, ℂ → Y n, (∀ n z (hz : z ∈ V), g n z = J n ⟨f z, hK hz⟩) ∧
      ∀ᶠ n in atTop, ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g n) z ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p n ∘ g n) z := by
  classical
  let g (n : ℕ) (z : ℂ) : Y n := if hz : z ∈ V then J n ⟨f z, hK hz⟩ else e n
  have hg (n z) (hz : z ∈ V) : g n z = J n ⟨f z, hK hz⟩ := dite_eq_left hz
  refine ⟨g, hg, ?_⟩
  have hgC (n : ℕ) : ContinuousOn (g n) V := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact ((J n).continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _)).congr
      (fun z => (hg n z z.2).symm)
  filter_upwards [hProj, E.conformal i L hL hSmall] with n ⟨hMap, hP⟩ ⟨a, hA, hHol, hEq⟩ z hz
  let w (z : ℂ) := z ^ d
  have hwe : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) w z :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.pow _)
  have hHol' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a ∘ w) z :=
    (hHol (w z) (hd hz)).comp z hwe
  have hComm : p n ∘ g n =ᶠ[𝓝 z] a ∘ w := by
    filter_upwards [hV.mem_nhds hz] with y hy
    change p n (g n y) = a (w y)
    rw [hg n y hy, hP, hEq _ (interior_subset (hd hy))]
    exact congrArg (P.place n) (Subtype.ext (hPow hy))
  exact ⟨mdifferentiableAt_of_covering_lift (hp n) (hpd n)
      ((hgC n).continuousAt (hV.mem_nhds hz)) hHol' hComm,
    hHol'.congr_of_eventuallyEq hComm⟩

end Thurston

