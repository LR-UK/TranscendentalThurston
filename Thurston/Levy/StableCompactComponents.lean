module

public import Thurston.Levy.StableEndAnnuliFromPlacements
public import Thurston.Levy.PuncturedEndAtlas
public import Thurston.Levy.PositiveNormalizedStableChart
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Levy.StableCapAnnulusModulus

@[expose] public section

/-! # Classical geometry of the smooth components of a marked stable limit -/

open Set Filter Function Metric Topology TauCeti LiZhongQC
open scoped Manifold ContDiff ENNReal
noncomputable section
namespace Thurston

universe u v

/-- At the ends of a smooth limit component, common marking placements
are conformal on compact punctured cap collars, and each placed
cap circle is homotopic to a long annulus core. -/
structure StableComponentEnds
    {B : Type u} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {b : B}
    (P : StableConformalPlacements (X := X) b) (D : PuncturedEndAtlas B) where
  conformal : ∀ i (K : Set ℂ), IsCompact K → K ⊆ unitDiscPuncturedOpen →
    ∀ᶠ n in atTop, ∃ (g : ℂ → X n) (h : MapsTo (puncturedEndChart D.cap D.embedding i).symm K (P.core n)),
      (∀ z ∈ interior K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) ∧
      ∀ z (hz : z ∈ K), g z = P.place n ⟨(puncturedEndChart D.cap D.embedding i).symm z, h hz⟩

/-- Conformal placements of compact end collars supply annuli of
diverging modulus in the puncture-circle class. -/
theorem StableComponentEnds.annuli
    {B : Type u} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {b : B}
    {P : StableConformalPlacements (X := X) b} {D : PuncturedEndAtlas B}
    (G : StableComponentEnds P D) (i : D.Index) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ H : ∀ n, ConfAnnulus (X n), Tendsto (fun n => (H n).mod) atTop (𝓝 ⊤) ∧
      ∀ᶠ n in atTop, StableEndRepresentsCore P D.cap D.embedding i hr hr₁ n (H n) := by
  have fallback (n : ℕ) : Nonempty (ConfAnnulus (X n)) := by
    letI : Nonempty (X n) := ⟨P.place n ⟨b, P.base_mem n⟩⟩
    exact nonempty_confAnnulus_of_surface
  exact exists_diverging_annuli_of_eventually_large P D.cap D.embedding i hr hr₁ fallback
    (eventually_large_annulus_of_stable_conformal_end P D.cap D.embedding i (G.conformal i) hr hr₁)

/-- The compact set on a moving marked surface is covered by compact
pieces of the finitely many smooth stable components. No differential
or covering map is part of the compact-part geometry. -/
structure StableCompactComponents
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] (C : ∀ n, Set (X n)) where
  count : ℕ
  B : Fin count → Type u
  topo : ∀ j, TopologicalSpace (B j)
  charts : ∀ j, letI := topo j; ChartedSpace ℂ (B j)
  complex : ∀ j, letI := topo j; letI := charts j; IsManifold 𝓘(ℂ) ω (B j)
  hausdorff : ∀ j, letI := topo j; T2Space (B j)
  connected : ∀ j, letI := topo j; PathConnectedSpace (B j)
  secondCountable : ∀ j, letI := topo j; SecondCountableTopology (B j)
  b : ∀ j, B j
  places : ∀ j, letI := topo j; letI := charts j; StableConformalPlacements (X := X) (b j)
  ends : ∀ j, letI := topo j; letI := charts j; letI := complex j; PuncturedEndAtlas (B j)
  collarGeometry : ∀ j, letI := topo j; letI := charts j; letI := complex j;
    StableComponentEnds (places j) (ends j)
  compactPart : ∀ j, Set (B j)
  compact : ∀ j, letI := topo j; IsCompact (compactPart j)
  covers : letI := topo; letI := charts; ∀ᶠ n in atTop, C n ⊆ ⋃ j,
    (places j).place n '' ((Subtype.val : (places j).core n → B j) ⁻¹' compactPart j)


/-- Restrict the end geometry to a further increasing subsequence of
the same marked surfaces. -/
def StableComponentEnds.alongSubsequence
    {B : Type u} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {b : B}
    {P : StableConformalPlacements (X := X) b} {D : PuncturedEndAtlas B}
    (G : StableComponentEnds P D) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StableComponentEnds (P.alongSubsequence σ hσ) D where
  conformal i K hK hSmall := hσ.tendsto_atTop.eventually (G.conformal i K hK hSmall)

/-- Subsequence restriction keeps the compact parts and their stable
components, and restricts the actual coordinate placements. -/
def StableCompactComponents.alongSubsequence
    {X : ℕ → Type v} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {C : ∀ n, Set (X n)}
    (G : StableCompactComponents.{u, v} C) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StableCompactComponents.{u, v} (fun n => C (σ n)) where
  count := G.count
  B := G.B
  topo := G.topo
  charts := G.charts
  complex := G.complex
  hausdorff := G.hausdorff
  connected := G.connected
  secondCountable := G.secondCountable
  b := G.b
  places j := by
    let := G.topo j
    let := G.charts j
    exact (G.places j).alongSubsequence σ hσ
  ends := G.ends
  collarGeometry j := by
    let := G.topo j
    let := G.charts j
    let := G.complex j
    exact (G.collarGeometry j).alongSubsequence σ hσ
  compactPart := G.compactPart
  compact := G.compact
  covers := hσ.tendsto_atTop.eventually G.covers

/-- The stable compact predicate in the fixed marking used by the
calibrated ray mass argument. -/
def StableMarkedCompactParts
    {X : Type*} [TopologicalSpace X]
    {Y : ℝ → Type v} [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace ℂ (Y s)]
    [∀ s, IsManifold 𝓘(ℂ) ω (Y s)]
    (φ : ∀ s, X ≃ₜ Y s) (t : ℕ → ℝ) (K : ℕ → Set X) : Prop :=
  Nonempty (StableCompactComponents.{u, v} (fun n => φ (t n) '' K n))

theorem StableMarkedCompactParts.alongSubsequence
    {X : Type*} [TopologicalSpace X]
    {Y : ℝ → Type v} [∀ s, TopologicalSpace (Y s)] [∀ s, ChartedSpace ℂ (Y s)]
    [∀ s, IsManifold 𝓘(ℂ) ω (Y s)]
    {φ : ∀ s, X ≃ₜ Y s} {t : ℕ → ℝ} {K : ℕ → Set X}
    (h : StableMarkedCompactParts.{u} φ t K) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    StableMarkedCompactParts.{u} φ (t ∘ σ) (K ∘ σ) := by
  obtain ⟨G⟩ := h
  exact ⟨G.alongSubsequence σ hσ⟩

end Thurston

