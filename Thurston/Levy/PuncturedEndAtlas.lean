module

public import Thurston.Levy.CoverCapAssembly
public import Thurston.Levy.HausdorffFilledCover
public import Thurston.Levy.PunctureFillingInterior
public import Thurston.Levy.PuncturedDifferentialExtension
public import TauCeti.Geometry.Manifold.Complex.Chart

@[expose] public section

/-! # Successive compatible punctured cap atlases in a finite covering tower -/

open Set Filter Function Metric Topology TauCeti
open scoped ContDiff Manifold
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- A conformal punctured disc gives a holomorphic end chart
in the maximal atlas of the covering surface. -/
theorem puncturedEndChart_mem_maximalAtlas_of_holomorphic
    {X I : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (φ : I → 𝔻* → X) (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : I)
    (hHol : ∀ z : unitDiscPuncturedOpen,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : unitDiscPuncturedOpen => φ i z) z) :
    puncturedEndChart φ hφ i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := by
  let e := puncturedEndChart φ hφ i
  have hO := e.open_target
  apply e.mem_maximalAtlas_of_contMDiffOn_symm
  apply MDifferentiableOn.contMDiffOn _ hO
  intro z hz
  let J := openInclusionInverse unitDiscPuncturedOpen puncturedDiscBasepoint
  have hz' : z ∈ unitDiscPuncturedOpen := by
    change z ∈ ball (0 : ℂ) 1 \ {0}
    simpa only [e, puncturedEndChart_target] using hz
  have hd := (hHol (J z)).comp z (openInclusionInverse_holomorphic puncturedDiscBasepoint hz')
  apply MDifferentiableAt.mdifferentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hO.mem_nhds hz] with w hw
  have hw' : w ∈ unitDiscPuncturedOpen := by
    change w ∈ ball (0 : ℂ) 1 \ {0}
    simpa only [e, puncturedEndChart_target] using hw
  have he : J w = (⟨w, hw'⟩ : unitDiscPuncturedOpen) :=
    Subtype.ext (openInclusionInverse_val puncturedDiscBasepoint hw')
  change e.symm w = φ i (J w)
  rw [he]
  exact puncturedEndChart_symm φ hφ i ⟨w, hw'⟩

universe u

/-- The disjoint punctured cap charts of a surface and their compact
Hausdorff filling. It records the data on the limiting surface alone. -/
structure PuncturedEndAtlas (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  Index : Type u
  index_finite : Finite Index
  cap : Index → 𝔻* → X
  embedding : ∀ i, IsOpenEmbedding (cap i)
  disjoint : Pairwise fun i j => Disjoint (range (cap i)) (range (cap j))
  holomorphic : ∀ i, puncturedEndChart cap embedding i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X
  compact_filling : CompactSpace (PunctureFilling cap)
  hausdorff_filling : T2Space (PunctureFilling cap)

/-- Pulling the given cap atlas back through a finite holomorphic
cover supplies a compact filled source and exact power charts,
including every end above the base caps. -/
theorem exists_puncturedEndAtlas_of_finite_cover
    {E B : Type u} [TopologicalSpace E] [T2Space E] [ChartedSpace ℂ E]
    [IsManifold 𝓘(ℂ) ω E] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    (D : PuncturedEndAtlas B) {p : E → B} (hp : IsCoveringMap p)
    (hFin : ∀ x, (p ⁻¹' {x}).Finite) (hHol : ∀ x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p x) :
    ∃ C : PuncturedEndAtlas E, ∃ (κ : C.Index → D.Index) (d : C.Index → ℕ) (hd : ∀ i, 0 < d i),
      (∀ i z, p (C.cap i z) = D.cap (κ i) (puncturedDiscPow (hd i).ne' z)) ∧
      (∀ x, p x ∈ ⋃ j, range (D.cap j) → ∃ i, x ∈ range (C.cap i)) := by
  let : Finite D.Index := D.index_finite
  let : CompactSpace (PunctureFilling D.cap) := D.compact_filling
  let : T2Space (PunctureFilling D.cap) := D.hausdorff_filling
  let η (j : D.Index) : B → ℂ := puncturedEndChart D.cap D.embedding j
  have hη (j : D.Index) (z : 𝔻*) : η j (D.cap j z) = (z : ℂ) :=
    puncturedEndChart_apply D.cap D.embedding j z
  have hηhol (j : D.Index) (x : B) (hx : x ∈ range (D.cap j)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (η j) x := by
    have hx' : x ∈ (puncturedEndChart D.cap D.embedding j).source := by
      simpa only [puncturedEndChart_source] using hx
    exact (contMDiffAt_of_mem_maximalAtlas (D.holomorphic j) hx').mdifferentiableAt (by decide)
  obtain ⟨I, φ, κ, d, hd, hI, hφ, hSep, hD, hpw, hCov, hComp⟩ :=
    exists_compact_filled_cover_power_charts hp hFin hHol D.cap D.embedding D.disjoint η hη hηhol
  let C : PuncturedEndAtlas E :=
    { Index := I
      index_finite := hI
      cap := φ
      embedding := hφ
      disjoint := hSep
      holomorphic := fun i => puncturedEndChart_mem_maximalAtlas_of_holomorphic φ hφ i (hD i)
      compact_filling := hComp
      hausdorff_filling := t2Space_punctureFilling_of_power_models φ D.cap hφ hSep hp.continuous κ d hd hpw }
  exact ⟨C, κ, d, hd, hpw, hCov⟩

end Thurston
