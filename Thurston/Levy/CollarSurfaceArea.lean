module

public import Thurston.Levy.AnnularFlatChart
public import Thurston.Analysis.BranchIntrinsicArea

@[expose] public section

/-! # Transport of a planar flat collar to the surface -/

open Set MeasureTheory LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- An actual collar parametrisation carries a flat planar subannulus
to a flat cylinder of the same modulus on the marked surface. -/
theorem ConfAnnulus.exists_flatCylChart_of_mapped_collar
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (B : ConfAnnulus Y)
    (E : ConfAnnulus ℂ) (hE : E.image ⊆ B.dom) {c : ℂ} (hc : c ≠ 0)
    (hflat : ∀ z ∈ E.dom, pbQD q B.e (E.e z) (E.e z) * deriv E.e z ^ 2 = c / z ^ 2) :
    ∃ D : FlatCylChart (fun p z => (‖c‖ : ℂ) / c * q p z),
      D.annulus.image = B.e '' E.image ∧ D.annulus.mod = E.mod := by
  let F : ConfAnnulus Y := {
    r₁ := E.r₁
    r₂ := E.r₂
    pos := E.pos
    lt := E.lt
    e := B.e ∘ E.e
    inj := B.inj.comp E.inj (fun _ hz => hE (mem_image_of_mem _ hz))
    holo := fun z hz => (B.holo _ (hE (mem_image_of_mem _ hz))).comp z (E.holo z hz) }
  have hcoef : ∀ z ∈ F.dom, ∀ p : Y, F.e z ∈ (chartAt ℂ p).source →
      q p (chartAt ℂ p (F.e z)) * deriv (chartAt ℂ p ∘ F.e) z ^ 2 = c / z ^ 2 := by
    intro z hz p hp
    have hm : E.e z ∈ B.dom := hE (mem_image_of_mem _ hz)
    have hd : DifferentiableAt ℂ (chartAt ℂ p ∘ B.e) (E.e z) :=
      mdifferentiableAt_iff_differentiableAt.1
        ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
          (show B.e (E.e z) ∈ (chartAt ℂ p).source from hp)).comp _ (B.holo _ hm))
    have hchain : deriv (chartAt ℂ p ∘ F.e) z =
        deriv (chartAt ℂ p ∘ B.e) (E.e z) * deriv E.e z :=
      (hd.hasDerivAt.comp z (mdifferentiableAt_iff_differentiableAt.1
        (E.holo z hz)).hasDerivAt).deriv
    have hdcoef := pbQD_diagonal_in_chart hq (B.holo _ hm) p hp
    rw [hchain, mul_pow, ← mul_assoc]
    change q p (chartAt ℂ p (B.e (E.e z))) *
      deriv (fun w => chartAt ℂ p (B.e w)) (E.e z) ^ 2 * deriv E.e z ^ 2 = c / z ^ 2
    rw [← hdcoef]
    exact hflat z hz
  obtain ⟨D, hD, hmod⟩ := F.exists_flatCylChart_of_pullback_eq hc hcoef
  refine ⟨D, ?_, hmod.trans ?_⟩
  · rw [hD]
    exact (Set.image_image B.e E.e _).symm
  · rfl

variable [SecondCountableTopology Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

/-- On the actual surface the omitted area in a parametrised collar agrees
with the planar integral of the logarithmic collar coefficient. -/
theorem quadAreaMeasure_collar_omitted_eq
    {q : Y → ℂ → ℂ} (hq : IsHolQuadDiff q) (B : ConfAnnulus Y)
    (Φ : ℂ → ℂ) (hΦ : ∀ z ∈ B.dom, pbQD q B.e z z = Φ z / z ^ 2)
    {W : Set ℂ} (hW : MeasurableSet W) (hWB : W ⊆ B.dom) {U : Set Y}
    (hU : MeasurableSet (B.e ⁻¹' U ∩ B.dom)) :
    quadAreaMeasure q (B.e '' W \ U) =
      ∫⁻ z in W \ B.e ⁻¹' U, ENNReal.ofReal (‖Φ z‖ / ‖z‖ ^ 2) := by
  have hdiff : W \ B.e ⁻¹' U = W \ (B.e ⁻¹' U ∩ B.dom) := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      exact ⟨hz, fun hu => hn hu.1⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, fun hu => hn ⟨hu, hWB hz⟩⟩
  have hm : MeasurableSet (W \ B.e ⁻¹' U) := hdiff.symm ▸ hW.diff hU
  have hsub : W \ B.e ⁻¹' U ⊆ B.dom := sdiff_subset.trans hWB
  have heq : B.e '' W \ U = B.e '' (W \ B.e ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨z, ⟨hz, h⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, h⟩
  rw [heq, (quadAreaMeasure_image_eq_lintegral_pbQD hq
    (isOpen_annulus _ _) B.holo B.inj hm hsub).2]
  refine setLIntegral_congr_fun hm fun z hz => ?_
  rw [hΦ z (hsub hz), norm_div, norm_pow]

end Thurston
