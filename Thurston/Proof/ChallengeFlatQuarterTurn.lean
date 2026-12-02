module

public import Thurston.Proof.ChallengeFlatVariationLength

@[expose] public section

open Set Complex
open scoped Manifold ContDiff Interval

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : MarkedSurface P S} {A : Set S}

/-- A quarter turn of the natural coordinate interchanges the two
variations of the same piecewise smooth representative. -/
theorem HasFlatVariations.neg
    {q : X.surface.carrier → ℂ → ℂ} {α : CurveClass P A} {h v : ℝ}
    (H : HasFlatVariations P X A q α h v) :
    HasFlatVariations P X A (-q) α v h := by
  obtain ⟨γ, δ, hγ, hClass, hδ, n, τ, a, p, b, hτ, h₀, h₁, hPiece, hh, hv⟩ := H
  let b' (i : Fin n) (u : ℝ) := Complex.I * b i u
  refine ⟨γ, δ, hγ, hClass, hδ, n, τ, a, p, b', hτ, h₀, h₁, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hPiece i).1, continuousOn_const.mul (hPiece i).2.1, ?_⟩
    intro u hu
    obtain ⟨z, hz, hS, hP, hR⟩ := (hPiece i).2.2 u hu
    exact ⟨z, hz, hS, hP, by simp only [b', mul_pow, Complex.I_sq, neg_one_mul, hR, Pi.neg_apply]⟩
  · simpa only [b', mul_assoc, Complex.I_mul_re, abs_neg] using hv
  · simpa only [b', mul_assoc, Complex.I_mul_im] using hh

theorem sInf_verticalVariation_eq_sInf_horizontalVariation_neg
    (q : X.surface.carrier → ℂ → ℂ) (α : CurveClass P A) :
    (sInf {v : ℝ | ∃ h, HasFlatVariations P X A q α h v}) =
      sInf {h : ℝ | ∃ v, HasFlatVariations P X A (-q) α h v} := by
  congr 1
  ext v
  constructor
  · rintro ⟨h, H⟩
    exact ⟨h, H.neg⟩
  · rintro ⟨h, H⟩
    exact ⟨h, by simpa only [neg_neg] using H.neg⟩

end TranscendentalThurston

