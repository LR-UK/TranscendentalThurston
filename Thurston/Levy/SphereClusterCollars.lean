module

public import Thurston.Levy.AffineSphereAnnulus
public import Thurston.Teichmuller.LZBridge

@[expose] public section

/-! # Collars separating a finite cluster of moving sphere marks -/

open Set Filter Topology LiZhongQC
open scoped Classical Manifold

noncomputable section
namespace Thurston

local instance sphereClusterCollarsChartedSpace : ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace

/-- A finite labelled affine configuration, with the mark at infinity. -/
def sphereMarksOfAffineConfiguration {I : Type*} [Fintype I] (z : I → ℂ) :
    Finset (OnePoint ℂ) :=
  insert OnePoint.infty (Finset.univ.image (fun i => OnePoint.some (z i)))

/-- A round annulus between affine marks embeds conformally in
the punctured sphere. -/
theorem exists_affineSphereAnnulus_of_mark_separation
    {I : Type*} [Fintype I] (z : I → ℂ) (p : ℂ) {r R : ℝ}
    (hr : 0 < r) (h : r < R) (hsep : ∀ i, ‖z i - p‖ < r ∨ R < ‖z i - p‖) :
    ∃ B : ConfAnnulus (puncturedOpens (sphereMarksOfAffineConfiguration z)),
      B.r₁ = r ∧ B.r₂ = R ∧
      ∀ w ∈ B.dom, (B.e w : OnePoint ℂ) = OnePoint.some (w + p) := by
  let A := sphereMarksOfAffineConfiguration z
  let B := affineSphereAnnulus p r R hr h
  have hskip (w : ℂ) (hw : w ∈ B.dom) : B.e w ∈ puncturedOpens A := by
    apply (LZBridge.mem_puncturedOpens_iff _ _).2
    change OnePoint.some (w + p) ∉ insert OnePoint.infty
      (Finset.univ.image fun i => OnePoint.some (z i))
    simp only [Finset.mem_insert, OnePoint.coe_ne_infty, false_or, Finset.mem_image,
      Finset.mem_univ, true_and]
    rintro ⟨i, he⟩
    have hwi : w = z i - p := by
      apply (eq_sub_iff_add_eq).2
      exact (OnePoint.coe_injective he).symm
    change r < ‖w‖ ∧ ‖w‖ < R at hw
    rw [hwi] at hw
    rcases hsep i with hi | hi
    · exact hi.not_ge hw.1.le
    · exact hi.not_ge hw.2.le
  refine ⟨B.toOpens _ hskip, rfl, rfl, ?_⟩
  intro w hw
  exact ConfAnnulus.val_toOpens_e B _ hskip hw

/-- On any fixed annulus separating one limiting mark cluster
from the other centres, the affine chart eventually lands in the moving punctured sphere. -/
theorem eventually_affineSphereAnnulus_of_cluster
    {I : Type*} [Fintype I] (z : ℕ → I → ℂ) (zlim : I → ℂ)
    (hlim : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 (zlim i)))
    (p : ℂ) {r R : ℝ} (hr : 0 < r) (h : r < R)
    (hsep : ∀ i, zlim i = p ∨ R < ‖zlim i - p‖) :
    ∀ᶠ n in atTop, ∃ B : ConfAnnulus (puncturedOpens (sphereMarksOfAffineConfiguration (z n))),
      B.r₁ = r ∧ B.r₂ = R ∧
      ∀ w ∈ B.dom, (B.e w : OnePoint ℂ) = OnePoint.some (w + p) := by
  have hmarks (i : I) : ∀ᶠ n in atTop, ‖z n i - p‖ < r ∨ R < ‖z n i - p‖ := by
    have hn := ((hlim i).sub_const p).norm
    rcases hsep i with he | he
    · rw [he, sub_self, norm_zero] at hn
      filter_upwards [hn.eventually_lt_const hr] with n hn
      exact Or.inl hn
    · filter_upwards [hn.eventually_const_lt he] with n hn
      exact Or.inr hn
  filter_upwards [Filter.eventually_all.2 hmarks] with n hn
  exact exists_affineSphereAnnulus_of_mark_separation (z n) p hr h hn

end Thurston

