module

public import Thurston.Teichmuller.QCCalculus
public import Thurston.Analysis.QCBridge

@[expose] public section

/-! # Countable exceptional sets in quasiconformal markings -/

open Set Filter Function MeasureTheory LiZhongQC
open scoped Manifold ContDiff

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- A homeomorphism with a uniform local quasiconformal bound off a countable
set has that bound everywhere. The countable set may contain a limit point
of the other exceptional points, as it does for a meromorphic marking. -/
theorem isKQuasiconformal_of_local_off_countable
    {K : ℝ} (hK : 1 ≤ K) (f : X ≃ₜ Y) {A : Set X} (hA : A.Countable)
    (hlocal : ∀ x z, z ∈ localDomain f x → (chartAt ℂ x).symm z ∉ A →
      ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ localDomain f x ∧ IsKQC (localExpr f x) U K) :
    IsKQuasiconformal K f := by
  refine ⟨hK, fun x => ?_⟩
  let e := chartAt ℂ x
  let e' := chartAt ℂ (f x)
  let L := e '' (A ∩ e.source)
  have hL : L.Countable := (hA.mono inter_subset_left).image e
  refine s13x_removable (L := L) (isOpen_localDomain f.continuous x) hK
    (isHomeomorphOnto_chartExpr f e e') (hL.measure_zero volume) ?_ ?_ ?_
  · exact Eventually.of_forall fun u => hL.preimage (f := fun v : ℝ => (u : ℂ) + (v : ℂ) * Complex.I)
      (fun v w h => by simpa using congrArg Complex.im h)
  · exact Eventually.of_forall fun v => hL.preimage (f := fun u : ℝ => (u : ℂ) + (v : ℂ) * Complex.I)
      (fun u w h => by simpa using congrArg Complex.re h)
  · intro z hz
    exact hlocal x z hz.1 fun h => hz.2
      ⟨e.symm z, ⟨h, e.map_target hz.1.1⟩, e.right_inv hz.1.1⟩

/-- A quasiconformal homeomorphism is conformal almost everywhere on a
countable set. In particular the omitted point of the sphere imposes no
further condition on the source marking. -/
theorem IsKQuasiconformal.conformalAEOn_countable {K : ℝ} {f : X ≃ₜ Y}
    (hf : IsKQuasiconformal K f) {A : Set X} (hA : A.Countable) :
    IsConformalAEOn f A := by
  intro x
  let e := chartAt ℂ x
  have hL : (localDomain f x ∩ e.symm ⁻¹' A).Countable := by
    have hN : (A ∩ e.source).Countable := hA.mono inter_subset_left
    refine (hN.image e).mono ?_
    intro z hz
    exact ⟨e.symm z, ⟨hz.2, e.map_target hz.1.1⟩, e.right_inv hz.1.1⟩
  obtain ⟨hΩ, -, D, hD, -, -⟩ := isQuasiregularOn_of_isKQC (hf.2 x)
  refine ⟨hΩ, D, hD, ?_⟩
  rw [ae_restrict_eq_bot.2 (hL.measure_zero volume)]
  simp

end Thurston
