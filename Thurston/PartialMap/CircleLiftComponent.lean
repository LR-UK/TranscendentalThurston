module

public import Thurston.Topology.SimpleLoopPower
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! # Components of closed curve preimages -/

open Set Function Complex Metric Topology

noncomputable section

namespace Thurston

/-- The positive power map of the parameter circle is a covering. -/
theorem isCoveringMap_circlePower {d : ℕ} (hd : 0 < d) :
    IsCoveringMap (circlePower (d : ℤ)) := by
  have hsub : sphere (0 : ℂ) 1 ⊆ ({0}ᶜ : Set ℂ) :=
    fun z hz => norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; exact one_pos)
  have hc := ((isCoveringMapOn_npow d (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne')).mono
    hsub).isCoveringMap_restrictPreimage
  have heq : sphere (0 : ℂ) 1 = (fun z : ℂ => z ^ d) ⁻¹' sphere (0 : ℂ) 1 := by
    ext z
    rw [mem_preimage, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_pow]
    exact ⟨fun h => by simp [h], fun h => (pow_left_inj₀ (norm_nonneg _) zero_le_one hd.ne').1
      (by simpa using h)⟩
  let H : Circle ≃ₜ (fun z : ℂ => z ^ d) ⁻¹' sphere (0 : ℂ) 1 :=
    (Homeomorph.setCongr heq : (sphere (0 : ℂ) 1) ≃ₜ _)
  let f : Circle → Circle := fun z => (sphere (0 : ℂ) 1).restrictPreimage
    (fun w : ℂ => w ^ d) (H z)
  have hf : IsCoveringMap f := hc.comp_homeomorph H
  have he : (circlePower (d : ℤ) : Circle → Circle) = f := by
    funext z
    apply Circle.ext
    change ((z ^ (d : ℤ) : Circle) : ℂ) = (z : ℂ) ^ d
    simp
  exact he ▸ hf

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E] [T2Space E]
  {p : E → X}

/-- A simple closed power lift of a simple curve is an actual connected component of
the preimage of that curve. -/
theorem range_eq_connectedComponentIn_of_simple_power (cov : IsCoveringMap p)
    {α : C(Circle, E)} {β : C(Circle, X)} {d : ℕ} (hd : 0 < d)
    (hβ : Injective β)
    (hproj : ∀ z, p (α z) = β (circlePower (d : ℤ) z)) :
    range α = connectedComponentIn (p ⁻¹' range β) (α 1) := by
  let T := p ⁻¹' range β
  let q : T → range β := (range β).restrictPreimage p
  have hq : IsCoveringMap q := (cov.isCoveringMapOn.mono (subset_univ _)).isCoveringMap_restrictPreimage
  let H := (β.continuous.isClosedEmbedding hβ).isEmbedding.toHomeomorph
  let a : Circle → T := fun z => ⟨α z, ⟨circlePower (d : ℤ) z, (hproj z).symm⟩⟩
  have ha : Continuous a := α.continuous.subtype_mk _
  have heq : q ∘ a = H ∘ circlePower (d : ℤ) := funext fun z => Subtype.ext (hproj z)
  have hqa : IsLocalHomeomorph (q ∘ a) := by
    rw [heq]
    exact H.isLocalHomeomorph.comp (isCoveringMap_circlePower hd).isLocalHomeomorph
  have hcl : IsClopen (range a) :=
    ⟨(isCompact_range ha).isClosed, (hqa.of_comp hq.isLocalHomeomorph ha).isOpenMap.isOpen_range⟩
  have hm : a 1 ∈ range a := mem_range_self 1
  have hcomp : range a = connectedComponent (a 1) :=
    Subset.antisymm ((isConnected_range ha).2.subset_connectedComponent hm)
      (hcl.connectedComponent_subset hm)
  rw [connectedComponentIn_eq_image (a 1).2, ← hcomp, ← range_comp]
  rfl

end Thurston

