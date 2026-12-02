module

public import Thurston.Obstruction.MarkedParallelLiftAnnuli
public import Thurston.Topology.ModFinite

@[expose] public section

/-! # Geometric matrix finiteness on the actual marked pullback chain -/

open Set Function SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

open LZBridge

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : LocalMap S} {A : Finset S}

/-- Every geometric matrix entry is finite if the target class has a
conformal annulus in the initial marked structure and the source marked
complement has a disc cover. Holomorphy is used on the pullback chain. -/
theorem tsum_inv_degree_geometricLiftsInClass_lt_top_of_markedChain
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    (p₀ : puncturedOpens ((M 0).markImage A))
    {π : ℂ → (M k).carrier} (hπ : MS.IsHoloDiscCover ((M k).markImage A : Set _) π)
    (α β : CurveRep A)
    (D : ConfAnnulus (puncturedOpens ((M 0).markImage A)))
    (hD : D.HasCore (((M 0).puncturedMarking A : C(_, _)).comp β.loop)) :
    (∑' L : GeometricLiftsInClass hA k α β, ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) < ⊤ := by
  have hbound := tsum_geometric_mod_div_degree_le_markedMod hf hsing hA hc p₀ hπ
    α (fun _ : Unit => β) (fun _ => D) (fun _ => hD)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let e : GeometricLiftsInClass hA k α β ≃ (Σ _ : Unit, GeometricLiftsInClass hA k α β) :=
    ⟨fun L => ⟨(), L⟩, Sigma.snd, fun _ => rfl, by rintro ⟨⟨⟩, L⟩; rfl⟩
  have hweighted : (∑' L : GeometricLiftsInClass hA k α β,
      D.mod * ((L.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹) ≤
        SimpleClass.mod (M k) (Quotient.mk _ α) :=
    (e.tsum_eq (fun L => D.mod * ((L.2.1.choose.degree : ℕ) : ℝ≥0∞)⁻¹)).trans_le hbound
  have hfin : SimpleClass.mod (M k) (Quotient.mk _ α) < ⊤ :=
    curveMod_lt_top_puncturedOpens hπ _
      (isEssentialLoop_comp_homeomorph ((M k).puncturedMarking A) α.essential)
      (not_isPeripheralLoop_puncturedMarking (M k) α.nonperipheral)
  rw [ENNReal.tsum_mul_left] at hweighted
  have hm : D.mod ≠ 0 := by
    rw [D.mod_eq]
    exact (ENNReal.ofReal_pos.2 (div_pos (Real.log_pos ((one_lt_div D.pos).2 D.lt)) Real.two_pi_pos)).ne'
  by_contra! h
  rw [top_unique h, ENNReal.mul_top hm] at hweighted
  exact hfin.ne (top_unique hweighted)

end Thurston
