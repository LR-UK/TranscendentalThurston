module

public import Thurston.Levy.FilledPowerMaps

@[expose] public section

/-! # Separation of the filled compactification of a finite cover -/

open Set Filter Function Metric Topology TauCeti
noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The filled covering surface is Hausdorff. Its different ends
are disjoint, and the map to the filled base separates every end
from every ordinary point. -/
theorem t2Space_punctureFilling_of_power_models
    {E B I J : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    (φ : I → 𝔻* → E) (ψ : J → 𝔻* → B)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise (Disjoint on fun i => range (φ i)))
    [T2Space (PunctureFilling ψ)]
    {p : E → B} (hp : Continuous p) (κ : I → J)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hPower : ∀ i z, p (φ i z) = ψ (κ i) (puncturedDiscPow (hd i).ne' z)) :
    T2Space (PunctureFilling φ) := by
  let F := PunctureFilling.map (φ := φ) (φ' := ψ) p κ
  have hF : Continuous F := (continuous_filling_map_of_power_models φ ψ hp κ d hd hPower).1
  let G := F ∘ PunctureFilling.incl φ
  let H := comap ((↑) : 𝔻* → ℂ) (𝓝 0)
  apply PunctureFilling.t2Space (fun i => (hφ i).continuous) (fun i => (hφ i).isOpenMap)
  · intro i x
    apply disjoint_of_map (f := G)
    have hx : Tendsto G (𝓝 x) (𝓝 (G x)) :=
      (hF.comp PunctureFilling.continuous_incl).continuousAt
    have hi : Tendsto G (map (φ i) H) (𝓝 (F (PunctureFilling.center φ i))) := by
      rw [Tendsto, map_map]
      exact hF.continuousAt.tendsto.comp (PunctureFilling.tendsto_incl_comp_nhds_center i)
    have he : G x ≠ F (PunctureFilling.center φ i) := by
      change F (PunctureFilling.incl φ x) ≠ F (PunctureFilling.center φ i)
      rw [show F (PunctureFilling.incl φ x) = PunctureFilling.incl ψ (p x) from
          PunctureFilling.map_incl p κ x,
        show F (PunctureFilling.center φ i) = PunctureFilling.center ψ (κ i) from
          PunctureFilling.map_center p κ i]
      exact PunctureFilling.incl_ne_center _ _
    exact (disjoint_nhds_nhds.2 he).mono hx hi
  · intro i j hij
    exact disjoint_of_disjoint_of_mem (hsep hij)
      (mem_map.2 (Eventually.of_forall fun z => mem_range_self z))
      (mem_map.2 (Eventually.of_forall fun z => mem_range_self z))

end Thurston
