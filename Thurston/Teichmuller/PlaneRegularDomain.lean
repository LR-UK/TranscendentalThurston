module

public import Thurston.PartialMap.DiscreteMarkedFibres
public import Thurston.Teichmuller.RegularDomainCover
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! # The regular domain of a one-puncture sphere map is connected -/

open Set Topology Filter SurfaceDynamics
noncomputable section

namespace Thurston

local notation "Sphere" => OnePoint ℂ

/-- In the affine coordinate the regular domain is the complement of
a countable set, so it is path connected. -/
theorem isPathConnected_regDomain_of_plane
    {f : LocalMap Sphere} (hsource : (f.source : Set Sphere) = {OnePoint.infty}ᶜ)
    (hdiscrete : ∀ x ∈ (f.source : Set Sphere), ∀ᶠ y in 𝓝[≠] x, f.totalize y ≠ f.totalize x)
    {B : Set Sphere} (hB : B.Countable) :
    IsPathConnected (regDomain f B) := by
  let E : Set Sphere := (f.source : Set Sphere) ∩ f.totalize ⁻¹' B
  let C : Set ℂ := (OnePoint.some : ℂ → Sphere) ⁻¹' E
  have hE : E.Countable := f.countable_marked_fibres_of_eventually_ne hdiscrete hB
  have hC : C.Countable := hE.preimage OnePoint.coe_injective
  have hPath : IsPathConnected Cᶜ := hC.isPathConnected_compl_of_one_lt_rank (by simp)
  have himage : (OnePoint.some : ℂ → Sphere) '' Cᶜ = regDomain f B := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzs : (z : Sphere) ∈ (f.source : Set Sphere) := by
        rw [hsource]
        exact OnePoint.coe_ne_infty z
      exact ⟨hzs, fun hzB => hz ⟨hzs, hzB⟩⟩
    · intro hx
      have hne : x ≠ OnePoint.infty := by simpa only [hsource, mem_compl_iff, mem_singleton_iff] using hx.1
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
      exact ⟨z, fun hz => hx.2 hz.2, rfl⟩
  rw [← himage]
  exact hPath.image OnePoint.continuous_coe

/-- An infinite unmarked fibre on the plane belongs to a single
regular component, the hypothesis for strict pullback contraction. -/
theorem exists_infinite_regular_component_fibre_of_plane
    {f : LocalMap Sphere} (hsource : (f.source : Set Sphere) = {OnePoint.infty}ᶜ)
    (hdiscrete : ∀ x ∈ (f.source : Set Sphere), ∀ᶠ y in 𝓝[≠] x, f.totalize y ≠ f.totalize x)
    {B : Set Sphere} (hB : B.Countable) {y : Sphere} (hy : y ∉ B)
    (hinf : ((f.source : Set Sphere) ∩ f.totalize ⁻¹' {y}).Infinite) :
    ∃ x₀ : Sphere, {x | x ∈ connectedComponentIn (regDomain f B) x₀ ∧ f.totalize x = y}.Infinite := by
  have hConn := (isPathConnected_regDomain_of_plane hsource hdiscrete hB).isConnected
  obtain ⟨x₀, hx₀⟩ := hConn.nonempty
  refine ⟨x₀, ?_⟩
  rw [hConn.isPreconnected.connectedComponentIn hx₀]
  apply hinf.mono
  intro x hx
  have hVal : f.totalize x = y := hx.2
  have hxB : f.totalize x ∉ B := by rwa [hVal]
  exact ⟨⟨hx.1, hxB⟩, hVal⟩

end Thurston
