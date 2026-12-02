module

public import Thurston.Levy.PlanarSphereFilling
public import Thurston.Topology.GenusOfSphereFilling

@[expose] public section

/-! # A filled surface with a planar bordered core has genus zero -/

open Set Metric Topology Filter TauCeti LiZhongQC
noncomputable section

namespace Thurston

/-- If a closed disc filling has a planar bordered core, matching the
indexed cap circles, its filled surface is of genus zero. -/
theorem hasGenus_zero_of_planar_bordered_core
    {I X : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    {K : Set X} {L : Set ℂ} (F : ClosedDiscFilling I X K)
    (e : K ≃ₜ L) (C : I → Set ℂ)
    (hMatch : ∀ i (x : K), (x : X) ∈ F.boundary i ↔ (e x : ℂ) ∈ C i)
    (hL : IsCompact L) (hne : (interior L).Nonempty) (hconn : IsPreconnected (interior L))
    (hcl : L ⊆ closure (interior L)) (hJ : ∀ i, IsJordanCurve (C i))
    (hFront : frontier L = ⋃ i, C i)
    (hsep : Pairwise fun i j => Disjoint (C i) (C j))
    (hside : ∀ i x, x ∈ C i → ∃ W ∈ 𝓝 x, IsPreconnected (W \ L)) :
    HasGenus X 0 := by
  obtain ⟨r, hr, hball⟩ := hL.isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨i, hi, -, hOut, -, hSep⟩ := planar_core_outer_boundary_and_inner_caps C hL.isClosed
    (hne.mono interior_subset) hconn hcl hJ hFront hsep hside hr hball
  obtain ⟨G, hG⟩ := exists_planar_core_sphere_filling C i hL hne hJ hFront hsep hside hi hOut hSep
  let t := compactChartHomeomorph hL OnePoint.continuous_coe.continuousOn OnePoint.coe_injective.injOn
  let E := e.trans t
  have hE (i : I) (x : K) : (x : X) ∈ F.boundary i ↔
      (E x : OnePoint ℂ) ∈ G.boundary i := by
    rw [hG, hMatch i x]
    change (e x : ℂ) ∈ C i ↔ OnePoint.some (e x : ℂ) ∈ OnePoint.some '' C i
    constructor
    · exact mem_image_of_mem _
    · rintro ⟨z, hz, he⟩
      exact OnePoint.coe_injective he ▸ hz
  obtain ⟨H, -⟩ := exists_homeomorph_of_closed_disc_fillings F G E hE
  exact hasGenus_zero_of_homeomorph_onePoint_complex H

end Thurston
