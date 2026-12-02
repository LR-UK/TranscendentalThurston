module

public import Thurston.MS.HoloDiscCover
public import RiemannDynamics.Uniformization.HyperbolicSurface

@[expose] public section

/-! # Existence of a holomorphic disc covering of a hyperbolic punctured surface

Let `X` be a complex manifold of dimension one and `U ⊆ X` open, connected and hyperbolic in
the sense of RiemannDynamics (`RiemannDynamics.IsHyperbolic`: the universal path cover is
biholomorphic to the unit disc). Composing the inverse biholomorphism `E.symm` from the disc to the
path cover with the covering projection and the inclusion `U ↪ X` gives a map `π : ℂ → X`
(`discCoverMap`) with `IsHoloDiscCover Uᶜ π` (`isHoloDiscCover_discCoverMap`). For a closed
`A ⊆ X` with hyperbolic connected complement this gives `exists_isHoloDiscCover`.
-/

open Set Metric Filter Topology Complex TopologicalSpace RiemannDynamics
open scoped Manifold ContDiff

namespace Thurston.MS

/-- Eventual statements on an open subset transfer to the ambient space. -/
theorem eventually_nhds_of_opens {M : Type*} [TopologicalSpace M] (U : Opens M) {u : U}
    {P : U → Prop} (h : ∀ᶠ v in 𝓝 u, P v) :
    ∀ᶠ z in 𝓝 (u : M), ∀ hz : z ∈ U, P ⟨z, hz⟩ := by
  rw [← U.isOpenEmbedding'.map_nhds_eq u, eventually_map]
  filter_upwards [h] with v hv _ using hv

/-- The projection of the universal path cover is analytic. -/
theorem contMDiff_pathCoverProj {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] (x₀ : M) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (pathCoverProj x₀) := by
  intro pc
  obtain ⟨e, he, f, hf, hpc, hp, hall, hcomm⟩ := exists_charts_pathCoverProj_comm x₀ pc
  have hA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e pc := contMDiffAt_of_mem_maximalAtlas he hpc
  have hepc : e pc ∈ f.target := by rw [← hcomm pc hpc]; exact f.map_source hp
  have hB : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f.symm (e pc) :=
    contMDiffAt_symm_of_mem_maximalAtlas hf hepc
  refine (hB.comp pc hA).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hpc] with qc hqc
  simp only [Function.comp_apply, ← hcomm qc hqc, f.left_inv (hall qc hqc)]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open Classical in
/-- The disc covering map of a hyperbolic open set `U ⊆ X`: the inverse of the uniformizing
biholomorphism `E`, followed by the projection of the path cover and the inclusion `U ↪ X`.
Outside the disc it takes the value `y₀`. -/
noncomputable def discCoverMap (U : Opens X) {y₀ : U}
    (E : PathCover y₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥unitDiscOpens) (w : ℂ) : X :=
  if hw : w ∈ ball (0 : ℂ) 1 then ((pathCoverProj y₀ (E.symm ⟨w, hw⟩) : U) : X) else (y₀ : X)

theorem discCoverMap_coe (U : Opens X) {y₀ : U}
    (E : PathCover y₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥unitDiscOpens) (v : ↥unitDiscOpens) :
    discCoverMap U E (v : ℂ) = ((pathCoverProj y₀ (E.symm v) : U) : X) := by
  unfold discCoverMap; exact dite_eq_left (show (v : ℂ) ∈ ball (0 : ℂ) 1 from v.2)

/-- **The disc covering map of a hyperbolic open set is a holomorphic disc covering.** -/
theorem isHoloDiscCover_discCoverMap [IsManifold 𝓘(ℂ) ω X] (U : Opens X) [ConnectedSpace U] {y₀ : U}
    (E : PathCover y₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ↥unitDiscOpens) :
    IsHoloDiscCover (U : Set X)ᶜ (discCoverMap U E) := by
  classical
  have hπ : ∀ v : ↥unitDiscOpens,
      discCoverMap U E (v : ℂ) = ((pathCoverProj y₀ (E.symm v) : U) : X) :=
    discCoverMap_coe U E
  refine ⟨fun w hw => ?_, fun y hy => ?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · -- `not_mem`
    rw [hπ ⟨w, mem_ball_zero_iff.2 hw⟩]
    exact fun h => h (pathCoverProj y₀ (E.symm _)).2
  · -- `surj`
    have hyU : y ∈ U := not_not.1 hy
    have : LocallyPathConnectedSpace U := ChartedSpace.locallyPathConnectedSpace ℂ U
    have : PathConnectedSpace U := PathConnectedSpace.of_locallyPathConnectedSpace
    let pc : PathCover y₀ :=
      ⟨⟨y, hyU⟩, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ _)⟩
    refine ⟨(E pc : ℂ), mem_ball_zero_iff.1 (E pc).2, ?_⟩
    rw [hπ, E.symm_apply_apply]
    rfl
  · -- `isCoveringMapOn`
    rw [compl_compl]
    have hmem : ∀ x : ball (0 : ℂ) 1, discCoverMap U E x ∈ (U : Set X) := fun x =>
      (hπ ⟨x, x.2⟩) ▸ (pathCoverProj y₀ (E.symm _)).2
    refine IsCoveringMapOn.of_isCoveringMap_subtype U.isOpen hmem ?_
    have hcov : IsCoveringMap (pathCoverProj y₀ ∘ E.toHomeomorph.symm) :=
      (pathCoverProj_isCoveringMap y₀).comp_homeomorph _
    have heq : (fun x : ball (0 : ℂ) 1 => (⟨discCoverMap U E x, hmem x⟩ : (U : Set X))) =
        fun x : ↥unitDiscOpens => (pathCoverProj y₀ ∘ E.toHomeomorph.symm) x := by
      funext x
      exact Subtype.ext (hπ ⟨x, x.2⟩)
    rw [heq]
    exact hcov
  · -- `mdiff`
    have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
        (fun v : ↥unitDiscOpens => ((pathCoverProj y₀ (E.symm v) : U) : X)) :=
      contMDiff_subtype_val.comp ((contMDiff_pathCoverProj y₀).comp E.symm.contMDiff)
    have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ↥unitDiscOpens => discCoverMap U E v)
        ⟨w, mem_ball_zero_iff.2 hw⟩ := by
      rw [funext hπ]
      exact hg.contMDiffAt
    exact (contMDiffAt_subtype_iff.1 h1).mdifferentiableAt (by simp)
  · -- `localInv`
    set u : ↥unitDiscOpens := ⟨w, mem_ball_zero_iff.2 hw⟩ with hu
    set pc := E.symm u with hpcdef
    obtain ⟨e, he, f, hf, hpc, hp, hall, hcomm⟩ := exists_charts_pathCoverProj_comm y₀ pc
    have hπw : discCoverMap U E w = ((pathCoverProj y₀ pc : U) : X) := hπ u
    have hfy : f (pathCoverProj y₀ pc) ∈ e.target := by
      rw [hcomm pc hpc]; exact e.map_source hpc
    let s : X → ℂ := fun x =>
      if hx : x ∈ U then ((E (e.symm (f ⟨x, hx⟩)) : ↥unitDiscOpens) : ℂ) else 0
    have hsU : ∀ x : U, s x = ((E (e.symm (f x)) : ↥unitDiscOpens) : ℂ) := fun x =>
      dite_eq_left x.2
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [hπw]
      have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun x : U => s x) (pathCoverProj y₀ pc) := by
        rw [funext hsU]
        have hf' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (pathCoverProj y₀ pc) :=
          contMDiffAt_of_mem_maximalAtlas hf hp
        have he' : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (f (pathCoverProj y₀ pc)) :=
          contMDiffAt_symm_of_mem_maximalAtlas he hfy
        exact contMDiff_subtype_val.contMDiffAt.comp _
          (E.contMDiff.contMDiffAt.comp _ (he'.comp _ hf'))
      exact (contMDiffAt_subtype_iff.1 h1).mdifferentiableAt (by simp)
    · rw [hπw]
      have hev : ∀ᶠ y' in 𝓝 (pathCoverProj y₀ pc), y' ∈ f.source ∧ f y' ∈ e.target := by
        filter_upwards [f.open_source.mem_nhds hp,
          (f.continuousAt hp).preimage_mem_nhds (e.open_target.mem_nhds hfy)] with y' h1 h2
        exact ⟨h1, h2⟩
      filter_upwards [eventually_nhds_of_opens U hev,
        U.isOpen.mem_nhds (pathCoverProj y₀ pc).2] with x hx hxU
      obtain ⟨h1, h2⟩ := hx hxU
      have hsx := hsU ⟨x, hxU⟩
      refine ⟨?_, ?_⟩
      · rw [hsx]; exact mem_ball_zero_iff.1 (E _).2
      · rw [hsx, hπ, E.symm_apply_apply]
        have hq : e.symm (f ⟨x, hxU⟩) ∈ e.source := e.map_target h2
        have hinj : pathCoverProj y₀ (e.symm (f ⟨x, hxU⟩)) = ⟨x, hxU⟩ :=
          f.injOn (hall _ hq) h1 (by rw [hcomm _ hq, e.right_inv h2])
        rw [hinj]
    · have hev : ∀ᶠ v in 𝓝 u, E.symm v ∈ e.source :=
        E.symm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hpc)
      have hev' : ∀ᶠ z in 𝓝 w, ∀ hz : z ∈ unitDiscOpens, E.symm ⟨z, hz⟩ ∈ e.source :=
        eventually_nhds_of_opens unitDiscOpens hev
      filter_upwards [hev', isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)] with z hz hzb
      have hqc := hz hzb
      rw [show discCoverMap U E z = _ from hπ ⟨z, hzb⟩, hsU, hcomm _ hqc, e.left_inv hqc,
        E.apply_symm_apply]

/-- **Existence of a holomorphic disc covering** of the complement of a closed set `A` in a
Riemann surface, when that complement is connected and hyperbolic. -/
theorem exists_isHoloDiscCover [IsManifold 𝓘(ℂ) ω X] {A : Set X} (hA : IsClosed A)
    [ConnectedSpace ↥(⟨Aᶜ, hA.isOpen_compl⟩ : Opens X)]
    (hhyp : IsHyperbolic ↥(⟨Aᶜ, hA.isOpen_compl⟩ : Opens X)) :
    ∃ π : ℂ → X, IsHoloDiscCover A π := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(⟨Aᶜ, hA.isOpen_compl⟩ : Opens X))
  obtain ⟨E⟩ := hhyp y₀
  have h := isHoloDiscCover_discCoverMap _ E
  have hc : ((⟨Aᶜ, hA.isOpen_compl⟩ : Opens X) : Set X)ᶜ = A := compl_compl A
  rw [hc] at h
  exact ⟨_, h⟩

end Thurston.MS
