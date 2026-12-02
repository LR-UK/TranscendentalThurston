module

public import Thurston.Obstruction.SmallMarkedSphereCover

@[expose] public section

/-! # Excluding two marked points for a parabolic-source cover -/

open Set Filter Function Topology SurfaceDynamics
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

local instance instChartedSpaceComplexOnePointTwoMarkExclusion :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

/-- In independent source and target coordinates the two finite
markings have the same size. For an infinite-degree holomorphic
map from the plane, that common size is at least three. -/
theorem three_le_card_of_parabolic_source_cover
    {g : LocalMap Sphere} (hsource : (g.source : Set Sphere) = {OnePoint.infty}ᶜ)
    (hg : Continuous g.map) (hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g.totalize (g.source : Set Sphere))
    (B C : Finset Sphere) (hCard : C.card = B.card) (hs : g.singularValues ⊆ (B : Set Sphere))
    (hForward : ∀ x ∈ (C : Set Sphere), x ∈ (g.source : Set Sphere) → g.totalize x ∈ (B : Set Sphere))
    (hd : ∀ x ∈ (g.source : Set Sphere), ∀ᶠ z in 𝓝[≠] x, g.totalize z ≠ g.totalize x)
    {y : Sphere} (hy : y ∉ B)
    (hInf : ((g.source : Set Sphere) ∩ g.totalize ⁻¹' {y}).Infinite) : 3 ≤ B.card := by
  classical
  have hTwo := two_le_card_of_sphere_infinite_regular_cover hsource B hs hd hy hInf
  by_contra! hn
  have hB2 : B.card = 2 := by omega
  obtain ⟨a, b, hab, hB⟩ := Finset.card_eq_two.1 hB2
  obtain ⟨E, hEa, hEb⟩ := exists_sphere_coords_zero_infty hab
  have hMem (z : Sphere) : z ∈ (B : Set Sphere) ↔ E z ∈ sphereEnds := by
    simp only [hB, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      sphereEnds, ← hEa, ← hEb]
    change z = a ∨ z = b ↔ E z = E a ∨ E z = E b
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg E h)
      · exact Or.inr (congrArg E h)
    · rintro (h | h)
      · exact Or.inl (E.injective h)
      · exact Or.inr (E.injective h)
  let jB : ↥((B : Set Sphere)ᶜ) ≃ₜ PuncturedComplex :=
    (E.toHomeomorph.subtype (fun z => not_congr (hMem z))).trans puncturedComplexSphere.symm
  have hjB (z : ↥((B : Set Sphere)ᶜ)) : ((jB z : ℂ) : Sphere) = E z := by
    exact congrArg Subtype.val (puncturedComplexSphere.apply_symm_apply
      (E.toHomeomorph.subtype (fun z => not_congr (hMem z)) z))
  let V := regDomain g (B : Set Sphere)
  let D := (fun z : ℂ => (z : Sphere)) ⁻¹' V
  have hsV (v : V) : (v : Sphere) ≠ OnePoint.infty := by
    have hv := v.2.1
    simpa only [hsource, mem_compl_iff, mem_singleton_iff] using hv
  have hAff (v : V) : ((OnePoint.affineChart (v : Sphere) : ℂ) : Sphere) = v := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hsV v)
    rw [← hz, OnePoint.affineChart_coe]
  have hDinv (v : V) : OnePoint.affineChart (v : Sphere) ∈ D := by
    change ((OnePoint.affineChart (v : Sphere) : ℂ) : Sphere) ∈ V
    rw [hAff]
    exact v.2
  let jD : D ≃ₜ V :=
    { toFun := fun z => ⟨((z : ℂ) : Sphere), z.2⟩
      invFun := fun v => ⟨OnePoint.affineChart (v : Sphere), hDinv v⟩
      left_inv := fun z => Subtype.ext (OnePoint.affineChart_coe (z : ℂ))
      right_inv := fun v => Subtype.ext (hAff v)
      continuous_toFun := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuousOn_iff_continuous_domRestrict.1
          (OnePoint.affineChart.continuousOn.mono
            (show V ⊆ (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ).source from
              fun v hv => by rw [OnePoint.affineChart_source]; exact hsV ⟨v, hv⟩))).subtype_mk hDinv }
  have hD : IsOpen D :=
    (isOpen_regDomain hg B.finite_toSet.isClosed).preimage OnePoint.continuous_coe
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_regDomain_of_plane hsource hd B.finite_toSet.countable)
  letI : PathConnectedSpace D := jD.symm.surjective.pathConnectedSpace jD.symm.continuous
  have hDC : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  let G (z : V) : ↥((B : Set Sphere)ᶜ) := ⟨g.totalize z, z.2.2⟩
  let p (z : ℂ) := OnePoint.affineChart (E (g.totalize (z : Sphere)))
  have hProj (z : D) : p z = (jB (G (jD z)) : ℂ) := by
    have h := hjB (G (jD z))
    change ((jB (G (jD z)) : ℂ) : Sphere) = E (g.totalize ((z : ℂ) : Sphere)) at h
    unfold p
    rw [← h, OnePoint.affineChart_coe]
  have hp0 (z : ℂ) (hz : z ∈ D) : p z ≠ 0 := hProj ⟨z, hz⟩ ▸ (jB (G (jD ⟨z, hz⟩))).2
  have hCover : IsCoveringMap (fun z : D => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)) := by
    have hEq : (fun z : D => (⟨p z, hp0 z z.2⟩ : PuncturedComplex)) = (jB ∘ G) ∘ jD :=
      funext fun z => Subtype.ext (hProj z)
    rw [hEq]
    exact ((isCoveringMap_regularDomain_endpoint g hs).homeomorph_comp jB).comp_homeomorph jD
  have hpd (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ p z := by
    have hs : (z : Sphere) ∈ (g.source : Set Sphere) := hz.1
    have hC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => (z : Sphere)) z :=
      OnePoint.contMDiff_coe.mdifferentiableAt (by simp)
    have hM := (hHol (z : Sphere) hs).mdifferentiableAt (g.source.isOpen.mem_nhds hs)
    have hE := (E.contMDiff.mdifferentiableAt (by simp)).comp z (hM.comp z hC)
    have hOut : E (g.totalize (z : Sphere)) ∈ (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ).source := by
      rw [OnePoint.affineChart_source, ← show ((jB (G (jD ⟨z, hz⟩)) : ℂ) : Sphere) =
        E (g.totalize (z : Sphere)) from hjB (G (jD ⟨z, hz⟩))]
      exact OnePoint.coe_ne_infty _
    have hAtlas : (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ) ∈ atlas ℂ Sphere := by
      rw [← OnePoint.chartAt_coe (0 : ℂ)]
      exact chart_mem_atlas _ _
    exact ((mdifferentiableAt_atlas hAtlas hOut).comp z hE).differentiableAt
  let y₀ : ↥((B : Set Sphere)ᶜ) := ⟨y, hy⟩
  let I := (g.source : Set Sphere) ∩ g.totalize ⁻¹' {y}
  let P (z : D) : PuncturedComplex := ⟨p z, hp0 z z.2⟩
  have hPInf : (P ⁻¹' {jB y₀}).Infinite := by
    have hVal (x : I) : g.totalize x = y := x.2.2
    let lift (x : I) : V := ⟨x, x.2.1, fun h => hy (hVal x ▸ h)⟩
    have hProj' (x : I) : P (jD.symm (lift x)) = jB y₀ := by
      apply Subtype.ext
      change p (jD.symm (lift x)) = _
      rw [hProj, jD.apply_symm_apply]
      exact congrArg (fun w => (jB w : ℂ)) (Subtype.ext (hVal x))
    let F (x : I) : P ⁻¹' {jB y₀} := ⟨jD.symm (lift x), hProj' x⟩
    letI : Infinite I := hInf.to_subtype
    exact Set.infinite_coe_iff.1 (Infinite.of_injective F fun x x' h => by
      apply Subtype.ext
      exact congrArg (fun z : V => (z : Sphere)) (jD.symm.injective (congrArg Subtype.val h)))
  have hFull := eq_univ_of_infinite_covering_puncturedComplex hD hDC hpd hp0 hCover hPInf
  have hAll (x : Sphere) (hx : x ∈ (g.source : Set Sphere)) : x ∈ V := by
    have hx' : x ≠ OnePoint.infty := by simpa only [hsource, mem_compl_iff, mem_singleton_iff] using hx
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx'
    have hz : z ∈ D := hFull.symm ▸ mem_univ z
    exact hz
  have hCsub : C ⊆ {OnePoint.infty} := by
    intro x hx
    by_contra hn
    have hsx : x ∈ (g.source : Set Sphere) := by simpa [hsource] using hn
    exact (hAll x hsx).2 (hForward x hx hsx)
  have hLe := Finset.card_le_card hCsub
  simp only [Finset.card_singleton, hCard, hB2] at hLe
  omega

end Thurston

