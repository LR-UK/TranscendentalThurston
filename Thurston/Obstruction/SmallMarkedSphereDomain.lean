module

public import Thurston.Obstruction.SmallMarkedSphereCover
public import Thurston.Obstruction.TotalSphereModel

@[expose] public section

/-! # Infinite coverings over spheres with at most two marks -/

open Set Function Metric Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

local instance instChartedSpaceComplexOnePointSmallSphereDomain :
    ChartedSpace ℂ (OnePoint ℂ) := OnePoint.instChartedSpace
local notation "Sphere" => OnePoint ℂ

private theorem simplyConnected_sphere_compl_small
    (B : Finset Sphere) (hB : B.card < 2) : SimplyConnectedSpace ↥((B : Set Sphere)ᶜ) := by
  have hSmall : B.card = 0 ∨ B.card = 1 := by omega
  rcases hSmall with hEmpty | hOne
  · have he := Finset.card_eq_zero.1 hEmpty
    subst B
    let e := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
    letI : SimplyConnectedSpace Sphere := e.toHomotopyEquiv.simplyConnectedSpace
    let j : ↥((↑(∅ : Finset Sphere) : Set Sphere)ᶜ) ≃ₜ Sphere :=
      (Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ Sphere)
    exact j.toHomotopyEquiv.simplyConnectedSpace
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hOne
    obtain ⟨a, ha⟩ := exists_ne b
    obtain ⟨e, -, he⟩ := exists_sphere_coords_zero_infty ha
    let j : ↥((↑({b} : Finset Sphere) : Set Sphere)ᶜ) ≃ₜ ↥({OnePoint.infty}ᶜ : Set Sphere) :=
      e.toHomeomorph.subtype (fun z => by
        simp only [Finset.coe_singleton, mem_compl_iff, mem_singleton_iff, ← he]
        change ¬ z = b ↔ ¬ e z = e b
        exact not_congr ⟨fun h => congrArg e h, fun h => e.injective h⟩)
    exact (j.trans sphereAffineHomeomorph.symm).toHomotopyEquiv.simplyConnectedSpace

/-- An infinite-degree regular holomorphic covering from a proper
domain in a sphere to a marked sphere forces at least three marks
if its source avoids an equally large marking. -/
theorem three_le_card_of_genus_zero_infinite_cover
    {S Y : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hS : HasGenus S 0) (hY : HasGenus Y 0) (A : Finset S) (B : Finset Y)
    (hCard : B.card = A.card) (U : TopologicalSpace.Opens Y)
    (hProper : (U : Set Y) ≠ univ) (hDisjoint : Disjoint (U : Set Y) (B : Set Y))
    (hConn : IsPathConnected (U : Set Y)) {g : Y → S}
    (hHol : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U)
    {p : U → puncturedOpens A} (hp : IsCoveringMap p) (hRead : ∀ z, (p z : S) = g z)
    (hInf : ∀ y, (p ⁻¹' {y}).Infinite) : 3 ≤ A.card := by
  classical
  obtain ⟨t₀⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hS
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : LocallyPathConnectedSpace (puncturedOpens A) := (puncturedOpens A).isOpen.locallyPathConnectedSpace
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hConn
  have : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  by_contra! hSmall
  have hTwo : 2 ≤ A.card := by
    by_contra! hOne
    let C := A.image t₀
    have hC : C.card = A.card := Finset.card_image_of_injective A t₀.injective
    let e : puncturedOpens A ≃ₜ ↥((C : Set Sphere)ᶜ) := t₀.toHomeomorph.subtype (fun z => by
      change z ∉ (A : Set S) ↔ t₀ z ∉ (C : Set Sphere)
      simp [C])
    letI : SimplyConnectedSpace ↥((C : Set Sphere)ᶜ) :=
      simplyConnected_sphere_compl_small C (hC ▸ hOne)
    let : LocallyPathConnectedSpace ↥((C : Set Sphere)ᶜ) :=
      C.finite_toSet.isClosed.isOpen_compl.locallyPathConnectedSpace
    have hInject := injective_covering_of_simply_connected_base (hp.homeomorph_comp e)
    let z : U := ⟨hConn.nonempty.choose, hConn.nonempty.choose_spec⟩
    obtain ⟨x, hx, w, hw, hne⟩ := (hInf (p z)).nontrivial
    exact hne (hInject (congrArg e (hx.trans hw.symm)))
  have hA2 : A.card = 2 := by omega
  obtain ⟨a, b, hab, hA⟩ := Finset.card_eq_two.1 hA2
  obtain ⟨t₁, ht₁a, ht₁b⟩ := exists_sphere_coords_zero_infty (t₀.injective.ne hab)
  let t := t₀.trans t₁
  have htA (z : S) : z ∈ (A : Set S) ↔ t z ∈ sphereEnds := by
    simp only [hA, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      sphereEnds]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl ht₁a
      · exact Or.inr ht₁b
    · rintro (he | he)
      · exact Or.inl (t.injective (he.trans ht₁a.symm))
      · exact Or.inr (t.injective (he.trans ht₁b.symm))
  let jT : puncturedOpens A ≃ₜ PuncturedComplex :=
    (t.toHomeomorph.subtype (fun z => not_congr (htA z))).trans puncturedComplexSphere.symm
  have hjT (z : puncturedOpens A) : ((jT z : ℂ) : Sphere) = t z :=
    congrArg Subtype.val (puncturedComplexSphere.apply_symm_apply
      (t.toHomeomorph.subtype (fun z => not_congr (htA z)) z))
  have hNu : ¬ univ ⊆ (U : Set Y) := fun h => hProper (eq_univ_of_univ_subset h)
  obtain ⟨v, -, hv⟩ := Set.not_subset.mp hNu
  obtain ⟨s₀⟩ := exists_biholomorphic_sphere_of_hasGenus_zero hY
  obtain ⟨w, hw⟩ := exists_ne (s₀ v)
  obtain ⟨s₁, -, hs₁⟩ := exists_sphere_coords_zero_infty hw
  let s := s₀.trans s₁
  have hsv : s v = OnePoint.infty := hs₁
  let d (z : ℂ) : Y := s.symm (z : Sphere)
  have hd : Continuous d := s.symm.continuous.comp OnePoint.continuous_coe
  let D := d ⁻¹' (U : Set Y)
  have hD : IsOpen D := U.isOpen.preimage hd
  have hFin (z : U) : s z ≠ OnePoint.infty := by
    rw [← hsv]
    exact fun he => hv (s.injective he ▸ z.2)
  have hAff (z : U) : ((OnePoint.affineChart (s z) : ℂ) : Sphere) = s z := by
    obtain ⟨w, he⟩ := OnePoint.ne_infty_iff_exists.mp (hFin z)
    rw [← he, OnePoint.affineChart_coe]
  have hDInv (z : U) : OnePoint.affineChart (s z) ∈ D := by
    change s.symm ((OnePoint.affineChart (s z) : ℂ) : Sphere) ∈ (U : Set Y)
    rw [hAff, s.symm_apply_apply]
    exact z.2
  let jD : D ≃ₜ U :=
    { toFun := fun z => ⟨d z, z.2⟩
      invFun := fun z => ⟨OnePoint.affineChart (s z), hDInv z⟩
      left_inv := fun z => Subtype.ext (by
        change OnePoint.affineChart (s (s.symm ((z : ℂ) : Sphere))) = (z : ℂ)
        rw [s.apply_symm_apply, OnePoint.affineChart_coe])
      right_inv := fun z => Subtype.ext (by
        change s.symm ((OnePoint.affineChart (s z) : ℂ) : Sphere) = (z : Y)
        rw [hAff, s.symm_apply_apply])
      continuous_toFun := (hd.comp continuous_subtype_val).subtype_mk (fun z : D => z.2)
      continuous_invFun := (OnePoint.affineChart.continuousOn.comp_continuous
        (s.continuous.comp continuous_subtype_val) (fun z => by
          rw [OnePoint.affineChart_source]
          exact hFin z)).subtype_mk hDInv }
  have hDC : IsPathConnected D := isPathConnected_iff_pathConnectedSpace.2
    (jD.symm.surjective.pathConnectedSpace jD.symm.continuous)
  let F (z : ℂ) := OnePoint.affineChart (t (g (d z)))
  have hF (z : D) : F z = (jT (p (jD z)) : ℂ) := by
    have he := hjT (p (jD z))
    rw [hRead] at he
    change ((jT (p (jD z)) : ℂ) : Sphere) = t (g (d z)) at he
    change OnePoint.affineChart (t (g (d z))) = _
    rw [← he, OnePoint.affineChart_coe]
  have hF0 (z : ℂ) (hz : z ∈ D) : F z ≠ 0 := by
    rw [hF ⟨z, hz⟩]
    exact (jT (p (jD ⟨z, hz⟩))).2
  have hFd (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ F z := by
    have hAffSource : t (g (d z)) ∈ (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ).source := by
      have he := (hRead (jD ⟨z, hz⟩)).symm
      change g (d z) = (p (jD ⟨z, hz⟩) : S) at he
      rw [OnePoint.affineChart_source, he, ← hjT]
      exact OnePoint.coe_ne_infty _
    have hAtlas : (OnePoint.affineChart : OpenPartialHomeomorph Sphere ℂ) ∈ atlas ℂ Sphere := by
      rw [← OnePoint.chartAt_coe (0 : ℂ)]
      exact chart_mem_atlas _ _
    have hd' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d z :=
      (s.symm.contMDiff.mdifferentiableAt (by simp)).comp z
        (OnePoint.contMDiff_coe.mdifferentiableAt (by simp))
    have hg' := (hHol (d z) hz).mdifferentiableAt (U.isOpen.mem_nhds hz)
    have ht' := (t.contMDiff.mdifferentiableAt (by simp)).comp z (hg'.comp z hd')
    exact ((mdifferentiableAt_atlas hAtlas hAffSource).comp z ht').differentiableAt
  let P (z : D) : PuncturedComplex := ⟨F z, hF0 z z.2⟩
  have heq : P = (jT ∘ p) ∘ jD := funext fun z => Subtype.ext (hF z)
  have hPC : IsCoveringMap P := by rw [heq]; exact (hp.homeomorph_comp jT).comp_homeomorph jD
  let u : PuncturedComplex := PuncturedComplex.one
  have hPI : (P ⁻¹' {u}).Infinite := by
    apply ((hInf (jT.symm u)).image jD.symm.injective.injOn).mono
    rintro _ ⟨z, hz, rfl⟩
    change p z = jT.symm u at hz
    change P (jD.symm z) = u
    rw [heq, Function.comp_apply, jD.apply_symm_apply, Function.comp_apply, hz, jT.apply_symm_apply]
  have hFull := eq_univ_of_infinite_covering_puncturedComplex hD hDC hFd hF0 hPC hPI
  have hBsmall : (B : Set Y) ⊆ {v} := by
    intro x hx
    by_contra hn
    have hxv : x ≠ v := hn
    have hsx : s x ≠ OnePoint.infty := fun h => hxv (s.injective (h.trans hsv.symm))
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hsx
    have hzD : z ∈ D := hFull.symm ▸ mem_univ z
    have hxU : x ∈ U := by
      change s.symm (z : Sphere) ∈ (U : Set Y) at hzD
      rwa [hz, s.symm_apply_apply] at hzD
    exact Set.disjoint_left.mp hDisjoint hxU hx
  have hB : B.card ≤ ({v} : Finset Y).card := Finset.card_le_card fun x hx => by
    simpa only [Set.mem_singleton_iff, Finset.mem_singleton] using hBsmall (show x ∈ (B : Set Y) from hx)
  simp [hCard, hA2] at hB

end Thurston

