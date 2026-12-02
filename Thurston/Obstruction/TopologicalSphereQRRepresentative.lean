module

public import Thurston.Obstruction.RationalSphereCoordinates
public import Thurston.Obstruction.RationalPostsingularSet
public import Thurston.PartialMap.CoordinateRepresentative
public import Thurston.Teichmuller.RegularDomainCover
public import Thurston.Teichmuller.LocalHolomorphicQC
public import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping

@[expose] public section

/-! # A quasiregular representative in independent sphere coordinates -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Classical
noncomputable section

namespace Thurston

local instance topologicalSphereQRChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ

private theorem isLocalPowerAt_postcompose_homeomorph
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {x : X} {d : ℕ} (h : IsLocalPowerAt f x d) (a : Y ≃ₜ Z) :
    IsLocalPowerAt (a ∘ f) x d := by
  obtain ⟨φ, ψ, hx, hMaps, hφ, hψ, hPow⟩ := TauCeti.isLocalPowerAt_iff.1 h
  apply TauCeti.isLocalPowerAt_iff.2
  refine ⟨φ, a.symm.toOpenPartialHomeomorph.trans ψ, hx, ?_, hφ, ?_, ?_⟩
  · intro y hy
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, comp_apply, mem_preimage]
    change a.symm (a (f y)) ∈ ψ.source
    rw [a.symm_apply_apply]
    exact hMaps hy
  · change ψ (a.symm (a (f x))) = 0
    rwa [a.symm_apply_apply]
  · intro z hz
    change ψ (a.symm (a (f (φ.symm z)))) = z ^ d
    rw [a.symm_apply_apply]
    exact hPow z hz

/-- Compose a holomorphic sphere model with a quasiconformal target
change. The marked local degree data and geometric regularity then
follow on the actual chosen representative. -/
theorem total_quasiregular_representative_of_sphere_model
    {f : LocalMap Sphere} (hFull : (f.source : Set Sphere) = univ)
    (A : Finset Sphere) (β a : Sphere ≃ₜ Sphere)
    (G : FiniteHolomorphicMap Sphere Sphere) (hEq : ∀ x, G (β x) = f.totalize x)
    (d : Sphere → ℕ) (hLocal : ∀ x, IsLocalPowerAt f.totalize x (d x))
    (hBranch : ∀ x, 1 < d x → f.totalize x ∈ A)
    {K : ℝ} (hQC : IsKQuasiconformal K a) :
    let g := f.coordinateRepresentative a β
    let B := A.image a
    f.singularValues ⊆ (A : Set Sphere) ∧
      (g.source : Set Sphere) = univ ∧ Continuous g.map ∧ IsOpenMap g.map ∧
      g.singularValues ⊆ (B : Set Sphere) ∧
      IsLocallyKQCOn K g.totalize (regDomain g (B : Set Sphere)) ∧
      (∀ z ∈ (g.source : Set Sphere), ∀ᶠ w in 𝓝[≠] z, g.totalize w ≠ g.totalize z) ∧
      ∀ z, IsLocalPowerAt g.totalize z (d (β.symm z)) := by
  intro g B
  have hBset : (B : Set Sphere) = a '' (A : Set Sphere) := by
    change (↑(A.image a) : Set Sphere) = _
    rw [Finset.coe_image]
  let g₀ : LocalMap Sphere := ⟨⊤, fun z => G (z : Sphere)⟩
  have hAll (x : Sphere) : x ∈ (f.source : Set Sphere) := hFull.symm ▸ mem_univ x
  have hAllG (z : Sphere) : z ∈ (g.source : Set Sphere) := hAll (β.symm z)
  have hFullG : (g.source : Set Sphere) = univ := eq_univ_iff_forall.2 hAllG
  have hModel : g₀.totalize = (G : Sphere → Sphere) :=
    funext fun z => g₀.totalize_eq (show z ∈ (univ : Set Sphere) from mem_univ z)
  have hRead (z : Sphere) : g.totalize z = a (G z) := by
    rw [f.coordinateRepresentative_totalize a β (hAllG z), ← hEq (β.symm z), β.apply_symm_apply]
  have hG : g.totalize = a ∘ (G : Sphere → Sphere) := funext hRead
  have hMap0 : g₀.map = (G : Sphere → Sphere) ∘ Homeomorph.Set.univ Sphere := rfl
  have hRegular : g₀.regularValues = G.branchValuesᶜ := by
    ext y
    constructor
    · rintro ⟨U, _, hyU, hCov⟩
      rw [hMap0] at hCov
      exact (G.isCoveringMapOn_iff U).1
        ((IsCoveringMapOn.comp_homeomorph_iff (Homeomorph.Set.univ Sphere)).1 hCov) hyU
    · intro hy
      refine ⟨G.branchValuesᶜ, G.finite_branchValues.isClosed.isOpen_compl, hy, ?_⟩
      rw [hMap0]
      exact ((G.isCoveringMapOn_iff _).2 subset_rfl).comp_homeomorph (Homeomorph.Set.univ Sphere)
  have hSing0 : g₀.singularValues = G.branchValues := by
    change g₀.regularValuesᶜ = _
    rw [hRegular, compl_compl]
  have hSingTransfer : g₀.singularValues = f.singularValues := by
    have h := f.singularValues_eq_image_of_coordinate_change g₀ (Homeomorph.refl Sphere) β
      (fun x => iff_of_true (mem_univ _) (hAll x))
      (fun x => (hEq x).trans (f.totalize_eq x.2))
    simpa only [Homeomorph.refl_apply, id_eq, image_id'] using h
  have hSing : f.singularValues ⊆ (A : Set Sphere) := by
    rw [← hSingTransfer, hSing0]
    have hB := branchValues_subset_of_marked_sphere_coordinates
      (α := Homeomorph.refl Sphere) hLocal hBranch hEq
    simpa only [Homeomorph.refl_apply, id_eq, image_id'] using hB
  have hSingG : g.singularValues ⊆ (B : Set Sphere) := by
    have h := f.singularValues_eq_image_of_coordinate_change g a β
      (fun x => iff_of_true (hAllG _) (hAll x))
      (fun x => by
        rw [← g.totalize_eq (hAllG (β x)), hRead, hEq, f.totalize_eq x.2])
    rw [h, hBset]
    exact image_mono hSing
  have hContinuous : Continuous g.map := by
    have he : g.map = (a ∘ (G : Sphere → Sphere)) ∘ (Subtype.val : g.source → Sphere) :=
      funext fun z => (g.totalize_eq z.2).symm.trans (hRead z)
    rw [he]
    exact (a.continuous.comp G.holomorphic.continuous).comp continuous_subtype_val
  have hOpen : IsOpenMap g.map := by
    have he : g.map = (a ∘ (G : Sphere → Sphere)) ∘ (Subtype.val : g.source → Sphere) :=
      funext fun z => (g.totalize_eq z.2).symm.trans (hRead z)
    rw [he]
    exact (a.isOpenMap.comp
      (isOpenMap_of_forall_not_eventuallyConst G.holomorphic G.not_eventuallyConst)).comp
      g.source.isOpen.isOpenMap_subtype_val
  have hLocalG (z : Sphere) : IsLocalPowerAt g.totalize z (d (β.symm z)) := by
    have he : g.totalize = a ∘ f.totalize ∘ β.symm := funext fun w =>
      f.coordinateRepresentative_totalize a β (hAllG w)
    rw [he]
    exact isLocalPowerAt_postcompose_homeomorph ((hLocal (β.symm z)).comp_homeomorph β.symm) a
  have hC₀ : Continuous g₀.map := G.holomorphic.continuous.comp continuous_subtype_val
  have hCSet : IsClosed ((A : Set Sphere)) := A.finite_toSet.isClosed
  have hReg : regDomain g (B : Set Sphere) = regDomain g₀ (A : Set Sphere) := by
    ext z
    change (z ∈ (g.source : Set Sphere) ∧ g.totalize z ∉ (B : Set Sphere)) ↔
      (z ∈ (univ : Set Sphere) ∧ g₀.totalize z ∉ (A : Set Sphere))
    rw [hFullG, hRead, hModel, hBset]
    simp only [a.injective.mem_set_image]
  have hLoc := isLocallyKQCOn_one_of_mdifferentiableAt_of_locallyInjOn
    (isOpen_regDomain hC₀ hCSet) (fun z _ => hModel.symm ▸ G.holomorphic z)
    (locallyInjOn_regDomain hC₀ hCSet (hSingTransfer.symm ▸ hSing))
  refine ⟨hSing, hFullG, hContinuous, hOpen, hSingG, ?_, fun z _ => (hLocalG z).eventually_ne,
    hLocalG⟩
  rw [hReg, hG, ← hModel]
  exact (one_mul K) ▸ hLoc.comp hQC

end Thurston