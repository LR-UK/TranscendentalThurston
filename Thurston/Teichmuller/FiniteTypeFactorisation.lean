module

public import Thurston.Teichmuller.GeometricQuasiregularity
public import Thurston.Teichmuller.LocalHolomorphicQC
public import Thurston.Levy.PuncturedDifferentialExtension

@[expose] public section

/-! # Extending a quasiregular factorisation to the ambient surface -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section

namespace Thurston

universe u

/-- A factorised quasiregular map has a quasiconformal source change
that is conformal almost everywhere outside the domain and makes
the map holomorphic inside it. -/
def LocalMap.IsFactorisedQuasiregular
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (f : LocalMap S) : Prop :=
  ∃ m : MarkedStructure S, IsMarkedPullback f (MarkedStructure.base S) m

/-- Local factorisation only changes the complex structure on the
original open domain. -/
def LocalMap.IsLocallyFactorisedQuasiregular
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    (f : LocalMap S) : Prop :=
  ∃ W : MarkedStructure f.source,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f.map ∘ W.marking.symm)

/-- Extend the Beltrami coefficient of the local marking by zero.
Solving it on the ambient surface makes the original map holomorphic
in the new source structure and gives the required exterior condition. -/
theorem LocalMap.isFactorisedQuasiregular_of_local_factorisation
    {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} (hDom : (f.source : Set S).Nonempty)
    (hQR : LocalMap.IsLocallyFactorisedQuasiregular f) :
    LocalMap.IsFactorisedQuasiregular f := by
  obtain ⟨W, hH⟩ := hQR
  obtain ⟨p, hp⟩ := hDom
  let j := openInclusionInverse f.source ⟨p, hp⟩
  have hj (x : S) (hx : x ∈ (f.source : Set S)) : (j x : S) = x :=
    openInclusionInverse_val (U := f.source) ⟨p, hp⟩ hx
  have hJ (x : S) (hx : x ∈ (f.source : Set S)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) j x :=
    openInclusionInverse_holomorphic (U := f.source) ⟨p, hp⟩ hx
  have hJi : InjOn j (f.source : Set S) := by
    intro x hx y hy he
    exact (hj x hx).symm.trans ((congrArg Subtype.val he).trans (hj y hy))
  have hLoc := isLocallyKQCOn_one_of_mdifferentiableAt_of_locallyInjOn
    f.source.isOpen hJ (fun x hx => ⟨f.source, f.source.isOpen.mem_nhds hx, hJi⟩)
  let G := W.marking ∘ j
  obtain ⟨K, hK⟩ := W.isQuasiconformal
  have hQ : IsLocallyKQCOn K G (f.source : Set S) :=
    (one_mul K) ▸ hLoc.comp hK
  have hGc : ContinuousOn G (f.source : Set S) :=
    W.marking.continuous.comp_continuousOn
      (fun x hx => (hJ x hx).continuousAt.continuousWithinAt)
  let d := pbData hK.1 f.source.isOpen hGc hQ
  let m := d.toMarkedStructure
  refine ⟨m, ?_, isConformalAEOn_toSurface_pbData hK.1 f.source.isOpen hGc hQ⟩
  change MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f.totalize ∘ m.marking.symm)
    (m.marking '' (f.source : Set S))
  let H := f.map ∘ W.marking.symm
  have hOpen := m.marking.isOpenMap (f.source : Set S) f.source.isOpen
  rintro _ ⟨x, hx, rfl⟩
  have hGH : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G ∘ m.marking.symm) (m.marking x) :=
    mdifferentiableAt_pbData hK.1 f.source.isOpen hGc hQ hx
  have he : (f.totalize ∘ m.marking.symm) =ᶠ[𝓝 (m.marking x)]
      H ∘ (G ∘ m.marking.symm) := by
    filter_upwards [hOpen.mem_nhds (mem_image_of_mem m.marking hx)] with y hy
    have hy' : m.marking.symm y ∈ (f.source : Set S) := m.marking.injective.mem_set_image.1
      ((m.marking.apply_symm_apply y).symm ▸ hy)
    have hj' : j (m.marking.symm y) = ⟨m.marking.symm y, hy'⟩ := Subtype.ext (hj _ hy')
    change f.totalize (m.marking.symm y) =
      f.map (W.marking.symm (W.marking (j (m.marking.symm y))))
    rw [W.marking.symm_apply_apply, hj']
    exact f.totalize_eq hy'
  exact ((hH _).comp _ hGH).congr_of_eventuallyEq he |>.mdifferentiableWithinAt

end Thurston
