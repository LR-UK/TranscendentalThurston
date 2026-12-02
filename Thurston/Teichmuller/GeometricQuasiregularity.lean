module

public import Thurston.Teichmuller.OpenHolomorphicDiscrete
public import Thurston.Teichmuller.RegularDomainCover
public import Thurston.Teichmuller.TotalIterateHyp
public import Thurston.Teichmuller.CountFibres

@[expose] public section

/-! # Geometric quasiregularity in straightened coordinates -/

open Set Function Filter Topology SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff
noncomputable section
namespace Thurston

/-- Restrict a quasiconformal marking to an open part of its source. -/
theorem IsKQuasiconformal.isLocallyKQCOn_of_open
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {K : ℝ} {e : X ≃ₜ Y} (he : IsKQuasiconformal K e) {V : Set X} (hV : IsOpen V) :
    IsLocallyKQCOn K e V := by
  intro x hx
  let C := chartAt ℂ x
  let D := localDomain e x
  let U := D ∩ C.symm ⁻¹' V
  have hU : IsOpen U := by
    change IsOpen ((C.target ∩ C.symm ⁻¹' (e ⁻¹' (chartAt ℂ (e x)).source)) ∩ C.symm ⁻¹' V)
    rw [inter_assoc, ← preimage_inter]
    exact C.isOpen_inter_preimage_symm (((chartAt ℂ (e x)).open_source.preimage e.continuous).inter hV)
  have hxC : x ∈ C.source := mem_chart_source ℂ x
  have hxU : C x ∈ U := by
    have hBack := C.left_inv hxC
    refine ⟨⟨C.map_source hxC, ?_⟩, ?_⟩
    · change e (C.symm (C x)) ∈ (chartAt ℂ (e x)).source
      rw [hBack]
      exact mem_chart_source ℂ (e x)
    · change C.symm (C x) ∈ V
      rwa [hBack]
  exact ⟨U, hU, hxU, inter_subset_left, (mapsTo_iff_image_subset.mp inter_subset_right),
    t3b_isKQC_restrict (he.2 x) hU inter_subset_left⟩

/-- A quasiconformal straightening of an open map supplies the geometric
local quasiconformal bound and discrete fibres used by the pullback
construction. The bound applies away from all marked values. -/
theorem geometric_quasiregularity_of_marked_pullback
    {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {f : LocalMap S} {A : Set S} (hf : Continuous f.map) (ho : IsOpenMap f.map)
    (hA : IsClosed A) (hSing : f.singularValues ⊆ A)
    (m : MarkedStructure S) (hm : IsMarkedPullback f (MarkedStructure.base S) m) :
    (∃ K, 1 ≤ K ∧ IsLocallyKQCOn K f.totalize (regDomain f A)) ∧
      ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x := by
  let e := m.marking
  let g := f.totalize ∘ e.symm
  let W := e '' (f.source : Set S)
  let V := regDomain f A
  let T := e '' V
  have hW : IsOpen W := e.isOpenMap _ f.source.isOpen
  have hV : IsOpen V := isOpen_regDomain hf hA
  have hT : IsOpen T := e.isOpenMap _ hV
  have hHol (z : m.carrier) (hz : z ∈ W) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z :=
    (hm.1 z hz).mdifferentiableAt (hW.mem_nhds hz)
  have hLoc (z : m.carrier) (hz : z ∈ T) : ∃ U ∈ 𝓝 z, InjOn g U := by
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨U, hU, hi⟩ := locallyInjOn_regDomain hf hA hSing x hx
    refine ⟨e '' U, ?_, ?_⟩
    · rw [← e.map_nhds_eq]
      simpa only [Filter.mem_map, e.injective.preimage_image] using hU
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      apply congrArg e (hi ha hb _)
      simpa only [g, Function.comp_apply, e.symm_apply_apply] using hab
  have hGqc : IsLocallyKQCOn 1 g T :=
    isLocallyKQCOn_one_of_mdifferentiableAt_of_locallyInjOn hT
      (fun z hz => hHol z (image_mono inter_subset_left hz)) hLoc
  obtain ⟨K, hK⟩ := m.isQuasiconformal
  have heqc : IsLocallyKQCOn K e V := hK.isLocallyKQCOn_of_open hV
  refine ⟨⟨K, hK.1, ?_⟩, ?_⟩
  · have hh := heqc.comp_of_mapsTo hGqc (mapsTo_image e V)
    simpa only [mul_one, g, Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id] using hh
  · have hOpen (O : Set m.carrier) (hO : IsOpen O) (hOW : O ⊆ W) : IsOpen (g '' O) := by
      change IsOpen ((f.totalize ∘ e.symm) '' O)
      rw [Set.image_comp]
      let Q := e.symm '' O
      have hQ : IsOpen Q := e.symm.isOpenMap _ hO
      have hQS : Q ⊆ (f.source : Set S) := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hOW hz
        rwa [e.symm_apply_apply]
      have heq : f.totalize '' Q = f.map '' ((Subtype.val : f.source → S) ⁻¹' Q) := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hQS hz⟩, hz, (f.totalize_eq (hQS hz)).symm⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, f.totalize_eq z.2⟩
      rw [heq]
      exact ho _ (hQ.preimage continuous_subtype_val)
    have hNoIso (y : S) : NeBot (𝓝[≠] y) := by
      by_contra h
      have hbot : 𝓝[≠] y = ⊥ := not_neBot.mp h
      have hOpenSingleton : IsOpen ({y} : Set S) := by
        apply isOpen_iff_mem_nhds.mpr
        intro z hz
        have heq : z = y := hz
        subst z
        have hempty : (∅ : Set S) ∈ 𝓝[≠] y := by rw [hbot]; simp
        obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hempty
        exact mem_of_superset hU fun w hw => by
          by_contra hw'
          exact hs ⟨hw, hw'⟩
      exact not_isOpen_singleton_of_chartedSpace y hOpenSingleton
    intro x hx
    have h := eventually_ne_of_open_holomorphic hW hHol hOpen hNoIso
      (mem_image_of_mem e hx)
    have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] e x) := (e.map_punctured_nhds_eq x).le
    filter_upwards [ht.eventually h] with z hz
    simpa only [g, Function.comp_apply, e.symm_apply_apply] using hz

end Thurston

