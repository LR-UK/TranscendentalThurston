module

public import Thurston.MS.LocalInverse
public import Thurston.PartialMap.InverseBranches
public import Thurston.Cylinder.CaseERay

@[expose] public section

/-! # Holomorphic inverse branches on a target disc -/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- All inverse branches over a holomorphic parametrisation of a simply connected
open subset of the target are holomorphic and have disjoint images. -/
theorem exists_holomorphic_inverse_branches {V : Set Y} (hV : IsOpen V) {G : Y → X}
    (hcov : IsCoveringMap (fun y : V => G y))
    (hG : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G y)
    {D : Set ℂ} (hD : IsOpen D) [SimplyConnectedSpace D]
    {u : ℂ → X} (hu : ∀ z ∈ D, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u z)
    (hui : InjOn u D) (a : D) :
    let ι := (fun y : V => G y) ⁻¹' {u a}
    ∃ b : ι → ℂ → Y,
      (∀ i, (∀ z ∈ D, b i z ∈ V ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z ∧ G (b i z) = u z)
        ∧ InjOn (b i) D) ∧
      Pairwise (Disjoint on fun i => b i '' D) ∧
      (⋃ i, b i '' D) = V ∩ G ⁻¹' (u '' D) := by
  classical
  intro ι
  have : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  have huc : ContinuousOn u D := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  let U : C(D, X) := ⟨fun z => u z, huc.domRestrict⟩
  obtain ⟨B, hB, hBd, hBU⟩ :=
    hcov.exists_inverse_branches U (fun v w h => Subtype.ext (hui v.2 w.2 h)) a
  let b : ι → ℂ → Y := fun i z => if hz : z ∈ D then (B i ⟨z, hz⟩ : Y) else (i.1 : Y)
  have hb (i : ι) (z : ℂ) (hz : z ∈ D) : b i z = (B i ⟨z, hz⟩ : Y) := dite_eq_left hz
  have hbU (i : ι) (z : ℂ) (hz : z ∈ D) : b i z ∈ V := by
    rw [hb i z hz]
    exact (B i ⟨z, hz⟩).2
  have hproj (i : ι) (z : ℂ) (hz : z ∈ D) : G (b i z) = u z := by
    rw [hb i z hz]
    exact congrFun (hB i).2.1 ⟨z, hz⟩
  have hbc (i : ι) : ContinuousOn (b i) D := by
    apply continuousOn_iff_continuous_domRestrict.2
    have heq : D.domRestrict (b i) = Subtype.val ∘ B i :=
      funext fun z => hb i z z.2
    rw [heq]
    exact continuous_subtype_val.comp (B i).continuous
  have hloc (y : Y) (hy : y ∈ V) : ∃ N ∈ 𝓝 y, InjOn G N :=
    injOn_nhds_of_isCoveringMap' hV hcov (fun _ _ => rfl) y hy
  have hbd (i : ι) (z : ℂ) (hz : z ∈ D) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (b i) z := by
    obtain ⟨s, hs, hsG⟩ := MS.exists_localInverse_of_isOpen hV hG hloc _ (hbU i z hz)
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s ∘ u) z :=
      (show MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (u z) by rwa [← hproj i z hz]).comp z (hu z hz)
    apply hd.congr_of_eventuallyEq
    filter_upwards [(hbc i |>.continuousAt (hD.mem_nhds hz)).eventually hsG, hD.mem_nhds hz] with w hw hwD
    exact ((congrArg s (hproj i w hwD).symm).trans hw).symm
  have himg (i : ι) : b i '' D = Subtype.val '' range (B i) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨B i ⟨z, hz⟩, mem_range_self _, (hb i z hz).symm⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, z.2, hb i z z.2⟩
  refine ⟨b, fun i => ⟨fun z hz => ⟨hbU i z hz, hbd i z hz, hproj i z hz⟩,
    fun z hz w hw h => hui hz hw
      ((hproj i z hz).symm.trans ((congrArg G h).trans (hproj i w hw)))⟩, ?_, ?_⟩
  · intro i j hij
    change Disjoint (b i '' D) (b j '' D)
    rw [himg, himg]
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact (disjoint_left.1 (hBd hij)) hx (Subtype.ext he ▸ hy)
  · simp_rw [himg]
    rw [← image_iUnion]
    have heq : (⋃ i : ι, range (B i)) = (fun y : V => G y) ⁻¹' range U := hBU
    rw [heq]
    ext y
    constructor
    · rintro ⟨z, ⟨w, hw⟩, rfl⟩
      exact ⟨z.2, w, w.2, hw⟩
    · rintro ⟨hy, w, hw, he⟩
      exact ⟨⟨y, hy⟩, ⟨⟨w, hw⟩, he⟩, rfl⟩

end Thurston

