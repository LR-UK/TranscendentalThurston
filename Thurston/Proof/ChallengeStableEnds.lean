module

public import Thurston.Challenge.ClassicalInputs
public import Thurston.Proof.StableClosedFilling
public import Thurston.Topology.SerialBridge
public import Thurston.Levy.PuncturedEndAtlas

@[expose] public section

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
local notation "𝔻" => Set.Elem (ball (0 : ℂ) 1)
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
  {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S} {A : Set S}

/-- The ordinary puncture charts of the compact limit provide the
native atlas on its smooth locus. Filling these charts recovers the
given compact Hausdorff surface. -/
theorem StableComponent.exists_nativeEndAtlas (K : StableComponent P A X) :
    let _ : T2Space K.limit.carrier := K.hausdorff
    ∃ D : Thurston.PuncturedEndAtlas (LiZhongQC.puncturedOpens K.ends),
      ∃ label : D.Index ≃ K.ends, ∀ i (z : 𝔻*),
        (D.cap i z : K.limit.carrier) = K.endChart (label i) z := by
  let _ : T2Space K.limit.carrier := K.hausdorff
  let _ : CompactSpace K.limit.carrier := K.compact
  let U := LiZhongQC.puncturedOpens K.ends
  let _ : ChartedSpace ℂ (↥((K.ends : Set K.limit.carrier)ᶜ)) :=
    inferInstanceAs (ChartedSpace ℂ (LiZhongQC.puncturedOpens K.ends))
  let _ : IsManifold 𝓘(ℂ) ω (↥((K.ends : Set K.limit.carrier)ᶜ)) :=
    inferInstanceAs (IsManifold 𝓘(ℂ) ω (LiZhongQC.puncturedOpens K.ends))
  let _ : ChartedSpace ℂ U :=
    inferInstanceAs (ChartedSpace ℂ (LiZhongQC.puncturedOpens K.ends))
  let _ : IsManifold 𝓘(ℂ) ω U :=
    inferInstanceAs (IsManifold 𝓘(ℂ) ω (LiZhongQC.puncturedOpens K.ends))
  let c (a : K.ends) (z : 𝔻) := K.endChart a z
  have hBall : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hPuncture : IsOpen (ball (0 : ℂ) 1 \ {0}) := hBall.sdiff isClosed_singleton
  have hEmb (a : K.ends) : IsOpenEmbedding (c a) := by
    let e := K.endChart a
    let j : 𝔻 → e.source := inclusion (K.endChart_source a)
    have hJ : IsOpenEmbedding j :=
      IsOpenEmbedding.of_comp j e.open_source.isOpenEmbedding_subtypeVal hBall.isOpenEmbedding_subtypeVal
    exact e.isOpenEmbedding_restrict.comp hJ
  have hSep : Pairwise fun a b => Disjoint (range (c a)) (range (c b)) := by
    intro a b hab
    have hRange (i : K.ends) : range (c i) = (K.endChart i) '' ball (0 : ℂ) 1 := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, z.property, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    simpa only [hRange] using K.endChart_disjoint hab
  obtain ⟨φ, hφ, H, _, _⟩ := Thurston.exists_homeomorph_punctureFilling_of_discs
    K.ends c hEmb (fun a => K.endChart_center a) hSep
  have hInclusion : IsOpenEmbedding (inclusion sdiff_subset : 𝔻* → 𝔻) :=
    IsOpenEmbedding.of_comp _ hBall.isOpenEmbedding_subtypeVal hPuncture.isOpenEmbedding_subtypeVal
  have hφEmb (a : K.ends) : IsOpenEmbedding (φ a) := by
    let j : ↥((K.ends : Set K.limit.carrier)ᶜ) → K.limit.carrier := Subtype.val
    have hEq : j ∘ φ a = c a ∘ (inclusion sdiff_subset : 𝔻* → 𝔻) := funext (hφ a)
    have hJ : IsOpenEmbedding j := U.isOpen.isOpenEmbedding_subtypeVal
    apply IsOpenEmbedding.of_comp _ hJ
    rw [hEq]
    exact (hEmb a).comp hInclusion
  have hφSep : Pairwise fun a b => Disjoint (range (φ a)) (range (φ b)) := by
    intro a b hab
    apply disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    apply disjoint_left.1 (hSep hab) (mem_range_self (inclusion sdiff_subset z))
    exact ⟨inclusion sdiff_subset w, (hφ b w).symm.trans
      ((congrArg Subtype.val hw).trans (hφ a z))⟩
  have hφHol (a : K.ends) : ∀ z : Thurston.unitDiscPuncturedOpen,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : Thurston.unitDiscPuncturedOpen => φ a z) z := by
    intro z
    let e := K.endChart a
    have hMap (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1 \ {0}) : e w ∈ U := by
      have he : (φ a ⟨w, hw⟩ : K.limit.carrier) = e w := hφ a ⟨w, hw⟩
      rw [← he]
      exact (φ a ⟨w, hw⟩).property
    let f := Thurston.codRestrictOpens U e (φ a z)
    have hAnalytic : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (z : ℂ) :=
      Thurston.mdifferentiableAt_codRestrictOpens _ hPuncture hMap z.property
        ((K.endChart_holomorphic a z z.property.1).mdifferentiableAt (hBall.mem_nhds z.property.1))
    have hEq : (fun z : Thurston.unitDiscPuncturedOpen => φ a z) = f ∘ Subtype.val := by
      funext w
      apply Subtype.ext
      exact (hφ a w).trans (Thurston.val_codRestrictOpens (hMap w w.property)).symm
    rw [hEq]
    exact hAnalytic.comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  let D : Thurston.PuncturedEndAtlas U :=
    { Index := K.ends
      index_finite := inferInstance
      cap := φ
      embedding := hφEmb
      disjoint := hφSep
      holomorphic := fun a =>
        Thurston.puncturedEndChart_mem_maximalAtlas_of_holomorphic φ hφEmb a (hφHol a)
      compact_filling := H.symm.compactSpace
      hausdorff_filling := H.symm.t2Space }
  exact ⟨D, Equiv.refl _, fun i z => hφ i z⟩

end TranscendentalThurston

