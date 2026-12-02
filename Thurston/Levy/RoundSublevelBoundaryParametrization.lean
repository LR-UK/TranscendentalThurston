module

public import Thurston.Levy.RoundComplexCalculus
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Boundary

@[expose] public section

/-! # Parametrizing the boundary components of a round excision -/

open Set Function Filter Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

local instance : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
local notation "Ibd" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))

/-- Each round excision circle parametrizes one open component of the
regular sublevel boundary. Its ambient coordinate is the original
counterclockwise parameter. -/
theorem exists_round_sublevel_boundary_parametrization
    {X I : Type*} [Finite I] [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    {F : X → ℝ} (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F)
    (hReg : IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) F 0)
    (D : I → PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ X ∞)
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hSource : ∀ i, closedBall 0 (r i) ⊆ (D i).source)
    (hDis : Pairwise fun i j => Disjoint (D i '' closedBall 0 (r i)) (D j '' closedBall 0 (r j)))
    (hZero : {x | F x = 0} = ⋃ i, D i '' sphere 0 (r i))
    (hn : Module.finrank ℝ ℂ = 1 + 1) :
    let M := {x : X // F x ≤ 0}
    letI := scalarRegularSublevelChartedSpace (hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hReg hn
    letI := isManifold_scalarRegularSublevel hReg hn (by simp : (1 : ℕ∞ω) ≤ ∞) hF
    ∃ Γ : I → AddCircle (1 : ℝ) → (𝓡∂ 2).boundary M,
      (∀ i, IsOpenEmbedding (Γ i)) ∧
      (∀ i, MDifferentiable 𝓘(ℝ) Ibd (Γ i)) ∧
      (Pairwise fun i j => Disjoint (range (Γ i)) (range (Γ j))) ∧
      (∀ x, ∃ i, x ∈ range (Γ i)) ∧
      ∀ i t, ((Γ i t).1 : X) = D i (roundCircleParam (r i) t) := by
  let M := {x : X // F x ≤ 0}
  let hF₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 F := hF.of_le (by simp)
  letI := scalarRegularSublevelChartedSpace hF₁ hReg hn
  let : IsManifold (𝓡∂ 2) ∞ M := isManifold_scalarRegularSublevel hReg hn (by simp) hF
  let L := {x : X // F x = 0}
  have hn' : Module.finrank ℝ ℂ - Module.finrank ℝ ℝ = 1 := finrank_sub_finrank_real_eq hn
  letI := regularLevelChartedSpace (fun _ _ => hF₁.contMDiffAt) hReg hn'
  let E := scalarRegularSublevelBoundaryDiffeomorph hF₁ hReg hn 1
  let e := scalarRegularSublevelBoundaryHomeomorph hF₁ hReg hn
  have hE : E.toHomeomorph = e := toHomeomorph_scalarRegularSublevelBoundaryDiffeomorph _ _ _ _
  have hNorm (i : I) (t : AddCircle (1 : ℝ)) : ‖roundCircleParam (r i) t‖ = r i := by
    simp [roundCircleParam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr i)]
  have hS (i : I) (t : AddCircle (1 : ℝ)) :
      roundCircleParam (r i) t ∈ sphere 0 (r i) := mem_sphere_zero_iff_norm.2 (hNorm i t)
  have hImage (i : I) (t : AddCircle (1 : ℝ)) :
      F (D i (roundCircleParam (r i) t)) = 0 :=
    (Set.ext_iff.1 hZero _).2 (mem_iUnion.2 ⟨i, _, hS i t, rfl⟩)
  let γ (i : I) (t : AddCircle (1 : ℝ)) : L :=
    ⟨D i (roundCircleParam (r i) t), hImage i t⟩
  let Γ (i : I) : AddCircle (1 : ℝ) → (𝓡∂ 2).boundary M := E.symm ∘ γ i
  have hComp (i : I) (t : AddCircle (1 : ℝ)) :
      ((Γ i t).1 : X) = D i (roundCircleParam (r i) t) := by
    change ((E.symm (γ i t)).1 : X) = _
    have h := coe_scalarRegularSublevelBoundaryHomeomorph_symm_apply hF₁ hReg hn (γ i t)
    change ((e.symm (γ i t)).1 : X) = _ at h
    rw [← hE] at h
    exact h
  have hγ (i : I) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, Fin 1 → ℝ) 1 (γ i) := by
    intro t
    have hEmb := isSmoothEmbedding_coe_regularLevel (m := 1) le_rfl
      (fun _ _ => hF₁.contMDiffAt) hReg hn'
    rw [ContMDiffAt.iff_comp_isImmersionAt (hEmb.isImmersion.isImmersionAt (γ i t))]
    have hDSource := hSource i (sphere_subset_closedBall (hS i t))
    have hD := ((D i).contMDiffOn_toFun.contMDiffAt
      ((D i).open_source.mem_nhds hDSource)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
    have hs := hD.comp t ((contMDiff_roundCircleParam (r i) t).of_le (by simp))
    refine ⟨?_, hs⟩
    exact (continuousAt_codRestrict_iff (f := D i ∘ roundCircleParam (r i))
      (t := {x : X | F x = 0}) (hImage i)).2 hs.continuousAt
  have hΓ (i : I) : ContMDiff 𝓘(ℝ) Ibd 1 (Γ i) := E.symm.contMDiff.comp (hγ i)
  have hZSource (i : I) (t : AddCircle (1 : ℝ)) :
      roundCircleParam (r i) t ∈ (D i).source :=
    hSource i (sphere_subset_closedBall (hS i t))
  have hInj (i : I) : Injective (Γ i) := by
    intro t t' h
    have he := congrArg (fun x : (𝓡∂ 2).boundary M => (x.1 : X)) h
    rw [hComp, hComp] at he
    have hParam := (D i).toPartialEquiv.injOn (hZSource i t) (hZSource i t') he
    apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
    apply Circle.ext
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr i).ne') hParam
  have hΓSep : Pairwise fun i j => Disjoint (range (Γ i)) (range (Γ j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨s, he⟩
    have hi : ((Γ i t).1 : X) ∈ D i '' closedBall 0 (r i) :=
      ⟨_, sphere_subset_closedBall (hS i t), (hComp i t).symm⟩
    have hj : ((Γ i t).1 : X) ∈ D j '' closedBall 0 (r j) := by
      rw [← he]
      exact ⟨_, sphere_subset_closedBall (hS j s), (hComp j s).symm⟩
    exact Set.disjoint_left.1 (hDis hij) hi hj
  have hParam (i : I) (z : ℂ) (hz : z ∈ sphere 0 (r i)) :
      ∃ t : AddCircle (1 : ℝ), roundCircleParam (r i) t = z := by
    have hri := Complex.ofReal_ne_zero.2 (hr i).ne'
    let w : ℂ := z / (r i : ℂ)
    have hw : ‖w‖ = 1 := by
      simp [w, mem_sphere_zero_iff_norm.1 hz, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr i), (hr i).ne']
    let v : Circle := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).surjective v
    refine ⟨t, ?_⟩
    simp only [roundCircleParam, ht, v, w]
    field_simp [hri]
  have hCover (x : (𝓡∂ 2).boundary M) : ∃ i, x ∈ range (Γ i) := by
    have hx : F (x.1 : X) = 0 := (boundary_scalarRegularSublevel hReg hn
      (by simp : (1 : ℕ∞ω) ≤ ∞) hF).le x.2
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 ((Set.ext_iff.1 hZero _).1 hx)
    obtain ⟨t, ht⟩ := hParam i z hz
    exact ⟨i, t, Subtype.ext (Subtype.ext ((hComp i t).trans (ht ▸ he)))⟩
  refine ⟨Γ, ?_, fun i => (hΓ i).mdifferentiable one_ne_zero, hΓSep, hCover, hComp⟩
  intro i
  have hCl (j : I) : IsClosed (range (Γ j)) := (isCompact_range (hΓ j).continuous).isClosed
  have hOp : IsOpen (range (Γ i)) := by
    have he : (range (Γ i))ᶜ = ⋃ j : {j : I // j ≠ i}, range (Γ j.1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hCover x
        have he : j ≠ i := fun h => hx (h ▸ hj)
        exact mem_iUnion.2 ⟨⟨j, he⟩, hj⟩
      · rintro hx hxi
        obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact Set.disjoint_left.1 (hΓSep j.2) hj hxi
    have hc : IsClosed (range (Γ i))ᶜ := by
      rw [he]
      exact isClosed_iUnion_of_finite (fun j => hCl j.1)
    simpa only [compl_compl] using hc.isOpen_compl
  exact ⟨((hΓ i).continuous.isClosedEmbedding (hInj i)).isEmbedding, hOp⟩

end Thurston
