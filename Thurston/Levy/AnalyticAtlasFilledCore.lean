module

public import Thurston.Levy.PunctureFillingManifold
public import TauCeti.Geometry.Manifold.Gluing.Basic

@[expose] public section

/-! # Giving a filled surface an analytic atlas on an open core and its caps -/

open Set Filter Metric Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace Thurston

local notation "𝔻" => Opens.mk (ball (0 : ℂ) 1) isOpen_ball

universe u
local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- The analytic atlas on a puncture filling may use just an open core of
the old surface. The remaining points lie in the filling discs. -/
theorem exists_analytic_atlas_punctureFilling_of_open_core
    {E : Type u} {I : Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [IsManifold 𝓘(ℂ) ω E] (V : Opens E) (φ : I → 𝔻* → E)
    (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hsep : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hcover : ∀ z : E, z ∈ V ∨ ∃ i, z ∈ range (φ i))
    (hToDisc : ∀ (i : I) (x : V) (y : 𝔻),
      PunctureFilling.incl φ x.1 = PunctureFilling.disc φ i y →
      ∃ T : V → 𝔻, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧
        PunctureFilling.disc φ i ∘ T =ᶠ[𝓝 x] PunctureFilling.incl φ ∘ Subtype.val)
    (hToCore : ∀ (i : I) (y : 𝔻) (x : V),
      PunctureFilling.disc φ i y = PunctureFilling.incl φ x.1 →
      ∃ T : 𝔻 → V, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T y ∧
        (PunctureFilling.incl φ ∘ Subtype.val) ∘ T =ᶠ[𝓝 y] PunctureFilling.disc φ i) :
    ∃ c : ChartedSpace ℂ (PunctureFilling φ),
      letI := c
      IsManifold 𝓘(ℂ) ω (PunctureFilling φ) ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (PunctureFilling.incl φ ∘ (Subtype.val : V → E)) ∧
        ∀ i, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : 𝔻 => PunctureFilling.disc φ i z) := by
  let D := ULift.{u} (↥𝔻)
  let down : D ≃ₜ ↥𝔻 := Homeomorph.ulift
  let F : D → ℂ := Subtype.val ∘ down
  have hF : IsOpenEmbedding F := (isOpen_ball.isOpenEmbedding_subtypeVal).comp down.isOpenEmbedding
  let : Nonempty D := ⟨ULift.up ⟨0, mem_ball_self one_pos⟩⟩
  letI : ChartedSpace ℂ D := hF.singletonChartedSpace
  let : IsManifold 𝓘(ℂ) ω D := hF.isManifold_singleton
  have hDown : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω down := by
    intro z
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ) 𝓘(ℂ) ω) (U := 𝔻) down univ z).1
        (contMDiff_isOpenEmbedding hF z).contMDiffWithinAt
  have hUp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω down.symm := by
    apply ContMDiff.of_comp_isOpenEmbedding hF
    have hEq : F ∘ down.symm = (Subtype.val : 𝔻 → ℂ) := by
      funext z
      exact congrArg Subtype.val (down.apply_symm_apply z)
    rw [hEq]
    exact contMDiff_subtype_val
  let U : Option I → Type u := fun j => j.elim (↥V) (fun _ => D)
  letI (j : Option I) : TopologicalSpace (U j) := by
    cases j <;> dsimp [U] <;> infer_instance
  letI (j : Option I) : ChartedSpace ℂ (U j) := by
    cases j <;> dsimp [U] <;> infer_instance
  let (j : Option I) : IsManifold 𝓘(ℂ) ω (U j) := by
    cases j <;> dsimp [U] <;> infer_instance
  let ψ (j : Option I) : U j → PunctureFilling φ := by
    cases j with
    | none => exact PunctureFilling.incl φ ∘ (Subtype.val : V → E)
    | some i => exact PunctureFilling.disc φ i ∘ down
  have hc : ∀ i, Continuous (φ i) := fun i => (hφ i).continuous
  have ho (j : Option I) : IsOpenEmbedding (ψ j) := by
    cases j with
    | none => exact (PunctureFilling.isOpenEmbedding_incl hc).comp V.isOpen.isOpenEmbedding_subtypeVal
    | some i => exact (PunctureFilling.isOpenEmbedding_disc hc (hφ i)).comp down.isOpenEmbedding
  have hC (y : PunctureFilling φ) : ∃ j, y ∈ range (ψ j) := by
    induction y using PunctureFilling.induction with
    | incl x =>
      rcases hcover x with hx | ⟨i, z, rfl⟩
      · exact ⟨none, ⟨⟨x, hx⟩, rfl⟩⟩
      · refine ⟨some i, ⟨down.symm (inclusion sdiff_subset z), ?_⟩⟩
        change PunctureFilling.disc φ i (down (down.symm (inclusion sdiff_subset z))) = _
        rw [down.apply_symm_apply, PunctureFilling.disc_inclusion]
    | center i =>
      let z : 𝔻 := ⟨0, mem_ball_self one_pos⟩
      refine ⟨some i, ⟨down.symm z, ?_⟩⟩
      change PunctureFilling.disc φ i (down (down.symm z)) = _
      rw [down.apply_symm_apply]
      exact PunctureFilling.disc_zero (φ := φ) i
  have hD (j k : Option I) (x : U j) (y : U k) (hxy : ψ j x = ψ k y) :
      ∃ T : U j → U k, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T x ∧
        ψ k ∘ T =ᶠ[𝓝 x] ψ j := by
    cases j <;> cases k
    · exact ⟨id, contMDiffAt_id, EventuallyEq.rfl⟩
    · obtain ⟨T, hT, hEq⟩ := hToDisc _ x (down y) hxy
      refine ⟨down.symm ∘ T, (hUp _).comp x hT, ?_⟩
      filter_upwards [hEq] with z hz
      change PunctureFilling.disc φ _ (down (down.symm (T z))) = PunctureFilling.incl φ z.1
      rw [down.apply_symm_apply]
      exact hz
    · obtain ⟨T, hT, hEq⟩ := hToCore _ (down x) y hxy
      exact ⟨T ∘ down, hT.comp x (hDown x), (hDown x).continuousAt.eventually hEq⟩
    · rename_i i j
      have h : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (disjoint_ranges_fillingDiscs φ hsep hij)
          (mem_range_self (down x)) ⟨down y, hxy.symm⟩
      subst j
      exact ⟨id, contMDiffAt_id, EventuallyEq.rfl⟩
  let A : ChartedSpace ℂ (PunctureFilling φ) :=
    chartedSpaceOfIsOpenEmbedding (H := ℂ) ho hC
  letI : ChartedSpace ℂ (PunctureFilling φ) := A
  refine ⟨A, isManifold_chartedSpaceOfIsOpenEmbedding ho hC hD, ?_, ?_⟩
  · exact contMDiff_chartedSpaceOfIsOpenEmbedding ho hC hD none
  · intro i
    have h := (contMDiff_chartedSpaceOfIsOpenEmbedding ho hC hD (some i)).comp hUp
    change ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (PunctureFilling.disc φ i ∘ down ∘ down.symm) at h
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using h

end Thurston
