module

public import Thurston.Levy.CapChartAttachment
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # The actual overlap attaches a punctured or unpunctured cap -/

open Set Function Metric Topology
noncomputable section

namespace Thurston

/-- An embedded enlarged cap with its one possible puncture at the
centre has the annulus-surjectivity property in the actual punctured
surface. The punctures can be a proper subset of the marked points. -/
theorem punctured_cap_chart_attachment
    {X : Type*} [TopologicalSpace X] {K P : Set X} {Φ : ℂ → X} {r : ℝ} (hr : 1 < r)
    (hΦ : IsLocalHomeomorph Φ) (hinj : InjOn Φ (closedBall 0 r))
    (hmark : (Φ '' ball (0 : ℂ) r) ∩ P ⊆ {Φ 0})
    (hcollar : (Φ '' ball (0 : ℂ) r) ∩ K = Φ '' (ball 0 r \ closedBall 0 1)) :
    let K' : Set (Pᶜ : Set X) := Subtype.val ⁻¹' K
    let V : Set (Pᶜ : Set X) := Subtype.val ⁻¹' (Φ '' ball (0 : ℂ) r)
    IsOpen V ∧ IsPathConnected V ∧ IsPathConnected (K' ∩ V) ∧
      ∃ x : ↥(K' ∩ V), Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (inter_subset_right : K' ∩ V ⊆ V)) x) := by
  classical
  let K' : Set (Pᶜ : Set X) := Subtype.val ⁻¹' K
  let V : Set (Pᶜ : Set X) := Subtype.val ⁻¹' (Φ '' ball (0 : ℂ) r)
  let Z : Set ℂ := if Φ 0 ∈ P then {0} else ∅
  let D := ball (0 : ℂ) r \ Z
  have hrpos : 0 < r := zero_lt_one.trans hr
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hrpos.le
  have hZ : Z = ∅ ∨ Z = {0} := by by_cases h : Φ 0 ∈ P <;> simp [Z, h]
  have hMark (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : Φ z ∈ P ↔ z ∈ Z := by
    constructor
    · intro hzP
      have he : Φ z = Φ 0 := hmark ⟨mem_image_of_mem _ hz, hzP⟩
      have hz0 := hinj (ball_subset_closedBall hz) h0 he
      simp [Z, ← hz0, hzP]
    · intro hzP
      by_cases h : Φ 0 ∈ P
      · have hz0 : z = 0 := by simpa [Z, h] using hzP
        exact hz0.symm ▸ h
      · simp [Z, h] at hzP
  have hD : IsOpen D := isOpen_ball.sdiff
    (hZ.elim (fun h => h.symm ▸ isClosed_empty) (fun h => h.symm ▸ isClosed_singleton))
  let f : D → V := fun z =>
    ⟨⟨Φ z, fun h => z.2.2 ((hMark z z.2.1).1 h)⟩, mem_image_of_mem _ z.2.1⟩
  have hf : Continuous f :=
    ((hΦ.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have hi : Injective f := by
    intro z w hzw
    exact Subtype.ext (hinj (ball_subset_closedBall z.2.1) (ball_subset_closedBall w.2.1)
      (congrArg (fun v : V => ((v : (Pᶜ : Set X)) : X)) hzw))
  have hs : Surjective f := by
    intro x
    obtain ⟨z, hz, hzx⟩ := x.2
    have hzZ : z ∉ Z := fun h => x.1.2 (hzx ▸ (hMark z hz).2 h)
    exact ⟨⟨z, hz, hzZ⟩, Subtype.ext (Subtype.ext hzx)⟩
  have ho : IsOpenMap f := by
    intro S hS
    let g : V → X := fun v => ((v : (Pᶜ : Set X)) : X)
    have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
    have he : f '' S = g ⁻¹' (Φ '' (Subtype.val '' S)) := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, mem_image_of_mem _ hz, rfl⟩
      · rintro ⟨z, ⟨w, hw, rfl⟩, heq⟩
        exact ⟨w, hw, Subtype.ext (Subtype.ext heq)⟩
    rw [he]
    exact (hΦ.isOpenMap _ (hD.isOpenMap_subtype_val _ hS)).preimage hg
  let H : D ≃ₜ V := (IsOpenEmbedding.of_continuous_injective_isOpenMap hf hi ho).isEmbedding
    |>.toHomeomorphOfSurjective hs
  have hH (z : D) : (H z : (Pᶜ : Set X)) ∈ K' ↔ (z : ℂ) ∉ closedBall 0 1 := by
    change Φ z ∈ K ↔ (z : ℂ) ∉ closedBall 0 1
    have hz := mem_image_of_mem Φ z.2.1
    constructor
    · intro hx
      have h : Φ z ∈ (Φ '' ball (0 : ℂ) r) ∩ K := ⟨hz, hx⟩
      rw [hcollar] at h
      obtain ⟨w, hw, he⟩ := h
      have hwz := hinj (ball_subset_closedBall hw.1) (ball_subset_closedBall z.2.1) he
      exact hwz ▸ hw.2
    · intro hx
      have h : Φ z ∈ Φ '' (ball (0 : ℂ) r \ closedBall 0 1) :=
        mem_image_of_mem Φ ⟨z.2.1, hx⟩
      rw [← hcollar] at h
      exact h.2
  exact ⟨(hΦ.isOpenMap _ isOpen_ball).preimage continuous_subtype_val,
    pathConnected_and_surjective_of_cap_chart hr hZ H hH⟩

end Thurston
