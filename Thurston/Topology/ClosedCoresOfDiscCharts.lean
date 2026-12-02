module

public import Thurston.Topology.DiscFillingHomeomorphism
public import Mathlib.Topology.Covering.Basic

@[expose] public section

/-! # The closed bordered core complementary to smaller coordinate discs -/

open Set Function Metric Topology
noncomputable section

namespace Thurston

/-- Removing smaller discs from disjoint open coordinate charts gives
a closed core whose filling is the original surface. -/
theorem exists_closed_disc_filling_of_open_disc_charts_varying_radii
    {I X : Type*} [TopologicalSpace X]
    (d : I → ball (0 : ℂ) 1 → X) (hd : ∀ i, IsOpenEmbedding (d i))
    (hdisj : Pairwise fun i j => Disjoint (range (d i)) (range (d j)))
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hr₁ : ∀ i, r i < 1) :
    let K : Set X := (⋃ i, d i '' (Subtype.val ⁻¹' ball (0 : ℂ) (r i)))ᶜ
    ∃ F : ClosedDiscFilling I X K, ∀ i, F.boundary i = d i '' (Subtype.val ⁻¹' sphere (0 : ℂ) (r i)) := by
  classical
  let B (a : ℝ) : Set (ball (0 : ℂ) 1) := Subtype.val ⁻¹' ball (0 : ℂ) a
  let K : Set X := (⋃ i, d i '' B (r i))ᶜ
  have hnorm (i : I) (z : ℂ) : ‖r i • z‖ = r i * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
  have hfit (i : I) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : r i • z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hnorm i]
    exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (hr i).le).trans_eq (mul_one _)).trans_lt (hr₁ i)
  let a (i : I) (z : ℂ) : X :=
    if h : r i • z ∈ ball (0 : ℂ) 1 then d i ⟨r i • z, h⟩ else d i ⟨0, mem_ball_self one_pos⟩
  have hA (i : I) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      a i z = d i ⟨r i • z, hfit i z hz⟩ := by
    simp only [a, dite_eq_left (hfit i z hz)]
  have hCont (i : I) : ContinuousOn (a i) (closedBall (0 : ℂ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.2
    let f : closedBall (0 : ℂ) 1 → ball (0 : ℂ) 1 := fun z => ⟨r i • (z : ℂ), hfit i z z.2⟩
    have hc : Continuous (fun z : closedBall (0 : ℂ) 1 => r i • (z : ℂ)) := by fun_prop
    have hf : Continuous f := hc.subtype_mk _
    exact ((hd i).continuous.comp hf).congr (fun z => (hA i z z.2).symm)
  have hInj (i : I) : InjOn (a i) (closedBall (0 : ℂ) 1) := by
    intro x hx y hy h
    have he := (hd i).injective ((hA i x hx).symm.trans (h.trans (hA i y hy)))
    have hs : r i • x = r i • y := congrArg Subtype.val he
    have hcancel (w : ℂ) : (r i)⁻¹ • (r i • w) = w := by rw [smul_smul, inv_mul_cancel₀ (hr i).ne', one_smul]
    simpa only [hcancel] using congrArg (fun q : ℂ => (r i)⁻¹ • q) hs
  have hRange (i : I) : a i '' closedBall (0 : ℂ) 1 ⊆ range (d i) := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨_, (hA i z hz).symm⟩
  have hClosedDisj : Pairwise fun i j =>
      Disjoint (a i '' closedBall (0 : ℂ) 1) (a j '' closedBall (0 : ℂ) 1) :=
    fun i j hij => (hdisj hij).mono (hRange i) (hRange j)
  have hUnscale (i : I) (w : ℂ) : r i • ((r i)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]
  have hNormUnscale (i : I) (w : ℂ) : ‖(r i)⁻¹ • w‖ = (r i)⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hr i))]
  have hOpen (i : I) : a i '' ball (0 : ℂ) 1 = d i '' B (r i) := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨r i • w, hfit i w (ball_subset_closedBall hw)⟩, ?_, (hA i w (ball_subset_closedBall hw)).symm⟩
      change r i • w ∈ ball (0 : ℂ) (r i)
      rw [mem_ball_zero_iff, hnorm i]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) (hr i)
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : ‖(w : ℂ)‖ < (r i) := mem_ball_zero_iff.1 hw
      have hball : (r i)⁻¹ • (w : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, hNormUnscale i]
        calc
          _ < (r i)⁻¹ * (r i) := mul_lt_mul_of_pos_left hw' (inv_pos.2 (hr i))
          _ = 1 := inv_mul_cancel₀ (hr i).ne'
      refine ⟨(r i)⁻¹ • (w : ℂ), hball, (hA i _ (ball_subset_closedBall hball)).trans ?_⟩
      exact congrArg (d i) (Subtype.ext (hUnscale i w))
  have hSphere (i : I) : a i '' sphere (0 : ℂ) 1 = d i '' (Subtype.val ⁻¹' sphere (0 : ℂ) (r i)) := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨⟨r i • w, hfit i w (sphere_subset_closedBall hw)⟩, ?_,
        (hA i w (sphere_subset_closedBall hw)).symm⟩
      apply mem_sphere_zero_iff_norm.2
      rw [hnorm i, mem_sphere_zero_iff_norm.1 hw, mul_one]
    · rintro _ ⟨w, hw, rfl⟩
      have hs : (r i)⁻¹ • (w : ℂ) ∈ sphere (0 : ℂ) 1 := by
        apply mem_sphere_zero_iff_norm.2
        rw [hNormUnscale i, mem_sphere_zero_iff_norm.1 hw, inv_mul_cancel₀ (hr i).ne']
      exact ⟨(r i)⁻¹ • (w : ℂ), hs, (hA i _ (sphere_subset_closedBall hs)).trans
        (congrArg (d i) (Subtype.ext (hUnscale i w)))⟩
  let V (i : I) := a i '' ball (0 : ℂ) 1
  have hK : K = (⋃ i, V i)ᶜ := congrArg (fun U : Set X => Uᶜ) (congrArg iUnion (funext hOpen)).symm
  have hKclosed : IsClosed K :=
    (isOpen_iUnion fun i => (hd i).isOpenMap _ (isOpen_ball.preimage continuous_subtype_val)).isClosed_compl
  have hOver (i : I) : K ∩ (a i '' closedBall (0 : ℂ) 1) = a i '' sphere 0 1 := by
    apply subset_antisymm
    · rintro _ ⟨hKi, ⟨z, hz, rfl⟩⟩
      refine ⟨z, mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hz) ?_), rfl⟩
      apply le_of_not_gt
      intro h
      have hV : a i z ∈ V i := mem_image_of_mem _ (mem_ball_zero_iff.2 h)
      exact (hK ▸ hKi) (mem_iUnion.2 ⟨i, hV⟩)
    · rintro _ ⟨z, hz, rfl⟩
      have hz' : a i z ∈ a i '' closedBall (0 : ℂ) 1 := mem_image_of_mem _ (sphere_subset_closedBall hz)
      refine ⟨hK.symm ▸ ?_, hz'⟩
      intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      by_cases hji : j = i
      · subst j
        obtain ⟨w, hw, he⟩ := hj
        have hEq := hInj i (ball_subset_closedBall hw) (sphere_subset_closedBall hz) he
        exact (mem_ball_zero_iff.1 (hEq ▸ hw)).ne (mem_sphere_zero_iff_norm.1 hz)
      · exact Set.disjoint_left.1 (hClosedDisj hji) (image_mono ball_subset_closedBall hj) hz'
  have hcover : K ∪ (⋃ i, a i '' closedBall (0 : ℂ) 1) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · have hi : x ∈ ⋃ i, V i := by
        rw [hK] at hx
        exact not_not.mp hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hi
      exact Or.inr (mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩)
  let F : ClosedDiscFilling I X K :=
    ⟨a, hCont, hInj, hKclosed, hClosedDisj, hOver, hcover⟩
  exact ⟨F, hSphere⟩

/-- The same disc radius can be used in every chart. -/
theorem exists_closed_disc_filling_of_open_disc_charts
    {I X : Type*} [TopologicalSpace X]
    (d : I → ball (0 : ℂ) 1 → X) (hd : ∀ i, IsOpenEmbedding (d i))
    (hdisj : Pairwise fun i j => Disjoint (range (d i)) (range (d j)))
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    let K : Set X := (⋃ i, d i '' (Subtype.val ⁻¹' ball (0 : ℂ) r))ᶜ
    ∃ F : ClosedDiscFilling I X K, ∀ i, F.boundary i = d i '' (Subtype.val ⁻¹' sphere (0 : ℂ) r) :=
  exists_closed_disc_filling_of_open_disc_charts_varying_radii d hd hdisj
    (fun _ => r) (fun _ => hr) (fun _ => hr₁)

end Thurston
