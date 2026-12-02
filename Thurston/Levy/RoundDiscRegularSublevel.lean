module

public import Thurston.Levy.RoundComplexCalculus
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.DefiningFunction

@[expose] public section

/-! # A regular sublevel for the complement of disjoint round discs -/

open Set Filter Function Metric Topology TauCeti
open scoped Manifold ContDiff BigOperators

noncomputable section

namespace Thurston

private theorem normSq_sub_sq_deriv_apply_radial (r : ℝ) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => Complex.normSq w - r ^ 2) z z = 2 * Complex.normSq z := by
  rw [((contDiff_complex_normSq.differentiable (by simp) z).hasFDerivAt.sub_const (r ^ 2)).fderiv]
  exact fderiv_complex_normSq_apply_radial z

/-- The complement of finitely many disjoint closed-coordinate discs is
a regular sublevel. Its outward direction at each boundary is the
negative radial vector transported by the disc coordinate. -/
theorem exists_regular_sublevel_compl_round_discs
    {X I : Type*} [Fintype I] [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    (D : I → PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ X ∞)
    (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (hSource : ∀ i, closedBall 0 (r i) ⊆ (D i).source)
    (hDis : Pairwise fun i j => Disjoint (D i '' closedBall 0 (r i)) (D j '' closedBall 0 (r j))) :
    ∃ F : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F ∧
      IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) F 0 ∧
      {x | F x ≤ 0} = (⋃ i, D i '' ball 0 (r i))ᶜ ∧
      {x | F x = 0} = ⋃ i, D i '' sphere 0 (r i) ∧
      ∀ i z, z ∈ sphere 0 (r i) → 0 < fderiv ℝ (F ∘ D i) z (-z) := by
  classical
  let u (i : I) (z : ℂ) := Complex.normSq z - r i ^ 2
  have hu₁ (i : I) : {z | u i z ≤ 0} = closedBall (0 : ℂ) (r i) := by
    ext z
    change Complex.normSq z - r i ^ 2 ≤ 0 ↔ z ∈ closedBall (0 : ℂ) (r i)
    rw [sub_nonpos, ← Complex.sq_norm, mem_closedBall_zero_iff]
    exact sq_le_sq₀ (norm_nonneg z) (hr i).le
  have hu₂ (i : I) : {z | u i z < 0} = ball (0 : ℂ) (r i) := by
    ext z
    change Complex.normSq z - r i ^ 2 < 0 ↔ z ∈ ball (0 : ℂ) (r i)
    rw [sub_neg, ← Complex.sq_norm, mem_ball_zero_iff]
    exact sq_lt_sq₀ (norm_nonneg z) (hr i).le
  have hu₃ (i : I) : {z | u i z = 0} = sphere (0 : ℂ) (r i) := by
    ext z
    change Complex.normSq z - r i ^ 2 = 0 ↔ z ∈ sphere (0 : ℂ) (r i)
    rw [sub_eq_zero, ← Complex.sq_norm, mem_sphere_zero_iff_norm]
    exact sq_eq_sq₀ (norm_nonneg z) (hr i).le
  have hu (i : I) : ContDiff ℝ ∞ (u i) := contDiff_complex_normSq.sub contDiff_const
  have huReg (i : I) (z : ℂ) (hz : u i z = 0) :
      IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (u i) z := by
    have hz' : ‖z‖ = r i := mem_sphere_zero_iff_norm.1 (hu₃ i ▸ hz)
    have hq : 0 < 2 * Complex.normSq z := by rw [← Complex.sq_norm, hz']; exact mul_pos (by norm_num) (sq_pos_of_pos (hr i))
    apply isRegularPoint_iff_surjective_fderiv.2
    intro y
    refine ⟨(y / (2 * Complex.normSq z)) • z, ?_⟩
    rw [map_smul, smul_eq_mul, normSq_sub_sq_deriv_apply_radial, div_mul_cancel₀ _ hq.ne']
  have hg (i : I) : ∃ g : C^∞⟮𝓘(ℝ, ℂ), X; 𝓘(ℝ), ℝ⟯,
      (∀ z ∈ closedBall 0 (r i), (g : X → ℝ) =ᶠ[𝓝 (D i z)] u i ∘ (D i).symm) ∧
      {x | g x ≤ 0} = D i '' closedBall 0 (r i) ∧
      {x | g x < 0} = D i '' ball 0 (r i) ∧
      {x | g x = 0} = D i '' sphere 0 (r i) := by
    have hImage : IsClosed (D i '' closedBall 0 (r i)) :=
      ((isCompact_closedBall 0 (r i)).image_of_continuousOn
        ((D i).contMDiffOn_toFun.continuousOn.mono (hSource i))).isClosed
    obtain ⟨g, -, hLocal, hC, hO, hS⟩ := (D i).exists_contMDiffMap_regular_definingFunction
      ((hu i).contMDiff.contMDiffOn) (hu₁ i ▸ hSource i) (hu₁ i ▸ hImage) (huReg i)
    refine ⟨g, fun z hz => hLocal z (show z ∈ {w | u i w ≤ 0} by rwa [hu₁ i]), ?_, ?_, ?_⟩
    · rwa [hu₁ i] at hC
    · rwa [hu₂ i] at hO
    · rwa [hu₃ i] at hS
  choose g hgerm hClosed hOpen hSphere using hg
  have hMemC (i : I) (x : X) : g i x ≤ 0 ↔ x ∈ D i '' closedBall 0 (r i) := by
    exact Set.ext_iff.1 (hClosed i) x
  have hMemO (i : I) (x : X) : g i x < 0 ↔ x ∈ D i '' ball 0 (r i) := by
    exact Set.ext_iff.1 (hOpen i) x
  have hMemS (i : I) (x : X) : g i x = 0 ↔ x ∈ D i '' sphere 0 (r i) := by
    exact Set.ext_iff.1 (hSphere i) x
  have hProd (s : Finset I) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun x => ∏ i ∈ s, g i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty] using (contMDiff_const (c := (1 : ℝ)))
    | @insert i s hi hs =>
      simp only [Finset.prod_insert hi]
      exact ((contDiff_fst.mul contDiff_snd).contMDiff :
        ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ => p.1 * p.2)).comp
        ((g i).contMDiff.prodMk_space hs)
  let F (x : X) := -(∏ i, g i x)
  have hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ F :=
    (hProd Finset.univ).neg
  let H (i : I) (x : X) := ∏ j ∈ Finset.univ.erase i, g j x
  have hH (i : I) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (H i) :=
    hProd (Finset.univ.erase i)
  have hFactor (i : I) (x : X) : F x = -(H i x) * g i x := by
    change -(∏ j, g j x) = -(∏ j ∈ Finset.univ.erase i, g j x) * g i x
    rw [neg_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hHpos (i : I) (x : X) (hx : g i x ≤ 0) : 0 < H i x := by
    apply Finset.prod_pos
    intro j hj
    by_contra! hJ
    exact Set.disjoint_left.1 (hDis (Finset.ne_of_mem_erase hj).symm)
      ((hMemC i x).1 hx) ((hMemC j x).1 hJ)
  have hSublevel : {x | F x ≤ 0} = (⋃ i, D i '' ball 0 (r i))ᶜ := by
    ext x
    change F x ≤ 0 ↔ x ∉ ⋃ i, D i '' ball 0 (r i)
    constructor
    · intro hfx hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have hg' : g i x < 0 := (hMemO i x).2 hi
      have hp : 0 < F x := by
        rw [hFactor i x]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hHpos i x hg'.le)) hg'
      exact hp.not_ge hfx
    · intro hx
      apply neg_nonpos.2
      exact Finset.prod_nonneg fun i _ => le_of_not_gt fun h =>
        hx (mem_iUnion.2 ⟨i, (hMemO i x).1 h⟩)
  have hZeros : {x | F x = 0} = ⋃ i, D i '' sphere 0 (r i) := by
    ext x
    change -(∏ i, g i x) = 0 ↔ x ∈ ⋃ i, D i '' sphere 0 (r i)
    rw [neg_eq_zero, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, -, hi⟩
      exact mem_iUnion.2 ⟨i, (hMemS i x).1 hi⟩
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨i, Finset.mem_univ i, (hMemS i x).2 hi⟩
  have hRadial (i : I) (z : ℂ) (hz : z ∈ sphere 0 (r i)) :
      0 < fderiv ℝ (F ∘ D i) z (-z) := by
    have hzC : z ∈ closedBall 0 (r i) := sphere_subset_closedBall hz
    have hzD : z ∈ (D i).source := hSource i hzC
    have hzO : (D i).source ∈ 𝓝 z := (D i).open_source.mem_nhds hzD
    have hD := (D i).contMDiffOn_toFun.contMDiffAt hzO
    have hGlocal : (g i : X → ℝ) ∘ D i =ᶠ[𝓝 z] u i := by
      have h := hD.continuousAt.eventually (hgerm i z hzC)
      filter_upwards [h, hzO] with w hw hW
      change g i (D i w) = u i ((D i).symm (D i w)) at hw
      exact hw.trans (congrArg (u i) ((D i).toPartialEquiv.left_inv hW))
    have hOther : DifferentiableAt ℝ (fun w : ℂ => -(H i (D i w))) z :=
      (((hH i (D i z)).comp z hD).neg.contDiffAt).differentiableAt (by simp)
    have huZ : u i z = 0 := (Set.ext_iff.1 (hu₃ i) z).2 hz
    have hFShape : F ∘ D i =ᶠ[𝓝 z] fun w : ℂ => -(H i (D i w)) * u i w := by
      filter_upwards [hGlocal] with w hw
      change F (D i w) = _
      rw [hFactor i (D i w)]
      exact congrArg (fun x => -(H i (D i w)) * x) hw
    have hDer := (hOther.hasFDerivAt.mul ((hu i).differentiable (by simp) z).hasFDerivAt).fderiv
    have hDerV := congrArg (fun A : ℂ →L[ℝ] ℝ => A (-z)) hDer
    have hUder : fderiv ℝ (u i) z (-z) = -(2 * Complex.normSq z) := by
      rw [map_neg, normSq_sub_sq_deriv_apply_radial]
    have hgi : g i (D i z) = 0 := (hMemS i (D i z)).2 (mem_image_of_mem _ hz)
    rw [hFShape.fderiv_eq]
    change 0 < fderiv ℝ ((fun w => -(H i (D i w))) * u i) z (-z)
    rw [hDerV]
    simp only [huZ, zero_smul, add_zero, smul_apply, smul_eq_mul,
      hUder, neg_mul_neg]
    have hNorm : 0 < Complex.normSq z := by
      rw [← Complex.sq_norm, mem_sphere_zero_iff_norm.1 hz]
      exact sq_pos_of_pos (hr i)
    exact mul_pos (hHpos i (D i z) hgi.le) (mul_pos (by norm_num) hNorm)
  refine ⟨F, hF, ?_, hSublevel, hZeros, hRadial⟩
  rw [isRegularValue_iff]
  intro x hx
  have hx' := (Set.ext_iff.1 hZeros x).1 hx
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx'
  have hD := (D i).contMDiffOn_toFun.contMDiffAt
    ((D i).open_source.mem_nhds (hSource i (sphere_subset_closedBall hz)))
  let v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D i) z (-z)
  let d : TangentSpace 𝓘(ℝ, ℂ) (D i z) →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) F (D i z)
  have hv : 0 < d v := by
    have he := mfderiv_comp z ((hF (D i z)).mdifferentiableAt (by simp))
      (hD.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he
    have hEq : fderiv ℝ (F ∘ D i) z (-z) = d v :=
      congrArg (fun A : ℂ →L[ℝ] ℝ => A (-z)) he
    exact hEq ▸ hRadial i z hz
  apply isRegularPoint_iff.2
  intro (t : ℝ)
  change ∃ w, d w = t
  refine ⟨(t / d v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.ne']

end Thurston
