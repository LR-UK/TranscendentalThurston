module

public import LiZhongQC.Ch03.S15_Distortion
public import Thurston.MS.Reflection
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # Compactness of the boundary maps of normalised `K`-q.c. self-maps of the disc

`𝓜_K` (`IsNormalizedQCDisc K f`): `f` is a homeomorphism of the closed unit disc onto itself,
maps the open disc onto itself, is `K`-q.c. on the open disc and fixes `0`.

* `norm_sub_le_mori`: Mori's theorem (Li–Zhong `thm15_2_mori`) on the closed disc,
  `|f z₁ - f z₂| ≤ 16 |z₁ - z₂|^{1/K}`.
* `isNormalizedQCDisc_inv`: the inverse `invFunOn f (closedBall 0 1)` is again in `𝓜_K`.
* `bdryMap f : C(Circle, Circle)`, with `bdryMap_inv_comp`, `bdryMap_comp_inv`.
* `exists_isCompact_bdryMap`: the boundary maps of `𝓜_K` lie in a compact subset of
  `C(Circle, Circle)` all of whose elements are bijections (Arzelà–Ascoli).
-/

open Complex Set Metric LiZhongQC Filter Topology

noncomputable section

namespace Thurston.MS

/-- The family `𝓜_K` of normalised `K`-q.c. self-maps of the closed disc. -/
def IsNormalizedQCDisc (K : ℝ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
    f '' closedBall 0 1 = closedBall 0 1 ∧ f '' ball 0 1 = ball 0 1 ∧
    IsKQC f (ball 0 1) K ∧ f 0 = 0

section Family

variable {K : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedQCDisc K f)
include hf

theorem IsNormalizedQCDisc.one_le : 1 ≤ K := hf.2.2.2.2.1.2.1

theorem IsNormalizedQCDisc.norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖f z‖ = 1 := by
  obtain ⟨-, hinj, hB, hb, -⟩ := hf
  have hzB : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hfz : ‖f z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hB ▸ mem_image_of_mem f hzB)
  refine le_antisymm hfz (not_lt.1 fun hlt => ?_)
  obtain ⟨y, hy, hyz⟩ := hb.symm ▸ mem_ball_zero_iff.2 hlt
  have hyz' := hinj (ball_subset_closedBall hy) hzB hyz
  rw [hyz', mem_ball_zero_iff, hz] at hy
  exact lt_irrefl _ hy

/-- **Mori's theorem on the closed disc.** -/
theorem norm_sub_le_mori {z₁ z₂ : ℂ} (h₁ : z₁ ∈ closedBall (0 : ℂ) 1)
    (h₂ : z₂ ∈ closedBall (0 : ℂ) 1) : ‖f z₁ - f z₂‖ ≤ 16 * ‖z₁ - z₂‖ ^ (1 / K) := by
  obtain ⟨hc, -, -, hb, hqc, h0⟩ := hf
  have hK : 0 < K := by linarith [hqc.2.1]
  have hin : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
      ‖f p.1 - f p.2‖ ≤ 16 * ‖p.1 - p.2‖ ^ (1 / K) := by
    intro p hp
    obtain ⟨ha, hb'⟩ := Set.mem_prod.1 hp
    by_cases hab : p.1 = p.2
    · rw [hab]; simp only [sub_self, norm_zero]; positivity
    · exact (thm15_2_mori hqc hb h0 ha hb' hab).le
  have hcl : closure (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) = closedBall 0 1 ×ˢ closedBall 0 1 := by
    rw [closure_prod_eq, closure_ball _ one_ne_zero]
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖f p.1 - f p.2‖)
      (closure (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) := by
    rw [hcl]
    have h1 : MapsTo (fun p : ℂ × ℂ => p.1) (closedBall 0 1 ×ˢ closedBall 0 1) (closedBall 0 1) :=
      fun p hp => (Set.mem_prod.1 hp).1
    have h2 : MapsTo (fun p : ℂ × ℂ => p.2) (closedBall 0 1 ×ˢ closedBall 0 1) (closedBall 0 1) :=
      fun p hp => (Set.mem_prod.1 hp).2
    exact ((hc.comp continuousOn_fst h1).sub (hc.comp continuousOn_snd h2)).norm
  have hcont' : ContinuousOn (fun p : ℂ × ℂ => 16 * ‖p.1 - p.2‖ ^ (1 / K))
      (closure (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :=
    (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.rpow_const
      fun _ => Or.inr (by positivity))).continuousOn
  exact le_on_closure hin hcont hcont'
    (show ((z₁, z₂) : ℂ × ℂ) ∈ closure (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) by
      rw [hcl]; exact ⟨h₁, h₂⟩)

/-- The inverse of a member of `𝓜_K`. -/
abbrev discInv (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f (closedBall 0 1)

omit hf in
theorem discInv_def : discInv f = Function.invFunOn f (closedBall 0 1) := rfl

theorem IsNormalizedQCDisc.inv_apply {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    discInv f (f z) = z := hf.2.1.leftInvOn_invFunOn hz

theorem IsNormalizedQCDisc.apply_inv {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    f (discInv f w) = w := by
  have hs : SurjOn f (closedBall 0 1) (closedBall 0 1) := by
    intro w hw; rw [hf.2.2.1]; exact hw
  exact hs.rightInvOn_invFunOn hw

theorem IsNormalizedQCDisc.inv_mem {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    discInv f w ∈ closedBall (0 : ℂ) 1 := by
  have hs : SurjOn f (closedBall 0 1) (closedBall 0 1) := by
    intro w hw; rw [hf.2.2.1]; exact hw
  exact hs.mapsTo_invFunOn hw

/-- The inverse of a member of `𝓜_K` is in `𝓜_K`. -/
theorem isNormalizedQCDisc_inv : IsNormalizedQCDisc K (discInv f) := by
  obtain ⟨hc, hinj, hB, hb, hqc, h0⟩ := id hf
  have hball_inv : ∀ w ∈ ball (0 : ℂ) 1, discInv f w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    have hwB := ball_subset_closedBall hw
    rcases (mem_closedBall_zero_iff.1 (hf.inv_mem hwB)).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · have := hf.norm_eq_one h
      rw [hf.apply_inv hwB] at this
      rw [mem_ball_zero_iff, this] at hw
      exact absurd hw (lt_irrefl 1)
  refine ⟨continuousOn_invFunOn_of_isCompact (isCompact_closedBall 0 1) hc hinj hB, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a ha b hb' hab
    rw [← hf.apply_inv ha, hab, hf.apply_inv hb']
  · refine Subset.antisymm (fun _ ⟨w, hw, hwe⟩ => hwe ▸ hf.inv_mem hw) fun z hz => ?_
    exact ⟨f z, hB ▸ mem_image_of_mem f hz, hf.inv_apply hz⟩
  · refine Subset.antisymm (fun _ ⟨w, hw, hwe⟩ => hwe ▸ hball_inv w hw) fun z hz => ?_
    exact ⟨f z, hb ▸ mem_image_of_mem f hz, hf.inv_apply (ball_subset_closedBall hz)⟩
  · have h := thm7_2_inv hqc
    rw [hb] at h
    refine ad_isKQC_congr h fun w hw => ?_
    have hs : SurjOn f (ball 0 1) (ball 0 1) := by intro w hw; rw [hb]; exact hw
    have ha := hs.mapsTo_invFunOn hw
    have hfa := hs.rightInvOn_invFunOn hw
    exact hinj (hf.inv_mem (ball_subset_closedBall hw)) (ball_subset_closedBall ha)
      ((hf.apply_inv (ball_subset_closedBall hw)).trans hfa.symm)
  · have := hf.inv_apply (z := 0) (mem_closedBall_self zero_le_one)
    rwa [h0] at this

/-- The boundary map `∂f : Circle → Circle` of a member of `𝓜_K`. -/
def bdryMap : C(Circle, Circle) where
  toFun x := ⟨f x, mem_sphere_zero_iff_norm.2 (hf.norm_eq_one x.norm_coe)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact hf.1.comp_continuous continuous_subtype_val fun x =>
      mem_closedBall_zero_iff.2 x.norm_coe.le

theorem coe_bdryMap (x : Circle) : (bdryMap hf x : ℂ) = f x := rfl

end Family

theorem bdryMap_inv_comp {K : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedQCDisc K f) :
    (bdryMap (isNormalizedQCDisc_inv hf)).comp (bdryMap hf) = ContinuousMap.id Circle := by
  ext x
  simp only [ContinuousMap.comp_apply, coe_bdryMap, ContinuousMap.id_apply]
  exact hf.inv_apply (mem_closedBall_zero_iff.2 x.norm_coe.le)

theorem bdryMap_comp_inv {K : ℝ} {f : ℂ → ℂ} (hf : IsNormalizedQCDisc K f) :
    (bdryMap hf).comp (bdryMap (isNormalizedQCDisc_inv hf)) = ContinuousMap.id Circle := by
  ext x
  simp only [ContinuousMap.comp_apply, coe_bdryMap, ContinuousMap.id_apply]
  exact hf.apply_inv (mem_closedBall_zero_iff.2 x.norm_coe.le)

/-! ### Arzelà–Ascoli -/

theorem exists_delta_mori {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : ℝ, 0 ≤ d → d < δ → 16 * d ^ (1 / K) < ε := by
  refine ⟨(ε / 16) ^ K, by positivity, fun d hd hdδ => ?_⟩
  have h := Real.rpow_lt_rpow hd hdδ (one_div_pos.2 hK)
  rw [one_div, Real.rpow_rpow_inv (by positivity) hK.ne'] at h
  rw [one_div]
  linarith

/-- The Hölder set `{g : |g x - g y| ≤ 16 |x - y|^{1/K}}` of self-maps of the circle. -/
def moriSet (K : ℝ) : Set (Circle → Circle) :=
  {g | ∀ x y : Circle, dist (g x) (g y) ≤ 16 * dist x y ^ (1 / K)}

theorem isCompact_moriSet (K : ℝ) : IsCompact (moriSet K) := by
  refine isCompact_univ.of_isClosed_subset ?_ (subset_univ _)
  simp only [moriSet, setOf_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const

theorem continuous_of_mem_moriSet {K : ℝ} (hK : 0 < K) {g : Circle → Circle}
    (hg : g ∈ moriSet K) : Continuous g := by
  refine Metric.continuous_iff.2 fun x ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := exists_delta_mori hK hε
  exact ⟨δ, hδ, fun y hy => (hg y x).trans_lt (h _ dist_nonneg hy)⟩

/-- **Compactness of boundary maps.** The boundary maps of the normalised `K`-q.c. self-maps of
the disc lie in a compact subset of `C(Circle, Circle)` consisting of bijections. -/
theorem exists_isCompact_bdryMap (K : ℝ) :
    ∃ C : Set C(Circle, Circle), IsCompact C ∧ (∀ φ ∈ C, Function.Bijective φ) ∧
      ∀ (f : ℂ → ℂ) (hf : IsNormalizedQCDisc K f), bdryMap hf ∈ C := by
  by_cases hK : 0 < K
  swap
  · refine ⟨∅, isCompact_empty, by simp, fun f hf => absurd (by linarith [hf.one_le]) hK⟩
  -- the Hölder set in `C(Circle, Circle)`
  set E : Set C(Circle, Circle) := {φ | ∀ x y : Circle, dist (φ x) (φ y) ≤ 16 * dist x y ^ (1 / K)}
    with hE
  have hEc : IsClosed E := by
    simp only [hE, setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((continuous_eval_const x).dist
        (continuous_eval_const y)) continuous_const
  have hEcpt : IsCompact E := by
    refine ArzelaAscoli.isCompact_of_equicontinuous E ?_ ?_
    · have : ContinuousMap.toFun '' E = moriSet K := by
        ext g
        refine ⟨fun ⟨φ, hφ, he⟩ => he ▸ hφ, fun hg => ⟨⟨g, continuous_of_mem_moriSet hK hg⟩, hg, rfl⟩⟩
      rw [this]
      exact isCompact_moriSet K
    · intro x₀
      refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
      obtain ⟨δ, hδ, h⟩ := exists_delta_mori hK hε
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with y hy
      intro φ
      exact (φ.2 x₀ y).trans_lt (h _ dist_nonneg (by rw [dist_comm]; exact hy))
  have hmem : ∀ (f : ℂ → ℂ) (hf : IsNormalizedQCDisc K f), bdryMap hf ∈ E := by
    intro f hf x y
    show dist (f x) (f y) ≤ 16 * dist (x : ℂ) (y : ℂ) ^ (1 / K)
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_mori hf (mem_closedBall_zero_iff.2 x.norm_coe.le)
      (mem_closedBall_zero_iff.2 y.norm_coe.le)
  -- pairs of a boundary map and the boundary map of the inverse
  set T : Set (C(Circle, Circle) × C(Circle, Circle)) :=
    {p | ∃ (f : ℂ → ℂ) (hf : IsNormalizedQCDisc K f),
      p = (bdryMap hf, bdryMap (isNormalizedQCDisc_inv hf))} with hT
  have hTE : closure T ⊆ E ×ˢ E := by
    refine closure_minimal ?_ (hEc.prod hEc)
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨hmem f hf, hmem _ (isNormalizedQCDisc_inv hf)⟩
  have hTc : IsCompact (closure T) := (hEcpt.prod hEcpt).of_isClosed_subset isClosed_closure hTE
  set Z : Set (C(Circle, Circle) × C(Circle, Circle)) :=
    {p | p.2.comp p.1 = ContinuousMap.id Circle ∧ p.1.comp p.2 = ContinuousMap.id Circle} with hZ
  have hZc : IsClosed Z :=
    (isClosed_eq ContinuousMap.continuous_comp' continuous_const).inter
      (isClosed_eq (ContinuousMap.continuous_comp'.comp continuous_swap) continuous_const)
  have hTZ : closure T ⊆ Z := by
    refine closure_minimal ?_ hZc
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨bdryMap_inv_comp hf, bdryMap_comp_inv hf⟩
  refine ⟨Prod.fst '' closure T, hTc.image continuous_fst, ?_, fun f hf => ?_⟩
  · rintro _ ⟨⟨φ, ψ⟩, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hTZ hp
    refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun x => ?_, fun x => ?_⟩
    · exact DFunLike.congr_fun h1 x
    · exact DFunLike.congr_fun h2 x
  · exact ⟨_, subset_closure ⟨f, hf, rfl⟩, rfl⟩

end Thurston.MS
