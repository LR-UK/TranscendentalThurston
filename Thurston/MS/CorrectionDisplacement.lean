module

public import Thurston.MS.DEDisplacement
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance

@[expose] public section

/-! # Uniform hyperbolic displacement of the Douady–Earle correction

For a `K`-q.c. homeomorphism `a` of the closed disc (`IsQCDiscHomeo K a`) and `ψ = ∂(a⁻¹)`, the
Douady–Earle correction `T(a) = E(ψ) ∘ a` moves every point of the open disc by a hyperbolic
distance bounded in terms of `K` alone (`exists_hyperbolicDist_correction_le`).

Proof: fix `z`, put `w = a z`, `M = g_{-z}` (so `M 0 = z`) and `N = g_w` (so `N w = 0`). Then
`b = N ∘ a ∘ M` lies in the normalised family `𝓜_K`, conformal naturality of `E` gives
`E(∂(b⁻¹))(0) = g_z (T(a) z)`, and Möbius invariance gives `d(z, T(a) z) = d(0, g_z (T(a) z))`,
which `exists_bound_extension_zero` bounds.
-/

open Complex Set Metric LiZhongQC

noncomputable section

namespace Thurston.MS

/-- A `K`-q.c. homeomorphism of the closed unit disc mapping the open disc onto itself
(`𝓜_K` without the normalisation `a 0 = 0`). -/
def IsQCDiscHomeo (K : ℝ) (a : ℂ → ℂ) : Prop :=
  ContinuousOn a (closedBall 0 1) ∧ InjOn a (closedBall 0 1) ∧
    a '' closedBall 0 1 = closedBall 0 1 ∧ a '' ball 0 1 = ball 0 1 ∧ IsKQC a (ball 0 1) K

theorem IsQCDiscHomeo.isNormalizedQCDisc {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a)
    (h0 : a 0 = 0) : IsNormalizedQCDisc K a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, h0⟩

section Homeo

variable {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a)
include ha

theorem IsQCDiscHomeo.norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖a z‖ = 1 := by
  obtain ⟨-, hinj, hB, hb, -⟩ := ha
  have hzB : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  have hfz : ‖a z‖ ≤ 1 := mem_closedBall_zero_iff.1 (hB ▸ mem_image_of_mem a hzB)
  refine le_antisymm hfz (not_lt.1 fun hlt => ?_)
  obtain ⟨y, hy, hyz⟩ := hb.symm ▸ mem_ball_zero_iff.2 hlt
  have hyz' := hinj (ball_subset_closedBall hy) hzB hyz
  rw [hyz', mem_ball_zero_iff, hz] at hy
  exact lt_irrefl _ hy

theorem IsQCDiscHomeo.inv_apply {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    discInv a (a z) = z := ha.2.1.leftInvOn_invFunOn hz

theorem IsQCDiscHomeo.apply_inv {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    a (discInv a w) = w := by
  have hs : SurjOn a (closedBall 0 1) (closedBall 0 1) := by
    intro w hw; rw [ha.2.2.1]; exact hw
  exact hs.rightInvOn_invFunOn hw

theorem IsQCDiscHomeo.inv_mem {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    discInv a w ∈ closedBall (0 : ℂ) 1 := by
  have hs : SurjOn a (closedBall 0 1) (closedBall 0 1) := by
    intro w hw; rw [ha.2.2.1]; exact hw
  exact hs.mapsTo_invFunOn hw

/-- A boundary map `ψ` of `a⁻¹` is a bijective continuous self-map of the circle. -/
theorem IsQCDiscHomeo.bdry_inv_props (ψ : Circle → Circle)
    (hψ : ∀ ζ : Circle, (ψ ζ : ℂ) = discInv a ζ) : Function.Bijective ψ ∧ Continuous ψ := by
  have hζB : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 ζ.norm_coe.le
  refine ⟨⟨fun ζ₁ ζ₂ h => ?_, fun η => ?_⟩, ?_⟩
  · have h' := congrArg (fun ζ : Circle => a (ζ : ℂ)) h
    simp only [hψ, ha.apply_inv (hζB _)] at h'
    exact Circle.ext h'
  · have hmem : a (η : ℂ) ∈ Submonoid.unitSphere ℂ :=
      mem_sphere_zero_iff_norm.2 (ha.norm_eq_one η.norm_coe)
    let ζ : Circle := ⟨a (η : ℂ), hmem⟩
    have hζ : (ζ : ℂ) = a (η : ℂ) := rfl
    refine ⟨ζ, Circle.ext ?_⟩
    rw [hψ ζ, hζ]
    exact ha.inv_apply (hζB η)
  · have hc : ContinuousOn (discInv a) (closedBall 0 1) :=
      continuousOn_invFunOn_of_isCompact (isCompact_closedBall 0 1) ha.1 ha.2.1 ha.2.2.1
    refine continuous_induced_rng.2 ?_
    have : (fun ζ : Circle => ((ψ ζ : Circle) : ℂ)) = fun ζ : Circle => discInv a ζ :=
      funext hψ
    change Continuous (fun ζ : Circle => ((ψ ζ : Circle) : ℂ))
    rw [this]
    exact hc.comp_continuous continuous_subtype_val hζB

end Homeo

/-! ### Disc automorphisms `g_c = diskAut c` -/

section DiskAut

variable {c : ℂ} (hc : ‖c‖ < 1)
include hc

theorem isDiskAut_diskAut : IsDiskAut (diskAut c) :=
  Or.inl ⟨1, c, by simp, hc, fun z => by simp⟩

theorem diskAut_diskAut_neg {u : ℂ} (hu : ‖u‖ ≤ 1) : diskAut c (diskAut (-c) u) = u :=
  diskAut_neg_left_inv hc hu

theorem diskAut_neg_diskAut {u : ℂ} (hu : ‖u‖ ≤ 1) : diskAut (-c) (diskAut c u) = u := by
  have := diskAut_neg_left_inv (a := -c) (by rwa [norm_neg]) hu
  rwa [neg_neg] at this

theorem continuousOn_diskAut : ContinuousOn (diskAut c) (closedBall 0 1) := fun u hu =>
  (diskAut_differentiableAt c u hc (mem_closedBall_zero_iff.1 hu)).continuousAt.continuousWithinAt

theorem image_diskAut_closedBall : diskAut c '' closedBall 0 1 = closedBall 0 1 := by
  have hnc : ‖-c‖ < 1 := by rwa [norm_neg]
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_closedBall_zero_iff.2 (diskAut_norm_le_one c v hc (mem_closedBall_zero_iff.1 hv))
  · have hu' := mem_closedBall_zero_iff.1 hu
    exact ⟨diskAut (-c) u, mem_closedBall_zero_iff.2 (diskAut_norm_le_one (-c) u hnc hu'),
      diskAut_diskAut_neg hc hu'⟩

theorem image_diskAut_ball : diskAut c '' ball 0 1 = ball 0 1 := by
  have hnc : ‖-c‖ < 1 := by rwa [norm_neg]
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_ball_zero_iff.2 (diskAut_maps_disk_to_disk c v hc (mem_ball_zero_iff.1 hv))
  · have hu' := mem_ball_zero_iff.1 hu
    exact ⟨diskAut (-c) u, mem_ball_zero_iff.2 (diskAut_maps_disk_to_disk (-c) u hnc hu'),
      diskAut_diskAut_neg hc hu'.le⟩

theorem injOn_diskAut : InjOn (diskAut c) (closedBall 0 1) := by
  intro u hu v hv huv
  rw [← diskAut_neg_diskAut hc (mem_closedBall_zero_iff.1 hu), huv,
    diskAut_neg_diskAut hc (mem_closedBall_zero_iff.1 hv)]

theorem isKQC_diskAut : IsKQC (diskAut c) (ball 0 1) 1 :=
  isKQC_one_of_conformal Metric.isOpen_ball
    ⟨fun u hu => (diskAut_differentiableAt c u hc
      (mem_ball_zero_iff.1 hu).le).differentiableWithinAt,
     (injOn_diskAut hc).mono ball_subset_closedBall, image_diskAut_ball hc⟩

end DiskAut

/-- `b = g_w ∘ a ∘ g_{-z}` lies in `𝓜_K` when `w = a z`. -/
theorem isNormalizedQCDisc_conj {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a) {z : ℂ}
    (hz : ‖z‖ < 1) :
    IsNormalizedQCDisc K (fun u => diskAut (a z) (a (diskAut (-z) u))) := by
  obtain ⟨hac, hai, haB, hab, haK⟩ := ha
  have hnz : ‖-z‖ < 1 := by rwa [norm_neg]
  have hw : ‖a z‖ < 1 := mem_ball_zero_iff.1 (hab ▸ mem_image_of_mem a (mem_ball_zero_iff.2 hz))
  have hMB : MapsTo (diskAut (-z)) (closedBall 0 1) (closedBall 0 1) := fun u hu =>
    image_diskAut_closedBall hnz ▸ mem_image_of_mem _ hu
  have haBm : MapsTo a (closedBall 0 1) (closedBall 0 1) := fun u hu => haB ▸ mem_image_of_mem _ hu
  have himg : ∀ s : Set ℂ, (fun u => diskAut (a z) (a (diskAut (-z) u))) '' s =
      diskAut (a z) '' (a '' (diskAut (-z) '' s)) := fun s => by
    simp only [image_image]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_diskAut hw).comp (hac.comp (continuousOn_diskAut hnz) hMB)
      (haBm.comp hMB)
  · exact (injOn_diskAut hw).comp (hai.comp (injOn_diskAut hnz) hMB) (haBm.comp hMB)
  · rw [himg, image_diskAut_closedBall hnz, haB, image_diskAut_closedBall hw]
  · rw [himg, image_diskAut_ball hnz, hab, image_diskAut_ball hw]
  · have h1 := thm7_1_comp (isKQC_diskAut hnz) haK (image_diskAut_ball hnz).le
    have h2 := thm7_1_comp h1 (isKQC_diskAut hw) (by
      rw [image_comp, image_diskAut_ball hnz, hab])
    rw [one_mul, mul_one] at h2
    exact h2
  · simp only
    rw [diskAut_zero, neg_neg, diskAut_self _ hw]

/-- **Uniform hyperbolic displacement of the Douady–Earle correction.** For every `K` there is
`C` such that for every `K`-q.c. homeomorphism `a` of the closed disc, every boundary map `ψ` of
`a⁻¹`, and every `z` in the open disc, `d(z, T(a) z) ≤ C`, where `T(a) = E(ψ) ∘ a`. -/
theorem exists_hyperbolicDist_correction_le (K : ℝ) :
    ∃ C : ℝ, ∀ (a : ℂ → ℂ), IsQCDiscHomeo K a → ∀ ψ : Circle → Circle,
      (∀ ζ : Circle, (ψ ζ : ℂ) = discInv a ζ) → ∀ z : ℂ, ‖z‖ < 1 →
        TauCeti.hyperbolicDist z (correction a ψ z) ≤ C := by
  obtain ⟨r, hr1, hr⟩ := exists_bound_extension_zero K
  refine ⟨Real.artanh r, fun a ha ψ hψ z hz => ?_⟩
  obtain ⟨hψb, hψc⟩ := ha.bdry_inv_props ψ hψ
  set w := a z with hwdef
  have hw : ‖w‖ < 1 :=
    mem_ball_zero_iff.1 (ha.2.2.2.1 ▸ mem_image_of_mem a (mem_ball_zero_iff.2 hz))
  have hnz : ‖-z‖ < 1 := by rwa [norm_neg]
  have hnw : ‖-w‖ < 1 := by rwa [norm_neg]
  have hb := isNormalizedQCDisc_conj ha hz
  set b : ℂ → ℂ := fun u => diskAut w (a (diskAut (-z) u)) with hbdef
  -- the boundary map of `b⁻¹`
  set ψg := diskAutToCircle (diskAut z) (isDiskAut_diskAut hz)
  set ψh := diskAutToCircle (diskAut (-w)) (isDiskAut_diskAut hnw)
  have hζB : ∀ ζ : Circle, (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := fun ζ =>
    mem_closedBall_zero_iff.2 ζ.norm_coe.le
  have hbdry : (bdryMap (isNormalizedQCDisc_inv hb) : Circle → Circle) = ψg ∘ ψ ∘ ψh := by
    funext ζ
    apply Circle.ext
    rw [coe_bdryMap]
    change discInv b ζ = diskAut z (ψ (ψh ζ))
    rw [hψ]
    change discInv b ζ = diskAut z (discInv a (diskAut (-w) ζ))
    have hu : diskAut (-w) ζ ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (diskAut_norm_le_one _ _ hnw ζ.norm_coe.le)
    have hv : discInv a (diskAut (-w) ζ) ∈ closedBall (0 : ℂ) 1 := ha.inv_mem hu
    have hcand : diskAut z (discInv a (diskAut (-w) ζ)) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (diskAut_norm_le_one _ _ hz (mem_closedBall_zero_iff.1 hv))
    refine hb.2.1 (hb.inv_mem (hζB ζ)) hcand ?_
    rw [hb.apply_inv (hζB ζ)]
    change (ζ : ℂ) = diskAut w (a (diskAut (-z) (diskAut z (discInv a (diskAut (-w) ζ)))))
    rw [diskAut_neg_diskAut hz (mem_closedBall_zero_iff.1 hv), ha.apply_inv hu,
      diskAut_diskAut_neg hw ζ.norm_coe.le]
  -- naturality
  have hnat := extension_naturality ψ (diskAut z) (diskAut (-w)) ψg ψh (isDiskAut_diskAut hz)
    (isDiskAut_diskAut hnw) (fun _ => rfl) (fun _ => rfl) hψb hψc
    (bijective_diskAutToCircle_of_isDiskAut _ _) (bijective_diskAutToCircle_of_isDiskAut _ _)
    0 (by norm_num)
  rw [diskAut_zero, neg_neg] at hnat
  have hbound := hr b hb
  rw [hbdry, hnat] at hbound
  -- Möbius invariance
  set T := extension ψ w with hT
  have hTn : ‖T‖ < 1 := extension_mem_disk ψ hψb hψc w hw
  have hcorr : correction a ψ z = T := rfl
  have hinv := TauCeti.hyperbolicDist_unitDiscMoebius (Complex.UnitDisc.mk z hz)
    (Complex.UnitDisc.mk z hz) (Complex.UnitDisc.mk T hTn)
  simp only [Complex.UnitDisc.coe_mk] at hinv
  have e1 : ((z - z) / (1 - (starRingEnd ℂ) z * z)) = 0 := by simp
  have e2 : (T - z) / (1 - (starRingEnd ℂ) z * T) = diskAut z T := rfl
  rw [e1, e2] at hinv
  rw [hcorr, ← hinv, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]
  exact Real.artanh_le_artanh (by linarith [norm_nonneg (diskAut z T)]) hr1 hbound

end Thurston.MS
