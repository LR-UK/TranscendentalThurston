module

public import Thurston.MS.BeltramiPath
public import Thurston.MS.ExtensionContinuity

@[expose] public section

/-! # The Earle–McMullen isotopy on the disc (continuity, endpoints, displacement)

Let `F` be a `K`-q.c. homeomorphism of the closed disc (`IsQCDiscHomeo K F`) fixing the unit
circle pointwise. With `ã_t = beltramiPathBar F t` the Beltrami path of `t μ_F`
(`Thurston.MS.BeltramiPath`) and `ψ_t = ∂(ã_t⁻¹)`, the Earle–McMullen isotopy is
`H_t = T(ã_t) = correction ã_t ψ_t = E(ψ_t) ∘ ã_t`, `t ∈ [0,1]` (`emIsotopy`).

Main theorem `exists_earleMcMullen_isotopy`: `H` is jointly continuous on
`[0,1] × closedBall 0 1`, each `H_t` is a homeomorphism of the closed disc preserving the open
disc, the inverses are jointly continuous, `H_t` fixes the unit circle, `H_0 = id`, `H_1 = F`,
`H_t` and `H_t⁻¹` move points of the open disc a uniformly bounded hyperbolic distance, and
`H_1` is `K`-q.c.; moreover `H_t = correction ã_t ψ_t` with `ã_t` uniformly quasiconformal.
-/

open Complex Set Metric Filter Topology LiZhongQC

noncomputable section

namespace Thurston.MS

/-- A homeomorphism of the closed unit disc that maps the open disc onto itself. -/
def IsDiscHomeo (f : ℂ → ℂ) : Prop :=
  ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
    f '' closedBall 0 1 = closedBall 0 1 ∧ f '' ball 0 1 = ball 0 1

theorem IsQCDiscHomeo.norm_discInv_eq_one {K : ℝ} {a : ℂ → ℂ} (ha : IsQCDiscHomeo K a) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : ‖discInv a ζ‖ = 1 := by
  have hB : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hζ.le
  refine le_antisymm (mem_closedBall_zero_iff.1 (ha.inv_mem hB)) (not_lt.1 fun hlt => ?_)
  have h := ha.norm_lt_one hlt
  rw [ha.apply_inv hB, hζ] at h
  exact lt_irrefl _ h

/-- `E(ψ)` maps the open disc onto itself. -/
theorem image_extension_ball (ψ : Circle → Circle) (hbij : Function.Bijective ψ)
    (hc : Continuous ψ) : extension ψ '' ball 0 1 = ball 0 1 := by
  have hE := (extension_isHomeomorphOn ψ hbij hc).1
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (extension_mem_disk ψ hbij hc z (mem_ball_zero_iff.1 hz))
  · obtain ⟨z, hz, rfl⟩ := hE.surjOn (ball_subset_closedBall hw)
    refine ⟨z, ?_, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    · exfalso
      have hm : z ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 h
      have h1 := extension_eq_boundary ψ ⟨z, hm⟩
      have h2 := Circle.norm_coe (ψ ⟨z, hm⟩)
      rw [← h1] at h2
      rw [mem_ball_zero_iff] at hw
      exact lt_irrefl (1 : ℝ) (h2 ▸ hw)

/-- `E(id) = id` on the closed disc. -/
theorem extension_id_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : extension id z = z := by
  rcases hz.lt_or_eq with h | h
  · exact extension_id z h
  · exact extension_eq_boundary id ⟨z, mem_sphere_zero_iff_norm.2 h⟩

section Isotopy

variable {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F)
include hF

/-- The uniform q.c. constant `K₁ = (1 + k₁)/(1 - k₁)`, `k₁ = (K-1)/K`, of the path `ã_t`. -/
theorem isQCDiscHomeo_emPath (t : unitInterval) :
    IsQCDiscHomeo ((1 + (K - 1) / K) / (1 - (K - 1) / K)) (beltramiPathBar F ((t : ℝ) : ℂ)) :=
  isQCDiscHomeo_beltramiPathBar hF (norm_unitInterval_lt hF t)

/-- `(t, w) ↦ ã_t⁻¹ w` is continuous on `[0,1] × closedBall 0 1`. -/
theorem continuousOn_emPath_inv :
    ContinuousOn (fun p : unitInterval × ℂ => discInv (beltramiPathBar F ((p.1 : ℝ) : ℂ)) p.2)
      (univ ×ˢ closedBall 0 1) :=
  continuousOn_invFunOn_family (G := fun (t : unitInterval) => beltramiPathBar F ((t : ℝ) : ℂ))
    (isCompact_closedBall 0 1) (continuousOn_beltramiPathBar hF)
    (fun t => (isQCDiscHomeo_emPath hF t).2.1) (fun t => (isQCDiscHomeo_emPath hF t).2.2.1)

theorem continuous_emPath_inv_circle :
    Continuous fun p : unitInterval × Circle =>
      discInv (beltramiPathBar F ((p.1 : ℝ) : ℂ)) (p.2 : ℂ) := by
  have hc : Continuous (fun ζ : Circle => (ζ : ℂ)) := continuous_subtype_val
  have hg : Continuous fun p : unitInterval × Circle => ((p.1, (p.2 : ℂ)) : unitInterval × ℂ) :=
    continuous_fst.prodMk (hc.comp continuous_snd)
  have hm : ∀ p : unitInterval × Circle,
      ((p.1, (p.2 : ℂ)) : unitInterval × ℂ) ∈ (univ ×ˢ closedBall (0 : ℂ) 1) :=
    fun p => ⟨mem_univ _, mem_closedBall_zero_iff.2 p.2.norm_coe.le⟩
  have h2 := (continuousOn_emPath_inv hF).comp_continuous hg hm
  exact h2

omit hF in
/-- The boundary maps `(t, ζ) ↦ ψ_t ζ = ã_t⁻¹ ζ`, as a continuous map. -/
def emBdryInv {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F) :
    C(unitInterval × Circle, Circle) :=
  ⟨fun p => (⟨discInv (beltramiPathBar F ((p.1 : ℝ) : ℂ)) (p.2 : ℂ),
    mem_sphere_zero_iff_norm.2
      ((isQCDiscHomeo_emPath hF p.1).norm_discInv_eq_one p.2.norm_coe)⟩ : Circle),
    (continuous_emPath_inv_circle hF).subtype_mk _⟩

omit hF in
/-- `ψ_t = ∂(ã_t⁻¹) : C(Circle, Circle)`, continuous in `t`. -/
def emBdry {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F) : C(unitInterval, C(Circle, Circle)) :=
  (emBdryInv hF).curry

theorem coe_emBdry_apply (t : unitInterval) (ζ : Circle) :
    ((emBdry hF t ζ : Circle) : ℂ) = discInv (beltramiPathBar F ((t : ℝ) : ℂ)) ζ := rfl

theorem emBdry_props (t : unitInterval) :
    Function.Bijective (emBdry hF t) ∧ Continuous (emBdry hF t) :=
  (isQCDiscHomeo_emPath hF t).bdry_inv_props _ (coe_emBdry_apply hF t)

omit hF in
/-- **The Earle–McMullen isotopy** `H_t = T(ã_t) = E(ψ_t) ∘ ã_t`. -/
def emIsotopy {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F) (t : unitInterval) : ℂ → ℂ :=
  correction (beltramiPathBar F ((t : ℝ) : ℂ)) (emBdry hF t)

/-- Joint continuity of the isotopy. -/
theorem continuousOn_emIsotopy :
    ContinuousOn (fun p : unitInterval × ℂ => emIsotopy hF p.1 p.2) (univ ×ˢ closedBall 0 1) := by
  rintro ⟨t, z⟩ ⟨-, hz⟩
  have ha := isQCDiscHomeo_emPath hF t
  have hinner : ContinuousWithinAt
      (fun p : unitInterval × ℂ => (emBdry hF p.1, beltramiPathBar F ((p.1 : ℝ) : ℂ) p.2))
      (univ ×ˢ closedBall 0 1) (t, z) :=
    ((emBdry hF).continuous.comp continuous_fst).continuousWithinAt.prodMk
      (continuousOn_beltramiPathBar hF (t, z) ⟨mem_univ _, hz⟩)
  have hmaps : MapsTo
      (fun p : unitInterval × ℂ => (emBdry hF p.1, beltramiPathBar F ((p.1 : ℝ) : ℂ) p.2))
      (univ ×ˢ closedBall 0 1) ({φ : C(Circle, Circle) | Function.Bijective φ} ×ˢ closedBall 0 1) := by
    rintro ⟨s, w⟩ ⟨-, hw⟩
    exact ⟨(emBdry_props hF s).1, mem_closedBall_zero_iff.2
      ((isQCDiscHomeo_emPath hF s).norm_le_one (mem_closedBall_zero_iff.1 hw))⟩
  exact ContinuousWithinAt.comp (g := fun p : C(Circle, Circle) × ℂ => extension p.1 p.2)
    (f := fun p : unitInterval × ℂ => (emBdry hF p.1, beltramiPathBar F ((p.1 : ℝ) : ℂ) p.2))
    (x := (t, z)) (continuousWithinAt_extension_pair (emBdry hF t) (emBdry_props hF t).1
      (ha.norm_le_one (mem_closedBall_zero_iff.1 hz))) hinner hmaps

/-- Each `H_t` is a homeomorphism of the closed disc mapping the open disc onto itself. -/
theorem isDiscHomeo_emIsotopy (t : unitInterval) : IsDiscHomeo (emIsotopy hF t) := by
  have ha := isQCDiscHomeo_emPath hF t
  obtain ⟨hbij, hc⟩ := emBdry_props hF t
  have hE := extension_isHomeomorphOn (emBdry hF t) hbij hc
  have hmaps : MapsTo (beltramiPathBar F ((t : ℝ) : ℂ)) (closedBall 0 1) (closedBall 0 1) :=
    fun z hz => ha.2.2.1 ▸ mem_image_of_mem _ hz
  have he : emIsotopy hF t =
      extension (emBdry hF t) ∘ beltramiPathBar F ((t : ℝ) : ℂ) := rfl
  refine ⟨hE.2.1.comp ha.1 hmaps, hE.1.injOn.comp ha.2.1 hmaps, ?_, ?_⟩
  · rw [he, image_comp, ha.2.2.1, hE.1.image_eq]
  · rw [he, image_comp, ha.2.2.2.1, image_extension_ball _ hbij hc]

/-- Joint continuity of the inverses. -/
theorem continuousOn_emIsotopy_inv :
    ContinuousOn (fun p : unitInterval × ℂ =>
      Function.invFunOn (emIsotopy hF p.1) (closedBall 0 1) p.2) (univ ×ˢ closedBall 0 1) :=
  continuousOn_invFunOn_family (isCompact_closedBall 0 1) (continuousOn_emIsotopy hF)
    (fun t => (isDiscHomeo_emIsotopy hF t).2.1) (fun t => (isDiscHomeo_emIsotopy hF t).2.2.1)

/-- `H_t` is the identity on the unit circle. -/
theorem emIsotopy_boundary (t : unitInterval) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    emIsotopy hF t ζ = ζ := by
  have ha := isQCDiscHomeo_emPath hF t
  have hm : beltramiPathBar F ((t : ℝ) : ℂ) ζ ∈ Submonoid.unitSphere ℂ :=
    mem_sphere_zero_iff_norm.2 (ha.norm_eq_one hζ)
  set η : Circle := ⟨beltramiPathBar F ((t : ℝ) : ℂ) ζ, hm⟩ with hη
  have h1 := extension_eq_boundary (emBdry hF t) η
  show extension (emBdry hF t) (beltramiPathBar F ((t : ℝ) : ℂ) ζ) = ζ
  refine h1.trans ?_
  rw [coe_emBdry_apply]
  exact ha.inv_apply (mem_closedBall_zero_iff.2 hζ.le)

/-- If `ã_t = g` on the closed disc and `g` fixes the circle, then `H_t = g` there. -/
theorem emIsotopy_eq_of_path (t : unitInterval) (g : ℂ → ℂ)
    (hg : ∀ z, ‖z‖ ≤ 1 → beltramiPathBar F ((t : ℝ) : ℂ) z = g z)
    (hgb : ∀ ζ : ℂ, ‖ζ‖ = 1 → g ζ = ζ) {z : ℂ} (hz : ‖z‖ ≤ 1) : emIsotopy hF t z = g z := by
  have ha := isQCDiscHomeo_emPath hF t
  have hψ : ⇑(emBdry hF t) = id := by
    funext ζ
    apply Circle.ext
    rw [coe_emBdry_apply]
    show discInv (beltramiPathBar F ((t : ℝ) : ℂ)) (ζ : ℂ) = (ζ : ℂ)
    have hζ : ‖(ζ : ℂ)‖ ≤ 1 := ζ.norm_coe.le
    have h1 := ha.inv_apply (mem_closedBall_zero_iff.2 hζ)
    rwa [hg _ hζ, hgb _ ζ.norm_coe] at h1
  show extension (emBdry hF t) (beltramiPathBar F ((t : ℝ) : ℂ) z) = g z
  rw [hψ, extension_id_of_norm_le (ha.norm_le_one hz), hg z hz]

theorem emIsotopy_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : emIsotopy hF 0 z = z := by
  have hcoe : (((0 : unitInterval) : ℝ) : ℂ) = 0 := by simp
  refine emIsotopy_eq_of_path hF 0 id (fun w hw => ?_) (fun _ _ => rfl) hz
  rw [hcoe]
  exact beltramiPathBar_zero hF hw

theorem emIsotopy_one (hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    emIsotopy hF 1 z = F z := by
  have hcoe : (((1 : unitInterval) : ℝ) : ℂ) = 1 := by simp
  refine emIsotopy_eq_of_path hF 1 F (fun w hw => ?_) hFb hz
  rw [hcoe]
  exact beltramiPathBar_one hF hFb hw

/-- Uniform hyperbolic displacement of `H_t` and of its inverse. -/
theorem exists_hyperbolicDist_emIsotopy_le :
    ∃ C : ℝ, ∀ (t : unitInterval) (z : ℂ), ‖z‖ < 1 →
      TauCeti.hyperbolicDist z (emIsotopy hF t z) ≤ C ∧
      TauCeti.hyperbolicDist z (Function.invFunOn (emIsotopy hF t) (closedBall 0 1) z) ≤ C := by
  obtain ⟨C, hC⟩ := exists_hyperbolicDist_correction_le ((1 + (K - 1) / K) / (1 - (K - 1) / K))
  have hd : ∀ (t : unitInterval) (z : ℂ), ‖z‖ < 1 →
      TauCeti.hyperbolicDist z (emIsotopy hF t z) ≤ C := fun t z hz =>
    hC _ (isQCDiscHomeo_emPath hF t) (emBdry hF t) (coe_emBdry_apply hF t) z hz
  refine ⟨C, fun t w hw => ⟨hd t w hw, ?_⟩⟩
  obtain ⟨-, hinj, -, hball⟩ := isDiscHomeo_emIsotopy hF t
  obtain ⟨z, hz, rfl⟩ := hball.symm ▸ mem_ball_zero_iff.2 hw
  rw [hinj.leftInvOn_invFunOn (ball_subset_closedBall hz), TauCeti.hyperbolicDist_comm]
  exact hd t z (mem_ball_zero_iff.1 hz)

/-- `H_1` is `K`-q.c. on the open disc. -/
theorem isKQC_emIsotopy_one (hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) :
    IsKQC (emIsotopy hF 1) (ball 0 1) K :=
  ad_isKQC_congr hF.2.2.2.2 fun z hz =>
    emIsotopy_one hF hFb (mem_ball_zero_iff.1 hz).le

end Isotopy

/-- **The Earle–McMullen isotopy on the disc.** Let `F` be a `K`-q.c. homeomorphism of the closed
unit disc fixing the unit circle pointwise. There are a uniformly quasiconformal path `a_t` of
homeomorphisms of the closed disc, the boundary maps `ψ_t = ∂(a_t⁻¹)`, continuous in `t`, and
`H_t = correction a_t ψ_t` (`t ∈ [0,1]`) such that:
1. `(t, z) ↦ H_t z` is continuous on `[0,1] × closedBall 0 1`;
2. each `H_t` is a homeomorphism of the closed disc mapping the open disc onto itself;
3. `(t, w) ↦ H_t⁻¹ w` is continuous on `[0,1] × closedBall 0 1`;
4. `H_t` fixes the unit circle pointwise;
5. `H_0 = id` and `H_1 = F` on the closed disc;
6. `H_t` and `H_t⁻¹` move points of the open disc a uniformly bounded hyperbolic distance;
7. `H_1` is `K`-q.c. on the open disc. -/
theorem exists_earleMcMullen_isotopy {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F)
    (hFb : ∀ ζ : ℂ, ‖ζ‖ = 1 → F ζ = ζ) :
    ∃ (K' : ℝ) (a : unitInterval → ℂ → ℂ) (ψ : C(unitInterval, C(Circle, Circle)))
      (H : unitInterval → ℂ → ℂ),
      (∀ t, IsQCDiscHomeo K' (a t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => a p.1 p.2) (univ ×ˢ closedBall 0 1) ∧
      (∀ t (ζ : Circle), ((ψ t ζ : Circle) : ℂ) = discInv (a t) ζ) ∧
      (∀ t, H t = correction (a t) (ψ t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => H p.1 p.2) (univ ×ˢ closedBall 0 1) ∧
      (∀ t, IsDiscHomeo (H t)) ∧
      ContinuousOn (fun p : unitInterval × ℂ => Function.invFunOn (H p.1) (closedBall 0 1) p.2)
        (univ ×ˢ closedBall 0 1) ∧
      (∀ t (ζ : ℂ), ‖ζ‖ = 1 → H t ζ = ζ) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → H 0 z = z) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → H 1 z = F z) ∧
      (∃ C : ℝ, ∀ t (z : ℂ), ‖z‖ < 1 →
        TauCeti.hyperbolicDist z (H t z) ≤ C ∧
        TauCeti.hyperbolicDist z (Function.invFunOn (H t) (closedBall 0 1) z) ≤ C) ∧
      IsKQC (H 1) (ball 0 1) K :=
  ⟨_, fun t => beltramiPathBar F ((t : ℝ) : ℂ), emBdry hF, emIsotopy hF,
    isQCDiscHomeo_emPath hF, continuousOn_beltramiPathBar hF, coe_emBdry_apply hF,
    fun _ => rfl, continuousOn_emIsotopy hF, isDiscHomeo_emIsotopy hF,
    continuousOn_emIsotopy_inv hF, fun t _ hζ => emIsotopy_boundary hF t hζ,
    fun _ hz => emIsotopy_zero hF hz, fun _ hz => emIsotopy_one hF hFb hz,
    exists_hyperbolicDist_emIsotopy_le hF, isKQC_emIsotopy_one hF hFb⟩

end Thurston.MS
