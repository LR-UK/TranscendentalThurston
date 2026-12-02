module

public import Thurston.MS.EarleMcMullen
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

@[expose] public section

/-! # Equivariance of the Earle–McMullen isotopy

Let `F` be a `K`-q.c. homeomorphism of the closed disc and `γ` an orientation-preserving disc
automorphism (`IsDiskAutPlus γ`) with `F ∘ γ = γ ∘ F` on the closed disc. Then every
`H_t = emIsotopy hF t` commutes with `γ` on the closed disc (`emIsotopy_comm`).

Proof.
1. `μ = μ_F` is `γ`-invariant: `μ (γ z) · conj γ'(z)/γ'(z) = μ z` on the disc
   (`complexDilatation_invariant`), by the Wirtinger chain rules for holomorphic pre- and
   post-composition (`s23_dilatation_comp_right`, `s23_dilatation_comp_left`), pointwise.
2. Hence `a_t ∘ γ` has dilatation `t μ` a.e. (the a.e. statement is pulled back through `γ` by
   `s23_c2_ae_pullback`), the same as `a_t = beltramiPath F t`; by Li–Zhong `uq_conformal_auto`
   there is a conformal self-map `φ` of the disc with `a_t ∘ γ = φ ∘ a_t`.
3. `φ` is a Möbius automorphism (Tau Ceti
   `exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`).
4. The relation extends to the closed disc by continuity; on the circle it gives
   `ψ_t ∘ ∂φ = ∂γ ∘ ψ_t`, and `correction_comm` concludes.
-/

open Complex Set Metric Filter Topology LiZhongQC MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Thurston.MS

open Thurston.MS.LZ

/-! ### Disc automorphisms -/

theorem diskAutPlus_norm_le_one {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖γ z‖ ≤ 1 := by
  obtain ⟨lam, c, hlam, hc, hform⟩ := hγ
  rw [hform, norm_mul, hlam, one_mul]
  exact diskAut_norm_le_one c z hc hz

theorem diskAutPlus_continuousOn {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) :
    ContinuousOn γ (closedBall 0 1) := fun z hz => by
  obtain ⟨c, -, hd⟩ := hasDerivAt_isDiskAutPlus γ hγ (mem_closedBall_zero_iff.1 hz)
  exact hd.continuousAt.continuousWithinAt

theorem eventually_leftInv_of_norm_lt {p q : ℂ → ℂ} (h : ∀ z, ‖z‖ ≤ 1 → p (q z) = z) {z : ℂ}
    (hz : ‖z‖ < 1) : ∀ᶠ w in 𝓝 z, p (q w) = w := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
  exact h w (mem_ball_zero_iff.1 hw).le

theorem image_diskAutPlus_ball {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) :
    γ '' ball 0 1 = ball 0 1 := by
  obtain ⟨g, hg, -, hright⟩ := isDiskAutPlus_inv γ hγ
  refine Subset.antisymm ?_ fun w hw => ⟨g w, ?_, hright w (mem_ball_zero_iff.1 hw).le⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (isDiskAutPlus_mapsTo_disk γ hγ z (mem_ball_zero_iff.1 hz))
  · exact mem_ball_zero_iff.2 (isDiskAutPlus_mapsTo_disk g hg w (mem_ball_zero_iff.1 hw))

theorem isConformalOnto_diskAutPlus {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) :
    IsConformalOnto γ unitDisc unitDisc := by
  obtain ⟨g, -, hleft, -⟩ := isDiskAutPlus_inv γ hγ
  refine ⟨fun z hz => (isDiskAutPlus_differentiableAt γ hγ z
    (mem_ball_zero_iff.1 hz)).differentiableWithinAt, fun x hx y hy hxy => ?_,
    image_diskAutPlus_ball hγ⟩
  rw [← hleft x (mem_ball_zero_iff.1 hx).le, ← hleft y (mem_ball_zero_iff.1 hy).le, hxy]

/-! ### Complex dilatation under disc automorphisms -/

theorem complexDilatation_congr_nhds {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    complexDilatation f z = complexDilatation g z := by
  simp only [complexDilatation, dz, dzbar, h.fderiv_eq]

/-- `μ_{f ∘ γ}(z) = μ_f(γ z) · conj γ'(z)/γ'(z)` on the disc. -/
theorem complexDilatation_comp_diskAutPlus (f : ℂ → ℂ) {γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    complexDilatation (f ∘ γ) z =
      complexDilatation f (γ z) * (conj (deriv γ z) / deriv γ z) := by
  obtain ⟨g, hg, hleft, hright⟩ := isDiskAutPlus_inv γ hγ
  have hγz := isDiskAutPlus_mapsTo_disk γ hγ z hz
  exact s23_dilatation_comp_right (isDiskAutPlus_differentiableAt γ hγ z hz)
    (isDiskAutPlus_differentiableAt g hg _ hγz) (eventually_leftInv_of_norm_lt hleft hz)
    (eventually_leftInv_of_norm_lt hright hγz)

/-- `μ_{γ ∘ f} = μ_f` at points where `f` is continuous with value in the disc. -/
theorem complexDilatation_diskAutPlus_comp {f γ : ℂ → ℂ} (hγ : IsDiskAutPlus γ) {z : ℂ}
    (hf : ContinuousAt f z) (hfz : ‖f z‖ < 1) :
    complexDilatation (γ ∘ f) z = complexDilatation f z := by
  obtain ⟨g, hg, hleft, -⟩ := isDiskAutPlus_inv γ hγ
  exact s23_dilatation_comp_left hf (isDiskAutPlus_differentiableAt γ hγ _ hfz)
    (isDiskAutPlus_differentiableAt g hg _ (isDiskAutPlus_mapsTo_disk γ hγ _ hfz))
    (eventually_leftInv_of_norm_lt hleft hfz)

/-- **Invariance of `μ_F`.** If `F ∘ γ = γ ∘ F` on the closed disc, then
`μ_F (γ z) · conj γ'(z)/γ'(z) = μ_F z` on the open disc. -/
theorem complexDilatation_invariant {K : ℝ} {F γ : ℂ → ℂ} (hF : IsQCDiscHomeo K F)
    (hγ : IsDiskAutPlus γ) (hFγ : ∀ z, ‖z‖ ≤ 1 → F (γ z) = γ (F z)) {z : ℂ} (hz : ‖z‖ < 1) :
    complexDilatation F (γ z) * (conj (deriv γ z) / deriv γ z) = complexDilatation F z := by
  have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
  have hev : F ∘ γ =ᶠ[𝓝 z] γ ∘ F := by
    filter_upwards [hnhds] with w hw
    exact hFγ w (mem_ball_zero_iff.1 hw).le
  have hFc : ContinuousAt F z := hF.1.continuousAt (mem_of_superset hnhds ball_subset_closedBall)
  rw [← complexDilatation_comp_diskAutPlus F hγ hz, complexDilatation_congr_nhds hev,
    complexDilatation_diskAutPlus_comp hγ hFc (hF.norm_lt_one hz)]

/-! ### Conjugating the Beltrami path -/

section Conj

variable {K : ℝ} {F γ : ℂ → ℂ} (hF : IsQCDiscHomeo K F) (hγ : IsDiskAutPlus γ)
  (hFγ : ∀ z, ‖z‖ ≤ 1 → F (γ z) = γ (F z))
include hF hγ hFγ

/-- `a_t ∘ γ = φ ∘ a_t` on the disc for a conformal self-map `φ` of the disc. -/
theorem exists_conformal_conj_beltramiPath {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    ∃ φ : ℂ → ℂ, IsConformalOnto φ unitDisc unitDisc ∧
      ∀ z ∈ unitDisc, beltramiPath F t (γ z) = φ (beltramiPath F t z) := by
  have hsol := isDiscNormalizedSolution_beltramiPath hF ht
  have hγc := isConformalOnto_diskAutPlus hγ
  have hγK : IsKQC γ unitDisc 1 := isKQC_one_of_conformal isOpen_ball hγc
  have hγimg : γ '' unitDisc = unitDisc := hγc.2.2
  obtain ⟨K', hK'⟩ := hsol.1
  have hg : LiZhongQC.IsQuasiconformal (beltramiPath F t ∘ γ) unitDisc :=
    ⟨1 * K', thm7_1_comp hγK hK' hγimg.subset⟩
  have hgD : (beltramiPath F t ∘ γ) '' unitDisc = unitDisc := by
    rw [image_comp, hγimg, hsol.2.1]
  have hpull : ∀ᵐ z ∂(volume.restrict unitDisc),
      complexDilatation (beltramiPath F t) (γ z) = t * complexDilatation F (γ z) :=
    s23_c2_ae_pullback hγK hγimg.subset hsol.2.2.1
  have hDm : MeasurableSet unitDisc := isOpen_ball.measurableSet
  have hμ : ∀ᵐ z ∂(volume.restrict unitDisc), complexDilatation (beltramiPath F t) z =
      complexDilatation (beltramiPath F t ∘ γ) z := by
    filter_upwards [hsol.2.2.1, hpull, ae_restrict_mem hDm] with z h1 h2 hz
    have h1' : complexDilatation (beltramiPath F t) z = t * complexDilatation F z := h1
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [complexDilatation_comp_diskAutPlus _ hγ hz', h1', h2, mul_assoc,
      complexDilatation_invariant hF hγ hFγ hz']
  exact uq_conformal_auto isOpen_ball hsol.1 hg hsol.2.1 hgD hμ

/-- The conjugating map is a Möbius automorphism of the disc. -/
theorem exists_diskAutPlus_conj_beltramiPath {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    ∃ φ : ℂ → ℂ, IsDiskAutPlus φ ∧
      ∀ z, ‖z‖ < 1 → beltramiPath F t (γ z) = φ (beltramiPath F t z) := by
  obtain ⟨φ, hφ, hconj⟩ := exists_conformal_conj_beltramiPath hF hγ hFγ ht
  have hψ := hφ.symm isOpen_ball
  have hmaps : MapsTo φ (ball 0 1) (ball 0 1) := fun z hz => by
    show φ z ∈ unitDisc
    rw [← hφ.2.2]
    exact mem_image_of_mem φ hz
  have hmaps' : MapsTo (Function.invFunOn φ unitDisc) (ball 0 1) (ball 0 1) := fun z hz => by
    exact hψ.2.2.subset (mem_image_of_mem _ hz)
  have hsurj : SurjOn φ unitDisc unitDisc := by
    intro w hw
    rw [hφ.2.2]
    exact hw
  obtain ⟨u, c, -, hform⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    hφ.1 hψ.1 hmaps hmaps' hφ.2.1.leftInvOn_invFunOn hsurj.rightInvOn_invFunOn
  refine ⟨fun z => (u : ℂ) * diskAut c z, ⟨u, c, Circle.norm_coe u, c.norm_lt_one,
    fun _ => rfl⟩, fun z hz => ?_⟩
  have hzD : z ∈ unitDisc := mem_ball_zero_iff.2 hz
  have hw' : beltramiPath F t z ∈ unitDisc :=
    (isDiscNormalizedSolution_beltramiPath hF ht).2.1 ▸ mem_image_of_mem _ hzD
  have hw : ‖beltramiPath F t z‖ < 1 := mem_ball_zero_iff.1 hw'
  rw [hconj z (mem_ball_zero_iff.2 hz)]
  have h := hform (Complex.UnitDisc.mk _ hw)
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk] at h
  rw [h]
  rfl

/-- The conjugacy on the closed disc, for the closed-disc path `ã_t`. -/
theorem exists_diskAutPlus_conj_beltramiPathBar {t : ℂ} (ht : ‖t‖ < (K + 1) / K) :
    ∃ φ : ℂ → ℂ, IsDiskAutPlus φ ∧
      ∀ z, ‖z‖ ≤ 1 → beltramiPathBar F t (γ z) = φ (beltramiPathBar F t z) := by
  obtain ⟨φ, hφ, h⟩ := exists_diskAutPlus_conj_beltramiPath hF hγ hFγ ht
  have ha := isQCDiscHomeo_beltramiPathBar hF ht
  refine ⟨φ, hφ, fun z hz => eqOn_closedBall_of_eqOn_ball
    (f := fun z => beltramiPathBar F t (γ z)) (g := fun z => φ (beltramiPathBar F t z))
    ?_ ?_ ?_ (mem_closedBall_zero_iff.2 hz)⟩
  · exact ha.1.comp (diskAutPlus_continuousOn hγ) fun w hw =>
      mem_closedBall_zero_iff.2 (diskAutPlus_norm_le_one hγ (mem_closedBall_zero_iff.1 hw))
  · exact (diskAutPlus_continuousOn hφ).comp ha.1 fun w hw =>
      mem_closedBall_zero_iff.2 (ha.norm_le_one (mem_closedBall_zero_iff.1 hw))
  · intro w hw
    have hw' := mem_ball_zero_iff.1 hw
    show beltramiPathBar F t (γ w) = φ (beltramiPathBar F t w)
    rw [beltramiPathBar_eq hF ht (isDiskAutPlus_mapsTo_disk γ hγ w hw'),
      beltramiPathBar_eq hF ht hw']
    exact h w hw'

/-- **Equivariance of the Earle–McMullen isotopy.** If `F ∘ γ = γ ∘ F` on the closed disc for a
disc automorphism `γ ∈ G₊`, then `H_t ∘ γ = γ ∘ H_t` on the closed disc for every `t`. -/
theorem emIsotopy_comm (t : unitInterval) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    emIsotopy hF t (γ z) = γ (emIsotopy hF t z) := by
  obtain ⟨φ, hφ, hconj⟩ :=
    exists_diskAutPlus_conj_beltramiPathBar hF hγ hFγ (norm_unitInterval_lt hF t)
  have ha := isQCDiscHomeo_emPath hF t
  obtain ⟨hψ, hψc⟩ := emBdry_props hF t
  have hcomm : emBdry hF t ∘ diskAutToCircle φ (Or.inl hφ) =
      diskAutToCircle γ (Or.inl hγ) ∘ emBdry hF t := by
    funext ζ
    apply Circle.ext
    simp only [Function.comp_apply]
    show discInv (beltramiPathBar F ((t : ℝ) : ℂ)) (φ ζ) =
      γ (discInv (beltramiPathBar F ((t : ℝ) : ℂ)) ζ)
    have hζ : (ζ : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ζ.norm_coe.le
    have hw := ha.inv_mem hζ
    have h2 := hconj _ (mem_closedBall_zero_iff.1 hw)
    rw [ha.apply_inv hζ] at h2
    rw [← h2]
    exact ha.inv_apply (mem_closedBall_zero_iff.2
      (diskAutPlus_norm_le_one hγ (mem_closedBall_zero_iff.1 hw)))
  exact correction_comm _ _ hψ hψc γ φ (Or.inl hγ) (Or.inl hφ) _ _ (fun _ => rfl) (fun _ => rfl)
    (bijective_diskAutToCircle γ hγ _) (bijective_diskAutToCircle φ hφ _) hcomm hconj
    (fun w hw => ha.norm_le_one hw) z hz

end Conj

/-- **The Earle–McMullen isotopy on the disc, equivariant form.** As
`exists_earleMcMullen_isotopy`, and moreover each `H_t` commutes on the closed disc with every
disc automorphism `γ ∈ G₊` that commutes with `F` on the closed disc. -/
theorem exists_earleMcMullen_isotopy_comm {K : ℝ} {F : ℂ → ℂ} (hF : IsQCDiscHomeo K F)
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
      IsKQC (H 1) (ball 0 1) K ∧
      (∀ γ : ℂ → ℂ, IsDiskAutPlus γ → (∀ z, ‖z‖ ≤ 1 → F (γ z) = γ (F z)) →
        ∀ t (z : ℂ), ‖z‖ ≤ 1 → H t (γ z) = γ (H t z)) :=
  ⟨_, fun t => beltramiPathBar F ((t : ℝ) : ℂ), emBdry hF, emIsotopy hF,
    isQCDiscHomeo_emPath hF, continuousOn_beltramiPathBar hF, coe_emBdry_apply hF,
    fun _ => rfl, continuousOn_emIsotopy hF, isDiscHomeo_emIsotopy hF,
    continuousOn_emIsotopy_inv hF, fun t _ hζ => emIsotopy_boundary hF t hζ,
    fun _ hz => emIsotopy_zero hF hz, fun _ hz => emIsotopy_one hF hFb hz,
    exists_hyperbolicDist_emIsotopy_le hF, isKQC_emIsotopy_one hF hFb,
    fun _ hγ hFγ t z hz => emIsotopy_comm hF hγ hFγ t z hz⟩

end Thurston.MS
