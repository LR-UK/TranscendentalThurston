module

public import Thurston.MS.HoloDiscCover
public import LiZhongQC.Ch09.S31_FiniteType
public import LiZhongQC.Ch07.S27_TeichmullerExistence
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.Conformal.LocalDegree

@[expose] public section

/-! # Disc covers of non-exceptional punctured surfaces (bridge step B1)

**Theorem** (`exists_isHoloDiscCover_punctured`). Let `X` be a closed Riemann surface of genus
`g` and `P` a set of `n` points with `(g, n, 0)` non-exceptional. Then `X ∖ P` has a holomorphic
disc cover in the sense of `MS.IsHoloDiscCover`.

**Proof.** Li–Zhong's uniformisation (`s31hy_core`) gives a holomorphic covering
`p : ℍ → X ∖ P`. Compose with the Cayley map `D⁻¹ : Δ → ℍ` (`s27v_dinv`). Local inverses are
holomorphic by the one-variable inverse function theorem in a chart at the image point. The chart
expression `z ↦ ψ (p z)` is holomorphic and injective near `z₀`, since `p` is a local
homeomorphism, so its derivative does not vanish.
-/

universe u

open Set Filter Topology LiZhongQC UpperHalfPlane
open scoped Manifold ContDiff UpperHalfPlane

noncomputable section

namespace Thurston

theorem s27v_dinv_im_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (s27v_dinv w).im := by
  have h : s27v_dinv w ∈ s27v_dinv '' unitDisc := mem_image_of_mem _ (mem_ball_zero_iff.2 hw)
  rw [s27v_dinv_conformal.2.2] at h
  exact h

theorem norm_s27v_dmap_lt {z : ℂ} (hz : 0 < z.im) : ‖s27v_dmap z‖ < 1 := by
  have h : s27v_dmap z ∈ s27v_dmap '' upperHalf := mem_image_of_mem _ hz
  rw [s27v_b_dmap_conformal.2.2] at h
  exact mem_ball_zero_iff.1 h

theorem differentiableAt_s27v_dinv {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ s27v_dinv w := by
  have h1 : (1 : ℂ) + w ≠ 0 := by
    intro h
    have : w = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hw
    exact lt_irrefl _ hw
  exact (s27v_b_hasDerivAt_dinv h1).differentiableAt

theorem differentiableAt_s27v_dmap {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ s27v_dmap z :=
  s27v_b_dmap_conformal.1.differentiableAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)

theorem continuousOn_s27v_dinv : ContinuousOn s27v_dinv (Metric.ball 0 1) := fun w hw =>
  (differentiableAt_s27v_dinv (mem_ball_zero_iff.1 hw)).continuousAt.continuousWithinAt

variable {X : ClosedRS.{u}} (P : Finset X.carrier)

/-- The disc `Δ` and `ℍ` are homeomorphic through the Cayley map. -/
def discHomeoUHP : Metric.ball (0 : ℂ) 1 ≃ₜ ℍ where
  toFun w := ⟨s27v_dinv w, s27v_dinv_im_pos (mem_ball_zero_iff.1 w.2)⟩
  invFun τ := ⟨s27v_dmap τ, mem_ball_zero_iff.2 (norm_s27v_dmap_lt τ.2)⟩
  left_inv w := Subtype.ext (s27v_b_dmap_dinv w.2)
  right_inv τ := UpperHalfPlane.ext (s27v_dinv_dmap τ.2)
  continuous_toFun := by
    rw [UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff]
    exact continuousOn_s27v_dinv.comp_continuous continuous_subtype_val fun w => w.2
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have : ContinuousOn s27v_dmap upperHalf := s27v_b_dmap_conformal.1.continuousOn
    exact this.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.2

/-- The disc parametrisation `w ↦ p (D⁻¹ w)` of `X ∖ P`. -/
def discUnif (p : ℍ → puncturedOpens P) (w : ℂ) : X.carrier :=
  ((p (ofComplex (s27v_dinv w)) : puncturedOpens P) : X.carrier)

theorem discUnif_of_mem (p : ℍ → puncturedOpens P) {w : ℂ} (hw : ‖w‖ < 1) :
    discUnif P p w = ((p (discHomeoUHP ⟨w, mem_ball_zero_iff.2 hw⟩) : puncturedOpens P) :
      X.carrier) := by
  unfold discUnif
  rw [ofComplex_apply_of_im_pos (s27v_dinv_im_pos hw)]
  rfl

theorem continuousAt_ofComplex {z : ℂ} (hz : 0 < z.im) : ContinuousAt ofComplex z :=
  (mdifferentiableAt_ofComplex hz).continuousAt

theorem mem_puncturedOpens_iff' (x : X.carrier) : x ∈ puncturedOpens P ↔ x ∉ P := by
  simp [puncturedOpens]

/-- **Disc covers of non-exceptional punctured surfaces.** -/
theorem exists_isHoloDiscCover_punctured {g n : ℕ} (hX : HasGenus X.carrier g) (hP : P.card = n)
    (hex : ¬ IsExceptionalType g n 0) :
    ∃ π : ℂ → X.carrier, MS.IsHoloDiscCover (↑P : Set X.carrier) π := by
  classical
  obtain ⟨Γ, p, -, -, hcov, hhol, hsurj, -⟩ := s31hy_core hX P hP hex
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : puncturedOpens P → X.carrier) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have hnot : ∀ w : ℂ, discUnif P p w ∉ (↑P : Set X.carrier) := fun w =>
    (mem_puncturedOpens_iff' P _).1 (p _).2
  -- holomorphy of the parametrisation on the disc
  have hmd : ∀ w : ℂ, ‖w‖ < 1 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (discUnif P p) w := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s27v_dinv w :=
      (differentiableAt_s27v_dinv hw).mdifferentiableAt
    have h2 := mdifferentiableAt_ofComplex (s27v_dinv_im_pos hw)
    exact (hval _).comp w ((hhol _).comp w (h2.comp w h1))
  refine ⟨discUnif P p, fun w _ => hnot w, ?_, ?_, hmd, ?_⟩
  · -- surjectivity
    intro y hy
    obtain ⟨τ, hτ⟩ := hsurj ⟨y, (mem_puncturedOpens_iff' P y).2 hy⟩
    have hw : ‖s27v_dmap τ‖ < 1 := norm_s27v_dmap_lt τ.2
    refine ⟨s27v_dmap τ, hw, ?_⟩
    rw [discUnif_of_mem P p hw]
    have : discHomeoUHP ⟨s27v_dmap τ, mem_ball_zero_iff.2 hw⟩ = τ :=
      discHomeoUHP.apply_symm_apply τ
    rw [this, hτ]
  · -- the covering property
    have hE : (puncturedOpens P : Set X.carrier) = (↑P : Set X.carrier)ᶜ := by
      ext x; simp [puncturedOpens]
    have hopen : IsOpen ((↑P : Set X.carrier)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
    let E : (puncturedOpens P : Set X.carrier) ≃ₜ ((↑P : Set X.carrier)ᶜ : Set X.carrier) :=
      Homeomorph.setCongr hE
    refine IsCoveringMapOn.of_isCoveringMap_subtype hopen (fun w => hnot w) ?_
    have hfun : (fun w : Metric.ball (0 : ℂ) 1 =>
        (⟨discUnif P p w, hnot w⟩ : ((↑P : Set X.carrier)ᶜ : Set X.carrier))) =
        E ∘ p ∘ discHomeoUHP := by
      funext w
      apply Subtype.ext
      exact discUnif_of_mem P p (mem_ball_zero_iff.1 w.2)
    rw [hfun]
    exact (hcov.comp_homeomorph discHomeoUHP).homeomorph_comp E
  · -- holomorphic local inverses, via the inverse function theorem in a chart
    intro w hw
    set z₀ := s27v_dinv w with hz₀
    have hz₀im : 0 < z₀.im := s27v_dinv_im_pos hw
    set τ := ofComplex z₀ with hτ
    set x := discUnif P p w with hx
    set ψ := chartAt ℂ x with hψ
    obtain ⟨e, hτe, hpe⟩ := hcov.isLocalHomeomorph τ
    set F : ℂ → ℂ := fun z => ψ ((p (ofComplex z) : puncturedOpens P) : X.carrier) with hF
    set O : Set ℂ := {z | 0 < z.im ∧ ofComplex z ∈ e.source ∧
      ((p (ofComplex z) : puncturedOpens P) : X.carrier) ∈ ψ.source} with hO
    have hpcont : Continuous p := hcov.continuous
    have hOo : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      rintro z ⟨hz, hze, hzψ⟩
      have hc := continuousAt_ofComplex hz
      have hC := (continuous_subtype_val.continuousAt.comp
        (hpcont.continuousAt.comp hc)).preimage_mem_nhds (ψ.open_source.mem_nhds hzψ)
      have hAll := Filter.inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
        (Filter.inter_mem (hc.preimage_mem_nhds (e.open_source.mem_nhds hze)) hC)
      exact Filter.mem_of_superset hAll fun z h => ⟨h.1, h.2.1, h.2.2⟩
    have hz₀O : z₀ ∈ O := ⟨hz₀im, hτe, mem_chart_source ℂ x⟩
    have hFd : DifferentiableOn ℂ F O := by
      intro z hz
      have h1 := mdifferentiableAt_ofComplex hz.1
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ ((p (ofComplex z) : puncturedOpens P) : X.carrier) :=
        mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hz.2.2
      have h3 := h2.comp z ((hval _).comp z ((hhol _).comp z h1))
      exact (mdifferentiableAt_iff_differentiableAt.1 h3).differentiableWithinAt
    have hFinj : InjOn F O := by
      intro a ha b hb hab
      have h1 := ψ.injOn ha.2.2 hb.2.2 hab
      have h2 : p (ofComplex a) = p (ofComplex b) := Subtype.ext h1
      rw [hpe] at h2
      have h3 := e.injOn ha.2.1 hb.2.1 h2
      rw [ofComplex_apply_of_im_pos ha.1, ofComplex_apply_of_im_pos hb.1] at h3
      exact congrArg UpperHalfPlane.coe h3
    have hne : deriv F z₀ ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hFd hOo hFinj hz₀O
    have hstrict : HasStrictDerivAt F (deriv F z₀) z₀ :=
      (hFd.analyticAt (hOo.mem_nhds hz₀O)).hasStrictDerivAt
    set L := hstrict.localInverse F (deriv F z₀) z₀ hne with hL
    have hLd : HasStrictDerivAt L (deriv F z₀)⁻¹ (F z₀) := hstrict.to_localInverse hne
    have hLz₀ : L (F z₀) = z₀ := (hstrict.eventually_left_inverse hne).self_of_nhds
    have hFz₀ : F z₀ = ψ x := rfl
    refine ⟨fun y => s27v_dmap (L (ψ y)), ?_, ?_, ?_⟩
    · -- holomorphy of the section at `x`
      have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ x :=
        mdifferentiableAt_atlas (chart_mem_atlas ℂ x) (mem_chart_source ℂ x)
      have hLx : DifferentiableAt ℂ L (ψ x) := by rw [← hFz₀]; exact (HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hLd))
      have hdm : DifferentiableAt ℂ s27v_dmap (L (ψ x)) := by
        rw [← hFz₀, hLz₀]; exact differentiableAt_s27v_dmap hz₀im
      exact (hdm.comp (ψ x) hLx).mdifferentiableAt.comp x hψ
    · -- `π ∘ s = id` near `x`
      have hLc : ContinuousAt (fun y => L (ψ y)) x := by
        have h1 : ContinuousAt L (ψ x) := by rw [← hFz₀]; exact (HasDerivAt.differentiableAt (HasStrictDerivAt.hasDerivAt hLd)).continuousAt
        exact h1.comp (ψ.continuousAt (mem_chart_source ℂ x))
      have hLO : ∀ᶠ y in 𝓝 x, L (ψ y) ∈ O :=
        hLc.preimage_mem_nhds (by rw [show L (ψ x) = z₀ from hLz₀]; exact hOo.mem_nhds hz₀O)
      have hR : ∀ᶠ y in 𝓝 x, F (L (ψ y)) = ψ y := by
        have h1 := hstrict.eventually_right_inverse hne
        rw [hFz₀] at h1
        exact (ψ.continuousAt (mem_chart_source ℂ x)).eventually h1
      have hsrc : ∀ᶠ y in 𝓝 x, y ∈ ψ.source := ψ.open_source.mem_nhds (mem_chart_source ℂ x)
      filter_upwards [hLO, hR, hsrc] with y hyO hyR hys
      refine ⟨norm_s27v_dmap_lt hyO.1, ?_⟩
      have hval' : discUnif P p (s27v_dmap (L (ψ y))) =
          ((p (ofComplex (L (ψ y))) : puncturedOpens P) : X.carrier) := by
        simp only [discUnif, s27v_dinv_dmap hyO.1]
      rw [hval']
      exact ψ.injOn hyO.2.2 hys hyR
    · -- `s ∘ π = id` near `w`
      have hdc : ContinuousAt s27v_dinv w := (differentiableAt_s27v_dinv hw).continuousAt
      have hl : ∀ᶠ z in 𝓝 w, L (F (s27v_dinv z)) = s27v_dinv z :=
        hdc.eventually (hstrict.eventually_left_inverse hne)
      have hball : ∀ᶠ z in 𝓝 w, ‖z‖ < 1 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))
          fun z hz => mem_ball_zero_iff.1 hz
      filter_upwards [hl, hball] with z hz hzb
      show s27v_dmap (L (F (s27v_dinv z))) = z
      rw [hz]
      exact s27v_b_dmap_dinv (mem_ball_zero_iff.2 hzb)

end Thurston

end
