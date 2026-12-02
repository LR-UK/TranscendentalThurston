module

public import Thurston.Modulus.CurveModulus
public import Thurston.Modulus.AnnulusDegree
public import Thurston.Teichmuller.PullbackExists
public import Thurston.Teichmuller.PullbackCoeff
public import Thurston.Analysis.EqualDilatation
public import LiZhongQC.Ch02.S13_Representation
public import LiZhongQC.Ch01.S08_Compactness
public import LiZhongQC.Lemmas.Conformal
public import LiZhongQC.Lemmas.AnnulusQC

@[expose] public section

/-! # Sharp `K`-quasiconformal distortion of `Mod_X(β)` (model (A), first milestone)

**Theorem** (`curveMod_le_mul_curveMod_comp`). Let `φ : X → Y` be a `K`-quasiconformal
homeomorphism of Riemann surfaces. Then for every free loop `γ`
  `Mod_X(γ) ≤ K · Mod_Y(φ ∘ γ)`.
Applied to `φ⁻¹`, this gives `Mod_Y(φ ∘ γ) ≤ K · Mod_X(γ)` (`curveMod_comp_le_mul_curveMod`).
The constant is the maximal dilatation `K` itself.

**Proof, for one embedded annulus `e : {r₁ < |z| < r₂} → X` with core in `γ`**
(`ConfAnnulus.exists_qc_image`).
1. `G = φ ∘ e` is locally `K`-QC on the annulus `V` (`isLocallyKQCOn_one_of_holo`,
   `IsLocallyKQCOn.comp`). Its Beltrami coefficient `μ = pbCoeff G V` is measurable with
   `|μ| ≤ (K-1)/(K+1)` (`PullbackCoeff`).
2. Solve the Beltrami equation on `ℂ` (Li–Zhong Theorem 13.7). This gives a `K`-QC homeomorphism
   `w` of the plane with dilatation `μ`. `h = G ∘ w⁻¹` is holomorphic on `B = w(V)`, since the two
   maps have equal dilatations (`differentiableOn_comp_invFunOn_of_dilatation_eq`).
3. `B` is doubly connected with `Mod V ≤ K Mod B` (Li–Zhong Theorem 7.4). In particular
   `Mod B < ∞`, so `B` is conformally a round annulus `ψ : B ≅ {s₁ < |z| < s₂}` (Theorem 2.1).
4. `e' = h ∘ ψ⁻¹` is an embedded round annulus in `Y` of modulus `Mod B`. The planar homeomorphism
   `ψ ∘ w` carries the core circle to ± the core circle (`exists_homotopy_core_of_leftInverse`),
   so the core of `e'` is freely homotopic to `φ ∘ (core of e)`, up to orientation.
-/

universe u v

open Set Function Complex LiZhongQC MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace Thurston

theorem chartAt_complex (q : ℂ) : chartAt ℂ q = OpenPartialHomeomorph.refl ℂ := chartAt_self_eq

section Holo

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A holomorphic map from a planar domain, injective there, is locally `1`-quasiconformal. -/
theorem isLocallyKQCOn_one_of_holo {e : ℂ → X} {V : Set ℂ} (hV : IsOpen V) (hinj : InjOn e V)
    (hh : ∀ z ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) : IsLocallyKQCOn 1 e V := by
  intro q hq
  set c := chartAt ℂ (e q)
  have hcont : ContinuousOn e V := fun z hz => (hh z hz).continuousAt.continuousWithinAt
  set O := V ∩ e ⁻¹' c.source with hO
  have hOo : IsOpen O := hcont.isOpen_inter_preimage hV c.open_source
  have hqO : q ∈ O := ⟨hq, mem_chart_source ℂ (e q)⟩
  have hE : chartExpr (chartAt ℂ q) c e = c ∘ e := by
    funext z; simp [chartExpr, chartAt_complex]
  refine ⟨O, hOo, by simpa [chartAt_complex] using hqO, ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨by simp, by simpa using hz.2⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa [chartAt_complex] using hz.1
  · rw [hE]
    refine isKQC_one_of_conformal hOo ⟨?_, ?_, rfl⟩
    · intro z hz
      have h := (mdifferentiableAt_iff_chart (F := e) (p := q) (x := z)
        (by simp [chartAt_complex]) hz.2).1 (hh z hz.1)
      have h2 := h.2
      simp only [chartAt_complex, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply] at h2
      exact h2.differentiableWithinAt
    · intro z₁ h₁ z₂ h₂ h
      exact hinj h₁.1 h₂.1 (c.injOn h₁.2 h₂.2 h)

end Holo

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {Y : Type v} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

theorem isDoublyConnected_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : r₁ < r₂) :
    IsDoublyConnected (annulus r₁ r₂) := by
  rw [← gsep_z_annulusAt_zero]; exact nf_g_isDoublyConnected_annulusAt 0 h₁ h₂

/-- **Quasiconformal image of an embedded annulus.** -/
theorem ConfAnnulus.exists_qc_image (A : ConfAnnulus X) {K : ℝ} {φ : X ≃ₜ Y}
    (hφ : IsKQuasiconformal K φ) :
    ∃ A' : ConfAnnulus Y, A'.e '' A'.dom = φ '' (A.e '' A.dom) ∧ A.mod ≤ ENNReal.ofReal K * A'.mod ∧
      (A'.core.Homotopic ((φ : C(X, Y)).comp A.core) ∨
        A'.core.Homotopic (reverseLoop ((φ : C(X, Y)).comp A.core))) := by
  have hK : 1 ≤ K := hφ.1
  set V := A.dom with hVdef
  have hV : IsOpen V := isOpen_annulus _ _
  set G : ℂ → Y := φ ∘ A.e with hGdef
  have hGc : ContinuousOn G V := φ.continuous.comp_continuousOn A.continuousOn_e
  have hloc : IsLocallyKQCOn K G V := by
    have := (isLocallyKQCOn_one_of_holo hV A.inj A.holo).comp hφ
    rwa [one_mul] at this
  -- step 1: the Beltrami coefficient
  set k := (K - 1) / (K + 1) with hkdef
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hk1 : k < 1 := by rw [hkdef, div_lt_one (by linarith)]; linarith
  set μ := pbCoeff G V (0 : ℂ) with hμdef
  have hμ : IsBeltramiCoeff μ univ k := by
    refine ⟨?_, ?_⟩
    · rw [Measure.restrict_univ]; exact aestronglyMeasurable_pbCoeff hV hGc hloc 0
    · rw [Measure.restrict_univ]; exact ae_norm_pbCoeff_le hK hV hGc hloc 0
  -- step 2: the straightening map
  obtain ⟨w, hwN, hwK, -⟩ := thm13_7_normalized_existence hk0 hk1 hμ
  have hKk : (1 + k) / (1 - k) = K := by
    rw [hkdef]; field_simp; ring
  rw [hKk] at hwK
  obtain ⟨-, hwinj, hwim, hwinvc⟩ := hwK.2.2.1
  have hwuniv : w '' univ = univ := hwN.2.1
  set winv := invFunOn w univ with hwinvdef
  have hwl : ∀ z, winv (w z) = z := fun z => hwinj.leftInvOn_invFunOn (mem_univ z)
  have hwinvc' : Continuous winv := by
    rw [← continuousOn_univ, ← hwuniv]; exact hwinvc
  set h : ℂ → Y := G ∘ winv with hhdef
  set B := w '' V with hBdef
  have hhw : ∀ z, h (w z) = G z := fun z => by simp [hhdef, hwl]
  have hwKV : IsKQC w V K := t3b_isKQC_restrict hwK hV (subset_univ _)
  have hBo : IsOpen B := isOpen_image_of_isKQC hwKV
  -- holomorphy of `h` on `B`
  have hholo : ∀ u ∈ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h u := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ vPart V (0 : ℂ) := by simp [vPart, chartAt_complex, hz]
    obtain ⟨O, hOo, hzO, hOV, -, hE, heq⟩ := exists_local_pbCoeff hV hGc hloc (0 : ℂ) hz'
    have hOV' : O ⊆ V := fun y hy => by simpa [vPart, chartAt_complex] using hOV hy
    set c := chartAt ℂ (G z) with hc
    have hEe : chartExpr (chartAt ℂ (0 : ℂ)) (chartAt ℂ (G ((chartAt ℂ (0 : ℂ)).symm z))) G =
        c ∘ G := by
      funext y; simp [chartExpr, chartAt_complex, hc]
    rw [hEe] at hE heq
    have hwO : IsKQC w O K := t3b_isKQC_restrict hwK hOo (subset_univ _)
    have hdil : ∀ᵐ y ∂volume, y ∈ O → complexDilatation (c ∘ G) y = complexDilatation w y := by
      filter_upwards [hwN.2.2.2.2] with y hy hyO
      rw [← heq hyO, hy]
    have hdiff := differentiableOn_comp_invFunOn_of_dilatation_eq hE hwO hdil
    have hwOo : IsOpen (w '' O) := isOpen_image_of_isKQC hwO
    have hinvO : ∀ y ∈ O, invFunOn w O (w y) = y := fun y hy =>
      (hwinj.mono (subset_univ O)).leftInvOn_invFunOn hy
    have heqOn : EqOn (c ∘ G ∘ invFunOn w O) (c ∘ h) (w '' O) := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [Function.comp_apply, hinvO y hy, hhw]
    have hdiffh : DifferentiableAt ℂ (c ∘ h) (w z) :=
      ((hdiff.congr fun u hu => (heqOn hu).symm).differentiableAt
        (hwOo.mem_nhds ⟨z, hzO, rfl⟩))
    have hpt : h (w z) = G z := hhw z
    rw [mdifferentiableAt_iff_chart (F := h) (p := w z) (x := w z)
      (mem_chart_source ℂ (w z)) (mem_chart_source ℂ (h (w z)))]
    refine ⟨?_, ?_⟩
    · have hGz : ContinuousAt G z := hGc.continuousAt (hV.mem_nhds hz)
      have : ContinuousAt (G ∘ winv) (w z) := by
        refine ContinuousAt.comp ?_ hwinvc'.continuousAt
        rw [hwl]; exact hGz
      exact this
    · rw [hpt]
      simpa [chartAt_complex, ← hc] using hdiffh
  -- step 3: the modulus of `B`, and its canonical round form
  have hVdc : IsDoublyConnected V := isDoublyConnected_annulus A.pos A.lt
  have hVcl : closure (toExt V) ⊆ toExt univ := by
    have hb : Bornology.IsBounded V :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := A.r₂)).subset fun z hz => by
        simpa using hz.2
    rw [closure_toExt_eq_toExt_closure_of_isBounded hb]
    exact image_mono (subset_univ _)
  obtain ⟨hBdc, hle, -⟩ := confMod_image_le_of_isKQC hwK hVdc hVcl
  obtain ⟨-, -, hdcle⟩ := thm7_4_dcModulus_quasi_invariance hwK hVdc hVcl
  have hVfin : dcModulus V ≠ ⊤ := by
    rw [hVdef, ConfAnnulus.dom, dcModulus_annulus A.pos A.lt]; exact ENNReal.ofReal_ne_top
  have hBfin : dcModulus B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hdcle
  have hnd : ∀ x ∈ (toExt B)ᶜ, connectedComponentIn (toExt B)ᶜ x ≠ {x} := by
    intro x hx hxx
    exact hBfin ((aqc_dcModulus_eq_top_iff hBdc).2 ⟨x, hx, hxx⟩)
  obtain ⟨s₁, s₂, hs₁, hs₂, ψ, hψ⟩ := thm2_1_canonical_form_annulus hBdc hnd
  have hψinv : IsConformalOnto (invFunOn ψ B) (annulus s₁ s₂) B := hψ.symm hBo
  set ψinv := invFunOn ψ B with hψinvdef
  have hψl : ∀ b ∈ B, ψinv (ψ b) = b := fun b hb => hψ.2.1.leftInvOn_invFunOn hb
  have hψinvB : ∀ z ∈ annulus s₁ s₂, ψinv z ∈ B := fun z hz => by
    rw [← hψinv.2.2]; exact mem_image_of_mem _ hz
  -- step 4: the new annulus
  have hhinj : InjOn h B := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ heq
    rw [hhw, hhw] at heq
    exact congrArg w (A.inj hy₁ hy₂ (φ.injective heq))
  let A' : ConfAnnulus Y :=
    { r₁ := s₁
      r₂ := s₂
      pos := hs₁
      lt := hs₂
      e := h ∘ ψinv
      inj := hhinj.comp hψinv.2.1 hψinvB
      holo := fun z hz => by
        have hd : DifferentiableAt ℂ ψinv z :=
          (hψinv.1 z hz).differentiableAt ((isOpen_annulus _ _).mem_nhds hz)
        exact (hholo _ (hψinvB z hz)).comp z hd.mdifferentiableAt }
  refine ⟨A', ?_, ?_, ?_⟩
  · -- the image
    show (h ∘ ψinv) '' annulus s₁ s₂ = φ '' (A.e '' V)
    rw [image_comp, hψinv.2.2, hBdef, ← image_comp, ← image_comp]
    exact image_congr fun z _ => hhw z
  · -- the modulus
    have hA'mod : A'.mod = confMod B := by
      show confMod (annulus s₁ s₂) = confMod B
      unfold confMod
      rw [dcModulus_annulus hs₁ hs₂, dcModulus_eq_of_equiv hBo hs₁ hs₂ ⟨ψ, hψ⟩]
    rw [hA'mod]; exact hle
  · -- the core class
    have hΦc : ContinuousOn (ψ ∘ w) V :=
      hψ.1.continuousOn.comp (hwK.2.2.1.1.mono (subset_univ V))
        (fun z hz => mem_image_of_mem w hz)
    have hΦm : MapsTo (ψ ∘ w) V (annulus s₁ s₂) := fun z hz => by
      rw [← hψ.2.2]; exact mem_image_of_mem _ (mem_image_of_mem w hz)
    have hΨc : ContinuousOn (winv ∘ ψinv) (annulus s₁ s₂) :=
      hwinvc'.comp_continuousOn hψinv.1.continuousOn
    have hΨm : MapsTo (winv ∘ ψinv) (annulus s₁ s₂) V := fun z hz => by
      obtain ⟨y, hy, hyz⟩ := hψinvB z hz
      simp only [Function.comp_apply, ← hyz, hwl]; exact hy
    have hinv : ∀ z ∈ V, (winv ∘ ψinv) ((ψ ∘ w) z) = z := fun z hz => by
      simp only [Function.comp_apply, hψl _ (mem_image_of_mem w hz), hwl]
    obtain ⟨d, hd, hH⟩ := exists_homotopy_core_of_leftInverse A.pos A.lt hs₁ hs₂ hΦc hΨc hΦm hΨm
      hinv
    obtain ⟨H, hHmem, hH0, hH1⟩ := hH A.coreRadius A'.coreRadius A.coreRadius_mem.1
      A.coreRadius_mem.2 A'.coreRadius_mem.1 A'.coreRadius_mem.2
    have hHc : Continuous fun p => A'.e (H p) :=
      A'.continuousOn_e.comp_continuous H.continuous hHmem
    have h0 : ∀ t : Circle, A'.e (H (0, t)) = ((φ : C(X, Y)).comp A.core) t := fun t => by
      rw [hH0]
      show h (ψinv (ψ (w _))) = φ (A.e _)
      rw [hψl _ (mem_image_of_mem w (A.mem_dom_of_norm A.coreRadius_mem t)), hhw]
      rfl
    have hhom : ∀ L : C(Circle, Y), (∀ t, A'.e (H (1, t)) = L t) →
        ((φ : C(X, Y)).comp A.core).Homotopic L := fun L hL =>
      ⟨{ toFun := fun p => A'.e (H p)
         continuous_toFun := hHc
         map_zero_left := h0
         map_one_left := hL }⟩
    rcases hd with rfl | rfl
    · left
      refine (hhom A'.core fun t => ?_).symm
      rw [hH1, zpow_one]; rfl
    · right
      have h1 := hhom (reverseLoop A'.core) fun t => by
        rw [hH1, zpow_neg_one]
        show A'.e (A'.coreRadius * (t : ℂ)⁻¹) = A'.e (A'.coreRadius * ((t⁻¹ : Circle) : ℂ))
        rw [Circle.coe_inv]
      have h2 := homotopic_reverseLoop h1.symm
      rwa [reverseLoop_reverseLoop] at h2

/-- **Sharp `K`-QC distortion of the curve modulus**, lower bound. -/
theorem curveMod_le_mul_curveMod_comp {K : ℝ} {φ : X ≃ₜ Y} (hφ : IsKQuasiconformal K φ)
    (γ : C(Circle, X)) : curveMod γ ≤ ENNReal.ofReal K * curveMod ((φ : C(X, Y)).comp γ) := by
  refine iSup₂_le fun A hA => ?_
  obtain ⟨A', -, hmod, hcore⟩ := A.exists_qc_image hφ
  suffices hcls : A'.HasCore ((φ : C(X, Y)).comp γ) by
    exact hmod.trans (by gcongr; exact A'.mod_le_curveMod hcls)
  have hrev : ∀ δ : C(Circle, X), (φ : C(X, Y)).comp (reverseLoop δ) =
      reverseLoop ((φ : C(X, Y)).comp δ) := fun δ => rfl
  have hφh : ∀ {δ δ' : C(Circle, X)}, δ.Homotopic δ' →
      ((φ : C(X, Y)).comp δ).Homotopic ((φ : C(X, Y)).comp δ') := fun h =>
    (ContinuousMap.Homotopic.refl _).comp h
  rcases hcore with h1 | h1 <;> rcases hA with h2 | h2
  · exact Or.inl (h1.trans (hφh h2))
  · exact Or.inr (h1.trans (by rw [← hrev]; exact hφh h2))
  · exact Or.inr (h1.trans (homotopic_reverseLoop (hφh h2)))
  · left
    have := h1.trans (homotopic_reverseLoop (hφh h2))
    rwa [hrev, reverseLoop_reverseLoop] at this

/-- **Sharp `K`-QC distortion of the curve modulus**, upper bound. -/
theorem curveMod_comp_le_mul_curveMod {K : ℝ} {φ : X ≃ₜ Y} (hφ : IsKQuasiconformal K φ)
    (γ : C(Circle, X)) : curveMod ((φ : C(X, Y)).comp γ) ≤ ENNReal.ofReal K * curveMod γ := by
  have h := curveMod_le_mul_curveMod_comp hφ.symm ((φ : C(X, Y)).comp γ)
  have he : (φ.symm : C(Y, X)).comp ((φ : C(X, Y)).comp γ) = γ := by ext t; simp
  rwa [he] at h

end Thurston
