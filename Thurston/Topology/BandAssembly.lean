module

public import Thurston.Topology.LiftedAnnulus
public import Thurston.Topology.RingSubset
public import Thurston.Topology.PlanarBand
public import Thurston.Topology.BandInjective
public import Thurston.Topology.BandAnnulus
public import Thurston.Topology.BandCore
public import Thurston.Topology.CoreLift
public import Thurston.Topology.AnnulusRing

@[expose] public section

/-! # Disjoint annuli in a class fit into one annulus (band route A, M2)

Fix a loop `γ` in `X ∖ A` with a periodic lift whose deck element `G` is a dilation `N ∘ G = kN`
(`ℓ = |log k|`). Let `e_i` (`i ∈ ι`, finite, nonempty) be embedded annuli `r₁ᵢ < |z| < r₂ᵢ` in
`X ∖ A` with pairwise disjoint images, each with a strip lift with deck element `G`. Fix trims
`r₁ᵢ < pᵢ < qᵢ < r₂ᵢ`.

**Theorem** (`exists_band_confAnnulus`). There is an embedded annulus `C` in `X ∖ A` with
`∑ᵢ log(qᵢ/pᵢ)/2π ≤ mod C`, whose core is freely homotopic to `γ` or to its reverse.

**Proof.**
1. Each `fᵢ = annulusMap` maps the annulus injectively into `dilAnnulus ℓ`, with
   `annProj ∘ fᵢ = eᵢ`. The images are pairwise disjoint because those of the `eᵢ` are.
2. The trimmed images are ring regions `Rᵢ` between the Jordan images of the circles `|z| = pᵢ, qᵢ`
   (`annulus_image_eq_ringRegion`), of modulus `log(qᵢ/pᵢ)/2π` (Li–Zhong, Theorem 2.2).
3. The planar band lemma `exists_band_sum_le` gives a ring region `B ⊇ ⋃ Rᵢ` with
   `∑ mod Rᵢ ≤ mod B`. It lies in `dilAnnulus ℓ` (`ringRegion_subset_annulus`).
4. `annProj` is injective on `B` (`hqMap_eq_of_pi_eq`, applied to the boundary circles of `B` and
   their lifts from `exists_circle_data`). So `annProj ∘ ψ`, for a round model `ψ` of `B`, is an
   embedded annulus of modulus `mod B` (`exists_confAnnulus_of_injOn`).
5. Its core circle is a Jordan curve around `0` (`round_model_circle_around_zero`), so its
   projection is in the class of `γ` up to orientation (`annProj_loop_homotopic`).
-/

open Set Metric Topology TauCeti LiZhongQC
open scoped Manifold

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- The common annulus contains the images of all the trimmed annuli. -/
theorem exists_band_confAnnulus_with_images (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {ι : Type*} [Fintype ι] [Nonempty ι] (r₁ r₂ p q : ι → ℝ) (h0 : ∀ i, 0 < r₁ i)
    (hrp : ∀ i, r₁ i < p i) (hpq : ∀ i, p i < q i) (hqr : ∀ i, q i < r₂ i) (e : ι → ℂ → X)
    (heinj : ∀ i, InjOn (e i) (annulus (r₁ i) (r₂ i)))
    (heh : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z)
    (heA : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), e i z ∉ A)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (e i '' annulus (r₁ i) (r₂ i)) (e j '' annulus (r₁ j) (r₂ j)))
    (E : ι → ℂ → ℂ) (hEc : ∀ i, ContinuousOn (E i) (logStrip (r₁ i) (r₂ i)))
    (hE : ∀ i, ∀ w ∈ logStrip (r₁ i) (r₂ i), ‖E i w‖ < 1 ∧ π (E i w) = e i (Complex.exp w))
    (hEG : ∀ i, ∀ w ∈ logStrip (r₁ i) (r₂ i),
      E i (w + 2 * Real.pi * Complex.I) = G (E i w)) :
    ∃ C : ConfAnnulus X, (∀ i, e i '' annulus (p i) (q i) ⊆ C.image) ∧
      (∀ z ∈ C.dom, C.e z ∉ A) ∧
      (∑ i, ENNReal.ofReal (Real.log (q i / p i) / (2 * Real.pi))) ≤ C.mod ∧
      ∃ δ : C(Circle, (Aᶜ : Set X)), (∀ θ, (δ θ : X) = C.core θ) ∧
        (δ.Homotopic γ ∨ δ.Homotopic (reverseLoop γ)) := by
  classical
  set ℓ := |Real.log k| with hℓdef
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  set f : ι → ℂ → ℂ := fun i => annulusMap ζ x ℓ (E i) with hfdef
  have hEd : ∀ i, ∀ w ∈ logStrip (r₁ i) (r₂ i), ‖E i w‖ < 1 := fun i w hw => (hE i w hw).1
  have h12 : ∀ i, r₁ i < r₂ i := fun i => ((hrp i).trans (hpq i)).trans (hqr i)
  have hfd : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), DifferentiableAt ℂ (f i) z := fun i z hz =>
    differentiableAt_annulusMap hπ (h0 i) (h12 i) (heh i) (hEc i) (hE i) (hEG i) hζ hk hk1 hkM hz
  have hfc : ∀ i, ContinuousOn (f i) (annulus (r₁ i) (r₂ i)) := fun i z hz =>
    (hfd i z hz).continuousAt.continuousWithinAt
  have hfinj : ∀ i, InjOn (f i) (annulus (r₁ i) (r₂ i)) := fun i =>
    injOn_annulusMap hπ (h0 i) (h12 i) (heinj i) (hE i) (hEG i) hζ hk hk1 hkM
  have hfm : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), f i z ∈ dilAnnulus ℓ := fun i z hz =>
    annulusMap_mem (h0 i) (hEd i) hζ hk hk1 hz
  have hproj : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), annProj π ζ x ℓ (f i z) = e i z :=
    fun i z hz => annProj_annulusMap hGd hGπ hζ hk hk1 hkM (h0 i) (hE i) hz
  have hJ : ∀ i r, r₁ i < r ∧ r < r₂ i →
      IsJordanCurve (f i '' sphere 0 r) ∧ (0 : ℂ) ∈ filledHull (f i '' sphere 0 r) :=
    fun i r hr => annulusMap_circle_jordan hπ (h0 i) (h12 i) (heinj i) (heh i) (hEc i) (hE i)
      (hEG i) hζ hk hk1 hkM hr
  have hsph : ∀ i r, r₁ i < r ∧ r < r₂ i → sphere (0 : ℂ) r ⊆ annulus (r₁ i) (r₂ i) :=
    fun i r hr z hz => by
      rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hr.1, hz ▸ hr.2⟩
  have hcirc : ∀ i r, r₁ i < r ∧ r < r₂ i → ∀ θ : Circle,
      (r : ℂ) * θ ∈ annulus (r₁ i) (r₂ i) := fun i r hr θ => hsph i r hr (by
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ((h0 i).trans hr.1).le, Circle.norm_coe, mul_one])
  have hpm : ∀ i, r₁ i < p i ∧ p i < r₂ i := fun i => ⟨hrp i, (hpq i).trans (hqr i)⟩
  have hqm : ∀ i, r₁ i < q i ∧ q i < r₂ i := fun i => ⟨(hrp i).trans (hpq i), hqr i⟩
  -- orientation of each trimmed annulus
  have hor : ∀ i, ∃ ro ri : ℝ, ((ro = p i ∧ ri = q i) ∨ (ro = q i ∧ ri = p i)) ∧
      f i '' sphere 0 ri ⊆ filledHull (f i '' sphere 0 ro) \ f i '' sphere 0 ro ∧
      f i '' annulus (p i) (q i) = ringRegion (f i '' sphere 0 ro) (f i '' sphere 0 ri) := by
    intro i
    rcases annulus_image_eq_ringRegion (h0 i) (hrp i) (hpq i) (hqr i) (hfc i) (hfinj i)
      (hJ i _ (hpm i)).1 (hJ i _ (hqm i)).1 (hJ i _ (hpm i)).2 (hJ i _ (hqm i)).2 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨q i, p i, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨p i, q i, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
  choose ro ri hpair hin hR using hor
  have hrom : ∀ i, r₁ i < ro i ∧ ro i < r₂ i := fun i => by
    rcases hpair i with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; exact hpm i
    · rw [h]; exact hqm i
  have hrim : ∀ i, r₁ i < ri i ∧ ri i < r₂ i := fun i => by
    rcases hpair i with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact hqm i
    · rw [h]; exact hpm i
  have hroi : ∀ i, ro i ≠ ri i := fun i => by
    rcases hpair i with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']; exact (hpq i).ne
    · rw [h, h']; exact (hpq i).ne'
  set O : ι → Set ℂ := fun i => f i '' sphere 0 (ro i) with hOdef
  set Iw : ι → Set ℂ := fun i => f i '' sphere 0 (ri i) with hIdef
  set F : ι → Set ℂ := fun i => f i '' annulus (r₁ i) (r₂ i) with hFdef
  have hFdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro w ⟨z, hz, hzw⟩ ⟨z', hz', hzw'⟩
    refine disjoint_left.1 (hdisj i j hij) ⟨z, hz, rfl⟩ ⟨z', hz', ?_⟩
    rw [← hproj j z' hz', ← hproj i z hz, hzw', hzw]
  have hOF : ∀ i, O i ⊆ F i := fun i => image_mono (hsph i _ (hrom i))
  have hIF : ∀ i, Iw i ⊆ F i := fun i => image_mono (hsph i _ (hrim i))
  have hRF : ∀ i, ringRegion (O i) (Iw i) ⊆ F i := fun i => by
    rw [← hR i]; exact image_mono (annulus_subset_annulus (hrp i).le (hqr i).le)
  have hRne : ∀ i, (ringRegion (O i) (Iw i)).Nonempty := fun i => by
    rw [← hR i]
    refine ⟨_, mem_image_of_mem _ (show (((p i + q i) / 2 : ℝ) : ℂ) ∈ annulus (p i) (q i) from ?_)⟩
    show p i < ‖(((p i + q i) / 2 : ℝ) : ℂ)‖ ∧ ‖(((p i + q i) / 2 : ℝ) : ℂ)‖ < q i
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [h0 i, hrp i, hpq i])]
    constructor <;> linarith [hpq i]
  -- the band
  obtain ⟨j, m, hjm, hsub, hsum⟩ := exists_band_sum_le O Iw (fun i => (hJ i _ (hrom i)).1)
    (fun i => (hJ i _ (hrim i)).1) hin (fun i => (hJ i _ (hrim i)).2) hRne
    (fun i j hij => (hFdisj i j hij).mono (hOF i) (hOF j))
    (fun i j hij => (hFdisj i j hij).mono (hIF i) (hIF j))
    (fun i j hij => (hFdisj i j hij).mono (hOF i) (hIF j))
    (fun i j hij => (hFdisj i j hij).mono (hRF i) (hOF j))
    (fun i j hij => (hFdisj i j hij).mono (hRF i) (hRF j))
  set B := ringRegion (O j) (Iw m) with hBdef
  have hOj := (hJ j _ (hrom j)).1
  have hIm := (hJ m _ (hrim m)).1
  have h0m := (hJ m _ (hrim m)).2
  have hOdil : O j ⊆ dilAnnulus ℓ := by
    rintro _ ⟨z, hz, rfl⟩; exact hfm j z (hsph j _ (hrom j) hz)
  have hIdil : Iw m ⊆ dilAnnulus ℓ := by
    rintro _ ⟨z, hz, rfl⟩; exact hfm m z (hsph m _ (hrim m) hz)
  have hB : B ⊆ dilAnnulus ℓ :=
    ringRegion_subset_annulus (Real.exp_pos _).le hOj hIm hOdil hIdil h0m
  have hBne : B.Nonempty := (hRne j).mono (hsub j)
  have hDC := isDoublyConnected_ringRegion hOj hIm hjm hBne
  have hnd := ringRegion_nondegenerate hOj hIm hjm
  have hpd : ∀ w ∈ B, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (annProj π ζ x ℓ) w := fun w hw =>
    annProj_mdifferentiableAt hπ hGd hGπ hζ hk hk1 hkM (hB hw)
  -- injectivity of the projection on the band
  have hpinj : InjOn (annProj π ζ x ℓ) B := by
    intro w hw w' hw' heq
    obtain ⟨γo, Γo, αo, hγo, hso, hΓo, hGΓo, hαo, hαor, hαom⟩ :=
      exists_circle_data hπ (h0 j) (h12 j) (heinj j) (heh j) (heA j) (hEc j) (hE j) (hEG j)
        hζ hk hk1 hkM (hrom j)
    obtain ⟨γi, Γi, αi, hγi, hsi, hΓi, hGΓi, hαi, hαir, hαim⟩ :=
      exists_circle_data hπ (h0 m) (h12 m) (heinj m) (heh m) (heA m) (hEc m) (hE m) (hEG m)
        hζ hk hk1 hkM (hrim m)
    have hoi : ∀ θ θ', (γo θ : X) ≠ γi θ' := by
      intro θ θ' h
      rw [hγo, hγi] at h
      by_cases hjm' : j = m
      · subst hjm'
        have h' := congrArg norm (heinj j (hcirc j _ (hrom j) θ) (hcirc j _ (hrim j) θ') h)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
          Circle.norm_coe, mul_one, mul_one, Real.norm_of_nonneg ((h0 j).trans (hrom j).1).le,
          Real.norm_of_nonneg ((h0 j).trans (hrim j).1).le] at h'
        exact hroi j h'
      · exact disjoint_left.1 (hdisj j m hjm') ⟨_, hcirc j _ (hrom j) θ, h⟩
          ⟨_, hcirc m _ (hrim m) θ', rfl⟩
    have hv : 0 < (branch ℓ 0 w).im := branch_mem hℓ 0 (hB hw)
    have hv' : 0 < (branch ℓ 0 w').im := branch_mem hℓ 0 (hB hw')
    have hΩ : ∀ u ∈ B, hqMap ℓ (branch ℓ 0 u) ∈
        filledHull (range αo) \ (filledHull (range αi) \ range αi) := fun u hu => by
      rw [hαor, hαir, hqMap_branch hℓ 0 (hB hu)]
      exact ⟨hu.1.1, fun h => hu.2 h.1⟩
    have key := hqMap_eq_of_pi_eq hπ γo γi hso hsi hoi hΓo hΓi hGd hGπ hGΓo hGΓi hζ hk hk1 hkM
      αo αi hαo hαi (hαor ▸ hOj) (hαir ▸ hIm) hαom hαim hv hv' (hΩ w hw) (hΩ w' hw') heq
    rwa [hqMap_branch hℓ 0 (hB hw), hqMap_branch hℓ 0 (hB hw')] at key
  obtain ⟨C, hCmod, ψ, hψ, hCe⟩ := exists_confAnnulus_of_injOn hDC hnd hpd hpinj
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro i _ hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz' : z ∈ annulus (r₁ i) (r₂ i) :=
      annulus_subset_annulus (hrp i).le (hqr i).le hz
    have hw : f i z ∈ B := hsub i (hR i ▸ mem_image_of_mem (f i) hz)
    have he : f i z ∈ ψ '' (annulus C.r₁ C.r₂) := hψ.2.2.symm ▸ hw
    obtain ⟨w, hw, he⟩ := he
    exact ⟨w, hw, by rw [hCe, he, hproj i z hz']⟩
  · -- values avoid `A`
    intro z hz
    rw [hCe]
    have hw : ψ z ∈ B := hψ.2.2.subset (mem_image_of_mem ψ hz)
    exact hπ.not_mem _ (norm_cayleyInv_lt hζ (branch_mem hℓ 0 (hB hw)))
  · -- the modulus
    have hRmod : ∀ i, confMod (ringRegion (O i) (Iw i)) =
        ENNReal.ofReal (Real.log (q i / p i) / (2 * Real.pi)) := fun i => by
      have hp0 : 0 < p i := (h0 i).trans (hrp i)
      have hsubA : annulus (p i) (q i) ⊆ annulus (r₁ i) (r₂ i) :=
        annulus_subset_annulus (hrp i).le (hqr i).le
      rw [← hR i, ← confMod_annulus hp0 (hpq i)]
      unfold confMod
      rw [thm2_2_dcModulus_conformal_invariant (isDoublyConnected_annulus hp0 (hpq i))
        ⟨f i, fun z hz => (hfd i z (hsubA hz)).differentiableWithinAt, (hfinj i).mono hsubA, rfl⟩]
    calc (∑ i, ENNReal.ofReal (Real.log (q i / p i) / (2 * Real.pi)))
        = ∑ i, confMod (ringRegion (O i) (Iw i)) :=
          Finset.sum_congr rfl fun i _ => (hRmod i).symm
      _ ≤ confMod B := hsum
      _ = C.mod := hCmod.symm
  · -- the core
    have hρ := C.coreRadius_mem
    obtain ⟨-, h0c⟩ := round_model_circle_around_zero hOj hIm hjm h0m C.pos hψ hρ
    have hψc : ContinuousOn ψ (annulus C.r₁ C.r₂) := hψ.1.continuousOn
    have hρ0 : 0 < C.coreRadius := C.pos.trans hρ.1
    have hsphC : sphere (0 : ℂ) C.coreRadius ⊆ annulus C.r₁ C.r₂ := fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hρ.1, hz ▸ hρ.2⟩
    obtain ⟨c, hcr, hc⟩ := exists_circle_loop hρ0 (hψc.mono hsphC)
    have hcinj : Function.Injective c := fun θ θ' h => by
      rw [hc, hc] at h
      have := hψ.2.1 (C.mem_dom_of_norm hρ θ) (C.mem_dom_of_norm hρ θ') h
      exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hρ0.ne') this)
    have hcB : ∀ θ, c θ ∈ B := fun θ => by
      rw [hc]; exact hψ.2.2.subset (mem_image_of_mem ψ (C.mem_dom_of_norm hρ θ))
    have hcA : ∀ θ, c θ ∈ dilAnnulus ℓ := fun θ => hB (hcB θ)
    have hpc : ContinuousOn (annProj π ζ x ℓ) (dilAnnulus ℓ) := fun w hw =>
      (annProj_mdifferentiableAt hπ hGd hGπ hζ hk hk1 hkM hw).continuousAt.continuousWithinAt
    let δ : C(Circle, (Aᶜ : Set X)) :=
      ⟨fun θ => ⟨annProj π ζ x ℓ (c θ),
        hπ.not_mem _ (norm_cayleyInv_lt hζ (branch_mem hℓ 0 (hcA θ)))⟩,
        (hpc.comp_continuous c.continuous hcA).subtype_mk _⟩
    refine ⟨δ, fun θ => ?_, annProj_loop_homotopic hπ hGd hGπ hζ hk hk1 hkM γ hΓγ hGΓγ c hcinj
      hcA (hcr ▸ h0c) δ fun θ => rfl⟩
    show annProj π ζ x ℓ (c θ) = C.e ((C.coreRadius : ℂ) * θ)
    rw [hCe, hc]

/-- Disjoint annuli in the class of the loop fit in one annulus with
at least their sum of trimmed moduli. -/
theorem exists_band_confAnnulus (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s)) {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k)
    (hk1 : k ≠ 1) (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {ι : Type*} [Fintype ι] [Nonempty ι] (r₁ r₂ p q : ι → ℝ) (h0 : ∀ i, 0 < r₁ i)
    (hrp : ∀ i, r₁ i < p i) (hpq : ∀ i, p i < q i) (hqr : ∀ i, q i < r₂ i) (e : ι → ℂ → X)
    (heinj : ∀ i, InjOn (e i) (annulus (r₁ i) (r₂ i)))
    (heh : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z)
    (heA : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), e i z ∉ A)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (e i '' annulus (r₁ i) (r₂ i)) (e j '' annulus (r₁ j) (r₂ j)))
    (E : ι → ℂ → ℂ) (hEc : ∀ i, ContinuousOn (E i) (logStrip (r₁ i) (r₂ i)))
    (hE : ∀ i, ∀ w ∈ logStrip (r₁ i) (r₂ i), ‖E i w‖ < 1 ∧ π (E i w) = e i (Complex.exp w))
    (hEG : ∀ i, ∀ w ∈ logStrip (r₁ i) (r₂ i),
      E i (w + 2 * Real.pi * Complex.I) = G (E i w)) :
    ∃ C : ConfAnnulus X, (∀ z ∈ C.dom, C.e z ∉ A) ∧
      (∑ i, ENNReal.ofReal (Real.log (q i / p i) / (2 * Real.pi))) ≤ C.mod ∧
      ∃ δ : C(Circle, (Aᶜ : Set X)), (∀ θ, (δ θ : X) = C.core θ) ∧
        (δ.Homotopic γ ∨ δ.Homotopic (reverseLoop γ)) := by
  obtain ⟨C, -, hCA, hmod, hcore⟩ := hπ.exists_band_confAnnulus_with_images γ hΓγ hGd hGπ
    hGΓγ hζ hk hk1 hkM r₁ r₂ p q h0 hrp hpq hqr e heinj heh heA hdisj E hEc hE hEG
  exact ⟨C, hCA, hmod, hcore⟩
end Thurston.MS.IsHoloDiscCover
