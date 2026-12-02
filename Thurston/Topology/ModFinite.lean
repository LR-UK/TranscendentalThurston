module

public import Thurston.Topology.BandAssembly
public import Thurston.Topology.ReflectAnnulus
public import Thurston.Topology.SerialBridge
public import Thurston.Foliation.Basic

@[expose] public section

/-! # The modulus of an essential nonperipheral class is finite

Let `γ` be a loop in `X ∖ A` whose deck element is a dilation `N ∘ G = kN`, `ℓ = |log k|`.

**Theorem** (`mod_le_of_dilation`, `curveMod_le_of_dilation`). Every embedded annulus in the class of
`γ` has modulus at most `π/ℓ`, the modulus of the round annular cover `dilAnnulus ℓ`. Hence
`Mod(γ) ≤ π/ℓ < ∞`. `curveMod_lt_top_puncturedOpens` covers essential nonperipheral loops on a
punctured compact surface. This is the finiteness hypothesis `hfin` of
`one_le_spectralRadius_of_cylinders`.

**Proof.**
- A trimmed annulus lifts to a ring region in `dilAnnulus ℓ`, as in the band assembly. Its boundary
  circles surround `0`, so it separates the two boundary components of `dilAnnulus ℓ`.
- The planar serial inequality for one domain (`confMod_finset_sum_le`) bounds its modulus
  `log(q/p)/2π` by `π/ℓ`. Let the trim go to zero.
-/

open Set Metric Topology TauCeti LiZhongQC TopologicalSpace
open scoped Manifold ENNReal

noncomputable section

namespace Thurston

/-- A round circle is a Jordan curve. -/
theorem isJordanCurve_sphere_zero {r : ℝ} (hr : 0 < r) : TauCeti.IsJordanCurve (sphere (0 : ℂ) r) := by
  obtain ⟨α, hαr, hα⟩ := exists_circle_loop (f := id) hr continuousOn_id
  have hinj : Function.Injective α := fun θ θ' h => by
    rw [hα, hα] at h
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hr.ne') h)
  have := isJordanCurve_range α.continuous hinj
  rwa [hαr, image_id] at this

/-- The round annulus is the ring region between its boundary circles. -/
theorem annulus_eq_ringRegion {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    annulus a b = ringRegion (sphere 0 b) (sphere 0 a) := by
  ext z
  simp only [ringRegion, filledHull_sphere (0 : ℂ) (ha.trans hab).le, filledHull_sphere (0 : ℂ) ha.le,
    mem_sdiff, mem_closedBall, mem_sphere, dist_zero_right]
  show a < ‖z‖ ∧ ‖z‖ < b ↔ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.le, h2.ne⟩, not_le.2 h1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨not_le.1 h3, lt_of_le_of_ne h1 h2⟩

/-- **A ring region around `0` inside a round annulus has smaller modulus.** -/
theorem confMod_ringRegion_le_annulus {O I : Set ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hO : TauCeti.IsJordanCurve O) (hI : TauCeti.IsJordanCurve I) (hin : I ⊆ filledHull O \ O)
    (h0 : (0 : ℂ) ∈ filledHull I) (hne : (ringRegion O I).Nonempty)
    (hOm : O ⊆ annulus a b) (hIm : I ⊆ annulus a b) :
    confMod (ringRegion O I) ≤ confMod (annulus a b) := by
  have hb : 0 < b := ha.trans hab
  have hsb := isJordanCurve_sphere_zero hb
  have hsa := isJordanCurve_sphere_zero ha
  have hsin : sphere (0 : ℂ) a ⊆ filledHull (sphere 0 b) \ sphere 0 b := by
    intro z hz
    rw [filledHull_sphere (0 : ℂ) hb.le]
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨mem_closedBall_zero_iff.2 (hz ▸ hab.le), fun h => ?_⟩
    rw [mem_sphere_zero_iff_norm] at h
    linarith
  -- `filledHull I ⊇ closedBall 0 a`
  have hdisj : Disjoint (closedBall (0 : ℂ) a) I := disjoint_left.2 fun y hy hyI => by
    have := (hIm hyI).1
    rw [mem_closedBall_zero_iff] at hy
    linarith
  have hP : filledHull (sphere (0 : ℂ) a) ⊆ filledHull I := by
    rw [filledHull_sphere (0 : ℂ) ha.le]
    rcases inside_or_outside hI (convex_closedBall (0 : ℂ) a).isPreconnected hdisj with h | h
    · exact h.trans diff_subset
    · exact absurd h0 (h (mem_closedBall_self ha.le))
  -- `filledHull O ⊆ closedBall 0 b`
  have hQ : filledHull O ⊆ filledHull (sphere (0 : ℂ) b) := by
    rw [filledHull_sphere (0 : ℂ) hb.le]
    exact (filledHull_subset_closedConvexHull hO.nonempty).trans
      (closedConvexHull_min (fun y hy => mem_closedBall_zero_iff.2 (hOm hy).2.le)
        (convex_closedBall 0 _) isClosed_closedBall)
  have hsep := separatesComplement_ringRegion hsb hsa hsin hO hI hin hP hQ
  rw [← annulus_eq_ringRegion ha hab] at hsep
  have h := confMod_finset_sum_le ({()} : Finset Unit) (B := annulus a b)
    (Bi := fun _ => ringRegion O I) (isDoublyConnected_annulus ha hab)
    (fun _ _ => isDoublyConnected_ringRegion hO hI hin hne)
    (fun _ _ => ringRegion_subset_annulus ha.le hO hI hOm hIm h0)
    (by simp) (fun _ _ => hsep)
  simpa using h

namespace MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **An embedded annulus in the class of `γ` has modulus at most `π/ℓ`.** -/
theorem mod_le_of_dilation (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x))
    {e : ℂ → X} {r₁ r₂ ρ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) (hρ : r₁ < ρ ∧ ρ < r₂)
    (heinj : InjOn e (annulus r₁ r₂))
    (heh : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z)
    (heA : ∀ z ∈ annulus r₁ r₂, e z ∉ A) (δ : C(Circle, (Aᶜ : Set X)))
    (hδ : ∀ θ : Circle, (δ θ : X) = e (ρ * θ)) (hγδ : γ.Homotopic δ) :
    Real.log (r₂ / r₁) / (2 * Real.pi) ≤ Real.pi / |Real.log k| := by
  set ℓ := |Real.log k| with hℓdef
  have hℓ : 0 < ℓ := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hk hk1)
  have hec : ContinuousOn e (annulus r₁ r₂) := fun z hz =>
    (heh z hz).continuousAt.continuousWithinAt
  obtain ⟨E, hEc, hE, hEG⟩ := hπ.exists_planar_lift γ hΓγ hG hGπ hGΓγ h0 h12 hρ hec heA δ hδ hγδ
  set f : ℂ → ℂ := annulusMap ζ x ℓ E with hfdef
  have hEd : ∀ w ∈ logStrip r₁ r₂, ‖E w‖ < 1 := fun w hw => (hE w hw).1
  have hfd : ∀ z ∈ annulus r₁ r₂, DifferentiableAt ℂ f z := fun z hz =>
    differentiableAt_annulusMap hπ h0 h12 heh hEc hE hEG hζ hk hk1 hkM hz
  have hfc : ContinuousOn f (annulus r₁ r₂) := fun z hz =>
    (hfd z hz).continuousAt.continuousWithinAt
  have hfinj : InjOn f (annulus r₁ r₂) := injOn_annulusMap hπ h0 h12 heinj hE hEG hζ hk hk1 hkM
  have hfm : ∀ z ∈ annulus r₁ r₂, f z ∈ dilAnnulus ℓ := fun z hz =>
    annulusMap_mem h0 hEd hζ hk hk1 hz
  have hJ : ∀ r, r₁ < r ∧ r < r₂ →
      TauCeti.IsJordanCurve (f '' sphere 0 r) ∧ (0 : ℂ) ∈ filledHull (f '' sphere 0 r) :=
    fun r hr => annulusMap_circle_jordan hπ h0 h12 heinj heh hEc hE hEG hζ hk hk1 hkM hr
  have hsph : ∀ r, r₁ < r ∧ r < r₂ → sphere (0 : ℂ) r ⊆ annulus r₁ r₂ := fun r hr z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ hr.1, hz ▸ hr.2⟩
  set a := Real.exp (-(2 * Real.pi ^ 2 / ℓ)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hround : confMod (annulus a 1) = ENNReal.ofReal (Real.pi / ℓ) := by
    rw [confMod_annulus ha0 ha1, ha, one_div, Real.log_inv, Real.log_exp]
    congr 1
    field_simp
  -- the bound for each trim
  have key : ∀ p q, r₁ < p → p < q → q < r₂ →
      Real.log (q / p) / (2 * Real.pi) ≤ Real.pi / ℓ := by
    intro p q hrp hpq hqr
    have hp0 : 0 < p := h0.trans hrp
    have hpm : r₁ < p ∧ p < r₂ := ⟨hrp, hpq.trans hqr⟩
    have hqm : r₁ < q ∧ q < r₂ := ⟨hrp.trans hpq, hqr⟩
    have hsubA : annulus p q ⊆ annulus r₁ r₂ := annulus_subset_annulus hrp.le hqr.le
    have hmodR : confMod (f '' annulus p q) =
        ENNReal.ofReal (Real.log (q / p) / (2 * Real.pi)) := by
      rw [← confMod_annulus hp0 hpq]
      unfold confMod
      rw [thm2_2_dcModulus_conformal_invariant (isDoublyConnected_annulus hp0 hpq)
        ⟨f, fun z hz => (hfd z (hsubA hz)).differentiableWithinAt, hfinj.mono hsubA, rfl⟩]
    have hne : (f '' annulus p q).Nonempty := by
      refine ⟨_, mem_image_of_mem _ (show (((p + q) / 2 : ℝ) : ℂ) ∈ annulus p q from ?_)⟩
      show p < ‖(((p + q) / 2 : ℝ) : ℂ)‖ ∧ ‖(((p + q) / 2 : ℝ) : ℂ)‖ < q
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith
    have hfin : ∀ ro ri, r₁ < ro ∧ ro < r₂ → r₁ < ri ∧ ri < r₂ →
        f '' sphere 0 ri ⊆ filledHull (f '' sphere 0 ro) \ f '' sphere 0 ro →
        f '' annulus p q = ringRegion (f '' sphere 0 ro) (f '' sphere 0 ri) →
        Real.log (q / p) / (2 * Real.pi) ≤ Real.pi / ℓ := by
      intro ro ri hro hri hin hR
      have hOm : f '' sphere 0 ro ⊆ annulus a 1 := by
        rintro _ ⟨z, hz, rfl⟩; exact hfm z (hsph ro hro hz)
      have hIm : f '' sphere 0 ri ⊆ annulus a 1 := by
        rintro _ ⟨z, hz, rfl⟩; exact hfm z (hsph ri hri hz)
      have h := confMod_ringRegion_le_annulus ha0 ha1 (hJ ro hro).1 (hJ ri hri).1 hin
        (hJ ri hri).2 (hR ▸ hne) hOm hIm
      rw [← hR, hmodR, hround] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    rcases annulus_image_eq_ringRegion h0 hrp hpq hqr hfc hfinj (hJ p hpm).1 (hJ q hqm).1
      (hJ p hpm).2 (hJ q hqm).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hfin q p hqm hpm h1 h2
    · exact hfin p q hpm hqm h1 h2
  -- let the trim go to zero
  set L := Real.log (r₂ / r₁) with hL
  have hLpos : 0 < L := Real.log_pos ((one_lt_div h0).2 h12)
  have hπ0 := Real.pi_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := min (ε * Real.pi) (L / 4) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by linarith)
  have htL : t ≤ L / 4 := min_le_right _ _
  have htε : t ≤ ε * Real.pi := min_le_left _ _
  have hr₂ : 0 < r₂ := h0.trans h12
  have hrp : r₁ < r₁ * Real.exp t := lt_mul_of_one_lt_right h0 (Real.one_lt_exp_iff.2 ht0)
  have hqr : r₂ * Real.exp (-t) < r₂ :=
    mul_lt_of_lt_one_right hr₂ (Real.exp_lt_one_iff.2 (by linarith))
  have hLsplit : Real.log r₂ - Real.log r₁ = L := by rw [hL, Real.log_div hr₂.ne' h0.ne']
  have hlog : Real.log ((r₂ * Real.exp (-t)) / (r₁ * Real.exp t)) = L - 2 * t := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hr₂.ne' (Real.exp_pos _).ne',
      Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    linarith
  have hpq : r₁ * Real.exp t < r₂ * Real.exp (-t) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul h0.ne' (Real.exp_pos _).ne', Real.log_mul hr₂.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    linarith
  have h := key _ _ hrp hpq hqr
  rw [hlog] at h
  have e1 : L / (2 * Real.pi) = (L - 2 * t) / (2 * Real.pi) + t / Real.pi := by
    field_simp; ring
  rw [e1]
  have : t / Real.pi ≤ ε := by rw [div_le_iff₀ hπ0]; linarith
  linarith

/-- **`Mod(γ) ≤ π/ℓ`** for a loop with dilation deck element (on the open subsurface `X ∖ A`). -/
theorem curveMod_le_of_dilation (hπ : IsHoloDiscCover A π) (hAo : IsOpen Aᶜ)
    (γ : C(Circle, ((⟨Aᶜ, hAo⟩ : Opens X) : Type _)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    curveMod γ ≤ ENNReal.ofReal (Real.pi / |Real.log k|) := by
  refine iSup₂_le fun Ann hA => ?_
  obtain ⟨C', hmod, -, hcore⟩ := Ann.exists_core_homotopic hA
  rw [← hmod, C'.mod_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  exact mod_le_of_dilation hπ γ hΓγ hG hGd hGπ hGΓγ hζ hk hk1 hkM (e := fun z => (C'.e z : X))
    C'.pos C'.lt C'.coreRadius_mem (fun z hz z' hz' h => C'.inj hz hz' (Subtype.ext h))
    (fun z hz => ((contMDiff_subtype_val (n := 1) (U := ⟨Aᶜ, hAo⟩) _).mdifferentiableAt
      one_ne_zero).comp z (C'.holo z hz))
    (fun z _ => (C'.e z).2) C'.core (fun θ => rfl) hcore.symm

end MS.IsHoloDiscCover

/-- **The modulus of an essential nonperipheral class is finite** (punctured compact surface with
a disc cover). -/
theorem curveMod_lt_top_puncturedOpens {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [CompactSpace X] {P : Finset X} {π : ℂ → X}
    (hπ : MS.IsHoloDiscCover (P : Set X) π) (γ : C(Circle, puncturedOpens P))
    (hess : IsEssentialLoop γ) (hnp : ¬ IsPeripheralLoop P γ) : curveMod γ < ⊤ := by
  obtain ⟨w₀, hw₀, hw₀π⟩ := hπ.surj (γ 1) (γ 1).2
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk1, hkM⟩ :=
    hπ.exists_dilation_normal_form P.finite_toSet γ hess hnp ⟨w₀, mem_ball_zero_iff.2 hw₀⟩ hw₀π
  exact (hπ.curveMod_le_of_dilation (puncturedOpens P).isOpen γ hΓ hG
    (isDiskAutPlus_mapsTo_disk G hG) hGπ hGΓ hζ hk hk1 hkM).trans_lt ENNReal.ofReal_lt_top

end Thurston
