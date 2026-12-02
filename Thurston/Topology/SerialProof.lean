module

public import Thurston.Topology.BandAssembly
public import Thurston.Topology.ReflectAnnulus
public import Thurston.Topology.SerialBridge
public import Thurston.Cylinder.LowerBound
public import Thurston.Foliation.Basic

@[expose] public section

/-! # The serial hypothesis holds (band route A, M2 complete)

**Theorem** (`serialHyp_of_dilation`). Let `π` be a holomorphic disc cover of `X ∖ A`, with `X ∖ A`
open. Let `γ` be a loop in `X ∖ A` with a periodic lift whose deck element is a dilation in Cayley
coordinates. Then `SerialHyp γ`: pairwise disjoint embedded annuli in the class of `γ` have total
modulus at most `Mod(γ)`.

**Corollary** (`serialHyp_puncturedOpens`). On a compact surface punctured at a finite set `P`, with
a disc cover, `SerialHyp γ` holds for every essential nonperipheral loop `γ`.

**Proof.** Take annuli `A_1, …, A_n`. Reflect them so that each core is homotopic to `γ` itself
(`exists_core_homotopic`), and lift each with the deck element of `γ` (`exists_planar_lift`). For
`t > 0` small, trim `A_i` to `r₁ e^t < |z| < r₂ e^{-t}`, of modulus `mod A_i − t/π`. The band
assembly (`exists_band_confAnnulus`) gives one annulus in the class of `γ` of modulus at least
`∑ (mod A_i − t/π)`. Let `t → 0`.
-/

open Set Metric Filter Topology TopologicalSpace LiZhongQC
open scoped Manifold ENNReal

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **The serial hypothesis for a loop with a dilation deck element.** -/
theorem serialHyp_of_dilation (hπ : IsHoloDiscCover A π) (hAo : IsOpen Aᶜ)
    (γ : C(Circle, ((⟨Aᶜ, hAo⟩ : Opens X) : Type _)))
    {Γγ : C(ℝ, ball (0 : ℂ) 1)} (hΓγ : ∀ s, π (Γγ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1)
    (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) (hGΓγ : ∀ s, (Γγ (s + 1) : ℂ) = G (Γγ s))
    {ζ : ℂ} {x k : ℝ} (hζ : ‖ζ‖ = 1) (hk : 0 < k) (hk1 : k ≠ 1)
    (hkM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x)) :
    SerialHyp γ := by
  unfold SerialHyp curveModFam
  refine iSup_le fun n => iSup_le fun Ann => iSup_le fun hA => iSup_le fun hd => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose C' hC'mod hC'img hC'core using fun i => (Ann i).exists_core_homotopic (hA i)
  -- the annuli as maps into `X`
  set r₁ : Fin n → ℝ := fun i => (C' i).r₁ with hr₁
  set r₂ : Fin n → ℝ := fun i => (C' i).r₂ with hr₂
  set e : Fin n → ℂ → X := fun i z => ((C' i).e z : X) with hedef
  have h0 : ∀ i, 0 < r₁ i := fun i => (C' i).pos
  have h12 : ∀ i, r₁ i < r₂ i := fun i => (C' i).lt
  have heinj : ∀ i, InjOn (e i) (annulus (r₁ i) (r₂ i)) := fun i z hz z' hz' h =>
    (C' i).inj hz hz' (Subtype.ext h)
  have heh : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e i) z :=
    fun i z hz => ((contMDiff_subtype_val (n := 1) (U := ⟨Aᶜ, hAo⟩) _).mdifferentiableAt
      one_ne_zero).comp z ((C' i).holo z hz)
  have hec : ∀ i, ContinuousOn (e i) (annulus (r₁ i) (r₂ i)) := fun i z hz =>
    (heh i z hz).continuousAt.continuousWithinAt
  have heA : ∀ i, ∀ z ∈ annulus (r₁ i) (r₂ i), e i z ∉ A := fun i z _ => ((C' i).e z).2
  have hdisjX : ∀ i j, i ≠ j →
      Disjoint (e i '' annulus (r₁ i) (r₂ i)) (e j '' annulus (r₁ j) (r₂ j)) := by
    intro i j hij
    have h : Disjoint (Ann i).image (Ann j).image := hd hij
    rw [← hC'img i, ← hC'img j] at h
    have h' := (disjoint_image_iff Subtype.val_injective).2 h
    rw [ConfAnnulus.image, ConfAnnulus.image, image_image, image_image] at h'
    exact h'
  -- strip lifts with the deck element of `γ`
  have hlift := fun i => exists_planar_lift hπ γ hΓγ hG hGπ hGΓγ (h0 i) (h12 i)
    (C' i).coreRadius_mem (hec i) (heA i) (C' i).core (fun θ => rfl) (hC'core i).symm
  choose E hEc hE hEG using hlift
  -- the trimmed sums
  set L : Fin n → ℝ := fun i => Real.log (r₂ i / r₁ i) with hLdef
  have hLpos : ∀ i, 0 < L i := fun i =>
    Real.log_pos ((one_lt_div (h0 i)).2 (h12 i))
  set g : ℝ → ℝ≥0∞ := fun t => ∑ i, ENNReal.ofReal ((L i - 2 * t) / (2 * Real.pi)) with hgdef
  have hgc : Continuous g :=
    continuous_finsetSum _ fun i _ => ENNReal.continuous_ofReal.comp (by fun_prop)
  have hg0 : g 0 = ∑ i, (Ann i).mod := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hC'mod i, ConfAnnulus.mod_eq]
    simp only [hLdef, mul_zero, sub_zero]
    rfl
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ curveMod γ := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t < L i / 2 :=
      (Filter.eventually_all.2 fun i => Iio_mem_nhds (half_pos (hLpos i))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht0 htL
    have ht0 : 0 < t := ht0
    set p : Fin n → ℝ := fun i => r₁ i * Real.exp t with hpdef
    set q : Fin n → ℝ := fun i => r₂ i * Real.exp (-t) with hqdef
    have hrp : ∀ i, r₁ i < p i := fun i =>
      lt_mul_of_one_lt_right (h0 i) (Real.one_lt_exp_iff.2 ht0)
    have hqr : ∀ i, q i < r₂ i := fun i =>
      mul_lt_of_lt_one_right ((h0 i).trans (h12 i)) (Real.exp_lt_one_iff.2 (neg_neg_of_pos ht0))
    have hexp2 : ∀ i, Real.exp (2 * t) < r₂ i / r₁ i := fun i =>
      (Real.lt_log_iff_exp_lt (div_pos ((h0 i).trans (h12 i)) (h0 i))).1
        (by have := htL i; simp only [hLdef] at this ⊢; linarith)
    have hsplit : Real.exp t = Real.exp (2 * t) * Real.exp (-t) := by
      rw [← Real.exp_add]; ring_nf
    have hpq : ∀ i, p i < q i := fun i => by
      have h1 := (lt_div_iff₀ (h0 i)).1 (hexp2 i)
      have h2 := Real.exp_pos (-t)
      simp only [hpdef, hqdef]
      rw [hsplit, ← mul_assoc]
      exact mul_lt_mul_of_pos_right (by linarith) h2
    have hlog : ∀ i, Real.log (q i / p i) = L i - 2 * t := fun i => by
      have hr₁0 := h0 i
      have hr₂0 := (h0 i).trans (h12 i)
      have he : q i / p i = r₂ i / r₁ i * Real.exp (-(2 * t)) := by
        simp only [hpdef, hqdef]
        rw [show -(2 * t) = -t - t by ring, Real.exp_sub]
        field_simp
      rw [he, Real.log_mul (div_pos hr₂0 hr₁0).ne' (Real.exp_pos _).ne', Real.log_exp]
      simp only [hLdef]; ring
    obtain ⟨C, hCA, hCsum, δ, hδ, hδγ⟩ := exists_band_confAnnulus hπ γ hΓγ hGd hGπ hGΓγ hζ hk
      hk1 hkM r₁ r₂ p q h0 hrp hpq hqr e heinj heh heA hdisjX E hEc hE hEG
    have hcore : (C.toOpens ⟨Aᶜ, hAo⟩ hCA).core = δ := C.toOpens_core ⟨Aᶜ, hAo⟩ hCA hδ
    have hHC : (C.toOpens ⟨Aᶜ, hAo⟩ hCA).HasCore γ := by
      unfold ConfAnnulus.HasCore; rw [hcore]; exact hδγ
    calc g t = ∑ i, ENNReal.ofReal (Real.log (q i / p i) / (2 * Real.pi)) :=
          Finset.sum_congr rfl fun i _ => by rw [hlog i]
      _ ≤ C.mod := hCsum
      _ = (C.toOpens ⟨Aᶜ, hAo⟩ hCA).mod := rfl
      _ ≤ curveMod γ := (C.toOpens ⟨Aᶜ, hAo⟩ hCA).mod_le_curveMod hHC
  rw [← hg0]
  exact le_of_tendsto (hgc.tendsto 0 |>.mono_left nhdsWithin_le_nhds) hev

end Thurston.MS.IsHoloDiscCover

namespace Thurston

/-- **The serial hypothesis on a punctured compact surface** (Epstein, Lemma 2.4, for the
single-annulus modulus): for an essential nonperipheral loop `γ` in `X ∖ P`, with a holomorphic
disc cover of `X ∖ P`. -/
theorem serialHyp_puncturedOpens {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X]
    [CompactSpace X] {P : Finset X} {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    (γ : C(Circle, puncturedOpens P)) (hess : IsEssentialLoop γ) (hnp : ¬ IsPeripheralLoop P γ) :
    SerialHyp γ := by
  obtain ⟨w₀, hw₀, hw₀π⟩ := hπ.surj (γ 1) (γ 1).2
  obtain ⟨Γ, -, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, k, hk, hk1, hkM⟩ :=
    hπ.exists_dilation_normal_form P.finite_toSet γ hess hnp ⟨w₀, mem_ball_zero_iff.2 hw₀⟩ hw₀π
  exact hπ.serialHyp_of_dilation (puncturedOpens P).isOpen γ hΓ hG
    (isDiskAutPlus_mapsTo_disk G hG) hGπ hGΓ hζ hk hk1 hkM

/-- **Lower bound in `prop:cylinder-asymptotic`, unconditional** for an essential nonperipheral
class on a punctured compact surface. -/
theorem tsum_le_exp_curveMod_puncturedOpens {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [CompactSpace X] {P : Finset X} {π : ℂ → X}
    (hπ : MS.IsHoloDiscCover (P : Set X) π) {ι : Type*} (A : ι → ConfAnnulus (puncturedOpens P))
    {γ : C(Circle, puncturedOpens P)} (hess : IsEssentialLoop γ) (hnp : ¬ IsPeripheralLoop P γ)
    (hA : ∀ i, (A i).HasCore γ) (hd : Pairwise fun i j => Disjoint (A i).image (A j).image)
    (t : ℝ) (c : ι → ℝ≥0∞) (hmod : ∀ i, (A i).mod = ENNReal.ofReal (Real.exp (2 * t)) * c i) :
    ∑' i, c i ≤ ENNReal.ofReal (Real.exp (-(2 * t))) * curveMod γ :=
  tsum_le_exp_curveMod A (serialHyp_puncturedOpens hπ γ hess hnp) hA hd t c hmod

/-- At time zero, unconditional: `∑ c_D ≤ Mod(α)`. -/
theorem tsum_le_curveMod_puncturedOpens {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X] [CompactSpace X] {P : Finset X} {π : ℂ → X}
    (hπ : MS.IsHoloDiscCover (P : Set X) π) {ι : Type*} (A : ι → ConfAnnulus (puncturedOpens P))
    {γ : C(Circle, puncturedOpens P)} (hess : IsEssentialLoop γ) (hnp : ¬ IsPeripheralLoop P γ)
    (hA : ∀ i, (A i).HasCore γ) (hd : Pairwise fun i j => Disjoint (A i).image (A j).image)
    (c : ι → ℝ≥0∞) (hmod : ∀ i, (A i).mod = c i) : ∑' i, c i ≤ curveMod γ :=
  tsum_le_curveMod A (serialHyp_puncturedOpens hπ γ hess hnp) hA hd c hmod

end Thurston
