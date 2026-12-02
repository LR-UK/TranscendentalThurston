module

public import Thurston.Levy.PunctureFillingManifold
public import Thurston.Levy.StableConformalPlacements
public import Thurston.Levy.PuncturedCapCircle
public import Thurston.Modulus.CurveModulus
public import TauCeti.Order.Filter.AtTopBot

@[expose] public section

/-! # Long annuli from conformal placements of fixed end collars -/

open Set Filter Function Metric Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace Thurston

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ω B]
  {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
  [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {b : B}

/-- The placed circle at a fixed radius represents the annular core. -/
def StableEndRepresentsCore (P : StableConformalPlacements (X := X) b)
    {I : Type*} (φ : I → 𝔻* → B) (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : I) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (n : ℕ) (H : ConfAnnulus (X n)) : Prop :=
  ∃ h : ∀ z, φ i (puncturedCapCircle hr hr₁ z) ∈ P.core n,
    ((P.place n).comp ⟨fun z => ⟨φ i (puncturedCapCircle hr hr₁ z), h z⟩,
      ((hφ i).continuous.comp (puncturedCapCircle hr hr₁).continuous).subtype_mk h⟩).Homotopic
        H.core

omit [IsManifold 𝓘(ℂ) ω B] [∀ n, IsManifold 𝓘(ℂ) ω (X n)] in
/-- Every fixed puncture circle eventually lies in the class of a conformal
annulus of any prescribed modulus. The annuli come from fixed compact
end charts of increasing modulus in the limit. -/
theorem eventually_large_annulus_of_stable_conformal_end
    (P : StableConformalPlacements (X := X) b) {I : Type*} (φ : I → 𝔻* → B) (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : I)
    (hConf : ∀ K : Set ℂ, IsCompact K → K ⊆ unitDiscPuncturedOpen →
      ∀ᶠ n in atTop, ∃ (g : ℂ → X n)
        (h : MapsTo (puncturedEndChart φ hφ i).symm K (P.core n)),
        (∀ z ∈ interior K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z) ∧
        ∀ z (hz : z ∈ K), g z = P.place n ⟨(puncturedEndChart φ hφ i).symm z, h hz⟩)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (L : ℕ) :
    ∀ᶠ n in atTop, ∃ H : ConfAnnulus (X n),
      (L : ℝ≥0∞) ≤ H.mod ∧ StableEndRepresentsCore P φ hφ i hr hr₁ n H := by
  let a := r * Real.exp (-(2 * Real.pi * (L + 1)))
  let R := (r + 1) / 2
  have ha : 0 < a := mul_pos hr (Real.exp_pos _)
  have har : a < r := by
    apply mul_lt_of_lt_one_right hr
    apply Real.exp_lt_one_iff.2
    exact neg_neg_of_pos (by positivity)
  have hRr : r < R := by dsimp [R]; linarith
  have hR₁ : R < 1 := by dsimp [R]; linarith
  let K := closedBall (0 : ℂ) R \ ball 0 a
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) R).diff isOpen_ball
  have hKsub : K ⊆ unitDiscPuncturedOpen := by
    rintro z ⟨hz, hza⟩
    change z ∈ ball (0 : ℂ) 1 \ ({0} : Set ℂ)
    refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hR₁), ?_⟩
    intro he
    rw [mem_singleton_iff.1 he] at hza
    exact hza (mem_ball_self ha)
  have hAK : annulus a R ⊆ K := fun z hz =>
    ⟨mem_closedBall_zero_iff.2 hz.2.le, fun hy => hz.1.not_ge (mem_ball_zero_iff.1 hy).le⟩
  have hAI : annulus a R ⊆ interior K := interior_maximal hAK (isOpen_annulus _ _)
  let e := puncturedEndChart φ hφ i
  have hTarget : K ⊆ e.target := by
    rw [show e.target = (unitDiscPuncturedOpen : Set ℂ) from puncturedEndChart_target _ _ _]
    exact hKsub
  filter_upwards [hConf K hK hKsub, P.injective] with n hn hP
  obtain ⟨g, hg, hHol, hEq⟩ := hn
  let H : ConfAnnulus (X n) :=
    { r₁ := a
      r₂ := R
      pos := ha
      lt := har.trans hRr
      e := g
      inj := by
        intro z hz w hw he
        rw [hEq z (hAK hz), hEq w (hAK hw)] at he
        exact e.symm.injOn (hTarget (hAK hz)) (hTarget (hAK hw)) (congrArg Subtype.val (hP he))
      holo := fun z hz => hHol z (hAI hz) }
  refine ⟨H, ?_, ?_⟩
  · rw [H.mod_eq, ← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_div (hr.trans hRr).ne' ha.ne']
    have hla : Real.log a = Real.log r - 2 * Real.pi * (L + 1) := by
      rw [show a = r * Real.exp (-(2 * Real.pi * (L + 1))) from rfl,
        Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hla]
    apply (le_div_iff₀ (by positivity)).2
    have hℓ := Real.log_lt_log hr hRr
    linarith [Real.pi_pos]
  · have hρ : H.r₁ < r ∧ r < H.r₂ := ⟨har, hRr⟩
    have hMap (z : Circle) : φ i (puncturedCapCircle hr hr₁ z) ∈ P.core n := by
      have hz := hAK (H.mem_dom_of_norm hρ z)
      have he : e.symm (((r : ℝ) : ℂ) * (z : ℂ)) = φ i (puncturedCapCircle hr hr₁ z) :=
        puncturedEndChart_symm φ hφ i (puncturedCapCircle hr hr₁ z)
      exact he ▸ hg hz
    refine ⟨hMap, ?_⟩
    let γ : C(Circle, X n) := (P.place n).comp
      ⟨fun z => ⟨φ i (puncturedCapCircle hr hr₁ z), hMap z⟩,
        ((hφ i).continuous.comp (puncturedCapCircle hr hr₁).continuous).subtype_mk hMap⟩
    have heq : γ = H.radialLoop r hρ := by
      ext z
      have hz := hAK (H.mem_dom_of_norm hρ z)
      change P.place n ⟨φ i (puncturedCapCircle hr hr₁ z), hMap z⟩ =
        g (((r : ℝ) : ℂ) * (z : ℂ))
      rw [hEq _ hz]
      apply congrArg (P.place n)
      apply Subtype.ext
      exact (puncturedEndChart_symm φ hφ i (puncturedCapCircle hr hr₁ z)).symm
    change γ.Homotopic H.core
    rw [heq]
    exact H.radialLoop_homotopic hρ H.coreRadius_mem


/-- A nonempty Riemann surface contains a conformal round annulus in a
single complex chart. -/
theorem nonempty_confAnnulus_of_surface
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [Nonempty X] : Nonempty (ConfAnnulus X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let e := extChartAt 𝓘(ℂ) x
  obtain ⟨r, hr, hrSub⟩ := Metric.mem_nhds_iff.1
    (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) x)
  have hTarget {z : ℂ} (hz : z ∈ annulus (r / 2) r) : e x + z ∈ e.target := by
    apply hrSub
    change dist (e x + z) (e x) < r
    simpa only [dist_eq_norm, add_sub_cancel_left] using hz.2
  refine ⟨{
    r₁ := r / 2
    r₂ := r
    pos := half_pos hr
    lt := half_lt_self hr
    e := fun z => e.symm (e x + z)
    inj := ?_
    holo := ?_ }⟩
  · intro z hz w hw h
    exact add_left_cancel (e.symm.injOn (hTarget hz) (hTarget hw) h)
  · intro z hz
    have hm := (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ)) (n := ω) x).contMDiffAt
      (extChartAt_target_mem_nhds' (I := 𝓘(ℂ)) (hTarget hz))
    have ht : DifferentiableAt ℂ (fun w : ℂ => e x + w) z := by fun_prop
    exact (hm.mdifferentiableAt (by simp)).comp z ht.mdifferentiableAt


/-- Choose annuli with moduli tending to infinity from the annuli on
fixed compact parts of the conformally placed end. -/
theorem exists_diverging_annuli_of_eventually_large
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ω B]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, IsManifold 𝓘(ℂ) ω (X n)] {b : B}
    (P : StableConformalPlacements (X := X) b) {I : Type*} (φ : I → 𝔻* → B) (hφ : ∀ i, IsOpenEmbedding (φ i)) (i : I)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (fallback : ∀ n, Nonempty (ConfAnnulus (X n)))
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ H : ConfAnnulus (X n),
      (k : ℝ≥0∞) ≤ H.mod ∧ StableEndRepresentsCore P φ hφ i hr hr₁ n H) :
    ∃ H : ∀ n, ConfAnnulus (X n), Tendsto (fun n => (H n).mod) atTop (𝓝 ⊤) ∧
      ∀ᶠ n in atTop, StableEndRepresentsCore P φ hφ i hr hr₁ n (H n) := by
  classical
  obtain ⟨κ, hκ, hGood⟩ := TauCeti.exists_tendsto_atTop_of_forall_eventually h
  let H (n : ℕ) : ConfAnnulus (X n) :=
    if hn : ∃ H : ConfAnnulus (X n), (κ n : ℝ≥0∞) ≤ H.mod ∧
        StableEndRepresentsCore P φ hφ i hr hr₁ n H then
      hn.choose
    else Classical.choice (fallback n)
  have hMod : ∀ᶠ n in atTop, (κ n : ℝ≥0∞) ≤ (H n).mod := by
    filter_upwards [hGood] with n hn
    simpa only [H, dite_eq_left hn] using hn.choose_spec.1
  have hCast : Tendsto (fun n : ℕ => (n : ℝ≥0∞)) atTop (𝓝 ⊤) := by
    refine tendsto_order.2 ⟨?_, fun a ha => (not_lt_of_ge le_top ha).elim⟩
    intro a ha
    obtain ⟨k, hk⟩ := exists_nat_gt a.toReal
    have hb : 0 < (k : ℝ) := ENNReal.toReal_nonneg.trans_lt hk
    have hak : a < (k : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal ha.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff hb).2 hk
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hak.trans_le (by exact_mod_cast hn)
  refine ⟨H, tendsto_nhds_top_mono (hCast.comp hκ) hMod, ?_⟩
  filter_upwards [hGood] with n hn
  simpa only [H, dite_eq_left hn] using hn.choose_spec.2

end Thurston