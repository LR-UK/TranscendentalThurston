module

public import Thurston.Cylinder.CaseG
public import Thurston.Cylinder.CircleLength
public import Thurston.Cylinder.RayFlow
public import Thurston.Analysis.ShortCompact

@[expose] public section

/-! # Testing circles on the unit interval

Use the same reparametrisation for the weighted length, the transverse estimates on subarcs,
and the pointwise comparison with the original radial loop.
-/

open Set Filter Topology MeasureTheory LiZhongQC Complex Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {Y X : Type*} [PseudoMetricSpace Y] [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A radial circle in the logarithmic radius window parametrises a continuous loop after
transport along a continuous map. Keep the angular map for estimates on subarcs. -/
theorem ConfAnnulus.exists_unit_testing_loop (A : ConfAnnulus X) (H : C(X, Y))
    (w : Y → ℝ≥0∞) {s : ℝ} (hs : s ∈ Ioo (Real.log A.r₁) (Real.log A.r₂)) :
    ∃ (hΓ : Continuous (fun θ : ℝ => H (A.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))))
      (g : C(Icc (0 : ℝ) 1, Y)) (Φ : C(Icc (-Real.pi) Real.pi, Icc (0 : ℝ) 1)),
      Monotone Φ ∧ Function.Surjective Φ ∧
      g.comp Φ = (ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi) ∧
      g ⟨0, left_mem_Icc.2 zero_le_one⟩ = g ⟨1, right_mem_Icc.2 zero_le_one⟩ ∧
      wLength w g ≤ wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi)) := by
  have hr : A.r₁ < Real.exp s ∧ Real.exp s < A.r₂ := by
    constructor
    · exact (Real.log_lt_iff_lt_exp A.pos).1 hs.1
    · exact (Real.lt_log_iff_exp_lt (A.pos.trans A.lt)).1 hs.2
  have hΓ : Continuous (fun θ : ℝ => H (A.e (Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)))) := by
    simp_rw [← A.radialLoop_circleExp s _ hr]
    exact H.continuous.comp ((A.radialLoop _ hr).continuous.comp Circle.exp.continuous)
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨g, hlen, h0, h1, -, Φ, hΦm, hΦs, hcomp⟩ :=
    exists_unit_reparam_with_map w hab ((ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi))
  refine ⟨hΓ, g, Φ, hΦm, hΦs, hcomp, h0.trans (Eq.trans ?_ h1.symm), hlen⟩
  change H (A.e (Complex.exp ((s : ℂ) + ((-Real.pi : ℝ) : ℂ) * Complex.I))) =
    H (A.e (Complex.exp ((s : ℂ) + (Real.pi : ℂ) * Complex.I)))
  rw [Complex.exp_add, Complex.exp_add, Complex.ofReal_neg, neg_mul,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  simp

/-- A surjective reparametrisation of a testing circle has the range of the radial loop. -/
theorem ConfAnnulus.range_unit_testing_loop (A : ConfAnnulus X) (H : C(X, Y))
    {s : ℝ} (hr : A.r₁ < Real.exp s ∧ Real.exp s < A.r₂)
    {g : C(Icc (0 : ℝ) 1, Y)} {Φ : C(Icc (-Real.pi) Real.pi, Icc (0 : ℝ) 1)}
    (hΦs : Function.Surjective Φ)
    (hcomp : ∀ θ : Icc (-Real.pi) Real.pi,
      g (Φ θ) = H (A.e (Complex.exp ((s : ℂ) + (θ : ℝ) * I)))) :
    range g = range (H.comp (A.radialLoop (Real.exp s) hr)) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨θ, rfl⟩ := hΦs t
    refine ⟨Circle.exp θ, ?_⟩
    rw [ContinuousMap.comp_apply, A.radialLoop_circleExp s _ hr, hcomp θ]
  · rintro ⟨t, rfl⟩
    obtain ⟨θ, hθ, heq⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ t)
    let a : Icc (-Real.pi) Real.pi := ⟨θ, hθ.1.le, hθ.2⟩
    refine ⟨Φ a, ?_⟩
    rw [hcomp a, ← A.radialLoop_circleExp s _ hr]
    exact congrArg (fun z => H (A.radialLoop (Real.exp s) hr z)) heq

/-- A periodic property valid almost everywhere on the principal interval holds almost
everywhere on the real line. It need not be measurable. -/
theorem ae_periodic_of_principal_angles {p : ℝ → Prop}
    (hper : Function.Periodic p (2 * Real.pi))
    (hp : ∀ᵐ θ : ℝ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), p θ) :
    ∀ᵐ θ : ℝ, p θ := by
  have hp' : ∀ᵐ θ : ℝ, θ ∈ Ioc (-Real.pi) Real.pi → p θ := by
    rw [← ae_restrict_iff' measurableSet_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hp
  have hshift (m : ℤ) : ∀ᵐ θ : ℝ, θ + (m : ℝ) * (2 * Real.pi) ∈ Ioc (-Real.pi) Real.pi →
      p (θ + (m : ℝ) * (2 * Real.pi)) :=
    (measurePreserving_add_right volume ((m : ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae hp'
  filter_upwards [ae_all_iff.mpr hshift] with θ hθ
  let a := Complex.arg (Circle.exp θ : ℂ)
  have ha : a ∈ Ioc (-Real.pi) Real.pi := ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp θ)).symm
  have hm' : θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) = a := by
    rw [Int.cast_neg]
    change θ = a + (m : ℝ) * (2 * Real.pi) at hm
    linarith
  have harg := hθ (-m) (by rw [hm']; exact ha)
  simpa only [(hper.int_mul (-m)) θ] using harg

/-- A preferred chart derivative exists at almost every angle of almost every testing circle. -/
theorem ae_differentiableAt_logCircle {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {F : ℂ → M} {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hd : ∀ᵐ z ∂(volume.restrict (annulus r₁ r₂)),
      DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z) :
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      ∀ᵐ θ : ℝ, DifferentiableAt ℝ
        (fun z' => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F z'))
        (exp ((s : ℂ) + (θ : ℂ) * I)) := by
  let bad : Set ℂ :=
    {z | ¬ DifferentiableAt ℝ (fun z' => chartAt ℂ (F z) (F z')) z} ∩ annulus r₁ r₂
  have hbad : volume bad = 0 := by
    rw [ae_iff, Measure.restrict_apply' (isOpen_annulus r₁ r₂).measurableSet] at hd
    exact hd
  filter_upwards [ae_logCircle_notMem_of_null h₁ h12 hbad, ae_restrict_mem measurableSet_Ioo] with
    s hs hsI
  let c := fun θ : ℝ => exp ((s : ℂ) + (θ : ℂ) * I)
  have hper : Function.Periodic c (2 * Real.pi) := by
    intro θ
    dsimp [c]
    push_cast
    rw [add_mul, ← add_assoc, exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hann (θ : ℝ) : c θ ∈ annulus r₁ r₂ := by
    change r₁ < ‖exp ((s : ℂ) + (θ : ℂ) * I)‖ ∧ ‖exp ((s : ℂ) + (θ : ℂ) * I)‖ < r₂
    rw [norm_exp]
    simpa using ⟨(Real.log_lt_iff_lt_exp h₁).1 hsI.1,
      (Real.lt_log_iff_exp_lt (h₁.trans h12)).1 hsI.2⟩
  change ∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ)
  apply ae_periodic_of_principal_angles
  · intro θ
    simp only [hper θ]
  · filter_upwards [hs] with θ hθ
    by_contra hnd
    exact hθ ⟨hnd, hann θ⟩

/-- Almost every testing circle has both local chart absolute continuity and the preferred
chart derivative at almost every angle. -/
theorem ae_testing_circle_locAC_and_diff {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ω M] [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ω N]
    {h : N ≃ₜ M} {K : ℝ} (hh : IsKQuasiconformal K h) {e : ℂ → N} {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h12 : r₁ < r₂) (he_inj : InjOn e (annulus r₁ r₂))
    (he_holo : ∀ z ∈ annulus r₁ r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z) :
    let F := h ∘ e
    ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (Real.log r₁) (Real.log r₂))),
      (∀ θ₀ : ℝ, ∃ (x : M) (a b : ℝ), a < θ₀ ∧ θ₀ < b ∧
        (∀ θ ∈ Icc a b, F (exp ((s : ℂ) + (θ : ℂ) * I)) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (exp ((s : ℂ) + (θ : ℂ) * I)))) a b) ∧
      (∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (exp ((s : ℂ) + (θ : ℂ) * I))) (F z'))
        (exp ((s : ℂ) + (θ : ℂ) * I))) := by
  intro F
  have hloc := exists_local_isKQC_comp hh he_inj he_holo
  exact (ae_locAC_circle_loc h₁ h12 hloc).and
    (ae_differentiableAt_logCircle h₁ h12 (ae_differentiableAt_prefChart_loc hloc))

/-- Analytic data for one radius of a quasiconformal image of an annulus. -/
def IsAdmissibleTestingCircle {Y : Type*} [MetricSpace Y] [ChartedSpace ℂ Y]
    (F : ℂ → Y) (w : Y → ℝ≥0∞) (ρ : Y → ℂ → ℝ≥0∞) (C s : ℝ) : Prop :=
  let c : ℝ → ℂ := fun θ => exp ((s : ℂ) + (θ : ℂ) * I)
  (∀ θ₀ : ℝ, ∃ (x : Y) (a b : ℝ), a < θ₀ ∧ θ₀ < b ∧
    (∀ θ ∈ Icc a b, F (c θ) ∈ (chartAt ℂ x).source) ∧
    AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) a b) ∧
  (∀ᵐ θ : ℝ, DifferentiableAt ℝ (fun z' => chartAt ℂ (F (c θ)) (F z')) (c θ)) ∧
  ∀ hΓ : Continuous (F ∘ c),
    wLength w ((ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi)) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp s) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (c θ))

/-- Almost all testing circles have local absolute continuity, almost-everywhere chart
differentiability, and the weighted-length bound, for one and the same set of radii. -/
theorem ConfAnnulus.ae_isAdmissibleTestingCircle {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    [MetricSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y)] [IsManifold 𝓘(ℝ, ℂ) 1 Y]
    [IsRiemannianManifold 𝓘(ℝ, ℂ) Y] {U : TopologicalSpace.Opens X}
    (Ann : ConfAnnulus U) {h : X ≃ₜ Y} {K : ℝ} (hh : IsKQuasiconformal K h)
    {ψ : PartitionOfUnity Y Y} (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (y : Y) (v : TangentSpace 𝓘(ℝ, ℂ) y),
      ‖v‖ ≤ C * (bgCoeff ψ y (chartAt ℂ y y) * ‖@id ℂ v‖))
    {w : Y → ℝ≥0∞} {ρ : Y → ℂ → ℝ≥0∞}
    (hdom : ∀ y z, z ∈ (chartAt ℂ y).target →
      w ((chartAt ℂ y).symm z) * bgDensity ψ y z ≤ ρ y z) :
    ∀ᵐ s ∂(volume.restrict (Ioo (Real.log Ann.r₁) (Real.log Ann.r₂))),
      s ∈ Ioo (Real.log Ann.r₁) (Real.log Ann.r₂) ∧
      IsAdmissibleTestingCircle (fun z => h (Ann.e z)) w ρ C s := by
  let e : ℂ → X := fun z => Ann.e z
  have he_inj : InjOn e (annulus Ann.r₁ Ann.r₂) :=
    fun a ha b hb hab => Ann.inj ha hb (Subtype.ext hab)
  have he_holo : ∀ z ∈ annulus Ann.r₁ Ann.r₂, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
    fun z hz => ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z (Ann.holo z hz)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_testing_circle_locAC_and_diff hh Ann.pos Ann.lt he_inj he_holo,
    circle_wLength_le_marked hψ hC0 hC hdom hh Ann.pos Ann.lt he_inj he_holo] with s hs hloc hlen
  exact ⟨hs, hloc.1, hloc.2, hlen⟩

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
  {f : SurfaceDynamics.LocalMap S}

/-- The transverse bound for an angular subarc passes to the unit-interval testing loop.
The right side is the annulus-coefficient length of the full testing circle. -/
theorem transverse_unit_testing_loop_ray {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₀ : IsPullbackChain f M₀ k)
    (hc₁ : IsPullbackChain f M₁ k) {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier} {TU : U₀ ≃ₜ U₁}
    (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hq : IsHolQuadDiff q)
    (hT : IsTeichmullerMap TU q q' kk) (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f A M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {B : Set U₀} {Z : U₀ → ℂ} (hB : s26v_IsFlowBox (-q) B Z)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    {ρ : (M₀ k).carrier → ℂ → ℝ≥0∞} {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 < C) (ht : 0 ≤ t)
    (hρall : ∀ y : (M₀ k).carrier,
      ENNReal.ofReal ε * bgDensity ψ y (chartAt ℂ y y) ≤ ρ y (chartAt ℂ y y))
    {W : Set (M₀ k).carrier} (hWo : IsOpen W)
    (hW : ∀ y ∈ W, y ∈ compDomain f A M₀ k ∧ compMapU f M₀ k U₀ p₀ y ∈ B ∧
      qRatio ψ (liftQD q (compMapU f M₀ k U₀ p₀)) y ≤ C)
    {e : ℂ → (M₁ k).carrier} {s : ℝ}
    (he : ∀ θ : ℝ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (exp ((s : ℂ) + (θ : ℂ) * I))) :
    let F : ℂ → (M₀ k).carrier := fun z => ((M₀ k).marking.symm.trans (M₁ k).marking).symm (e z)
    let c : ℝ → ℂ := fun θ => exp ((s : ℂ) + (θ : ℂ) * I)
    ∀ (hΓ : Continuous (F ∘ c))
      (_hlocAC : ∀ θ₀ : ℝ, ∃ (x : (M₀ k).carrier) (a₀ b₀ : ℝ), a₀ < θ₀ ∧ θ₀ < b₀ ∧
        (∀ θ ∈ Icc a₀ b₀, F (c θ) ∈ (chartAt ℂ x).source) ∧
        AbsolutelyContinuousOnInterval (fun θ => chartAt ℂ x (F (c θ))) a₀ b₀)
      {g : C(Icc (0 : ℝ) 1, (M₀ k).carrier)}
      {Φ : C(Icc (-Real.pi) Real.pi, Icc (0 : ℝ) 1)},
      Monotone Φ → Function.Surjective Φ →
      g.comp Φ = (ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi) →
      ∀ {a b : Icc (0 : ℝ) 1}, a ≤ b → MapsTo g (Icc a b) W →
      ENNReal.ofReal (ε * C⁻¹ * Real.exp (2 * t)) *
        ENNReal.ofReal |(Z (compMapU f M₀ k U₀ p₀ (g b))).im -
          (Z (compMapU f M₀ k U₀ p₀ (g a))).im| ≤
        ENNReal.ofReal (Real.exp s) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ F (c θ) := by
  intro F c hΓ hlocAC g Φ hΦm hΦs hcomp a b hab hmap
  have hc (θ : ℝ) : HasDerivAt c (c θ * I) θ := by
    have h : HasDerivAt (fun θ' : ℝ => (s : ℂ) + (θ' : ℂ) * I) I θ := by
      simpa using (((hasDerivAt_id θ).ofReal_comp).mul_const I).const_add (s : ℂ)
    simpa [c] using h.cexp
  have hspd (θ : ℝ) : ‖deriv c θ‖ₑ = ENNReal.ofReal (Real.exp s) := by
    rw [(hc θ).deriv, ← ofReal_norm, norm_mul, norm_I, mul_one]
    dsimp [c]
    rw [norm_exp]
    simp
  refine transverse_le_of_comp (g := (ContinuousMap.mk _ hΓ).restrict (Icc (-Real.pi) Real.pi))
    (Zc := Z ∘ compMapU f M₀ k U₀ p₀) hΦm hΦs
    (fun θ => congrArg (fun h : C(Icc (-Real.pi) Real.pi, (M₀ k).carrier) => h θ) hcomp.symm)
    (fun θa θb hθ hmem => ?_) hab (fun v hv₁ hv₂ => hmap ⟨hv₁, hv₂⟩)
  have hsub (θ : ℝ) (hθ' : θ ∈ Icc (θa : ℝ) (θb : ℝ)) : F (c θ) ∈ W :=
    hmem ⟨θ, θa.2.1.trans hθ'.1, hθ'.2.trans θb.2.2⟩ hθ'.1 hθ'.2
  refine (transverse_circle_ray hf hAc hsing hA hc₀ hc₁ hTU hq hT hK hU₀ p₀ hB hψ hε hC ht
    hρall hWo hW (fun θ => (hc θ).differentiableAt.hasDerivAt) he hΓ hlocAC hθ hsub).trans ?_
  change (∫⁻ θ in Ioc (θa : ℝ) (θb : ℝ), annulusCoeff ρ F (c θ) * ‖deriv c θ‖ₑ) ≤ _
  calc
    _ ≤ ∫⁻ θ in Ioc (-Real.pi) Real.pi, annulusCoeff ρ F (c θ) * ‖deriv c θ‖ₑ :=
      lintegral_mono_set (Ioc_subset_Ioc θa.2.1 θb.2.2)
    _ = _ := by
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun θ => by rw [hspd, mul_comm]

end Thurston
