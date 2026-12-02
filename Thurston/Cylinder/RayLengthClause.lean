module

public import Thurston.Cylinder.RayDensity
public import Thurston.Cylinder.RayDensityReduction
public import Thurston.Cylinder.RayLength
public import Thurston.Cylinder.LengthClause
public import Thurston.Cylinder.TestingClass
public import Thurston.Cylinder.TrajectoryCostY

@[expose] public section

/-! # The concrete short-loop argument on the marked ray -/

open Set Filter Topology MeasureTheory LiZhongQC Bundle
open scoped ENNReal ContDiff Manifold unitInterval

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {f : SurfaceDynamics.LocalMap S}

set_option maxHeartbeats 3500000 in
/-- Density reduction with the sign of the vertical flow fixed and the full short-loop
argument. The critical-set nullity and identification of each periodic limiting leaf with
a member of the given cylinder family are explicit inputs. -/
theorem cylinderDensityHyp_of_ray {A : Finset S} (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' (A : Set S)).Countable)
    {M₀ : ℕ → MarkedStructure S} (M : ℝ → ℕ → MarkedStructure S) {k : ℕ}
    (hc₀ : IsPullbackChain f M₀ k) (hc : ∀ t ≥ 0, IsPullbackChain f (M t) k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier} [ConnectedSpace U₀]
    (hU₀C : (U₀ : Set (M₀ 0).carrier) ⊆ ((M₀ 0).marking '' (A : Set S))ᶜ)
    (hU₀ : ∀ y ∈ compDomain f (A : Set S) M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {q : U₀ → ℂ → ℂ} (hq : IsHolQuadDiff q) (hqne : q ≠ 0)
    (hray : ∀ t ≥ 0, ∃ (U : TopologicalSpace.Opens (M t 0).carrier) (TU : U₀ ≃ₜ U)
      (q' : U → ℂ → ℂ) (kk : ℝ),
      (∀ x : U₀, ((TU x : U) : (M t 0).carrier) =
        ((M₀ 0).marking.symm.trans (M t 0).marking) x) ∧
      IsTeichmullerMap TU q q' kk ∧ (1 + kk) / (1 - kk) = Real.exp (2 * t))
    [MeasurableSpace (M₀ k).carrier] [BorelSpace (M₀ k).carrier]
    {x : ℕ → (M₀ k).carrier} {P : ℕ → Set (M₀ k).carrier} (hP : IsChartPartition _ x P)
    {ψ : PartitionOfUnity (M₀ k).carrier (M₀ k).carrier}
    (hψ : ψ.IsSubordinate fun i => (chartAt ℂ i).source)
    (β : C(Circle, puncturedOpens A)) (hess : IsEssentialLoop β) (hper : ¬ IsPeripheralLoop A β)
    (hnull : IsAreaNull (s26v_E (-q))) {ι : Type*} [Countable ι]
    (D : ι → FlatCylChart (liftQD q (compMapU f M₀ k U₀ p₀))) {b : ℝ} (hb : 0 ≤ b)
    (hmod : (∑' j, ENNReal.ofReal ((D j).w / (D j).ℓ)) ≤ ENNReal.ofReal b) :
    let G := compMapU f M₀ k U₀ p₀
    let V := compDomain f (A : Set S) M₀ k ∩ G ⁻¹' {y | IsRegularPoint q y}
    let U := puncturedOpens ((M₀ k).markImage A)
    let β₀ := ((M₀ k).puncturedMarking A : C(puncturedOpens A, U)).comp β
    (∀ j, (D j).F '' flatStrip (D j).w ⊆ V) →
    (∀ (γ : TauCeti.ClosedUnitPath U), (∀ t, (γ.1 t : (M₀ k).carrier) ∈ V) →
      ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := U)).symm γ).Homotopic β₀ ∨
        ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := U)).symm γ).Homotopic (reverseLoop β₀) →
      IsLeafPath (-q) (fun t => G (γ.1 (projIcc 0 1 zero_le_one t))) →
      (∃ c : C(ℝ, U₀), s26v_IsTraj (-q) c ∧ c 0 = G (γ.1 0)) →
      ∃ j, ∀ t, (γ.1 t : (M₀ k).carrier) ∈ (D j).F '' flatStrip (D j).w) →
    CylinderDensityHyp (fun t => M t k) β b := by
  classical
  intro G V U β₀ hDV hcounted
  let Y := (M₀ k).carrier
  letI : CompactSpace (M₀ 0).carrier := (M₀ 0).marking.compactSpace
  letI : SecondCountableTopology (M₀ 0).carrier := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  let m := Classical.choice (exists_bgRiemannianMetric (Y := Y))
  letI : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) :=
    ⟨m.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle ℂ (fun y : Y => TangentSpace 𝓘(ℝ, ℂ) y) :=
    ⟨m.toContinuousRiemannianMetric.inner, m.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩
  letI : MetricSpace Y := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℂ) Y
  obtain ⟨c₀, C₀, hc₀pos, hC₀, hcompare⟩ := bg_comparison hψ
  have hAc := A.finite_toSet.isClosed
  have hU : ∀ y ∈ V, y ∈ U := fun y hy => by
    change y ∈ ((M₀ k).markImage A : Set (M₀ k).carrier)ᶜ
    simpa only [MarkedStructure.markImage, Finset.coe_image] using compDomain_subset_punctured hA M₀ k hy.1
  obtain ⟨hVo, hcov⟩ :=
    isOpen_and_isCoveringMap_compMapU_regular A.finite_toSet hf hsing hA hc₀ hU₀C hU₀ p₀ hq
  let V₀ : TopologicalSpace.Opens Y := ⟨V, hVo⟩
  have hG (p : Y) (hp : p ∈ V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p :=
    mdifferentiableAt_compMapU hc₀ p₀ hp.1.1 (hU₀ p hp.1)
  have hGc : ContinuousOn G V := fun p hp => (hG p hp).continuousAt.continuousWithinAt
  have hqv : IsHolQuadDiff (-q) := Submodule.neg_mem _ hq
  have hreg (p : Y) (hp : p ∈ V) : (-q) (G p) (chartAt ℂ (G p) (G p)) ≠ 0 := by
    have h : q (G p) (chartAt ℂ (G p) (G p)) ≠ 0 := hp.2
    simpa only [Pi.neg_apply, neg_ne_zero] using h
  have hcR (c : ℝ → U₀) (ht : ∀ t, s26v_IsTrajAt (-q) c t) (t : ℝ) :
      c t ∈ {x | IsRegularPoint q x} := by
    change q (c t) (chartAt ℂ (c t) (c t)) ≠ 0
    simpa only [Pi.neg_apply, neg_ne_zero] using traj_ne_zero (ht t)
  obtain ⟨prD, hcovD, hprD⟩ :=
    exists_isCoveringMap_compMapU A.finite_toSet hf hsing hA M₀ k hU₀C hU₀ p₀
  have hinj (y : Y) (hy : y ∈ V) : ∃ N ∈ 𝓝 y, InjOn G N :=
    injOn_nhds_of_isCoveringMap' (isOpen_compDomain hf hAc M₀ k) hcovD hprD y hy.1
  have hqV (hVne : V.Nonempty) :
      ∃ p : V₀, liftQDHol (-q) (fun p : V₀ => G p) p (chartAt ℂ p p) ≠ 0 := by
    obtain ⟨p, hp⟩ := hVne
    refine ⟨⟨p, hp⟩, ?_⟩
    rw [liftQDHol_val_eq (V := V₀)]
    exact liftQD_ne_zero_of_injOn hqv (Filter.mem_of_superset (hVo.mem_nhds hp) fun u hu => hG u hu)
      (hinj p hp) (hreg p hp)
  let E := compDomain f (A : Set S) M₀ k ∩ G ⁻¹' s26v_E (-q)
  have hE : IsAreaNull E := hnull.preimage_compMapU hf hAc hsing hA hc₀ hU₀ p₀
  have hmarks : ∀ y : Y, IsClosed (((M₀ k).markImage A : Set Y) \ {y}) :=
    fun _ => ((M₀ k).markImage A).finite_toSet.sdiff.isClosed
  obtain ⟨s₀, hs₀, hchord⟩ := exists_unit_chord_of_essential hmarks
  let N := ENNReal.ofReal ((C₀ + 1) / s₀)
  have hN : N ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hNs : ENNReal.ofReal C₀ < N * ENNReal.ofReal s₀ := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (C₀ + 1) / s₀),
      div_mul_cancel₀ _ hs₀.ne']
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < C₀ + 1)).2 (by linarith)
  refine cylinderDensityHyp_of_ray_length hf hsing hA hcount M hc₀ hc hU₀ p₀ hq hqne hray hP β
    b (fun a ha => ?_)
  obtain ⟨ε, O, ρ, w, C, hε, hO, hVO, hρ, hρe, hDρ, hwl, hwρ, hwε, hwO, hwE, hwin,
    hρV, hC, hρE⟩ := exists_base_density_lift (V := V₀) hψ hP hq hqv hG hqV hE hN
      ENNReal.ofReal_ne_top hDV hb hmod ha
  refine ⟨ρ, C, hρ, hρe, hρV, hC, hρE, fun δ hδ hδ' => ?_⟩
  let F : ∀ t, ConfAnnulus (puncturedOpens ((M t k).markImage A)) → ℂ → Y :=
    fun t Ann z => ((M₀ k).marking.symm.trans (M t k).marking).symm (Ann.e z)
  let μ : ∀ t, ConfAnnulus (puncturedOpens ((M t k).markImage A)) → Measure ℝ :=
    fun _ Ann => volume.restrict (Ioo (Real.log Ann.r₁) (Real.log Ann.r₂))
  let Core : ∀ t, ConfAnnulus (puncturedOpens ((M t k).markImage A)) → Prop :=
    fun t Ann => Ann.HasCore (((M t k).puncturedMarking A : C(puncturedOpens A,
      puncturedOpens ((M t k).markImage A))).comp β)
  let Adm : ∀ t, ConfAnnulus (puncturedOpens ((M t k).markImage A)) → ℝ → Prop :=
    fun t Ann s => s ∈ Ioo (Real.log Ann.r₁) (Real.log Ann.r₂) ∧ IsAdmissibleTestingCircle (F t Ann) w ρ C₀ s
  refine length_clause_of_no_bad_seq (μ := μ) (Core := Core) (Adm := Adm) (fun t Ann => ?_) ?_
  · obtain ⟨K, hK⟩ := (M t k).isQuasiconformal.symm.trans (M₀ k).isQuasiconformal
    exact Ann.ae_isAdmissibleTestingCircle hK hψ hC₀.le (fun y v => (hcompare y v).2) hwρ
  intro t Ann s ht hCore hAdm hbad
  let ζ : ℕ → ℝ → ℂ := fun n θ => Complex.exp ((s n : ℂ) + (θ : ℂ) * Complex.I)
  have ht0 (n : ℕ) : 0 ≤ t n := (Nat.cast_nonneg n).trans (ht n)
  have htTop : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  choose U' TU q' kk hTU hTeich hK using fun n => hray (t n) (ht0 n)
  have hs n := (hAdm n).1
  have hr (n : ℕ) : (Ann n).r₁ < Real.exp (s n) ∧ Real.exp (s n) < (Ann n).r₂ :=
    ⟨(Real.log_lt_iff_lt_exp (Ann n).pos).1 (hs n).1,
      (Real.lt_log_iff_exp_lt ((Ann n).pos.trans (Ann n).lt)).1 (hs n).2⟩
  have hζ (n : ℕ) (θ : ℝ) : ζ n θ ∈ (Ann n).dom := by
    change (Ann n).r₁ < ‖ζ n θ‖ ∧ ‖ζ n θ‖ < (Ann n).r₂
    simp only [ζ, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
    exact hr n
  choose Γ hΓess hΓper hΓclass hΓeq using fun n =>
    exists_inverseMarked_radialLoop (M₀ k) (M (t n) k) hess hper (Ann n) (hCore n) (hr n)
  let H (n : ℕ) : C(puncturedOpens ((M (t n) k).markImage A), Y) :=
    (((M₀ k).marking.symm.trans (M (t n) k).marking).symm :
      C((M (t n) k).carrier, Y)).comp ⟨Subtype.val, continuous_subtype_val⟩
  choose hΓc g Φ hΦm hΦs hΦg hgloop hglen using fun n =>
    (Ann n).exists_unit_testing_loop (H n) w (hs n)
  have hshort (n : ℕ) : ENNReal.ofReal (Real.exp (s n)) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ (F (t n) (Ann n)) (ζ n θ) < ENNReal.ofReal (1 - δ) :=
    lt_of_not_ge (hbad n)
  have hshort₁ (n : ℕ) : ENNReal.ofReal (Real.exp (s n)) *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, annulusCoeff ρ (F (t n) (Ann n)) (ζ n θ) < 1 :=
    (hshort n).trans_le (by simpa using ENNReal.ofReal_le_ofReal (show 1 - δ ≤ 1 by linarith))
  have hangle (n) (θ : Icc (-Real.pi) Real.pi) : g n (Φ n θ) = (Γ n (Circle.exp θ) : Y) :=
    (congrArg (fun h : C(Icc (-Real.pi) Real.pi, Y) => h θ) (hΦg n)).trans (hΓeq n θ).symm
  have hrange (n : ℕ) : range (g n) = range fun t => (Γ n t : Y) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨θ, rfl⟩ := hΦs n t
      exact ⟨Circle.exp θ, (hangle n θ).symm⟩
    · rintro ⟨θ, rfl⟩
      obtain ⟨a, ha, heq⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ θ)
      exact ⟨Φ n ⟨a, ha.1.le, ha.2⟩, (hangle n _).trans (congrArg (fun z => (Γ n z : Y)) heq)⟩
  have hlen (n : ℕ) : wLength w (g n) ≤ ENNReal.ofReal C₀ := by
    have h := (hglen n).trans ((hAdm n).2.2.2 (hΓc n))
    exact h.trans (by simpa using mul_le_mul_right (hshort₁ n).le (ENNReal.ofReal C₀))
  have hρall (p : Y) :
      ENNReal.ofReal ε * bgDensity ψ p (chartAt ℂ p p) ≤ ρ p (chartAt ℂ p p) := by
    have hsrc := mem_chart_source ℂ p
    have h := hwρ p _ ((chartAt ℂ p).map_source hsrc)
    rw [(chartAt ℂ p).left_inv hsrc] at h
    exact (mul_le_mul_left (hwε p) _).trans h
  have he n θ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun z => ((Ann n).e z : (M (t n) k).carrier)) (ζ n θ) :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp _
      ((Ann n).holo _ (hζ n θ))
  have hbox := testing_loop_box_bounds_ray hf hAc hsing hA hc₀ (fun n => hc (t n) (ht0 n))
    hTU hq hTeich hK ht0 htTop hU₀ p₀ hψ hε zero_le_one hρall hVo (fun _ hy => hy.1)
    he hΓc (fun n => (hAdm n).2.1) g (fun n => ⟨Φ n, hΦm n, hΦs n, hΦg n⟩)
    (fun n => by
      change ENNReal.ofReal (Real.exp (s n)) * ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        annulusCoeff ρ (F (t n) (Ann n)) (ζ n θ) ≤ ENNReal.ofReal (1 : ℝ)
      rw [ENNReal.ofReal_one]
      exact (hshort₁ n).le)
  have hch (n : ℕ) := hchord (Γ n) (hΓess n) (hΓper n) (g n) (hrange n)
  by_cases hVne : V.Nonempty
  · obtain ⟨B, r, W, c, hnat, hcovers, hcpos, hwW, hwindows⟩ := hwin hVne
    refine false_of_short_loops hψ hc₀pos (fun y v => (hcompare y v).1) hqv hG
      hnat hcovers hcpos hwW hwindows hVo (pr := fun v : V => G v)
      (fun v : V => v.2.2) hcov hcR
      (fun _ _ => rfl) (fun _ hy => hy) hinj hreg (fun _ => le_rfl)
      (fun p hp hcrit => hwE p ⟨hp.1, hcrit⟩) hwl (ENNReal.ofReal_ne_zero_iff.mpr hε)
      hwε ENNReal.ofReal_ne_top g hgloop hlen hbox ?_
    intro γ g' φ hφ hcomp hlim hlen' hloop
    refine ⟨limit_not_outside hO hVO hwO hNs hch hcomp hlim hlen', ?_⟩
    intro hinside hleaf
    choose Ψ hΨm hΨs hΨg using hcomp
    have hγU : ∀ t, γ t ∈ (U : Set Y) := fun t => hU _ (hinside t)
    let p : TauCeti.ClosedUnitPath U :=
      ⟨⟨fun t => ⟨γ t, hγU t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext hloop⟩
    have hreparam (n : ℕ) (t : Icc (-Real.pi) Real.pi) :
        g' (φ n) ((Ψ (φ n)).comp (Φ (φ n)) t) = (Γ (φ n) (Circle.exp t) : Y) :=
      (congrArg (fun h : C(I, Y) => h (Φ (φ n) t)) (hΨg (φ n))).trans (hangle (φ n) t)
    obtain ⟨i, hhom⟩ := exists_homotopic_of_testing_limit U.isOpen (Γ ∘ φ) hγU hloop hlim
      (fun n => ⟨(Ψ (φ n)).comp (Φ (φ n)), (hΨm (φ n)).comp (hΦm (φ n)),
        (hΨs (φ n)).comp (hΦs (φ n)), hreparam n⟩)
    have hclass := (hΓclass (φ i)).imp hhom.trans hhom.trans
    have hliftess : IsEssentialLoop ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := U)).symm p) :=
      fun y hy => hΓess (φ i) y (hhom.symm.trans hy)
    have hnonconst : ∃ u v, γ u ≠ γ v := by
      by_contra hn
      push Not at hn
      apply hliftess (p.1 0)
      have heq : (TauCeti.circleMapHomeomorphClosedUnitPath (Q := U)).symm p =
          ContinuousMap.const Circle (p.1 0) := by
        ext t
        obtain ⟨v, rfl⟩ := TauCeti.unitToCircle_surjective t
        simp only [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle, ContinuousMap.const_apply]
        exact hn v 0
      rw [heq]
    have hfin : wLength w γ ≠ ⊤ := Ne.symm (ne_of_gt (lt_of_le_of_lt
      (wLength_le_of_tendsto hwl hlim (Eventually.of_forall fun n => hlen' (φ n))) ENNReal.ofReal_lt_top))
    have hη : Continuous (fun r => G (γ (projIcc 0 1 zero_le_one r))) :=
      hGc.comp_continuous (γ.continuous.comp continuous_projIcc) (fun _ => hinside _)
    obtain ⟨j, hj⟩ := hcounted p hinside hclass hleaf
      (exists_trajectory_of_finite_wLength_leaf_loop hqv hloop hnonconst
        (fun t ht => hwE _ ⟨(hinside t).1, ht⟩) hfin hη hleaf)
    have hrange' (n : ℕ) : range (g' (φ n)) = range fun t => (Γ (φ n) t : Y) := by
      rw [← hrange]
      rw [← hΨg (φ n), ContinuousMap.coe_comp, (hΨs (φ n)).range_comp]
    exact false_of_short_circles_limiting_in_cylinder D j
      (fun x y z hz hy hp => liftQD_law hz hy (hG _ (hDV j hp))) hDρ
      ((hDV j).trans hU) hlim hj (Γ ∘ φ) (fun n => hΓess (φ n)) hrange'
      (fun n => F (t (φ n)) (Ann (φ n))) (s ∘ φ) (fun n => hΓeq (φ n))
      (fun n θ => (((M₀ k).marking.symm.trans (M (t (φ n)) k).marking).symm.continuous.continuousAt).comp
        (he (φ n) θ).continuousAt)
      (fun n => (hAdm (φ n)).2.1) (fun n => (hAdm (φ n)).2.2.1) (fun n => hshort₁ (φ n))
  · obtain ⟨g', K, hK, hlen', hcomp, γ, hγK, φ, hφ, hlim⟩ :=
      exists_tendsto_subseq_of_wLength_le (ENNReal.ofReal_ne_zero_iff.mpr hε) hwε ENNReal.ofReal_ne_top g hlen
    exact limit_not_outside hO hVO hwO hNs hch hcomp hlim
      (fun n => (hlen' n).trans (hlen n)) (fun t ht => hVne ⟨γ t, ht⟩)


end Thurston
