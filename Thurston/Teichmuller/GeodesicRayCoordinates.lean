module

public import Thurston.Teichmuller.SameDirectionStretch

@[expose] public section

/-! # Compact directions and continuous geodesic rays in marked Teichmüller space -/

open Set Filter Function Topology Metric LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- The parameter of the Teichmüller deformation at nonnegative time,
extended constantly to negative time. -/
def teichRayParameter (t : ℝ) : ℝ :=
  (Real.exp (2 * max 0 t) - 1) / (Real.exp (2 * max 0 t) + 1)

theorem continuous_teichRayParameter : Continuous teichRayParameter := by
  unfold teichRayParameter
  have hE : Continuous (fun t : ℝ => Real.exp (2 * max 0 t)) := by fun_prop
  exact (hE.sub continuous_const).div (hE.add continuous_const) (fun t => by positivity)

@[simp] theorem teichRayParameter_zero : teichRayParameter 0 = 0 := by
  simp [teichRayParameter]

theorem teichRayParameter_nonneg (t : ℝ) : 0 ≤ teichRayParameter t := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.2 (Real.one_le_exp (by positivity))

theorem teichRayParameter_lt_one (t : ℝ) : teichRayParameter t < 1 := by
  apply (div_lt_one (by positivity)).2
  linarith

theorem teichRayParameter_pos {t : ℝ} (ht : 0 < t) : 0 < teichRayParameter t := by
  apply div_pos _ (by positivity)
  exact sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith [le_max_right (0 : ℝ) t]))

theorem teichRayParameter_mono : Monotone teichRayParameter := by
  intro s t hst
  dsimp only [teichRayParameter]
  have h : Real.exp (2 * max 0 s) ≤ Real.exp (2 * max 0 t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le_max le_rfl hst) (by norm_num))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem stretch_teichRayParameter {t : ℝ} (ht : 0 ≤ t) :
    (1 + teichRayParameter t) / (1 - teichRayParameter t) = Real.exp (2 * t) := by
  have hh := (teichRayParameter_lt_one t).ne'
  apply (div_eq_iff (sub_ne_zero.mpr hh)).2
  rw [teichRayParameter, max_eq_right ht]
  field_simp
  ring

namespace TeichM

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {g : ℕ}
  (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)

open LZBridge

local notation "D" => admissibleQDInterior (baseStructure S A hg)
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ D))
local notation "Q" => {v : V // v ∈ sphere (0 : V) 1}
local notation "T" => TeichM S A hg hex

/-- The base marking of the punctured surface in the finite-type model. -/
def finiteTypeBaseClass (hg : HasGenus S g) (A : Finset S) :
    TeichSpaceFiniteType (puncturedOpens A) g A.card 0 :=
  Quot.mk _ ⟨⟨puncturedOpens A, baseStructure S A hg⟩, Homeomorph.refl _, isQCRS_refl⟩

/-- The deformation chart provides the metric and topological input for
the ray argument. Its directions are the compact Euclidean unit sphere
in the finite-dimensional space of admissible differentials. -/
theorem exists_continuous_geodesic_rays_with_base
    (hd : 0 < Module.finrank ℝ D) :
    ∃ (e : D ≃ₗ[ℝ] V) (o : T) (ray : Q → ℝ → T),
      Continuous (fun p : Q × ℝ => ray p.1 p.2) ∧
      toLZTeich hg o = finiteTypeBaseClass hg A ∧
      (∀ q, ray q 0 = o) ∧
      (∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|) ∧
      (∀ y, ∃ q, ray q (dist o y) = y) ∧
      ∀ (q : Q) t, 0 < t →
        ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) (f : puncturedOpens A ≃ₜ B.X.carrier)
          (r : B.X.carrier → ℂ → ℂ),
          Quot.mk _ B = toLZTeich hg (ray q t) ∧
          (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f ∧
          IsTeichmullerMap f (e.symm (q : V)).1 r (teichRayParameter t) := by
  classical
  let F₀ := baseStructure S A hg
  obtain ⟨e, Φ, -, hOnto, hΦ0, hΦref⟩ := s82td_deformation_chart hex F₀
  choose L hL using toLZTeich_surjective (A := A) hg
  let Ψ : V → T := L ∘ Φ
  have hΨ (v : V) : toLZTeich hg (Ψ v) = Φ v := hL (Φ v)
  have hdist (v w : V) : dist (Ψ v) (Ψ w) = teichDistanceFT (Φ v) (Φ w) := by
    exact (Teich.dist_eq_teichDistanceFT hg hex (Ψ v) (Ψ w)).trans
      (congrArg₂ teichDistanceFT (hΨ v) (hΨ w))
  have hΨcont : Continuous fun v : ↥(ball (0 : V) 1) => Ψ v := by
    apply continuous_iff_seqContinuous.2
    intro vs v hv
    have hcs := (continuous_subtype_val.tendsto v).comp hv
    have hmetric := s82td_param_to_metric hex F₀ e Φ hΦ0 hΦref (v : V) v.2
      (fun j => (vs j : V)) (fun j => (vs j).2) hcs
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Function.comp_apply, hdist] using hmetric
  let u (q : Q) (t : ℝ) : V := teichRayParameter t • (q : V)
  have hunit (q : Q) : ‖(q : V)‖ = 1 := by
    simpa only [dist_zero_right] using (mem_sphere.1 q.2)
  have hnorm (q : Q) (t : ℝ) : ‖u q t‖ = teichRayParameter t := by
    rw [show u q t = teichRayParameter t • (q : V) from rfl,
      norm_smul, hunit, mul_one, Real.norm_of_nonneg (teichRayParameter_nonneg t)]
  have hin (q : Q) (t : ℝ) : u q t ∈ ball (0 : V) 1 := by
    rw [mem_ball_zero_iff, hnorm]
    exact teichRayParameter_lt_one t
  let o := Ψ 0
  let ray (q : Q) (t : ℝ) := Ψ (u q t)
  have hzero (q : Q) : ray q 0 = o := by simp [ray, o, u]
  have hrayCont : Continuous fun p : Q × ℝ => ray p.1 p.2 := by
    exact hΨcont.comp (((continuous_teichRayParameter.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk (fun p => hin p.1 p.2))
  have hrad (v : V) (hv : v ∈ ball (0 : V) 1) :
      dist o (Ψ v) = (1 / 2 : ℝ) * Real.log ((1 + ‖v‖) / (1 - ‖v‖)) := by
    by_cases hz : v = 0
    · subst v
      simp [o]
    · obtain ⟨B, f, q, r, k, hB, hhom, hMap, -, -, hk, -⟩ := hΦref v hv hz
      change dist (Ψ 0) (Ψ v) = _
      rw [hdist]
      have he := ft_radial_distance hex F₀ B f hMap hhom
      change teichDistanceFT (Φ 0) (Φ v) = _
      rw [← hk] at he
      exact (congrArg₂ teichDistanceFT hΦ0 hB.symm).trans he
  have hradius (q : Q) {t : ℝ} (ht : 0 ≤ t) : dist o (ray q t) = t := by
    change dist o (Ψ (u q t)) = t
    rw [hrad _ (hin q t), hnorm, stretch_teichRayParameter ht, Real.log_exp]
    ring
  have hrep (q : Q) (t : ℝ) (ht : 0 < t) :
      ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0)
        (f : puncturedOpens A ≃ₜ B.X.carrier) (r : B.X.carrier → ℂ → ℂ),
        Quot.mk _ B = toLZTeich hg (ray q t) ∧
        (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f ∧
        IsTeichmullerMap f (e.symm (q : V)).1 r (teichRayParameter t) := by
    have hp := teichRayParameter_pos ht
    have hu0 : u q t ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm]; exact hp.ne')
    obtain ⟨B, f, q', r, k, hB, hhom, hMap, -, -, hk, hv⟩ := hΦref _ (hin q t) hu0
    have hqNe : q' ≠ 0 := fun h => hMap.2.initial_ne (congrArg Subtype.val h)
    have heNe : ‖e q'‖ ≠ 0 := norm_ne_zero_iff.2 (fun h => hqNe (e.injective (h.trans e.map_zero.symm)))
    rw [hnorm] at hk
    have hqEq : e.symm (q : V) = ‖e q'‖⁻¹ • q' := by
      apply e.injective
      rw [e.apply_symm_apply, e.map_smul]
      apply smul_right_injective V hp.ne'
      change u q t = _
      rw [hv, ← hk, div_eq_mul_inv]
      exact (smul_smul _ _ _).symm
    have hT := s29_e12_teichMap_smul hMap.2 (inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) heNe.symm))
    refine ⟨B, f, (((‖e q'‖⁻¹ : ℝ) : ℂ) • r), ?_, hhom, ?_⟩
    · exact hB.trans (hΨ (u q t)).symm
    · rw [hqEq, hk]
      exact hT
  have hgeod₀ (q : Q) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      dist (ray q a) (ray q b) = b - a := by
    have hb := ha.trans hab
    apply le_antisymm
    · rcases ha.eq_or_lt with ha' | ha'
      · rw [← ha', hzero, hradius q hb, sub_zero]
      · obtain ⟨B₁, f₁, r₁, hB₁, hhom₁, h₁⟩ := hrep q a ha'
        obtain ⟨B₂, f₂, r₂, hB₂, hhom₂, h₂⟩ := hrep q b (ha'.trans_le hab)
        have hh := teichDistanceFT_le_log_ratio_same_direction B₁ B₂ h₁ h₂
          (teichRayParameter_mono hab) hhom₁ hhom₂
        rw [hB₁, hB₂, stretch_teichRayParameter ha, stretch_teichRayParameter hb,
          ← Real.exp_sub, Real.log_exp] at hh
        have he : dist (ray q a) (ray q b) =
            teichDistanceFT (toLZTeich hg (ray q a)) (toLZTeich hg (ray q b)) :=
          Teich.dist_eq_teichDistanceFT hg hex (ray q a) (ray q b)
        linarith
    · have hh := dist_triangle o (ray q a) (ray q b)
      rw [hradius q ha, hradius q hb] at hh
      linarith
  have hgeod (q : Q) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      dist (ray q a) (ray q b) = |a - b| := by
    rcases le_total a b with hab | hba
    · rw [hgeod₀ q a b ha hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
    · rw [dist_comm, hgeod₀ q b a hb hba, abs_of_nonneg (sub_nonneg.2 hba)]
  refine ⟨e, o, ray, hrayCont, (hΨ 0).trans hΦ0, hzero, hgeod, ?_, hrep⟩
  intro y
  obtain ⟨v, hv, hΦv⟩ := hOnto (toLZTeich hg y)
  have hy : Ψ v = y := by
    apply Teich.eq_of_dist_eq_zero hg hex
    exact (Teich.dist_eq_teichDistanceFT hg hex (Ψ v) y).trans
      ((congrArg (fun w => teichDistanceFT w (toLZTeich hg y)) ((hΨ v).trans hΦv)).trans
        (ft_teichDistanceFT_self _))
  by_cases hv0 : v = 0
  · let i : Fin (Module.finrank ℝ D) := ⟨0, hd⟩
    let w : V := EuclideanSpace.single i 1
    have hw : w ∈ sphere (0 : V) 1 := by
      rw [mem_sphere, dist_zero_right]
      exact EuclideanSpace.orthonormal_single.norm_eq_one i
    subst v
    have ho : o = y := hy
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [← ho, dist_self, hzero]
  · let w : V := ‖v‖⁻¹ • v
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hw : w ∈ sphere (0 : V) 1 := by
      rw [mem_sphere, dist_zero_right, show w = ‖v‖⁻¹ • v from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvp.le), inv_mul_cancel₀ hvp.ne']
    let q : Q := ⟨w, hw⟩
    have hn₁ := mem_ball_zero_iff.1 hv
    have hparam : teichRayParameter (dist o y) = ‖v‖ := by
      have hh := hrad v hv
      rw [hy] at hh
      have ht : 0 ≤ dist o y := dist_nonneg
      have he := stretch_teichRayParameter ht
      have hkp : 0 < (1 + ‖v‖) / (1 - ‖v‖) := div_pos (by positivity) (sub_pos.2 hn₁)
      have ho : 2 * ((1 / 2 : ℝ) * Real.log ((1 + ‖v‖) / (1 - ‖v‖))) =
          Real.log ((1 + ‖v‖) / (1 - ‖v‖)) := by ring
      have hexp : Real.exp (2 * dist o y) = (1 + ‖v‖) / (1 - ‖v‖) := by
        rw [hh, ho, Real.exp_log hkp]
      rw [hexp] at he
      rw [div_eq_div_iff (sub_ne_zero.mpr (teichRayParameter_lt_one _).ne')
        (sub_ne_zero.mpr hn₁.ne')] at he
      nlinarith
    refine ⟨q, ?_⟩
    change Ψ (teichRayParameter (dist o y) • w) = y
    rw [hparam, show w = ‖v‖⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
    exact hy

/-- The geometric ray field, with the base supplied as a marked
Teichmüller point. -/
theorem exists_continuous_geodesic_rays
    (hd : 0 < Module.finrank ℝ D) :
    ∃ (e : D ≃ₗ[ℝ] V) (o : T) (ray : Q → ℝ → T),
      Continuous (fun p : Q × ℝ => ray p.1 p.2) ∧
      (∀ q, ray q 0 = o) ∧
      (∀ q a b, 0 ≤ a → 0 ≤ b → dist (ray q a) (ray q b) = |a - b|) ∧
      (∀ y, ∃ q, ray q (dist o y) = y) ∧
      ∀ (q : Q) t, 0 < t →
        ∃ (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) (f : puncturedOpens A ≃ₜ B.X.carrier)
          (r : B.X.carrier → ℂ → ℂ),
          Quot.mk _ B = toLZTeich hg (ray q t) ∧
          (B.marking : C(puncturedOpens A, B.X.carrier)).Homotopic f ∧
          IsTeichmullerMap f (e.symm (q : V)).1 r (teichRayParameter t) := by
  obtain ⟨e, o, ray, hc, -, hzero, hgeod, honto, hrep⟩ :=
    exists_continuous_geodesic_rays_with_base hg hex hd
  exact ⟨e, o, ray, hc, hzero, hgeod, honto, hrep⟩

end TeichM
end Thurston
