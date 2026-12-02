module

public import Thurston.Topology.JordanDisc
public import Thurston.Topology.NullhomotopicLift
public import Thurston.PartialMap.LiftIntersection

@[expose] public section

/-! # A simple marked planar curve has a disjoint parallel representative -/

open Set Function Metric LiZhongQC TauCeti unitInterval

noncomputable section

namespace Thurston

/-- Push the standard circle slightly into its closed Jordan disc,
choosing the collar to avoid the finite marked set. -/
theorem exists_parallel_planar_loop {M : Set ℂ} (hM : M.Finite)
    (c : C(Circle, (Mᶜ : Set ℂ))) (hc : Injective c) :
    ∃ d : C(Circle, (Mᶜ : Set ℂ)), c.Homotopic d ∧ Disjoint (range c) (range d) := by
  let C : C(Circle, ℂ) := ⟨fun z => (c z : ℂ), continuous_subtype_val.comp c.continuous⟩
  have hC : IsJordanCurve (range C) := isJordanCurve_range C.continuous (Subtype.val_injective.comp hc)
  obtain ⟨E, hE, -, -⟩ := hC.exists_homeomorph_image_sphere
  let P := (fun z => ‖E.symm z‖) '' M
  have hP : P.Finite := hM.image _
  have h1 : (1 : ℝ) ∉ P := by
    rintro ⟨z, hz, hnorm⟩
    have hrad : E.symm z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hnorm
    have hzC : z ∈ range C := hE ▸ ⟨E.symm z, hrad, E.apply_symm_apply z⟩
    obtain ⟨t, rfl⟩ := hzC
    exact (c t).2 hz
  obtain ⟨ε, hε, hεP⟩ :=
    Metric.mem_nhds_iff.1 (hP.isClosed.isOpen_compl.mem_nhds h1)
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let R (t : I) : ℝ := 1 - δ * t.1
  have hRt (t : I) : 0 ≤ R t := by
    have h := mul_le_of_le_one_right hδ.le t.2.2
    have h' : δ ≤ 1 / 2 := min_le_right _ _
    dsimp [R]
    linarith
  have hnorm (t : Circle) : ‖E.symm (C t)‖ = 1 := by
    obtain ⟨z, hz, he⟩ : C t ∈ E '' sphere (0 : ℂ) 1 := hE.symm ▸ mem_range_self t
    rw [← he, E.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hz
  let G (p : I × Circle) := E (R p.1 • E.symm (C p.2))
  have hG : Continuous G := E.continuous.comp
    (((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).smul
      (E.symm.continuous.comp (C.continuous.comp continuous_snd)))
  have havoid (p : I × Circle) : G p ∉ M := by
    intro hp
    have hn : ‖E.symm (G p)‖ = R p.1 := by
      change ‖E.symm (E (R p.1 • E.symm (C p.2)))‖ = _
      rw [E.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hRt p.1), hnorm, mul_one]
    have hRP : R p.1 ∈ P := ⟨G p, hp, hn⟩
    have hb : R p.1 ∈ ball (1 : ℝ) ε := by
      rw [mem_ball, Real.dist_eq,
        show R p.1 - 1 = -(δ * p.1.1) by simp [R]]
      rw [abs_neg, abs_of_nonneg (mul_nonneg hδ.le p.1.2.1)]
      exact (mul_le_of_le_one_right hδ.le p.1.2.2).trans_lt hδε
    exact hεP hb hRP
  let H : C(I × Circle, (Mᶜ : Set ℂ)) := ⟨fun p => ⟨G p, havoid p⟩, hG.subtype_mk _⟩
  let d : C(Circle, (Mᶜ : Set ℂ)) := ⟨fun z => H (1, z),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨d, ⟨⟨H, fun z => ?_, fun _ => rfl⟩⟩, ?_⟩
  · apply Subtype.ext
    change E (R 0 • E.symm (C z)) = C z
    rw [show R 0 = 1 by simp [R], one_smul, E.apply_symm_apply]
  · apply disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hp : E (R 1 • E.symm (C w)) = C z := congrArg Subtype.val hw
    have hnp := congrArg (fun x => ‖E.symm x‖) hp
    change ‖E.symm (E (R 1 • E.symm (C w)))‖ = ‖E.symm (C z)‖ at hnp
    rw [E.symm_apply_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hRt 1), hnorm, hnorm, mul_one] at hnp
    have hR : R 1 = 1 - δ := by simp [R]
    rw [hR] at hnp
    linarith

/-- A marked simple curve has zero self-intersection when one of the
marks is the omitted point of a plane coordinate. -/
theorem loopInt_self_eq_zero_of_plane_complement
    {S : Type*} [TopologicalSpace S] [T2Space S] {A : Finset S} {e : S}
    (he : e ∈ A) {W : Set S} (hW : W = {e}ᶜ) (J : W ≃ₜ ℂ) (c : CurveRep A) :
    loopInt c.loop c.loop = 0 := by
  let M := (fun z : ℂ => (J.symm z : S)) ⁻¹' (A : Set S)
  have hM : M.Finite :=
    A.finite_toSet.preimage (Subtype.val_injective.comp J.symm.injective).injOn
  have hin (x : puncturedOpens A) : (x : S) ∈ W := by
    rw [hW]
    exact fun h => x.2 ((mem_singleton_iff.1 h).symm ▸ he)
  let u₀ : C(puncturedOpens A, ℂ) :=
    ⟨fun x => J ⟨x, hin x⟩, J.continuous.comp (continuous_subtype_val.subtype_mk hin)⟩
  have huM (x : puncturedOpens A) : u₀ x ∉ M := by
    change (J.symm (J ⟨(x : S), hin x⟩) : S) ∉ A
    rw [J.symm_apply_apply]
    exact x.2
  let u : C(puncturedOpens A, (Mᶜ : Set ℂ)) :=
    ⟨fun x => ⟨u₀ x, huM x⟩, u₀.continuous.subtype_mk _⟩
  let v : C((Mᶜ : Set ℂ), puncturedOpens A) :=
    ⟨fun z => ⟨(J.symm z : S), z.2⟩,
      ((continuous_subtype_val.comp J.symm.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hv : Injective v := fun _ _ h => Subtype.ext
    (J.symm.injective (Subtype.ext (congrArg (fun x : puncturedOpens A => (x : S)) h)))
  have hu : Injective u := fun _ _ h => Subtype.ext
    (congrArg (fun x : W => (x : S)) (J.injective (congrArg Subtype.val h)))
  have hvu : v.comp (u.comp c.loop) = c.loop := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (congrArg (fun x : W => (x : S)) (J.symm_apply_apply ⟨c.loop z, hin (c.loop z)⟩))
  obtain ⟨d, hd, hsep⟩ := exists_parallel_planar_loop hM (u.comp c.loop) (hu.comp c.simple)
  have hhom : (v.comp (u.comp c.loop)).Homotopic (v.comp d) :=
    (ContinuousMap.Homotopic.refl v).comp hd
  have hdisj : Disjoint (range (v.comp (u.comp c.loop))) (range (v.comp d)) := by
    apply disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 hsep (mem_range_self z) ⟨w, hv hw⟩
  rw [hvu] at hhom hdisj
  exact loopInt_eq_zero_iff_exists_disjoint.2
    ⟨c.loop, v.comp d, ContinuousMap.Homotopic.refl _, hhom.symm, hdisj⟩

end Thurston
