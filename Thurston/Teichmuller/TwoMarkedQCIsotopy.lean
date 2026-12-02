module

public import Thurston.Teichmuller.NormalizedQCIsotopy

@[expose] public section

/-! # Relative isotopy of quasiconformal maps fixing two sphere marks -/

open Set Function Topology Complex LiZhongQC TauCeti unitInterval

noncomputable section
namespace Thurston

/-- Nonzero complex multiplication is isotopic to the identity
on the sphere relative to zero and infinity. -/
theorem isIsotopicToIdRel_onePointCongr_mulLeft
    {a : ℂ} (ha : a ≠ 0) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      (Homeomorph.mulLeft₀ a ha).onePointCongr := by
  let b (t : I) : ℂ := Complex.exp ((t : ℝ) * Complex.log a)
  have hb₀ : b 0 = 1 := by simp [b]
  have hb₁ : b 1 = a := by simp [b, Complex.exp_log ha]
  have hbn (t : I) : b t ≠ 0 := Complex.exp_ne_zero _
  have hbc : Continuous b := by dsimp [b]; fun_prop
  let Φ : C(I × ℂ, ℂ) :=
    ⟨fun p => b p.1 * p.2, (hbc.comp continuous_fst).mul continuous_snd⟩
  have hP (K : Set ℂ) (hK : IsCompact K) : ∃ L : Set ℂ, IsCompact L ∧
      ∀ t : I, ∀ x : ℂ, Φ (t, x) ∈ K → x ∈ L := by
    let g (p : I × ℂ) := (b p.1)⁻¹ * p.2
    have hcont : Continuous g :=
      ((hbc.comp continuous_fst).inv₀ (fun p => hbn p.1)).mul continuous_snd
    refine ⟨g '' ((univ : Set I) ×ˢ K), (isCompact_univ.prod hK).image hcont, ?_⟩
    intro t x hx
    refine ⟨(t, Φ (t, x)), ⟨mem_univ _, hx⟩, ?_⟩
    change (b t)⁻¹ * (b t * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ (hbn t), one_mul]
  obtain ⟨Ψ, hinfty, hcoe⟩ := exists_ambientIsotopy_onePoint_of_uniformly_proper Φ
    (fun z => by change b 0 * z = z; rw [hb₀, one_mul])
    (fun t => (Homeomorph.mulLeft₀ (b t) (hbn t)).bijective) hP
  refine ⟨Ψ, ?_, ?_⟩
  · intro t x hx
    rcases mem_insert_iff.1 hx with rfl | hx
    · exact hinfty t
    obtain rfl := mem_singleton_iff.1 hx
    rw [hcoe]
    change ((b t * 0 : ℂ) : OnePoint ℂ) = _
    rw [mul_zero]
  · intro x
    induction x using OnePoint.rec with
    | infty => rw [Ψ.final_apply, hinfty]; rfl
    | coe z =>
      rw [Ψ.final_apply, hcoe]
      change ((b 1 * z : ℂ) : OnePoint ℂ) = ((a * z : ℂ) : OnePoint ℂ)
      rw [hb₁]

/-- A quasiconformal plane homeomorphism fixing zero is isotopic
to the identity on the sphere relative to zero and infinity. -/
theorem isIsotopicToIdRel_onePointCongr_of_planeQC
    (f : ℂ ≃ₜ ℂ) {K : ℝ} (hf : IsKQC f univ K) (hf₀ : f 0 = 0) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      f.onePointCongr := by
  let a := f 1
  have ha : a ≠ 0 := fun h => one_ne_zero (f.injective (h.trans hf₀.symm))
  let s := Homeomorph.mulLeft₀ a ha
  let g := f.trans s.symm
  have hmul : IsKQC (fun w : ℂ => a⁻¹ * w) univ 1 :=
    isKQC_one_of_conformal isOpen_univ ⟨(differentiable_id.const_mul a⁻¹).differentiableOn,
      fun _ _ _ _ h => mul_left_cancel₀ (inv_ne_zero ha) h, rfl⟩
  have hgqc : IsKQC g univ K := by
    have h := thm7_1_comp hf hmul (subset_univ _)
    rwa [mul_one] at h
  have hgs : g '' univ = univ := Set.image_univ_of_surjective g.surjective
  have hg₀ : g 0 = 0 := by change a⁻¹ * f 0 = 0; rw [hf₀, mul_zero]
  have hg₁ : g 1 = 1 := inv_mul_cancel₀ ha
  obtain ⟨Ψ, hfix, hfinal⟩ := isIsotopicToIdRel_onePointCongr_of_normalizedQC
    g ⟨hgqc, hgs, hg₀, hg₁⟩
  have hg : IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      g.onePointCongr := by
    refine ⟨Ψ, fun t x hx => hfix t x ?_, hfinal⟩
    rcases mem_insert_iff.1 hx with h | h
    · exact mem_insert_iff.2 (Or.inl h)
    · exact mem_insert_iff.2 (Or.inr (mem_insert_iff.2 (Or.inl (mem_singleton_iff.1 h))))
  refine (hg.trans (isIsotopicToIdRel_onePointCongr_mulLeft ha)).congr (fun x => ?_)
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change ((s (g z) : ℂ) : OnePoint ℂ) = (f z : OnePoint ℂ)
    exact congrArg (fun z : ℂ => (z : OnePoint ℂ)) (s.apply_symm_apply (f z))

end Thurston
