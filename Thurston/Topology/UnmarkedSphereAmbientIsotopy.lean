/-
The Schoenflies step adapts TauCeti.IsJordanCurve.exists_homeomorph_image_sphere_of_mem.
Copyright (c) 2026 The Tau Ceti contributors. Apache 2.0.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Analysis.Complex.Conformal.Jordan.Complement
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Complex.Determinant
public import TauCeti.Analysis.InnerProductSpace.Sphere.Stereographic
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Configuration
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Diffeomorph.Germ
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Logic.Equiv.Set
public import TauCeti.Topology.Homeomorph.Piecewise
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.Instances.AddCircle.Lift
public import Thurston.Teichmuller.QCCalculus
public import Thurston.Topology.JordanDisc
public import Thurston.Topology.OnePointIsotopy
public import Thurston.Topology.OrientedSphereMarkings
public import Thurston.Topology.SphereIsotopyFromLocalAgreement

@[expose] public section

/-! # Ambient isotopy of positive sphere homeomorphisms

Normalize the two ends by a diffeotopy. The holomorphic interior
Schoenflies map is localized by the positive-germ theorem of Palais,
then treated by Alexander isotopy. Interpolation of the circle lift
handles the round boundary map, and sphere homology excludes reflection.
-/

noncomputable section

section
open Set Function Metric Topology TauCeti CategoryTheory
open scoped InnerProductSpace ComplexConjugate
namespace Thurston

/-- Complex conjugation on the Riemann sphere is in the orientation-reversing
homotopy class. Under inverse stereographic projection it is a reflection
of the ordinary unit sphere. -/
private theorem not_homotopic_id_complexConjugationSphere :
    ¬ (Complex.conjCLE.toHomeomorph.onePointCongr : C(OnePoint ℂ, OnePoint ℂ)).Homotopic
      (ContinuousMap.id (OnePoint ℂ)) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  have hdim : Module.finrank ℝ E = 3 := by simp [E]
  let _ : Fact (Module.finrank ℝ E = 3) := ⟨hdim⟩
  let B := EuclideanSpace.basisFun (𝕜 := ℝ) (Fin 3)
  let v : E := B 2
  have hv : ‖v‖ = 1 := B.orthonormal.1 2
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero)
  let D := complexIsometryOrthogonalSpanSingleton hv0
  let w : E := (D Complex.I : E)
  have hw : w ≠ 0 := by
    intro h
    have hh : (D Complex.I : E) = (D 0 : E) := h.trans (by simp)
    exact Complex.I_ne_zero (D.injective (Subtype.ext hh))
  let R := (ℝ ∙ w)ᗮ.reflection
  let U := R.toLinearIsometry.unitSphereMap
  let K : OnePoint ℂ ≃ₜ sphere (0 : E) 1 :=
    D.toHomeomorph.onePointCongr.trans (onePointHyperplaneHomeoUnitSphere hv)
  let J : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr
  have hRv : R v = v :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (D Complex.I).2))
  have hR1 : R (D 1 : E) = (D 1 : E) := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.2
    change ⟪D Complex.I, D 1⟫_ℝ = 0
    rw [D.inner_map_map]
    simp [Complex.inner]
  have hRI : R (D Complex.I : E) = -(D Complex.I : E) :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg w
  have hDecomp (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hConj (z : ℂ) : R (D z : E) = (D (conj z) : E) := by
    nth_rw 1 [hDecomp z]
    rw [hDecomp (conj z)]
    simp only [map_add, map_smul, map_neg, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_neg,
      hR1, hRI, Complex.conj_re, Complex.conj_im, smul_neg, neg_smul]
  have hK (z : OnePoint ℂ) : U (K z) = K (J z) := by
    apply Subtype.ext
    simp only [U, LinearIsometry.coe_unitSphereMap_apply]
    induction z using OnePoint.rec with
    | infty =>
      change R (K OnePoint.infty : E) = (K (J OnePoint.infty) : E)
      simp [K, J, hRv]
    | coe z =>
      change R (K (z : OnePoint ℂ) : E) = (K (J (z : OnePoint ℂ)) : E)
      simp only [K, J, Homeomorph.trans_apply, Homeomorph.onePointCongr_apply, OnePoint.map_some,
        LinearIsometryEquiv.coe_toHomeomorph, ContinuousLinearEquiv.coe_toHomeomorph,
        Complex.conjCLE_apply, coe_onePointHyperplaneHomeoUnitSphere_coe]
      rw [map_smul, map_add, map_smul, map_smul, hConj, hRv]
      simp
  intro h
  have hMaps : (⟨U, R.toLinearIsometry.continuous_unitSphereMap⟩ :
      C(sphere (0 : E) 1, sphere (0 : E) 1)).Homotopic (ContinuousMap.id _) := by
    have hComp := ((ContinuousMap.Homotopic.refl (K : C(OnePoint ℂ, sphere (0 : E) 1))).comp h).comp
      (ContinuousMap.Homotopic.refl (K.symm : C(sphere (0 : E) 1, OnePoint ℂ)))
    convert hComp using 1
    · apply ContinuousMap.ext
      intro x
      change U x = K (J (K.symm x))
      simpa only [K.apply_symm_apply] using hK (K.symm x)
    · apply ContinuousMap.ext
      intro x
      change x = K (K.symm x)
      exact (K.apply_symm_apply x).symm
  let S := TopCat.of (sphere (0 : E) 1)
  let p : S ⟶ S := TopCat.ofHom ⟨U, R.toLinearIsometry.continuous_unitSphereMap⟩
  have hT : TopCat.Homotopy p (𝟙 S) := hMaps.some
  let A := ModuleCat.of ℤ ℤ
  have hH := reducedSingularHomologyFunctor_map_eq_of_homotopy A hT 2
  rw [show p = TopCat.ofHom ⟨R.toLinearIsometry.unitSphereMap,
      R.toLinearIsometry.continuous_unitSphereMap⟩ from rfl,
    reducedSingularHomologyFunctor_map_reflection_unitSphereMap A (n := 2) hdim hw,
    CategoryTheory.Functor.map_id] at hH
  let e := reducedSingularHomologySphereIso A B
  have hNeg : -𝟙 ((reducedSingularHomologyFunctor A 2).obj (TopCat.of (sphere (0 : E) 1))) =
      𝟙 ((reducedSingularHomologyFunctor A 2).obj (TopCat.of (sphere (0 : E) 1))) := hH
  have hN : -𝟙 A = 𝟙 A := by
    simpa only [Preadditive.comp_neg, Preadditive.neg_comp, Category.id_comp, Category.comp_id,
      Iso.inv_hom_id] using congrArg (fun g => e.inv ≫ g ≫ e.hom) hNeg
  have h₁ := congrArg (fun g => (g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (1 : ℤ)) hN
  norm_num [A] at h₁

end Thurston
end

section
/-! # Positive circle isotopy by interpolation of lifts -/

open Set Function Topology TauCeti unitInterval
namespace Thurston

/-- Interpolating an increasing lift to the identity on the real line
descends to an ambient circle isotopy. This gives a homeomorphism of the
closed annulus between the prescribed orientation-preserving boundary
map and the identity map on the other boundary. -/
private theorem exists_ambientIsotopy_of_increasing_addCircleLift
    {T : ℝ} [Fact (0 < T)] (φ : AddCircle T ≃ₜ AddCircle T)
    {F : ℝ → ℝ} (hF : Continuous F) (hMono : StrictMono F)
    (hPeriod : ∀ x, F (x + T) = F x + T)
    (hLift : ∀ x : ℝ, φ x = (F x : AddCircle T)) :
    ∃ H : AmbientIsotopy (AddCircle T), ∀ x, H.final x = φ x := by
  let v (t : I) (x : ℝ) := x + (t : ℝ) * (F x - x)
  have hvCont (t : I) : Continuous (v t) :=
    continuous_id.add (continuous_const.mul (hF.sub continuous_id))
  have hvStrict (t : I) : StrictMono (v t) := by
    intro x y hxy
    change x + (t : ℝ) * (F x - x) < y + (t : ℝ) * (F y - y)
    by_cases ht : (t : ℝ) = 0
    · simpa only [ht, zero_mul, add_zero] using hxy
    have h₁ := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 t.2.2)
    have h₂ := mul_lt_mul_of_pos_left (hMono hxy) (lt_of_le_of_ne t.2.1 (Ne.symm ht))
    linarith
  have hvPeriod (t : I) (x : ℝ) : v t (x + T) = v t x + T :=
    AddCircle.add_mul_sub_add_period hPeriod t x
  have hp : Function.Surjective ((↑) : ℝ → AddCircle T) := QuotientAddGroup.mk_surjective
  choose rep hRep using hp
  let W (p : I × AddCircle T) : AddCircle T := (v p.1 (rep p.2) : ℝ)
  have hW (t : I) (x : ℝ) : W (t, (x : AddCircle T)) = (v t x : AddCircle T) := by
    have he : (x : AddCircle T) = (rep (x : AddCircle T) : ℝ) := (hRep _).symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 he)
    have hr : rep (x : AddCircle T) = x + k * T := by
      rw [← zsmul_eq_mul, hk]
      ring
    simp only [W, hr, AddCircle.lift_add_int_mul (hvPeriod t), AddCircle.coe_add]
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have hCont : Continuous W := by
    have hq : IsOpenQuotientMap (Prod.map (id : I → I) ((↑) : ℝ → AddCircle T)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    rw [hq.isQuotientMap.continuous_iff]
    have hComp : W ∘ Prod.map (id : I → I) ((↑) : ℝ → AddCircle T) =
        fun p : I × ℝ => ((v p.1 p.2 : ℝ) : AddCircle T) :=
      funext fun p => hW p.1 p.2
    rw [hComp]
    exact continuous_quotient_mk'.comp (continuous_snd.add
      ((continuous_subtype_val.comp continuous_fst).mul ((hF.comp continuous_snd).sub continuous_snd)))
  have hBij (t : I) : Bijective (fun x : AddCircle T => W (t, x)) :=
    AddCircle.bijective_of_lift (hvStrict t) (hvCont t) (hvPeriod t) (hW t)
  let U (p : I × AddCircle T) : I × AddCircle T := (p.1, W p)
  have hU : Continuous U := continuous_fst.prodMk hCont
  have hUBij : Bijective U := by
    constructor
    · rintro ⟨t, x⟩ ⟨u, y⟩ he
      have htu : t = u := congrArg Prod.fst he
      subst u
      exact Prod.ext rfl ((hBij t).1 (congrArg Prod.snd he))
    · rintro ⟨t, x⟩
      obtain ⟨y, hy⟩ := (hBij t).2 x
      exact ⟨(t, y), Prod.ext rfl hy⟩
  let UHomeo : (I × AddCircle T) ≃ₜ (I × AddCircle T) :=
    hU.homeoOfEquivCompactToT2 (f := Equiv.ofBijective U hUBij)
  let H : AmbientIsotopy (AddCircle T) :=
    { toFun := W
      continuous_toFun := hCont
      isHomeomorph_total' := UHomeo.isHomeomorph
      map_zero_left' := by
        intro x
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (hW 0 u).trans (by simp [v]) }
  refine ⟨H, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [AmbientIsotopy.final_apply, show H.toContinuousMap (1, (u : AddCircle T)) = W (1, u) from rfl,
    hW, hLift]
  congr 1
  simp [v]

/-- A circle homeomorphism or its composition with inversion is its
identity component, by the two monotonicities of its lift. -/
private theorem exists_ambientIsotopy_circle_or_inv (φ : Circle ≃ₜ Circle) :
    (∃ H : AmbientIsotopy Circle, ∀ x, H.final x = φ x) ∨
      ∃ H : AmbientIsotopy Circle, ∀ x, H.final x = (φ x)⁻¹ := by
  let T := 2 * Real.pi
  have : Fact (0 < T) := ⟨by dsimp [T]; positivity⟩
  let A : AddCircle T ≃ₜ Circle := AddCircle.homeomorphCircle'
  let ψ : AddCircle T ≃ₜ AddCircle T := (A.trans φ).trans A.symm
  have hψ (x : Circle) : A (ψ (A.symm x)) = φ x := by
    simp [ψ]
  obtain ⟨F, hF, hLift⟩ := AddCircle.exists_continuous_lift ψ.continuous
  rcases AddCircle.strictMono_or_strictAnti_of_lift hF hLift with hp | hn
  · obtain ⟨H, hH⟩ := exists_ambientIsotopy_of_increasing_addCircleLift ψ hF hp.1 hp.2 hLift
    refine Or.inl ⟨conjAmbientIsotopy A H, fun z => ?_⟩
    rw [AmbientIsotopy.final_apply, conjAmbientIsotopy_apply, ← AmbientIsotopy.final_apply, hH, hψ]
  · let j : AddCircle T ≃ₜ AddCircle T :=
      { toFun := Neg.neg
        invFun := Neg.neg
        left_inv := neg_neg
        right_inv := neg_neg
        continuous_toFun := continuous_neg
        continuous_invFun := continuous_neg }
    have hFlip (x : ℝ) : (ψ.trans j) x = ((-F x : ℝ) : AddCircle T) := by
      change -ψ x = _
      rw [hLift, AddCircle.coe_neg]
    have hPer (x : ℝ) : -F (x + T) = -F x + T := by rw [hn.2 x]; ring
    obtain ⟨H, hH⟩ := exists_ambientIsotopy_of_increasing_addCircleLift (ψ.trans j)
      (continuous_neg.comp hF) (fun _ _ h => neg_lt_neg (hn.1 h)) hPer hFlip
    have hAinv (x : AddCircle T) : A (-x) = (A x)⁻¹ := by
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [← AddCircle.coe_neg]
      change AddCircle.homeomorphCircle' ((-y : ℝ) : AddCircle (2 * Real.pi)) =
        (AddCircle.homeomorphCircle' ((y : ℝ) : AddCircle (2 * Real.pi)))⁻¹
      rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.homeomorphCircle'_apply_mk, Circle.exp_neg]
    refine Or.inr ⟨conjAmbientIsotopy A H, fun z => ?_⟩
    rw [AmbientIsotopy.final_apply, conjAmbientIsotopy_apply, ← AmbientIsotopy.final_apply, hH]
    change A (-ψ (A.symm z)) = _
    rw [hAinv, hψ]

end Thurston
end

section
open Set Metric Filter Topology Bornology TauCeti unitInterval
namespace Thurston

/-- A homeomorphism preserving the unit disc has a compactly supported
local replacement when its boundary map is isotopic to the identity. -/
private theorem isIsotopicToIdRel_twoEnds_of_preserves_closedDisc_circle_isotopy
    (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0)
    (hD : BijOn f (closedBall 0 1) (closedBall 0 1))
    (Φ : AmbientIsotopy (sphere (0 : ℂ) 1))
    (hΦ : ∀ z : sphere (0 : ℂ) 1, (Φ.final z : ℂ) = f z) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      f.onePointCongr := by
  classical
  let t (z : ℂ) : I := projIcc 0 1 zero_le_one (2 - ‖z‖)
  have ht : Continuous t := continuous_projIcc.comp (continuous_const.sub continuous_norm)
  have htC (z : ℂ) (hz : ‖z‖ = 1) : t z = 1 := by
    apply Subtype.ext
    norm_num [t, hz]
  have htO (z : ℂ) (hz : 2 ≤ ‖z‖) : t z = 0 := by
    apply Subtype.ext
    simp [t, sub_nonpos.2 hz]
  let G (z : ℂ) : ℂ := (Φ.homeomorph (t z)).sphereCone z
  let J (z : ℂ) : ℂ := (Φ.homeomorph (t z)).symm.sphereCone z
  have hGn (z : ℂ) : ‖G z‖ = ‖z‖ := Homeomorph.norm_sphereCone_apply _ _
  have hJn (z : ℂ) : ‖J z‖ = ‖z‖ := Homeomorph.norm_sphereCone_apply _ _
  have hJG (z : ℂ) : J (G z) = z := by
    have hT : t (G z) = t z := by simp [t, hGn]
    change (Φ.homeomorph (t (G z))).symm.sphereCone (G z) = z
    rw [hT, ← Homeomorph.sphereCone_symm]
    exact (Φ.homeomorph (t z)).sphereCone.symm_apply_apply z
  have hGJ (z : ℂ) : G (J z) = z := by
    have hT : t (J z) = t z := by simp [t, hJn]
    change (Φ.homeomorph (t (J z))).sphereCone (J z) = z
    rw [hT]
    simpa only [J, Homeomorph.sphereCone_symm] using
      (Φ.homeomorph (t z)).sphereCone.apply_symm_apply z
  have hGB : BijOn G (closedBall (0 : ℂ) 1)ᶜ (closedBall 0 1)ᶜ := by
    have hM : ∀ z : ℂ, G z ∉ closedBall (0 : ℂ) 1 ↔ z ∉ closedBall (0 : ℂ) 1 :=
      fun z => by rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hGn]
    refine ⟨fun z hz => (hM z).2 hz, (Function.LeftInverse.injective hJG).injOn, ?_⟩
    intro z hz
    exact ⟨J z, by simpa only [mem_compl_iff, mem_closedBall_zero_iff, hJn] using hz, hGJ z⟩
  let D := (ball (0 : ℂ) 1)ᶜ
  have hNZ (z : D) : (z : ℂ) ≠ 0 :=
    fun e => z.2 (e ▸ mem_ball_self zero_lt_one)
  let U (z : D) : sphere (0 : ℂ) 1 :=
    (homeomorphUnitSphereProd ℂ ⟨z, mem_compl_singleton_iff.2 (hNZ z)⟩).1
  have hU : Continuous U := continuous_fst.comp ((homeomorphUnitSphereProd ℂ).continuous.comp
    (continuous_subtype_val.subtype_mk _))
  have hG : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hC : Continuous (fun z : D =>
        ‖(z : ℂ)‖ • (Φ.toContinuousMap (t z, U z) : ℂ)) :=
      (continuous_norm.comp continuous_subtype_val).smul (continuous_subtype_val.comp
        (Φ.toContinuousMap.continuous.comp ((ht.comp continuous_subtype_val).prodMk hU)))
    apply hC.congr
    intro z
    change ‖(z : ℂ)‖ • (Φ.toContinuousMap (t z, U z) : ℂ) =
      (Φ.homeomorph (t z)).sphereCone (z : ℂ)
    rw [Homeomorph.coe_sphereCone, TauCeti.sphereCone_of_ne_zero (hNZ z), Function.comp_apply,
      AmbientIsotopy.homeomorph_apply]
  have hGC (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : G z = f z := by
    let u : sphere (0 : ℂ) 1 := ⟨z, hz⟩
    calc
      G z = (Φ.homeomorph 1).sphereCone (u : ℂ) := by
        change (Φ.homeomorph (t z)).sphereCone z = _
        rw [htC z (mem_sphere_zero_iff_norm.1 hz)]
      _ = ((Φ.homeomorph 1) u : ℂ) := Homeomorph.sphereCone_apply_coe (Φ.homeomorph 1) u
      _ = f z := by
        simpa only [AmbientIsotopy.homeomorph_apply, ← AmbientIsotopy.final_apply] using hΦ u
  have hGO (z : ℂ) (hz : 2 ≤ ‖z‖) : G z = z := by
    have hz0 : Φ.homeomorph 0 = Homeomorph.refl _ := by
      apply Homeomorph.ext
      intro w
      rw [AmbientIsotopy.homeomorph_apply, Φ.map_zero_left]
      rfl
    simp [G, htO z hz, hz0]
  have hT : Tendsto G (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_id.congr'
    have hB : (closedBall (0 : ℂ) 2)ᶜ ∈ cobounded ℂ :=
      (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.2 ⟨2, trivial, Subset.rfl⟩
    filter_upwards [hB] with z hz
    exact (hGO z (le_of_lt (not_le.mp fun h => hz (mem_closedBall_zero_iff.2 h)))).symm
  obtain ⟨k, hkD, hkG⟩ := exists_homeomorph_of_bijOn_closedBall_compl
    f.continuous.continuousOn hD hG hGB (fun z hz => (hGC z hz).symm) hT
  refine isIsotopicToIdRel_twoEnds_of_compact_agreement f k h0 (r := 1) (R := 2)
    zero_lt_one (by norm_num)
    (fun z hz => (hkD (mem_closedBall_zero_iff.2 hz.le)).symm) ?_
  intro z hz
  exact (hkG (fun h => by linarith [mem_closedBall_zero_iff.1 h])).trans (hGO z hz)

end Thurston
end

section
open Set Metric Function Topology TauCeti
namespace Thurston

local notation "Sphere" => OnePoint ℂ
local notation "Ends" => ({OnePoint.infty, ((0 : ℂ) : Sphere)} : Set Sphere)

/-- A positive sphere homeomorphism that preserves the round closed
disc reduces to the orientation-preserving class of its circle map. -/
private theorem isIsotopicToId_of_positive_roundDisc_case
    (hRound : ∀ f : ℂ ≃ₜ ℂ, f 0 = 0 → BijOn f (closedBall 0 1) (closedBall 0 1) →
      ∀ H : AmbientIsotopy (sphere (0 : ℂ) 1),
        (∀ z : sphere (0 : ℂ) 1, (H.final z : ℂ) = f z) →
        IsotopicToIdRel Ends f.onePointCongr)
    (hCircle : ∀ φ : Circle ≃ₜ Circle,
      (∃ H : AmbientIsotopy Circle, ∀ z, H.final z = φ z) ∨
        ∃ H : AmbientIsotopy Circle, ∀ z, H.final z = (φ z)⁻¹)
    (hReflection : ¬ PositiveSphereHomeomorph Complex.conjCLE.toHomeomorph.onePointCongr)
    (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (hD : BijOn f (closedBall 0 1) (closedBall 0 1))
    (hPos : PositiveSphereHomeomorph f.onePointCongr) :
    IsotopicToIdRel (∅ : Set Sphere) f.onePointCongr := by
  have hS : f '' sphere (0 : ℂ) 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, f.image_frontier, hD.image_eq]
  have hMem (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ f z ∈ sphere (0 : ℂ) 1 := by
    constructor
    · intro hz
      exact hS ▸ mem_image_of_mem f hz
    · intro hz
      obtain ⟨w, hw, he⟩ := hS.symm ▸ hz
      exact f.injective he ▸ hw
  let θ : Circle ≃ₜ Circle := f.subtype hMem
  have hθ (z : Circle) : (θ z : ℂ) = f z := rfl
  rcases hCircle θ with ⟨H, hH⟩ | ⟨H, hH⟩
  · have hh (z : sphere (0 : ℂ) 1) : (H.final z : ℂ) = f z :=
      (congrArg (fun z : Circle => (z : ℂ)) (hH z)).trans (hθ z)
    obtain ⟨Ψ, -, hΨ⟩ := hRound f h0 hD H hh
    exact ⟨Ψ, by simp, hΨ⟩
  · let j := Complex.conjCLE.toHomeomorph
    let g := f.trans j
    have hJ (z : ℂ) : ‖j z‖ = ‖z‖ := by simp [j]
    have hjD : BijOn j (closedBall 0 1) (closedBall 0 1) := by
      have hM (z : ℂ) : j z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1 := by
        simp only [mem_closedBall_zero_iff, hJ]
      refine ⟨fun z hz => (hM z).2 hz, j.injective.injOn, ?_⟩
      intro z hz
      exact ⟨j.symm z, (hM _).1 ((j.apply_symm_apply z).symm ▸ hz), j.apply_symm_apply z⟩
    have hg0 : g 0 = 0 := by
      change j (f 0) = 0
      simp [h0, j]
    have hDG : BijOn g (closedBall 0 1) (closedBall 0 1) := hjD.comp hD
    have hh (z : sphere (0 : ℂ) 1) : (H.final z : ℂ) = g z := by
      let w : Circle := z
      have he := congrArg (fun z : Circle => (z : ℂ)) (hH w)
      rw [Circle.coe_inv_eq_conj, hθ w] at he
      change (H.final w : ℂ) = g (w : ℂ)
      simpa only [g, Homeomorph.trans_apply, j, ContinuousLinearEquiv.coe_toHomeomorph,
        Complex.conjCLE_apply] using he
    have hG := positiveSphereHomeomorph_of_isotopicToIdRel (hRound g hg0 hDG H hh)
    have hCancel : f.onePointCongr.symm.trans g.onePointCongr = j.onePointCongr := by
      apply Homeomorph.ext
      intro z
      induction z using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change ((j (f (f.symm z)) : ℂ) : Sphere) = (j z : Sphere)
        rw [f.apply_symm_apply]
    exact (hReflection (hCancel ▸ hPos.symm.trans hG)).elim

end Thurston
end

section
open Function Metric Set Filter Topology TauCeti
open scoped Manifold ContDiff
namespace Thurston

variable {C : Set ℂ} {p : ℂ}

/-- The planar Schoenflies homeomorphism can be chosen holomorphic on
the open unit disc, with the centre at a prescribed interior point. -/
private theorem exists_schoenflies_with_holomorphic_interior (hC : IsJordanCurve C)
    (hp : p ∈ filledHull C \ C) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = p ∧ e '' sphere 0 1 = C ∧ e '' ball 0 1 = filledHull C \ C ∧
      e '' closedBall 0 1 = filledHull C ∧ DifferentiableOn ℂ e (ball 0 1) := by
  obtain ⟨g, hgc, hgd, hgb, hgs, hg0, e₁, he₁⟩ := hC.exists_homeomorph_closedBall_filledHull hp
  obtain ⟨h, hhc, -, hhb, hhs, hht, -⟩ := hC.exists_homeomorph_compl_ball_compl_filledHull_sdiff
  have hg : BijOn g (closedBall 0 1) (filledHull C) := Equiv.bijOn_of_coe_eq e₁.toEquiv he₁
  have hsph : sphere (0 : ℂ) 1 ⊆ (ball 0 1)ᶜ := fun z hz => by
    simp [mem_sphere_zero_iff_norm.1 hz]
  /- The circle homeomorphism `σ = h⁻¹ ∘ g` comparing the two parametrizations of `C`. -/
  let Φg : sphere (0 : ℂ) 1 ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := hgs.equiv g)
    ((hgc.mono sphere_subset_closedBall).mapsToRestrict hgs.mapsTo)
  let Φh : sphere (0 : ℂ) 1 ≃ₜ C := Continuous.homeoOfEquivCompactToT2 (f := hhs.equiv h)
    ((hhc.mono hsph).mapsToRestrict hhs.mapsTo)
  let σ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := Φg.trans Φh.symm
  have hσ (u : sphere (0 : ℂ) 1) : h (σ u) = g u := by
    have : Φh (σ u) = Φg u := Φh.apply_symm_apply (Φg u)
    exact congrArg Subtype.val this
  /- Its cone `R` is a norm-preserving homeomorphism of `ℂ`, which on the circle is `σ`. -/
  let R : ℂ ≃ₜ ℂ := σ.sphereCone
  have hagree : EqOn g (h ∘ R) (sphere 0 1) := fun z hz => by
    have : R z = σ ⟨z, hz⟩ := σ.sphereCone_apply_coe ⟨z, hz⟩
    rw [comp_apply, this, hσ]
  /- Gluing `g` on the closed disc with `h ∘ R` on the closed exterior. -/
  have hRc : MapsTo R (ball 0 1)ᶜ (ball 0 1)ᶜ := fun z hz => by simpa [R] using hz
  obtain ⟨e, heg, -⟩ := exists_homeomorph_of_bijOn_closedBall_compl hgc hg
    (hhc.comp R.continuous.continuousOn hRc)
    (hhb.comp ((σ.bijOn_sphereCone_closedBall 1).compl R.bijective)) hagree
    (hht.comp σ.tendsto_sphereCone_cobounded)
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heg (mem_closedBall_self zero_le_one), hg0]
  · rw [(heg.mono sphere_subset_closedBall).image_eq, hgs.image_eq]
  · rw [(heg.mono ball_subset_closedBall).image_eq, hgb.image_eq]
  · rw [heg.image_eq, hg.image_eq]
  · exact hgd.congr (heg.mono ball_subset_closedBall)

/-- A plane homeomorphism holomorphic near its fixed origin can be
localized there by a compactly supported diffeomorphism, so its sphere
extension is isotopic to the identity relative to both ends. -/
private theorem isIsotopicToIdRel_twoEnds_of_holomorphic_near_zero
    (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (hd : DifferentiableOn ℂ f (ball 0 1)) :
    IsotopicToIdRel ({OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))
      f.onePointCongr := by
  have hB : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  have hC : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ 1 (f : ℂ → ℂ) z := by
    filter_upwards [hB] with z hz
    have hA : ContDiffAt ℂ 1 (f : ℂ → ℂ) z :=
      (hd.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt
    exact hA.restrict_scalars ℝ
  have hD : deriv (f : ℂ → ℂ) 0 ≠ 0 :=
    deriv_ne_zero_of_injOn hd isOpen_ball f.injective.injOn (mem_ball_self zero_lt_one)
  have hDiff : DifferentiableAt ℂ (f : ℂ → ℂ) 0 := hd.differentiableAt hB
  have hDet : 0 < (fderiv ℝ (f : ℂ → ℂ) 0).det := by
    have he := hDiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [he.fderiv, ← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ContinuousLinearMap.det_restrictScalars_smulRight_one]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.2 hD)
  obtain ⟨k, S, -, hSk, hk, hlocal⟩ :=
    exists_diffeomorph_eventuallyEq_of_det_fderiv_pos (n := 1) le_rfl hC h0 hDet hB
  obtain ⟨r, hr, hrEq⟩ := Metric.eventually_nhds_iff_ball.1 hlocal
  refine isIsotopicToIdRel_twoEnds_of_compact_agreement f k.toHomeomorph h0
    (r := r) (R := 1) hr zero_le_one ?_ ?_
  · intro z hz
    rw [Diffeomorph.coe_toHomeomorph]
    exact (hrEq z (mem_ball_zero_iff.2 hz)).symm
  · intro z hz
    rw [Diffeomorph.coe_toHomeomorph]
    exact hk (fun hm => hz.not_gt (mem_ball_zero_iff.1 (hSk hm)))

/-- The positive unmarked plane isotopy theorem reduces to the case
preserving the unit disc. A holomorphic-interior Schoenflies map
normalizes its image disc and is itself isotopic to the identity. -/
private theorem isIsotopicToId_of_positivePlaneHomeomorph_of_roundDisc_case
    (hDisc : ∀ g : ℂ ≃ₜ ℂ, g 0 = 0 → BijOn g (closedBall 0 1) (closedBall 0 1) →
      PositiveSphereHomeomorph g.onePointCongr →
      IsotopicToIdRel (∅ : Set (OnePoint ℂ)) g.onePointCongr)
    (f : ℂ ≃ₜ ℂ) (h0 : f 0 = 0) (hP : PositiveSphereHomeomorph f.onePointCongr) :
    IsotopicToIdRel (∅ : Set (OnePoint ℂ)) f.onePointCongr := by
  let C := f '' sphere (0 : ℂ) 1
  have hC : IsJordanCurve C := (isJordanCurve_sphere 0 one_pos).image_homeomorph f
  have hHull : f '' closedBall (0 : ℂ) 1 = filledHull C := by
    simpa only [C, filledHull_sphere _ zero_le_one] using image_filledHull f (sphere (0 : ℂ) 1)
  have hInside : (0 : ℂ) ∈ filledHull C \ C := by
    have hz : f 0 ∈ f '' closedBall (0 : ℂ) 1 := mem_image_of_mem f (mem_closedBall_self zero_le_one)
    rw [hHull, h0] at hz
    refine ⟨hz, ?_⟩
    rintro ⟨z, hz, he⟩
    have h := f.injective (he.trans h0.symm)
    subst z
    simp only [mem_sphere_zero_iff_norm, norm_zero, zero_ne_one] at hz
  obtain ⟨e, he0, -, -, heD, heDiff⟩ := exists_schoenflies_with_holomorphic_interior hC hInside
  obtain ⟨Φ, -, hΦ⟩ := isIsotopicToIdRel_twoEnds_of_holomorphic_near_zero e he0 heDiff
  have he : IsotopicToIdRel (∅ : Set (OnePoint ℂ)) e.onePointCongr := ⟨Φ, by simp, hΦ⟩
  let g := f.trans e.symm
  have hg0 : g 0 = 0 := by
    change e.symm (f 0) = 0
    exact (congrArg e.symm (h0.trans he0.symm)).trans (e.symm_apply_apply 0)
  have hgD : BijOn g (closedBall 0 1) (closedBall 0 1) := by
    have heq : g '' closedBall 0 1 = closedBall 0 1 := by
      change (e.symm ∘ f) '' closedBall 0 1 = _
      rw [image_comp, hHull, ← heD,
        ← image_comp, Homeomorph.symm_comp_self, image_id]
    exact ⟨fun z hz => heq ▸ mem_image_of_mem _ hz, g.injective.injOn,
      fun _ hz => heq.symm ▸ hz⟩
  have hgS : g.onePointCongr = f.onePointCongr.trans e.onePointCongr.symm := by
    apply Homeomorph.ext
    intro z
    induction z using OnePoint.rec <;> rfl
  have hgP : PositiveSphereHomeomorph g.onePointCongr := hgS.symm ▸
    hP.trans (positiveSphereHomeomorph_of_isotopicToIdRel he).symm
  have hgI := hDisc g hg0 hgD hgP
  rw [hgS] at hgI
  exact (hgI.trans he).congr (fun z => e.onePointCongr.apply_symm_apply (f.onePointCongr z))

end Thurston
end

section
open Set Function Metric Topology TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold
namespace Thurston

local notation "Sphere" => OnePoint ℂ

local instance sphereNormalisationChartedSpace : ChartedSpace ℂ Sphere :=
  OnePoint.instChartedSpace

/-- Moving the images of zero and infinity back by an ambient diffeotopy
reduces unmarked sphere isotopy to plane homeomorphisms fixing zero. -/
private theorem isIsotopicToId_of_positiveSphereHomeomorph_of_plane_case
    (hPlane : ∀ f : ℂ ≃ₜ ℂ, f 0 = 0 → PositiveSphereHomeomorph f.onePointCongr →
      IsotopicToIdRel (∅ : Set Sphere) f.onePointCongr)
    (α : Sphere ≃ₜ Sphere) (hα : PositiveSphereHomeomorph α) :
    IsotopicToIdRel (∅ : Set Sphere) α := by
  classical
  let zero : Sphere := ((0 : ℂ) : Sphere)
  let marks : Finset Sphere := {OnePoint.infty, zero}
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  obtain ⟨D, -, -, -, -, hD⟩ :=
    exists_diffeotopy_final_eqOn_of_isPreconnected (E := ℂ) (m := 1) (n := ω)
      hdim le_rfl (by simp) (U := Set.univ) isOpen_univ isPreconnected_univ marks
      (f := α) (g := id) α.injective.injOn Function.injective_id.injOn
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  let η := D.final.toHomeomorph
  have hη : IsotopicToIdRel (∅ : Set Sphere) η := by
    refine ⟨D.toAmbientIsotopy, by simp, fun z => ?_⟩
    rw [Diffeotopy.toAmbientIsotopy_final_apply]
    exact (congrFun (Diffeomorph.coe_toHomeomorph D.final) z).symm
  let β := α.trans η
  have hβfix (z : Sphere) (hz : z ∈ marks) : β z = z := by
    change η (α z) = z
    simpa only [η, Diffeomorph.coe_toHomeomorph, comp_apply, id_eq] using hD hz
  have hβpos : PositiveSphereHomeomorph β :=
    hα.trans (positiveSphereHomeomorph_of_isotopicToIdRel hη)
  obtain ⟨f, hf⟩ := exists_planeHomeomorph_of_fixes_infty β (hβfix _ (by simp [marks]))
  have hf0 : f 0 = 0 := by
    apply OnePoint.coe_injective
    change f.onePointCongr zero = zero
    rw [hf]
    exact hβfix _ (by simp [marks])
  have hβ : IsotopicToIdRel (∅ : Set Sphere) β :=
    hf ▸ hPlane f hf0 (hf.symm ▸ hβpos)
  exact (hβ.trans hη.symm).congr (fun z => η.symm_apply_apply (α z))

end Thurston
end

namespace Thurston

/-- An orientation-preserving homeomorphism of the sphere is ambient
isotopic to the identity. Positivity is the degree-one homotopy class. -/
theorem isIsotopicToId_of_positiveSphereHomeomorph
    (α : OnePoint ℂ ≃ₜ OnePoint ℂ) (hα : PositiveSphereHomeomorph α) :
    IsotopicToIdRel (∅ : Set (OnePoint ℂ)) α :=
  isIsotopicToId_of_positiveSphereHomeomorph_of_plane_case
    (isIsotopicToId_of_positivePlaneHomeomorph_of_roundDisc_case
      (isIsotopicToId_of_positive_roundDisc_case
        isIsotopicToIdRel_twoEnds_of_preserves_closedDisc_circle_isotopy
        exists_ambientIsotopy_circle_or_inv
        not_homotopic_id_complexConjugationSphere))
    α hα

end Thurston
