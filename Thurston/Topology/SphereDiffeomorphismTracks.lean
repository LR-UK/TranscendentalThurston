module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Diffeomorphism.LocalSection
public import TauCeti.Geometry.Diffeomorphism.Evaluation
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Connected
public import TauCeti.Geometry.Manifold.Orientation.Sign
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Algebra.GroupAction.OrbitTrivialization
public import TauCeti.Topology.Homotopy.Isotopy.Basic

@[expose] public section

/-! # Lifting finite point tracks to real diffeomorphisms of the sphere -/

open Set Function Topology Filter TauCeti unitInterval CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney
noncomputable section
namespace Thurston

local instance sphereDiffeomorphismTracksChartedSpace : ChartedSpace ℂ (OnePoint ℂ) :=
  OnePoint.instChartedSpace

local notation "Sphere" => OnePoint ℂ
local notation "SphereDiff" => Sphere ≃ₘ^1⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Sphere

/-- Positive orientation of a real diffeomorphism is read using the
canonical complex orientation of the sphere. -/
def positiveSphereDiffeomorphs : Subgroup SphereDiff :=
  Diffeomorph.orientationPreservingSubgroup one_ne_zero
    (.mk (complexOrientationLift ℂ Sphere))

private abbrev PositiveRelativeSphereDiff (A : Set Sphere) : Subgroup SphereDiff :=
  positiveSphereDiffeomorphs ⊓ Diffeomorph.fixingSubgroup A

private theorem maintainsMarks {A : Set Sphere} (f : PositiveRelativeSphereDiff A)
    {x : Sphere} (hx : x ∈ A) : (f : SphereDiff) x = x :=
  Diffeomorph.apply_eq_of_mem_fixingSubgroup f.2.2 hx

private theorem positive_of_eventuallyEqId (f : SphereDiff) {p : Sphere}
    (hp : (f : Sphere → Sphere) =ᶠ[𝓝 p] id) : f ∈ positiveSphereDiffeomorphs := by
  let o : Manifold.Orientation (𝓘(ℝ, ℂ)) Sphere (Fin (Module.finrank ℝ ℂ)) :=
    .mk (complexOrientationLift ℂ Sphere)
  have hSign : IsLocallyConstant (Manifold.Orientation.orientationSign o o f) := by
    intro s
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact (Manifold.Orientation.eventually_orientationSign_eq (o := o) (o' := o)
      f.contMDiff.contMDiffAt (f.isInvertible_mfderiv (x := x) one_ne_zero)).mono
        fun _ he => he.symm ▸ hx
  have hP : Manifold.Orientation.IsOrientationPreservingAt o o f p := by
    apply Manifold.Orientation.isOrientationPreservingAt_of_apply_eq_of_mfderiv_eq_id o
      hp.self_of_nhds
    rw [hp.mfderiv_eq, mfderiv_id]
    exact ContinuousLinearMap.ext fun _ => rfl
  change f ∈ Diffeomorph.orientationPreservingSubgroup one_ne_zero o
  apply Diffeomorph.mem_orientationPreservingSubgroup_iff.2
  intro x
  exact Manifold.Orientation.orientationSign_eq_one_iff.1
    ((hSign.apply_eq_of_preconnectedSpace x p).trans
      (Manifold.Orientation.orientationSign_of_isOrientationPreservingAt hP))

private def relativeDiffeomorphApply {A : Set Sphere}
    (f : PositiveRelativeSphereDiff A) (x : ↥Aᶜ) : ↥Aᶜ :=
  ⟨(f : SphereDiff) x, by
    intro h
    have he := maintainsMarks f h
    exact x.2 ((f : SphereDiff).injective he ▸ h)⟩

private instance relativeDiffMulActionComplement (A : Set Sphere) :
    MulAction (PositiveRelativeSphereDiff A) ↥Aᶜ where
  smul := relativeDiffeomorphApply
  one_smul x := Subtype.ext (Diffeomorph.one_apply (x : Sphere))
  mul_smul f g x := Subtype.ext (Diffeomorph.mul_apply (f : SphereDiff) (g : SphereDiff)
    (x : Sphere))

private instance relativeDiffContinuousSMulComplement (A : Set Sphere) :
    ContinuousSMul (PositiveRelativeSphereDiff A) ↥Aᶜ := by
  constructor
  let R := PositiveRelativeSphereDiff A
  have h : Continuous (fun p : R × ↥Aᶜ => (p.1 : SphereDiff) (p.2 : Sphere)) :=
    ContinuousEval.continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  change Continuous (fun p : R × ↥Aᶜ => relativeDiffeomorphApply p.1 p.2)
  exact h.subtype_mk _

/-- Evaluation at one unmarked point on the group of real C¹
diffeomorphisms fixing a finite marked set is a Serre fibration over
the complement of the marks. The local sections have controlled support. -/
private theorem relativeDiffeomorphEvaluation_mem_serreFibrations
    {A : Set Sphere} (hA : A.Finite) (x : ↥Aᶜ) :
    let R := PositiveRelativeSphereDiff A
    TauCeti.TopCat.serreFibrations
      (_root_.TopCat.ofHom ⟨fun f : R => f • x, continuous_id.smul continuous_const⟩ :
        _root_.TopCat.of R ⟶ _root_.TopCat.of ↥Aᶜ) := by
  classical
  intro R
  apply orbitMap_mem_serreFibrations x
  intro y
  have hOpen : IsOpen Aᶜ := hA.isClosed.isOpen_compl
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hConn : IsPreconnected Aᶜ :=
    (isConnected_compl_of_finite_of_one_lt_rank hdim hA).isPreconnected
  obtain ⟨D, K, _, hK, hDFix, hD⟩ :=
    exists_diffeotopy_final_apply_eq_of_isPreconnected («I» := 𝓘(ℝ, ℂ)) (m := 1) (n := ω)
      le_rfl (by simp) hOpen hConn x.2 y.2
  let g : R := ⟨D.final, ⟨Diffeomorph.mem_orientationPreservingSubgroup_iff.2
    (fun z => D.isOrientationPreservingAt_final le_rfl (.mk (complexOrientationLift ℂ Sphere)) z),
    Diffeomorph.mem_fixingSubgroup_of_forall
      (fun z hz => (D.final_apply z).trans (hDFix 1 (fun hzK => hK hzK hz)))⟩⟩
  obtain ⟨w, hwy⟩ := exists_ne (y : Sphere)
  let S := Aᶜ ∩ {w}ᶜ
  have hS : IsOpen S := hOpen.inter isOpen_compl_singleton
  have hyS : (y : Sphere) ∈ S := ⟨y.2, hwy.symm⟩
  obtain ⟨V, hyV, hV, L, s, hLcompact, hL, hs, _, hsY, hsFix⟩ :=
    exists_continuousOn_diffeomorph_apply_eq («I» := 𝓘(ℝ, ℂ)) (m := 1) le_rfl hS hyS
  have hwL : w ∉ L := fun h => (hL h).2 rfl
  have hAway : ∀ᶠ p in 𝓝 w, p ∉ L := hLcompact.isClosed.isOpen_compl.mem_nhds hwL
  let r (z : Sphere) : R := ⟨s z, ⟨positive_of_eventuallyEqId (s z)
    (hAway.mono (fun _ hz => hsFix z hz)),
    Diffeomorph.mem_fixingSubgroup_of_forall
      (fun z hz => hsFix _ (fun hzL => (hL hzL).1 hz))⟩⟩
  let U : Set ↥Aᶜ := Subtype.val ⁻¹' V
  have hyU : y ∈ U := (mem_of_mem_nhds hyV : (y : Sphere) ∈ V)
  have hsCont : ContinuousOn (fun z : ↥Aᶜ => s z) U :=
    hs.comp continuous_subtype_val.continuousOn (fun _ hz => hz)
  have hrCont : ContinuousOn (fun z : ↥Aᶜ => r z) U := by
    rw [continuousOn_iff_continuous_restrict] at hsCont ⊢
    exact hsCont.subtype_mk _
  refine ⟨U, hV.preimage continuous_subtype_val, hyU, fun z => r z * g,
    hrCont.mul continuousOn_const, ?_⟩
  intro z hz
  apply Subtype.ext
  change (s (z : Sphere) * D.final) (x : Sphere) = (z : Sphere)
  rw [Diffeomorph.mul_apply, hD, hsY _ hz]

/-- Follow a continuous track of one point while fixing all existing marks. -/
private theorem exists_relativeDiffeomorph_path_lift
    {A : Set Sphere} (hA : A.Finite) {a : ↥Aᶜ}
    (p : C(I, ↥Aᶜ)) (h0 : p 0 = a) :
    ∃ L : C(I, PositiveRelativeSphereDiff A),
      L 0 = 1 ∧ ∀ t : I, L t • a = p t := by
  let γ : Path ((1 : PositiveRelativeSphereDiff A) • a) (p 1) :=
    ⟨p, h0.trans (one_smul _ _).symm, rfl⟩
  obtain ⟨L, hL, hMap⟩ := TauCeti.TopCat.exists_path_lift_of_mem_serreFibrations
    (relativeDiffeomorphEvaluation_mem_serreFibrations hA a) γ
  exact ⟨L, hL, fun t => congrFun hMap t⟩

/-- Lift the simultaneous tracks of finitely many distinct points along an
ambient isotopy. The ambient isotopy itself may have no spatial smoothness,
while each map of the lifted path is a real C¹ diffeomorphism. -/
theorem exists_diffeomorph_path_matching_finite_ambientIsotopy
    (A : Finset Sphere) (Φ : AmbientIsotopy Sphere) :
    ∃ L : C(I, SphereDiff), L 0 = 1 ∧ (∀ t, L t ∈ positiveSphereDiffeomorphs) ∧
      ∀ (t : I) (x : Sphere), x ∈ A → L t x = Φ.toContinuousMap (t, x) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.const I 1, rfl, (fun _ => positiveSphereDiffeomorphs.one_mem), by simp⟩
  | @insert a A ha ih =>
    obtain ⟨L, hL, hLpos, hRead⟩ := ih
    let A' : Set Sphere := (A : Set Sphere)
    have ha' : a ∈ A'ᶜ := ha
    let a' : ↥A'ᶜ := ⟨a, ha'⟩
    let p (t : I) : Sphere := (L t)⁻¹ (Φ.toContinuousMap (t, a))
    have hp (t : I) : p t ∈ A'ᶜ := by
      intro hm
      have h := hRead t (p t) hm
      have hEq : Φ.toContinuousMap (t, a) = Φ.toContinuousMap (t, p t) := by
        rw [← h]
        exact (Diffeomorph.apply_symm_apply (L t) _).symm
      exact ha (((Φ.isHomeomorph_apply t).injective hEq).symm ▸ hm)
    have hpCont : Continuous p :=
      ContinuousEval.continuous_eval.comp (L.continuous.inv.prodMk
        (Φ.toContinuousMap.continuous.comp (continuous_id.prodMk continuous_const)))
    let P : C(I, ↥A'ᶜ) := ⟨fun t => ⟨p t, hp t⟩, hpCont.subtype_mk _⟩
    have hP : P 0 = a' := by
      apply Subtype.ext
      change (L 0)⁻¹ (Φ.toContinuousMap (0, a)) = a
      simp [hL, Φ.map_zero_left]
    obtain ⟨R, hR, hMatch⟩ := exists_relativeDiffeomorph_path_lift A.finite_toSet P hP
    let T : C(I, SphereDiff) := ⟨fun t => L t * (R t : SphereDiff),
      L.continuous.mul (continuous_subtype_val.comp R.continuous)⟩
    refine ⟨T, ?_, (fun t => positiveSphereDiffeomorphs.mul_mem (hLpos t) (R t).2.1), ?_⟩
    · change L 0 * (R 0 : SphereDiff) = 1
      simp [hL, hR]
    · intro t x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · have h : (R t : SphereDiff) x = p t :=
          congrArg Subtype.val (hMatch t)
        change (L t * (R t : SphereDiff)) x = _
        rw [Diffeomorph.mul_apply, h]
        exact (L t).apply_symm_apply _
      · change (L t * (R t : SphereDiff)) x = _
        rw [Diffeomorph.mul_apply, maintainsMarks (R t) hx]
        exact hRead t x hx

end Thurston
