module

public import Thurston.Proof.ChallengeChartAdapter
public import Thurston.Proof.ChallengeCurveClassAdapter
public import Thurston.Proof.ChallengePlumbingBridge
public import Thurston.Topology.SerialBridge
public import Thurston.PartialMap.SplitLiftImages
public import Thurston.Obstruction.AnnularLiftBound

@[expose] public section

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S]

/-- The native conformal structure with its original marking,
expressed using the challenge's analytic quasiconformality. -/
def publicMarkedStructure (m : Thurston.MarkedStructure S) :
    MarkedSurface surfacePredicates S :=
  ⟨⟨m.carrier⟩, m.marking, analyticallyQuasiregularOn_of_isQuasiconformal m.isQuasiconformal⟩

/-- A simple representative of an essential unoriented class is essential. -/
theorem essentialCurve_of_simple_in_class {A : Set S}
    {a b : C(Circle, ↥(Aᶜ : Set S))} (ha : EssentialCurve a)
    (hb : Injective b) (h : Thurston.UnorientedHomotopic b a) :
    EssentialCurve b := by
  refine ⟨hb, ?_, ?_⟩
  · intro x hConst
    apply ha.2.1 x
    rcases h with h | h
    · exact h.symm.trans hConst
    · have heq : Thurston.reverseLoop (ContinuousMap.const Circle x) = ContinuousMap.const Circle x :=
        ContinuousMap.ext fun _ => rfl
      simpa only [Thurston.reverseLoop_reverseLoop, heq] using
        Thurston.homotopic_reverseLoop (h.symm.trans hConst)
  · rintro ⟨p, hp, hSmall⟩
    apply ha.2.2
    refine ⟨p, hp, fun U hU => ?_⟩
    obtain ⟨c, hHom, hMem⟩ := hSmall U hU
    rcases h with h | h
    · exact ⟨c, hHom.trans h, hMem⟩
    · exact ⟨Thurston.reverseLoop c, by
        simpa only [Thurston.reverseLoop_reverseLoop] using
          Thurston.homotopic_reverseLoop (hHom.trans h),
        fun z => hMem z⁻¹⟩

variable [ConnectedSpace S] [CompactSpace S]

set_option backward.isDefEq.respectTransparency false in
/-- The public supremum over middle circles and the native supremum
over freely homotopic annulus cores give the same marked modulus. -/
theorem curveModulus_eq_native (A : Finset S) (m : Thurston.MarkedStructure S)
    (α : CurveClass surfacePredicates (A : Set S)) :
    curveModulus surfacePredicates (publicMarkedStructure m) α = (curveClassEquiv A α).mod m := by
  induction α using Quot.ind with
  | mk a =>
    let c := toNativeCurve A a
    let U := LiZhongQC.puncturedOpens (m.markImage A)
    letI : ChartedSpace ℂ U :=
      inferInstanceAs (ChartedSpace ℂ (LiZhongQC.puncturedOpens (m.markImage A)))
    letI : IsManifold 𝓘(ℂ) ω U :=
      inferInstanceAs (IsManifold 𝓘(ℂ) ω (LiZhongQC.puncturedOpens (m.markImage A)))
    let E := m.puncturedMarking A
    let C := (E : C(LiZhongQC.puncturedOpens A, U))
    change curveModulus surfacePredicates (publicMarkedStructure m)
      (curveClass surfacePredicates a.1 a.2) = Thurston.curveMod (C.comp c.loop)
    have hMarks : ((m.markImage A : Finset m.carrier) : Set m.carrier) = m.marking '' (A : Set S) := by
      simp [Thurston.MarkedStructure.markImage]
    apply le_antisymm
    · apply sSup_le
      rintro v ⟨B, ⟨hAvoid, γ, hγ, hClass, hCore⟩, rfl⟩
      let N : Thurston.ConfAnnulus m.carrier := B.toNative
      have hU : ∀ z ∈ N.dom, N.e z ∈ U := by
        intro z hz
        change N.e z ∈ (((m.markImage A : Finset m.carrier) : Set m.carrier)ᶜ)
        rw [hMarks]
        exact hAvoid (mem_image_of_mem B.embedding hz)
      let D := N.toOpens U hU
      have hEq : D.core = C.comp γ := by
        apply N.toOpens_core
        intro z
        exact hCore z
      have hClass' : Thurston.UnorientedHomotopic γ c.loop :=
        Quotient.exact (congrArg (curveClassEquiv A) hClass)
      have hD : D.HasCore (C.comp c.loop) := by
        change Thurston.UnorientedHomotopic D.core (C.comp c.loop)
        rw [hEq]
        exact hClass'.comp_target C
      have hm : N.mod = B.modulus := ConformalAnnulus.toNative_mod B
      rw [← hm]
      simpa only [D, Thurston.ConfAnnulus.mod_toOpens] using D.mod_le_curveMod hD
    · unfold Thurston.curveMod
      refine iSup₂_le fun D hD => ?_
      let B : ConformalAnnulus (publicMarkedStructure m).surface :=
        { innerRadius := D.r₁
          outerRadius := D.r₂
          inner_pos := D.pos
          radii_lt := D.lt
          embedding := Subtype.val ∘ D.e
          injective := fun x hx y hy h => D.inj hx hy (Subtype.ext h)
          holomorphic := fun z hz =>
            (((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).comp z
              (D.holo z hz)).mdifferentiableWithinAt }
      let γ := (E.symm : C(U, LiZhongQC.puncturedOpens A)).comp D.core
      have hClass' : Thurston.UnorientedHomotopic γ c.loop := by
        have h := (show Thurston.UnorientedHomotopic D.core (C.comp c.loop) from hD).comp_target
          (E.symm : C(U, LiZhongQC.puncturedOpens A))
        have heq : (E.symm : C(U, LiZhongQC.puncturedOpens A)).comp (C.comp c.loop) = c.loop := by
          apply ContinuousMap.ext
          intro t
          exact E.symm_apply_apply (c.loop t)
        exact heq ▸ h
      have hγ : EssentialCurve γ :=
        essentialCurve_of_simple_in_class a.2 (E.symm.injective.comp D.core_injective) hClass'
      refine le_sSup ⟨B, ⟨?_, γ, hγ, Quot.sound hClass', ?_⟩, ?_⟩
      · rintro _ ⟨z, _, rfl⟩
        change (D.e z : m.carrier) ∈ (m.marking '' (A : Set S))ᶜ
        rw [← hMarks]
        exact (D.e z).property
      · intro t
        exact congrArg (fun z : U => (z : m.carrier)) (E.apply_symm_apply (D.core t))
      · exact D.mod_eq

end TranscendentalThurston

