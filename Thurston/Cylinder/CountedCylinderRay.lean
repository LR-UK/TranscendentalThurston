module

public import Thurston.Cylinder.CountedCylinders
public import Thurston.Cylinder.RayCylinderStretch
public import Thurston.Cylinder.RayLowerBound

@[expose] public section

/-! # The modulus lower bound for counted cylinders on the marked pullback ray -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Thurston

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {f : SurfaceDynamics.LocalMap S}

/-- Every disjoint family of finite-degree lifts in a single punctured core class contributes
its entire modulus sum after stretching into the marked pullback. -/
theorem tsum_liftedCylinder_le_exp_markedMod {A : Finset S} (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hA : ∀ x : f.source, (x : S) ∈ (A : Set S) → f.map x ∈ (A : Set S))
    {M₀ M₁ : ℕ → MarkedStructure S} {k : ℕ} (hc₁ : IsPullbackChain f M₁ k)
    {U₀ : TopologicalSpace.Opens (M₀ 0).carrier}
    {U₁ : TopologicalSpace.Opens (M₁ 0).carrier}
    {TU : U₀ ≃ₜ U₁} (hTU : ∀ x : U₀, ((TU x : U₁) : (M₁ 0).carrier) =
      ((M₀ 0).marking.symm.trans (M₁ 0).marking) x)
    {q : U₀ → ℂ → ℂ} {q' : U₁ → ℂ → ℂ} {kk t : ℝ} (hT : IsTeichmullerMap TU q q' kk)
    (hK : (1 + kk) / (1 - kk) = Real.exp (2 * t))
    (hU₀ : ∀ y ∈ compDomain f (A : Set S) M₀ k, compMap f M₀ k y ∈ U₀)
    (p₀ : U₀) {V : TopologicalSpace.Opens (M₀ k).carrier}
    (hVD : (V : Set (M₀ k).carrier) ⊆ compDomain f (A : Set S) M₀ k)
    (hV : (V : Set (M₀ k).carrier) ⊆ puncturedOpens ((M₀ k).markImage A))
    (β : C(Circle, puncturedOpens A)) (hess : IsEssentialLoop β) (hper : ¬ IsPeripheralLoop A β)
    {π : ℂ → (M₁ k).carrier}
    (hπ : MS.IsHoloDiscCover ((M₁ k).markImage A : Set (M₁ k).carrier) π)
    {ι : Type*} (D : ι → LiftedMaximalCylinder q (compMapU f M₀ k U₀ p₀) V)
    (hdisj : Pairwise fun i j => Disjoint (D i).image (D j).image)
    (hcore : ∀ i, ((D i).annulus hV).HasCore
      (((M₀ k).puncturedMarking A :
        C(puncturedOpens A, puncturedOpens ((M₀ k).markImage A))).comp β)) :
    ∑' i, ENNReal.ofReal ((D i).lift.w / (D i).lift.ℓ) ≤
      ENNReal.ofReal (Real.exp (-(2 * t))) * markedMod A (M₁ k) β := by
  let W₀ := puncturedOpens ((M₀ k).markImage A)
  let W₁ := puncturedOpens ((M₁ k).markImage A)
  let R : W₀ ≃ₜ W₁ := ((M₀ k).puncturedMarking A).symm.trans ((M₁ k).puncturedMarking A)
  let β₀ := ((M₀ k).puncturedMarking A : C(puncturedOpens A, W₀)).comp β
  let β₁ := ((M₁ k).puncturedMarking A : C(puncturedOpens A, W₁)).comp β
  let F (i : ι) := (D i).puncturedStrip hV (β₀ 1)
  have hβ : (R : C(W₀, W₁)).comp β₀ = β₁ := by
    apply ContinuousMap.ext
    intro θ
    change (M₁ k).puncturedMarking A (((M₀ k).puncturedMarking A).symm
      ((M₀ k).puncturedMarking A (β θ))) = (M₁ k).puncturedMarking A (β θ)
    rw [Homeomorph.symm_apply_apply]
  have hFholo (i : ι) := (D i).puncturedStrip_holo hV (β₀ 1)
  have hFper (i : ι) := (D i).puncturedStrip_per hV (β₀ 1)
  have hFinj (i : ι) := (D i).puncturedStrip_inj hV (β₀ 1)
  have hFcore (i : ι) :
      (ConfAnnulus.ofPeriodic (D i).lift.hw (D i).lift.hℓ (hFholo i) (hFper i) (hFinj i)).HasCore β₀ := by
    unfold ConfAnnulus.HasCore
    rw [(D i).puncturedStrip_core hV (β₀ 1)]
    exact hcore i
  have hFdisj : Pairwise fun i j =>
      Disjoint (F i '' flatStrip (D i).lift.w) (F j '' flatStrip (D j).lift.w) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    have hix := (D i).val_puncturedStrip hV (β₀ 1) hu
    have hjx := (D j).val_puncturedStrip hV (β₀ 1) hv
    change F i u = x at hu'
    change F j v = x at hv'
    rw [show (D i).puncturedStrip hV (β₀ 1) u = x from hu'] at hix
    rw [show (D j).puncturedStrip hV (β₀ 1) v = x from hv'] at hjx
    exact Set.disjoint_left.1 (hdisj hij) ⟨u, hu, hix.symm⟩ ⟨v, hv, hjx.symm⟩
  have hStretch (i : ι) (z : ℂ) (hz : z ∈ flatStrip (Real.exp t * (D i).lift.w)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((R : C(W₀, W₁)) ∘ F i ∘ unstretch t) z := by
    apply mdifferentiableAt_of_val
    have hd (u : ℂ) (hu : u ∈ flatStrip (D i).lift.w) :
        (D i).lift.F u ∈ compDomain f (A : Set S) M₀ k := hVD ((D i).in_locus ⟨u, hu, rfl⟩).1
    have hz' : z ∈ flatStrip (Real.exp t * (D i).base.w) := (D i).width ▸ hz
    have hst := mdifferentiableAt_stretched_cylinder_lift_ray hf A.finite_toSet.isClosed hsing hA
      hc₁ hTU hT hK hU₀ p₀ (D i).base.vert
      (fun u hu => ((D i).lift.vert u ((D i).width.symm ▸ hu)).1)
      (fun u hu => hd u ((D i).width.symm ▸ hu))
      (fun u hu => (D i).proj u ((D i).width.symm ▸ hu)) hz'
    refine hst.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_unstretch t).continuousAt.preimage_mem_nhds
      ((isOpen_flatStrip _).mem_nhds (unstretch_mem hz))] with u hu
    change (↑(R (F i (unstretch t u))) : (M₁ k).carrier) =
      ((M₀ k).marking.symm.trans (M₁ k).marking) ((D i).lift.F (unstretch t u))
    rw [show (↑(R (F i (unstretch t u))) : (M₁ k).carrier) =
      ((M₀ k).marking.symm.trans (M₁ k).marking) (F i (unstretch t u) : (M₀ k).carrier) from rfl,
      (D i).val_puncturedStrip hV (β₀ 1) hu]
  have hser : SerialHyp ((R : C(W₀, W₁)).comp β₀) := by
    rw [hβ]
    exact serialHyp_puncturedOpens hπ β₁
      (isEssentialLoop_comp_homeomorph ((M₁ k).puncturedMarking A) hess)
      (not_isPeripheralLoop_puncturedMarking (M₁ k) hper)
  have h := tsum_le_exp_curveMod_stretch (fun i => (D i).lift.w) (fun i => (D i).lift.ℓ) F
    (fun i => (D i).lift.hw) (fun i => (D i).lift.hℓ) hFholo hFper hFinj hFdisj β₀ hFcore
    (R : C(W₀, W₁)) R.injective t hStretch hser
  rw [hβ] at h
  exact h

end Thurston
