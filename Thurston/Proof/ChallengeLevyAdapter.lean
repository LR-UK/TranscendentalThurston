module

public import Thurston.Proof.ChallengeLevyDefinitions

@[expose] public section

open Set Function Topology Thurston SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff

namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {Ω : TopologicalSpace.Opens S} {f : S → S} {A : Finset S}

/-- The degree-one lift cycle is invariant under the representation of
marked curves and the orientation chosen for the cyclic index. -/
theorem hasLevyCycle_iff_native
    (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ A)
    (hf : Continuous (asLocalMap Ω f).map)
    (hsing : (asLocalMap Ω f).singularValues ⊆ (A : Set S))
    {p : ℂ → S} (hp : MS.IsHoloDiscCover (A : Set S) p) :
    HasLevyCycle Ω (A : Set S) f ↔ Thurston.HasLevyCycle hA := by
  classical
  have hCov := (asLocalMap Ω f).isCoveringMap_regularIterateMap A.finite_toSet hf hsing hA 1
  constructor
  · rintro ⟨n, hn, Γ, hΓ, hDis, hLift⟩
    let c (i : Fin n) := toNativeCurve A ⟨Γ i.rev, hΓ i.rev⟩
    have hInj : Injective (fun i => (Quotient.mk _ (c i) : SimpleClass A)) := by
      intro i j h
      by_contra hij
      have hRev : i.rev ≠ j.rev := fun h' => hij (Fin.rev_injective h')
      exact (hDis _ _ hRev).2 (Quotient.exact h)
    refine ⟨n, hn, c, hInj, ?_, ?_⟩
    · intro i j
      by_cases h : i = j
      · subst j
        exact loopInt_self_eq_zero_of_curveMod_pos (c i) (curveMod_pos_of_isHoloDiscCover hp (c i))
      · exact loopInt_eq_zero_iff_exists_disjoint.2
          ⟨_, _, ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _,
            (hDis _ _ (fun h' => h (Fin.rev_injective h'))).1⟩
    · intro i
      apply (degree_one_geometricLift_iff_ambient hA hCov (c i) (c (cyclicPredecessor i))).2
      simpa only [c, toNativeCurve, rev_cyclicPredecessor hn i] using hLift i.rev
  · rintro ⟨n, hn, c, hInj, hDis, hLift⟩
    obtain ⟨d, hd, hdDis⟩ := exists_disjoint_representatives_of_pairwise_int_eq_zero hp
      (fun i => (Quotient.mk _ (c i) : SimpleClass A)) hInj (fun i j _ => hDis i j)
    have hClass (i : Fin n) : UnorientedHomotopic (c i).loop (d i).loop :=
      Quotient.exact (hd i).symm
    let Γ (i : Fin n) := (d i.rev).loop
    refine ⟨n, hn, Γ, fun i => (fromNativeCurve A (d i.rev)).2, ?_, ?_⟩
    · intro i j hij
      have hRev : i.rev ≠ j.rev := fun h' => hij (Fin.rev_injective h')
      refine ⟨hdDis _ _ hRev, fun h => hRev (hInj ?_)⟩
      exact (hd i.rev).symm.trans ((Quotient.sound h).trans (hd j.rev))
    · intro i
      let j := i.rev
      let k := cyclicPredecessor j
      obtain ⟨L, hL⟩ := hLift j
      obtain ⟨E, hE⟩ :=
        exists_equiv_geometricLiftsInClass_targetHomotopy hA hf hsing 1 (c j) (hClass k)
      have hGeom : ∃ L' : GeometricLiftsInClass hA 1 (d j) (d k), L'.1.choose.degree = 1 :=
        ⟨⟨(E L).1, (E L).2.trans (hClass j)⟩, (hE L).trans hL⟩
      have hPublic := (degree_one_geometricLift_iff_ambient hA hCov (d j) (d k)).1 hGeom
      have hIdx : k = (⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n).rev := by
        apply Fin.rev_injective
        simpa only [j, k, Fin.rev_rev] using rev_cyclicPredecessor hn i.rev
      rw [hIdx] at hPublic
      exact hPublic

end TranscendentalThurston

