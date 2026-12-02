module

public import Thurston.Proof.ChallengeObstructionAdapter
public import Thurston.Obstruction.LevyCycle
public import Thurston.Modulus.MarkedModulusPositivity

@[expose] public section

open Set Function Topology Thurston SurfaceDynamics LiZhongQC
open scoped Manifold ContDiff ENNReal

namespace TranscendentalThurston

/-- The public forward cyclic indexing becomes the native backward
cyclic indexing upon reversing the list. -/
theorem rev_cyclicPredecessor {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (cyclicPredecessor i).rev = (⟨(i.rev.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
  apply Fin.ext
  by_cases h : i.val = 0
  · simp only [cyclicPredecessor, dite_eq_left h, Fin.val_rev]
    rw [h]
    have hN : n - (0 + 1) + 1 = n := by omega
    rw [hN, Nat.mod_self]
    omega
  · simp only [cyclicPredecessor, dite_eq_right h, Fin.val_rev]
    have hN : n - (i.val + 1) + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hN]
    omega

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
  {Ω : TopologicalSpace.Opens S} {f : S → S} {A : Finset S}

/-- A core and another circle in the same conformal annulus provide
disjoint representatives of the same unoriented class. -/
theorem loopInt_self_eq_zero_of_curveMod_pos (c : CurveRep A) (h : 0 < curveMod c.loop) :
    loopInt c.loop c.loop = 0 := by
  classical
  have hAnn : ∃ D : ConfAnnulus (puncturedOpens A), D.HasCore c.loop := by
    by_contra! hNo
    have hz : curveMod c.loop ≤ 0 := by
      unfold curveMod
      exact iSup₂_le fun D hD => False.elim (hNo D hD)
    exact h.not_ge hz
  obtain ⟨D, hD⟩ := hAnn
  let r := (D.coreRadius + D.r₂) / 2
  have hR : r ∈ Ioo D.r₁ D.r₂ := by
    dsimp only [r]
    exact ⟨by linarith [D.coreRadius_mem.1, D.coreRadius_mem.2], by linarith [D.coreRadius_mem.2]⟩
  have hRadius : r ≠ D.coreRadius := by dsimp only [r]; linarith [D.coreRadius_mem.2]
  change UnorientedHomotopic D.core c.loop at hD
  rw [← loopInt_congr hD hD]
  refine loopInt_eq_zero_iff_exists_disjoint.2
    ⟨D.core, D.radialLoop r hR, ContinuousMap.Homotopic.refl _,
      D.radialLoop_homotopic hR D.coreRadius_mem, ?_⟩
  · apply Set.disjoint_left.2
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hEq := D.inj (D.mem_dom_of_norm hR w) (D.mem_dom_of_norm D.coreRadius_mem z) hw
    apply hRadius
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.pos.trans hR.1).le,
      Real.norm_of_nonneg (D.pos.trans D.coreRadius_mem.1).le, Circle.norm_coe, mul_one] using congrArg norm hEq

/-- Degree-one lifts are the same in the native covering domain and
in the ambient sphere or surface. -/
theorem degree_one_geometricLift_iff_ambient
    (hA : ∀ x : (asLocalMap Ω f).source, (x : S) ∈ (A : Set S) → (asLocalMap Ω f).map x ∈ A)
    (hCov : IsCoveringMap ((asLocalMap Ω f).regularIterateMap (A : Set S) 1))
    (a b : CurveRep A) :
    (∃ L : GeometricLiftsInClass hA 1 a b, L.1.choose.degree = 1) ↔
      ∃ δ : C(Circle, ↥((A : Set S)ᶜ)),
        ClosedLift Ω f ((ContinuousMap.subtypeVal ((A : Set S)ᶜ)).comp δ)
          ((ContinuousMap.subtypeVal ((A : Set S)ᶜ)).comp b.loop) 1 ∧ SameCurveClass δ a.loop := by
  let inc := regularDomainInclusion hA 1
  constructor
  · rintro ⟨L, hL⟩
    let δ := inc.comp L.1.choose.loop
    refine ⟨δ, (closedLift_iff_exists_regularCircleLift Ω f A δ b.loop 1).2 ⟨L.1.choose, hL, rfl⟩,
      L.2⟩
  · rintro ⟨δ, hLift, hClass⟩
    obtain ⟨L, hd, hL⟩ := (closedLift_iff_exists_regularCircleLift Ω f A δ b.loop 1).1 hLift
    let C : ClosedCircleLiftImage ((asLocalMap Ω f).regularIterateMap (A : Set S) 1) b.loop :=
      ⟨range L.loop, L, rfl⟩
    have hE : inc.comp L.loop = δ := by
      ext z
      exact congrArg (fun g : C(Circle, S) => g z) hL
    have hH := ClosedCircleLift.homotopic_of_range_eq hCov b.simple
      (L := C.choose) (M := L) C.range_choose
    refine ⟨⟨C, (UnorientedHomotopic.comp_target (Or.inl hH.symm) inc).trans ?_⟩,
      (ClosedCircleLift.degree_eq_of_range_eq hCov b.simple C.range_choose).trans hd⟩
    rwa [hE]

end TranscendentalThurston

