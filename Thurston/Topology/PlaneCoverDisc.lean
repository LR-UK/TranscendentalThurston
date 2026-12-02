module

public import Thurston.Topology.JordanDisc
public import Thurston.Topology.NullhomotopicLift
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed

@[expose] public section

/-! # Embedded discs from the topological universal cover by the plane -/

open Set Function Metric Topology TauCeti
noncomputable section

namespace Thurston

/-- In a surface with a topological plane universal cover, a simple
null-homotopic loop bounds an embedded disc. The same proof applies
when the plane represents the topological open disc. -/
theorem exists_embedded_disc_of_plane_cover
    {X : Type*} [TopologicalSpace X] [T2Space X] {π : ℂ → X}
    (hp : IsCoveringMap π) (hsurj : Surjective π)
    (γ : C(Circle, X)) (hγi : Injective γ) (hγ : γ.Nullhomotopic) :
    ∃ (Φ : ℂ → X) (a : C(Circle, ℂ)), Continuous Φ ∧ InjOn Φ (closedBall 0 1) ∧
      IsLocalHomeomorph Φ ∧ IsOpen (Φ '' ball 0 1) ∧ Φ '' sphere 0 1 = range γ ∧
      (∀ t, a t ∈ sphere (0 : ℂ) 1) ∧ ∀ t, Φ (a t) = γ t := by
  letI : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible _
  obtain ⟨w, hw⟩ := hsurj (γ 1)
  obtain ⟨u, ⟨-, hu⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le hw
    (by rw [range_map_eq_bot_of_nullhomotopic hγ]; exact bot_le)
  have hui : Injective u := fun s t he =>
    hγi ((congrFun hu s).symm.trans ((congrArg π he).trans (congrFun hu t)))
  have hJ : IsJordanCurve (range u) := isJordanCurve_range u.continuous hui
  have hdeck (x y : ℂ) (hxy : π x = π y) :
      ∃ D : ℂ ≃ₜ ℂ, (∀ z, π (D z) = π z) ∧ D x = y := by
    obtain ⟨D, hD, hπD⟩ := hp.exists_homeomorph_comp_eq_of_simplyConnectedSpace hp hxy rfl
    exact ⟨D, congrFun hπD, hD⟩
  have hfree (D : ℂ ≃ₜ ℂ) (hD : ∀ z, π (D z) = π z) (z : ℂ) (hz : D z = z) (w : ℂ) :
      D w = w :=
    congrFun (hp.eq_of_comp_eq D.continuous continuous_id (funext hD) z hz) w
  have hinj : InjOn π (range u) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    exact congrArg u (hγi ((congrFun hu s).symm.trans (h.trans (congrFun hu t))))
  have hHull : InjOn π (filledHull (range u)) := by
    simpa [Homeomorph.refl_apply] using
      (injOn_lifted_disc π (Homeomorph.refl ℂ) hdeck hfree
        (Ct := range u) (by simpa [Homeomorph.refl_apply] using hJ) hinj)
  obtain ⟨H, hS, -, hD⟩ := hJ.exists_homeomorph_image_sphere
  let Φ := π ∘ H
  let a : C(Circle, ℂ) := ⟨fun t => H.symm (u t), H.symm.continuous.comp u.continuous⟩
  have hSγ : Φ '' sphere 0 1 = range γ := by
    change (π ∘ H) '' sphere 0 1 = _
    calc
      _ = π '' (H '' sphere (0 : ℂ) 1) := (Set.image_image π (H : ℂ → ℂ) _).symm
      _ = π '' range u := by rw [hS]
      _ = range γ := by rw [← range_comp π u, hu]
  refine ⟨Φ, a, hp.continuous.comp H.continuous,
    hHull.comp H.injective.injOn (fun z hz => hD ▸ mem_image_of_mem H hz),
    hp.isLocalHomeomorph.comp H.isOpenEmbedding.isLocalHomeomorph, ?_, hSγ, ?_, ?_⟩
  · change IsOpen ((π ∘ H) '' ball (0 : ℂ) 1)
    have he : (π ∘ H) '' ball (0 : ℂ) 1 = π '' (H '' ball (0 : ℂ) 1) :=
      (Set.image_image π (H : ℂ → ℂ) _).symm
    rw [he]
    exact hp.isOpenMap _ (H.isOpenMap _ isOpen_ball)
  · intro t
    have huS : u t ∈ H '' sphere 0 1 := hS.symm ▸ mem_range_self t
    obtain ⟨z, hz, he⟩ := huS
    change H.symm (u t) ∈ sphere 0 1
    rwa [← he, H.symm_apply_apply]
  · intro t
    change π (H (H.symm (u t))) = γ t
    rw [H.apply_symm_apply]
    exact congrFun hu t

end Thurston
