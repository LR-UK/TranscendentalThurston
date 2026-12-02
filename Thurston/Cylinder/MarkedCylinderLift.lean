module

public import Thurston.Cylinder.LeafCylinderLift
public import Thurston.Cylinder.CylinderCorePower
public import Thurston.Cylinder.TestingClass
public import Thurston.Cylinder.CaseERay
public import Thurston.Topology.SerialBridge

@[expose] public section

/-! # Finite-degree lifts of a maximal cylinder in a marked simple curve class -/

open Set Filter Topology LiZhongQC
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
  [IsManifold 𝓘(ℂ) ω Y]

/-- The lifted cylinder through the limiting closed leaf has the simple testing class as
its core. The cylinder chart is expressed in the ambient charts of the marked surface. -/
theorem exists_maximal_cylinder_lift_of_marked_leaf {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {G : Y → X} {V : TopologicalSpace.Opens Y} {A : Finset Y}
    (hV : (V : Set Y) ⊆ puncturedOpens A)
    (hcov : IsCoveringMap (fun v : V => G v))
    (hG : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p)
    {π : ℂ → Y} (hπ : MS.IsHoloDiscCover (A : Set Y) π)
    (α : C(Circle, puncturedOpens A)) (hαs : Function.Injective α)
    (hαe : IsEssentialLoop α) (hαp : ¬ IsPeripheralLoop A α)
    (γ : TauCeti.ClosedUnitPath (puncturedOpens A))
    (hγ : ∀ t, (γ.1 t : Y) ∈ V)
    (hclass : (TauCeti.circleMapHomeomorphClosedUnitPath.symm γ).Homotopic α ∨
      (TauCeti.circleMapHomeomorphClosedUnitPath.symm γ).Homotopic (reverseLoop α))
    (hleaf : IsLeafPath (-q) fun t => G (γ.1 (projIcc 0 1 zero_le_one t)))
    {c : C(ℝ, X)} (hc : s26v_IsTraj (-q) c) (hc₀ : c 0 = G (γ.1 0))
    {x : ℕ → X} {P : ℕ → Set X} (hP : IsChartPartition X x P)
    (hfin : quadDiffNorm q ≠ ⊤) :
    ∃ (D : FlatCylChart q) (d : ℕ) (Dt : FlatCylChart (liftQD q G))
      (hDtA : ∀ z ∈ Dt.annulus.dom, Dt.annulus.e z ∈ puncturedOpens A),
      (∀ E : FlatCylChart q, D.F '' flatStrip D.w ⊆ E.F '' flatStrip E.w →
        E.F '' flatStrip E.w ⊆ D.F '' flatStrip D.w) ∧
      0 < d ∧ Dt.w = D.w ∧ Dt.ℓ = d * D.ℓ ∧
      (∀ z ∈ flatStrip Dt.w, G (Dt.F z) = D.F z) ∧
      Dt.F '' flatStrip Dt.w ⊆ (V : Set Y) ∩ G ⁻¹' {y | IsRegularPoint q y} ∧
      (Dt.annulus.toOpens (puncturedOpens A) hDtA).HasCore α ∧
      ∀ t, (γ.1 t : Y) ∈ Dt.F '' flatStrip Dt.w := by
  let e := TauCeti.circleMapHomeomorphClosedUnitPath (Q := puncturedOpens A)
  let Γ := e.symm γ
  have hΓe : IsEssentialLoop Γ := by
    rcases hclass with h | h
    · exact fun p hp => hαe p (h.symm.trans hp)
    · exact fun p hp => isEssentialLoop_reverseLoop hαe p (h.symm.trans hp)
  let γV : C(I, V) := ⟨fun t => ⟨γ.1 t, hγ t⟩,
    (continuous_subtype_val.comp γ.1.continuous).subtype_mk _⟩
  have hγV : γV 1 = γV 0 := Subtype.ext (congrArg (fun y : puncturedOpens A => (y : Y)) γ.2.symm)
  let incl : C(V, puncturedOpens A) :=
    ⟨fun v => ⟨v, hV v.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hne : ¬ γV.HomotopicRel (ContinuousMap.const I (γV 0)) {0, 1} := by
    intro h
    apply not_homotopicRel_const_of_essential (g := γ) hΓe
    exact h.comp_continuousMap incl
  have hgV (p : V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun v : V => G v) p :=
    (hG p p.2).comp p ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have harea : densityArea (flatDensity q univ) = quadDiffNorm q := by
    have hm (y : X) : MeasurableSet {z | z ∈ (chartAt ℂ y).target ∧ (chartAt ℂ y).symm z ∈ (univ : Set X)} := by
      simpa using (chartAt ℂ y).open_target.measurableSet
    rw [densityArea_flatDensity_eq_partition hP hm (isDensityFamily_flatDensity hq hm)]
    unfold quadDiffNorm
    simpa only [inter_univ, one_mul] using
      (s26v_surfaceIntegral_eq_tsum hq (fun _ => 1) hP).symm
  obtain ⟨D, d, Dv, hmax, hd, hw, hℓ, hproj, hγv⟩ :=
    exists_maximal_cylinder_lift_of_leaf_loop hq hcov hgV hγV hleaf hne hc hc₀ hP (by rwa [harea])
  let Ft : ℂ → Y := fun z => Dv.F z
  have hFtV : MapsTo Ft (flatStrip Dv.w) V := fun z _ => (Dv.F z).2
  have hFt (z : ℂ) (hz : z ∈ flatStrip Dv.w) : ContinuousAt Ft z :=
    continuous_subtype_val.continuousAt.comp (Dv.vert z hz).1
  have hinj := injOn_nhds_of_isCoveringMap' V.isOpen hcov (fun _ _ => rfl)
  let Dt : FlatCylChart (liftQD q G) :=
    { F := Ft
      w := Dv.w
      ℓ := Dv.ℓ
      hw := Dv.hw
      hℓ := Dv.hℓ
      per := fun z hz => congrArg Subtype.val (Dv.per z hz)
      inj := fun z hz z' hz' h => Dv.inj z hz z' hz' (Subtype.ext h)
      vert := by
        rw [hw]
        exact D.vert.liftQD_on hq V.isOpen hG hinj (by rwa [← hw]) (by rwa [← hw]) (by rwa [← hw]) }
  have hDt (z : ℂ) (hz : z ∈ flatStrip Dt.w) :
      Ft z ∈ (V : Set Y) ∩ G ⁻¹' {y | IsRegularPoint q y} := by
    refine ⟨hFtV hz, ?_⟩
    have hz' : z ∈ flatStrip D.w := hw ▸ hz
    have hq' := (D.vert z hz').2.2.self_of_nhds
    change q (G (Ft z)) (chartAt ℂ (G (Ft z)) (G (Ft z))) ≠ 0
    rw [hproj z hz]
    intro h0
    rw [h0, zero_mul] at hq'
    norm_num at hq'
  have hDtA (z : ℂ) (hz : z ∈ Dt.annulus.dom) : Dt.annulus.e z ∈ puncturedOpens A := by
    have he : Dt.annulus.e z ∈ Dt.annulus.image := ⟨z, hz, rfl⟩
    rw [Dt.image_annulus] at he
    obtain ⟨w, hw, he⟩ := he
    rw [← he]
    exact hV (hDt w hw).1
  have hγDt (t : I) : (γ.1 t : Y) ∈ Dt.F '' flatStrip Dt.w := by
    obtain ⟨z, hz, he⟩ := hγv (mem_range_self t)
    exact ⟨z, hz, congrArg Subtype.val he⟩
  let Ann := Dt.annulus.toOpens (puncturedOpens A) hDtA
  have hΓAnn (t : Circle) : Γ t ∈ Ann.image := by
    obtain ⟨s, rfl⟩ := TauCeti.unitToCircle_surjective t
    have hs := hγDt s
    rw [← Dt.image_annulus] at hs
    obtain ⟨z, hz, hz'⟩ := hs
    refine ⟨z, hz, Subtype.ext ?_⟩
    rw [ConfAnnulus.val_toOpens_e Dt.annulus (puncturedOpens A) hDtA hz]
    change Dt.annulus.e z = (e.symm γ (TauCeti.unitToCircle s) : Y)
    rw [TauCeti.circleMapHomeomorphClosedUnitPath_symm_unitToCircle]
    exact hz'
  have hcore : Ann.HasCore α := by
    rcases hclass with h | h
    · exact Ann.hasCore_of_loop_inside hπ α Γ hαs hαe hαp hΓAnn h
    · have h' : (reverseLoop Γ).Homotopic α := by
        simpa only [reverseLoop_reverseLoop] using homotopic_reverseLoop h
      exact Ann.hasCore_of_loop_inside hπ α (reverseLoop Γ) hαs hαe hαp (fun t => hΓAnn _) h'
  exact ⟨D, d, Dt, hDtA, hmax, hd, hw, hℓ, hproj,
    (by rintro _ ⟨z, hz, rfl⟩; exact hDt z hz), hcore, hγDt⟩

end Thurston
