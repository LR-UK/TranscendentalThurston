module

public import Thurston.Cylinder.CylinderData
public import Thurston.Foliation.Basic
public import Thurston.Cylinder.RiemannianBackground
public import TauCeti.Geometry.Manifold.LocallyEquiconnected
public import TauCeti.Topology.MappingSpace.FreeLoop
import TauCeti.Topology.Compactness.Compact

@[expose] public section

/-! # Close loops in an embedded annulus are homotopic (L6(g), Q0008)

Let `E` be an embedded conformal annulus in `Y` and `g = E.e⁻¹` on its image. Two loops in the
image whose annulus coordinates are pointwise closer than the distance to the boundary of the
annulus are homotopic: `H(s, t) = E.e((1 - s) g(γ t) + s g(γ' t))` stays in the annulus by
convexity of balls.

* `ConfAnnulus.homotopic_of_close`, `ConfAnnulus.eventually_homotopic`, `ConfAnnulus.eventually_essential`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Thurston

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- **Close loops in an embedded annulus are homotopic.** -/
theorem ConfAnnulus.homotopic_of_close (E : ConfAnnulus Y) {γ γ' : C(Circle, Y)}
    (hγ : ∀ t, γ t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂)
    (hγ' : ∀ t, γ' t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂)
    (hclose : ∀ t, ∃ r > 0, ball (Function.invFunOn E.e (LiZhongQC.annulus E.r₁ E.r₂) (γ t)) r ⊆
        LiZhongQC.annulus E.r₁ E.r₂ ∧
      Function.invFunOn E.e (LiZhongQC.annulus E.r₁ E.r₂) (γ' t) ∈
        ball (Function.invFunOn E.e (LiZhongQC.annulus E.r₁ E.r₂) (γ t)) r) :
    γ.Homotopic γ' := by
  set A := LiZhongQC.annulus E.r₁ E.r₂ with hA
  have hAo : IsOpen A := LiZhongQC.isOpen_annulus _ _
  have hec : ContinuousOn E.e A := fun z hz => (E.holo z hz).continuousAt.continuousWithinAt
  set g := Function.invFunOn E.e A with hg
  have hgc : ContinuousOn g (E.e '' A) := continuousOn_invFunOn_of_injOn hAo hec E.inj
  have hu : Continuous fun t => g (γ t) := hgc.comp_continuous γ.continuous hγ
  have hu' : Continuous fun t => g (γ' t) := hgc.comp_continuous γ'.continuous hγ'
  set h : unitInterval × Circle → ℂ := fun p =>
    (1 - (p.1 : ℝ)) • g (γ p.2) + (p.1 : ℝ) • g (γ' p.2) with hh
  have hhc : Continuous h := by
    simp only [hh]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hu.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (hu'.comp continuous_snd))
  have hhA : ∀ p, h p ∈ A := fun p => by
    obtain ⟨r, hr, hball, hmem⟩ := hclose p.2
    exact hball ((convex_ball _ r) (mem_ball_self hr) hmem (sub_nonneg.2 p.1.2.2) p.1.2.1
      (by ring))
  let H0 : C(unitInterval × Circle, Y) := ⟨fun p => E.e (h p), hec.comp_continuous hhc hhA⟩
  have h0 : ∀ t, H0 (0, t) = γ t := fun t => by
    show E.e (h (0, t)) = γ t
    simp only [hh, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    exact Function.invFunOn_eq (hγ t)
  have h1 : ∀ t, H0 (1, t) = γ' t := fun t => by
    show E.e (h (1, t)) = γ' t
    simp only [hh, Set.Icc.coe_one, sub_self, one_smul, zero_smul, zero_add]
    exact Function.invFunOn_eq (hγ' t)
  exact ⟨⟨H0, h0, h1⟩⟩


/-- **Loops near a loop in an embedded annulus are homotopic to it** (compact-open topology). -/
theorem ConfAnnulus.eventually_homotopic (E : ConfAnnulus Y) {β : C(Circle, Y)}
    (hβ : ∀ t, β t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂) :
    ∀ᶠ γ in 𝓝 β, (∀ t, γ t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂) ∧ γ.Homotopic β := by
  set A := LiZhongQC.annulus E.r₁ E.r₂ with hA
  have hAo : IsOpen A := LiZhongQC.isOpen_annulus _ _
  have hec : ContinuousOn E.e A := fun z hz => (E.holo z hz).continuousAt.continuousWithinAt
  set g := Function.invFunOn E.e A with hg
  have hgc : ContinuousOn g (E.e '' A) := continuousOn_invFunOn_of_injOn hAo hec E.inj
  have hu : Continuous fun t => g (β t) := hgc.comp_continuous β.continuous hβ
  have hgA : ∀ t, g (β t) ∈ A := fun t => Function.invFunOn_mem (hβ t)
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range hu).exists_thickening_subset_open hAo
    (range_subset_iff.2 hgA)
  set U : Circle → Set Y := fun t => E.e '' (ball (g (β t)) (δ / 2) ∩ A) with hU
  have hUo : ∀ t, IsOpen (U t) := fun t =>
    (isOpen_ball.inter hAo).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hec.mono inter_subset_right) (E.inj.mono inter_subset_right) rfl
  have hβU : ∀ t, β t ∈ U t := fun t =>
    ⟨g (β t), ⟨mem_ball_self (by positivity), hgA t⟩, Function.invFunOn_eq (hβ t)⟩
  -- `g` of a point of `U t` lies in the ball
  have hgU : ∀ t y, y ∈ U t → g y ∈ ball (g (β t)) (δ / 2) ∧ y ∈ E.e '' A := by
    rintro t _ ⟨w, ⟨hw, hwA⟩, rfl⟩
    refine ⟨?_, ⟨w, hwA, rfl⟩⟩
    rw [hg, E.inj.leftInvOn_invFunOn hwA]; exact hw
  have hK : ∀ t, ∃ K ∈ 𝓝 t, K ⊆ β ⁻¹' U t ∧ IsCompact K := fun t =>
    local_compact_nhds (β.continuous.continuousAt.preimage_mem_nhds ((hUo t).mem_nhds (hβU t)))
  choose K hKn hKs hKc using hK
  obtain ⟨s, -, hcov⟩ := (isCompact_univ (X := Circle)).elim_nhds_subcover K fun t _ => hKn t
  filter_upwards [(Filter.eventually_all_finset s).2 fun t _ =>
    ContinuousMap.eventually_mapsTo (hKc t) (hUo t) (hKs t)] with γ hγ
  have hmem : ∀ u, ∃ t ∈ s, u ∈ K t := fun u => by
    simpa using hcov (mem_univ u)
  have hγA : ∀ u, γ u ∈ E.e '' A := fun u => by
    obtain ⟨t, ht, hu⟩ := hmem u
    exact (hgU t _ (hγ t ht hu)).2
  refine ⟨hγA, (E.homotopic_of_close hβ hγA fun u => ?_).symm⟩
  obtain ⟨t, ht, hut⟩ := hmem u
  have h1 := (hgU t _ (hγ t ht hut)).1
  have h2 := (hgU t _ (hKs t hut)).1
  refine ⟨δ, hδ, (ball_subset_thickening (mem_range_self u) δ).trans hthick, ?_⟩
  rw [mem_ball] at h1 h2 ⊢
  calc dist (g (γ u)) (g (β u)) ≤ dist (g (γ u)) (g (β t)) + dist (g (β u)) (g (β t)) :=
        dist_triangle_right _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- **Loops near an essential loop in an embedded annulus are essential and stay in it.** -/
theorem ConfAnnulus.eventually_essential (E : ConfAnnulus Y) {β : C(Circle, Y)}
    (hβ : ∀ t, β t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂) (hess : IsEssentialLoop β) :
    ∀ᶠ γ in 𝓝 β, (∀ t, γ t ∈ E.e '' LiZhongQC.annulus E.r₁ E.r₂) ∧ IsEssentialLoop γ := by
  filter_upwards [E.eventually_homotopic hβ] with γ ⟨hγA, hγβ⟩
  exact ⟨hγA, fun y hy => hess y (hγβ.symm.trans hy)⟩
/-- A circle loop sufficiently close to a loop in an open subsurface is freely homotopic
to it through loops in that subsurface. -/
theorem eventually_homotopic_in_open {X : Type*} [TopologicalSpace X]
    [TauCeti.LocallyEquiconnectedSpace X] {U : Set X} (hU : IsOpen U)
    {γ : C(Circle, X)} (hγ : ∀ t, γ t ∈ U) :
    ∀ᶠ γ' in 𝓝 γ, ∃ hγ' : ∀ t, γ' t ∈ U,
      (⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩ : C(Circle, U)).Homotopic
        ⟨fun t => ⟨γ' t, hγ' t⟩, γ'.continuous.subtype_mk _⟩ := by
  obtain ⟨W, connect, hconn⟩ := TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  let D := W ∩ {p | ∀ t, connect p t ∈ U}
  have hD : IsOpen D := hconn.isOpen_inter_setOf_forall_mem hU
  have hdiag (t : Circle) : (γ t, γ t) ∈ D :=
    ⟨hconn.mk_self_mem _, fun u => (hconn.apply_self (γ t) u).symm ▸ hγ t⟩
  have hopen : IsOpen {g : C(Circle, X) | ∀ t, (γ t, g t) ∈ D} :=
    TauCeti.isOpen_forall_prodMk_mem continuous_id <| hD.preimage
      (by fun_prop : Continuous fun p : C(Circle, X) × Circle => (γ p.2, p.1 p.2))
  filter_upwards [hopen.mem_nhds hdiag] with γ' hγ'D
  have h' (t : Circle) : γ' t ∈ U := by
    simpa only [hconn.apply_one _ (hγ'D t).1] using (hγ'D t).2 1
  have hH : Continuous (fun p : I × Circle => connect (γ p.2, γ' p.2) p.1) :=
    hconn.continuous_comp (γ.continuous.comp continuous_snd) (γ'.continuous.comp continuous_snd)
      continuous_fst fun p => (hγ'D p.2).1
  refine ⟨h', ⟨⟨⟨fun p => ⟨connect (γ p.2, γ' p.2) p.1, (hγ'D p.2).2 p.1⟩,
    hH.subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · exact fun t => Subtype.ext (hconn.apply_zero _ (hγ'D t).1)
  · exact fun t => Subtype.ext (hconn.apply_one _ (hγ'D t).1)

/-- Close loops stay in the same free homotopy class of an open subsurface of a compact surface. -/
theorem eventually_homotopic_in_open_surface [IsManifold 𝓘(ℂ) ω Y] [CompactSpace Y] [T2Space Y]
    {U : Set Y} (hU : IsOpen U) {γ : C(Circle, Y)} (hγ : ∀ t, γ t ∈ U) :
    ∀ᶠ γ' in 𝓝 γ, ∃ hγ' : ∀ t, γ' t ∈ U,
      (⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩ : C(Circle, U)).Homotopic
        ⟨fun t => ⟨γ' t, hγ' t⟩, γ'.continuous.subtype_mk _⟩ := by
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Y := realManifold
  let : TauCeti.LocallyEquiconnectedSpace Y := Manifold.locallyEquiconnectedSpace 𝓘(ℝ, ℂ) Y
  exact eventually_homotopic_in_open hU hγ

/-- Compact-open convergence of closed unit-interval paths gives convergence of the
corresponding circle loops. -/
theorem tendsto_circle_of_closedUnitPath {X α : Type*} [TopologicalSpace X] {l : Filter α}
    {g : α → TauCeti.ClosedUnitPath X} {γ : TauCeti.ClosedUnitPath X}
    (hlim : Tendsto (fun n => (g n).1) l (𝓝 γ.1)) :
    Tendsto (fun n => (TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm (g n)) l
      (𝓝 ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm γ)) :=
  ((TauCeti.circleMapHomeomorphClosedUnitPath (Q := X)).symm.continuous.tendsto γ).comp
    (tendsto_subtype_rng.mpr hlim)

end Thurston
