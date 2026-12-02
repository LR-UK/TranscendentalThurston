module

public import Thurston.Topology.AxisRepresentative
public import Thurston.Topology.AxisIntersection
public import Thurston.Topology.BandInjective
public import Thurston.Topology.SharedAxisClass

@[expose] public section

/-! # Projecting a hyperbolic axis for a simple curve -/

open Set Function Metric Complex Topology Thurston.MS.IsHoloDiscCover

namespace Thurston.DilationLift

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {A : Set X} {p : ℂ → X} {γ : C(Circle, (Aᶜ : Set X))}

private theorem fixes_ends_of_eqOn_dilDeck (L : DilationLift p γ)
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) {j : ℤ}
    (he : EqOn h (dilDeck L.upper L.centre L.multiplier j) (ball 0 1)) :
    h L.lower = L.lower ∧ h L.upper = L.upper := by
  apply fixed_endpoints_of_cayley_dilation L.step L.upper_norm L.multiplier_pos
    L.multiplier_ne_one L.change_coordinate hh (zpow_pos L.multiplier_pos j)
  intro z hz
  rw [he (mem_ball_zero_iff.2 hz), dilDeck, Complex.ofReal_zpow]
  apply cayleyAt_cayleyInv L.upper_norm
  rw [← Complex.ofReal_zpow, im_ofReal_mul]
  exact mul_pos (zpow_pos L.multiplier_pos j) (cayleyAt_sub_im_pos L.upper_norm hz L.centre)

private theorem eqOn_dilDeck_of_intersecting_simple_lifts
    (L : DilationLift p γ) (hCover : MS.IsHoloDiscCover A p) (hs : IsSimpleLoop γ)
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hp : ∀ z, ‖z‖ < 1 → p (h z) = p z)
    {s t : ℝ} (he : h (L.lift t) = L.lift s) :
    ∃ j : ℤ, EqOn h (dilDeck L.upper L.centre L.multiplier j) (ball 0 1) := by
  have ht : ‖(L.lift t : ℂ)‖ < 1 := mem_ball_zero_iff.1 (L.lift t).2
  have hsame : p (L.lift s) = p (L.lift t) := (congrArg p he).symm.trans (hp _ ht)
  have hangle : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
    hs (Subtype.ext ((L.projects s).symm.trans (hsame.trans (L.projects t))))
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 hangle
  have hst : s = t + j := by
    apply mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
    rw [hj] <;> ring
  refine ⟨j, hCover.eqOn_dilDeck_of_eq_at
    (isDiskAutPlus_mapsTo_disk _ L.automorphism) L.deck_projects L.upper_norm
      L.multiplier_pos L.change_coordinate hh hp ht ?_⟩
  rw [he, hst, MS.IsHoloDiscCover.dilDeck_line L.step L.upper_norm L.multiplier_pos L.change_coordinate]

/-- A deck translate of the axis of a simple curve can meet that
axis only if the deck transformation is a power of the periodic deck map. -/
theorem eqOn_dilDeck_of_meeting_axis_translate
    (L : DilationLift p γ) (hCover : MS.IsHoloDiscCover A p) (hs : IsSimpleLoop γ)
    {h : ℂ → ℂ} (hh : IsDiskAutPlus h) (hp : ∀ z, ‖z‖ < 1 → p (h z) = p z)
    {z : ℂ} (hz : ‖z‖ < 1) (hz_axis : (cayleyAt L.upper z).re = L.centre)
    (hhz_axis : (cayleyAt L.upper (h z)).re = L.centre) :
    ∃ j : ℤ, EqOn h (dilDeck L.upper L.centre L.multiplier j) (ball 0 1) := by
  obtain ⟨M, hM, hU, hL, hAxis⟩ := L.exists_translated hh hp
  have hw : ‖h z‖ < 1 := isDiskAutPlus_mapsTo_disk h hh z hz
  have hx := hAxis z hz hz_axis
  rcases endpoints_eq_or_distinct_of_intersecting_cayley_axes L.upper_norm M.upper_norm
      hw hhz_axis hx with hfix | hswap | hdiff
  · have h₁ : h L.upper = L.upper := hU.symm.trans hfix.2.symm
    have h₂ : h L.lower = L.lower := hL.symm.trans hfix.1.symm
    obtain ⟨c, hc, hC⟩ := dilation_of_fixes_endpoints L.upper_norm hh h₁ h₂
    by_contra! hn
    exact MS.IsHoloDiscCover.false_of_dilation_not_dilDeck hCover γ hs L.projects
      (isDiskAutPlus_mapsTo_disk _ L.automorphism) L.deck_projects
      L.step L.upper_norm L.multiplier_pos L.multiplier_ne_one L.change_coordinate hh hp hc hC hn
  · have h₁ : h L.upper = L.lower := hU.symm.trans hswap.1.symm
    have h₂ : h L.lower = L.upper := hL.symm.trans hswap.2.symm
    have hfree (w : ℂ) (hw : ‖w‖ < 1) : h w ≠ w := by
      intro he
      have hOn := hCover.eqOn_dilDeck_of_eq_at
        (isDiskAutPlus_mapsTo_disk _ L.automorphism) L.deck_projects L.upper_norm L.multiplier_pos
        L.change_coordinate hh hp (j := 0) hw
        (he.trans (MS.IsHoloDiscCover.dilDeck_zero L.upper_norm hw).symm)
      exact L.lower_ne_upper ((fixes_ends_of_eqOn_dilDeck L hh hOn).1.symm.trans h₂)
    exact (false_of_swaps_endpoints L.upper_norm hh hfree h₁ h₂).elim
  · obtain ⟨q, hq⟩ := L.exists_path_with_ends
    obtain ⟨r, hr⟩ := M.exists_path_with_ends
    obtain ⟨s, t, he⟩ := lifts_intersect_of_cayley_axis_crossing L.lift M.lift
      L.upper_norm M.upper_norm hw hhz_axis hx hdiff.1 hdiff.2.1 hdiff.2.2.1 hdiff.2.2.2
      q r hq hr
    exact eqOn_dilDeck_of_intersecting_simple_lifts L hCover hs hh hp
      ((hM t).symm.trans (congrArg Subtype.val he).symm)

private theorem exists_period_parameter (z : Circle) : ∃ t : ℝ, Circle.exp (2 * Real.pi * t) = z :=
  ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg z⟩

/-- The injective axis of a periodic lift projects to a simple curve
if it represents the same periodic deck action as a simple curve. -/
theorem isSimpleLoop_of_axis
    (L : DilationLift p γ) (hCover : MS.IsHoloDiscCover A p) (hs : IsSimpleLoop γ)
    (δ : C(Circle, (Aᶜ : Set X))) (K : DilationLift p δ)
    (hU : K.upper = L.upper) (hC : K.centre = L.centre) (hM : K.multiplier = L.multiplier)
    (hK : Injective K.lift)
    (hAxis : ∀ s, (cayleyAt L.upper (K.lift s)).re = L.centre) :
    IsSimpleLoop δ := by
  intro u v huv
  obtain ⟨s, rfl⟩ := exists_period_parameter u
  obtain ⟨t, rfl⟩ := exists_period_parameter v
  have hproj := (K.projects s).trans ((congrArg Subtype.val huv).trans (K.projects t).symm)
  have hsD : ‖(K.lift s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (K.lift s).2
  have htD : ‖(K.lift t : ℂ)‖ < 1 := mem_ball_zero_iff.1 (K.lift t).2
  obtain ⟨h, hh, he, hp⟩ := hCover.exists_deck hsD htD hproj
  obtain ⟨j, hj⟩ := L.eqOn_dilDeck_of_meeting_axis_translate hCover hs hh hp hsD (hAxis s)
    (by rw [he]; exact hAxis t)
  have hKstep := MS.IsHoloDiscCover.dilDeck_line K.step K.upper_norm K.multiplier_pos K.change_coordinate s j
  rw [hU, hC, hM] at hKstep
  have ht : t = s + j := hK (Subtype.ext (he.symm.trans ((hj (K.lift s).2).trans hKstep)))
  apply Circle.exp_eq_exp.2
  exact ⟨-j, by rw [ht]; push_cast; ring⟩

/-- Distinct simple classes with zero geometric intersection have
disjoint projected axes. -/
theorem disjoint_axis_representatives [T2Space X] [CompactSpace X]
    (L : DilationLift p γ) (hCover : MS.IsHoloDiscCover A p) (hA : A.Finite)
    {δ : C(Circle, (Aᶜ : Set X))} (M : DilationLift p δ)
    (hγs : IsSimpleLoop γ) (hδs : IsSimpleLoop δ) (hδe : IsEssentialLoop δ)
    (hδp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ α' : C(Circle, (Aᶜ : Set X)),
      α'.Homotopic δ ∧ ∀ θ, (α' θ : X) ∈ U)
    (hne : ¬ UnorientedHomotopic γ δ) (hzero : loopInt γ δ = 0)
    {α β : C(Circle, (Aᶜ : Set X))} (K : DilationLift p α) (N : DilationLift p β)
    (hK : ∀ s, (cayleyAt L.upper (K.lift s)).re = L.centre)
    (hN : ∀ s, (cayleyAt M.upper (N.lift s)).re = M.centre) :
    Disjoint (range α) (range β) := by
  apply Set.disjoint_left.2
  rintro _ ⟨u, rfl⟩ ⟨v, he⟩
  obtain ⟨s, rfl⟩ := exists_period_parameter u
  obtain ⟨t, rfl⟩ := exists_period_parameter v
  have hs : ‖(K.lift s : ℂ)‖ < 1 := mem_ball_zero_iff.1 (K.lift s).2
  have ht : ‖(N.lift t : ℂ)‖ < 1 := mem_ball_zero_iff.1 (N.lift t).2
  have heq := (N.projects t).trans ((congrArg Subtype.val he).trans (K.projects s).symm)
  obtain ⟨h, hh, H, hp⟩ := hCover.exists_deck ht hs heq
  obtain ⟨M', -, -, -, hAxis⟩ := M.exists_translated hh hp
  have hAxis' : (cayleyAt M'.upper (K.lift s)).re = M'.centre := by
    rw [← H]
    exact hAxis _ ht (hN t)
  have hClass (hL : M'.deck L.lower = L.lower) (hU : M'.deck L.upper = L.upper) :
      UnorientedHomotopic γ δ :=
    hCover.unorientedHomotopic_of_shared_dilation_ends hA γ δ hγs hδs hδe hδp
      L.lift M'.lift L.projects M'.projects L.automorphism M'.automorphism
      L.deck_projects M'.deck_projects L.step M'.step L.upper_norm L.multiplier_pos
      L.multiplier_ne_one L.change_coordinate hU hL
  have hF := M'.deck_fixes_ends
  rcases endpoints_eq_or_distinct_of_intersecting_cayley_axes L.upper_norm M'.upper_norm
      hs (hK s) hAxis' with hsame | hswap | hdiff
  · have hl : L.lower = M'.lower := hsame.1
    exact hne (hClass (by rw [hl]; exact hF.1) (by rw [hsame.2]; exact hF.2))
  · have hl : L.lower = M'.upper := hswap.1
    have hu : L.upper = M'.lower := hswap.2
    exact hne (hClass (by rw [hl]; exact hF.2) (by rw [hu]; exact hF.1))
  · exact loopInt_ne_zero_of_intersecting_cayley_axes γ δ L.upper_norm M'.upper_norm hs
      (hK s) hAxis' hdiff.1 hdiff.2.1 hdiff.2.2.1 hdiff.2.2.2
      (L.exists_lift_with_ends hCover) (M'.exists_lift_with_ends hCover) hzero

end Thurston.DilationLift

