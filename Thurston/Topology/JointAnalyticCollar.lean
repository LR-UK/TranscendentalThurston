module

public import Thurston.Topology.ExtendedCollaredAnnulus
public import Thurston.Topology.NormalizeRoundCollar
public import Thurston.Topology.BandAnnulus
public import Thurston.Topology.RingSubset
public import Thurston.Topology.AnnulusWinding

@[expose] public section

/-! # Joint collar coordinates for nested analytic Jordan curves -/

open Set Function Metric Topology TauCeti LiZhongQC

noncomputable section

namespace Thurston

private theorem exists_planarAnnularCollar_of_sided {W : Set ℂ} {f : ℂ → ℂ} {a ρ b : ℝ}
    (ha : 0 < a) (haρ : a < ρ) (hρb : ρ < b)
    (hd : DifferentiableOn ℂ f (annulus a b)) (hi : InjOn f (annulus a b))
    (direct : Bool)
    (hSide : ∀ z ∈ annulus a b, f z ∈ W ↔ if direct then ρ < ‖z‖ else ‖z‖ < ρ) :
    ∃ D : PlanarAnnularCollar W (f '' sphere 0 ρ),
      D.e '' annulus D.low D.high ⊆ f '' annulus a b := by
  obtain ⟨l, u, hl, hl₁, hu₁, g, hgd, hgi, hgm, hgS, hgside⟩ :=
    exists_normalized_round_collar ha haρ hρb direct
  refine ⟨⟨l, u, hl, hl₁, hu₁, f ∘ g, hd.comp hgd hgm, hi.comp hgi hgm, ?_, ?_⟩, ?_⟩
  · exact (image_image f g (sphere (0 : ℂ) 1)).symm.trans (congrArg (fun s => f '' s) hgS)
  · exact fun z hz => (hSide (g z) (hgm hz)).trans (hgside z hz)
  · exact (image_image f g (annulus l u)).symm.subset.trans (image_mono hgm.image_subset)

private theorem exists_outer_planarAnnularCollar
    {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I) (hn : I ⊆ filledHull O \ O)
    {f : ℂ → ℂ} {a ρ b : ℝ} (ha : 0 < a) (haρ : a < ρ) (hρb : ρ < b)
    (hd : DifferentiableOn ℂ f (annulus a b)) (hi : InjOn f (annulus a b))
    (hOeq : f '' sphere 0 ρ = O) (hDis : Disjoint (f '' annulus a b) I) :
    ∃ D : PlanarAnnularCollar (ringRegion O I) O,
      D.e '' annulus D.low D.high ⊆ f '' annulus a b := by
  have hSO : sphere (0 : ℂ) ρ ⊆ annulus a b := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ haρ, hz ▸ hρb⟩
  have hOC : O ⊆ f '' annulus a b := hOeq.symm.subset.trans (image_mono hSO)
  have hOutside : f '' annulus a b ⊆ (filledHull I)ᶜ := by
    rcases inside_or_outside hI (isPreconnected_annulus_image ha (haρ.trans hρb) hd.continuousOn)
      hDis with hh | hh
    · obtain ⟨z, hz⟩ := hO.nonempty
      exact ((filledHull_subset_inside hO hI hn (hh (hOC hz)).1).2 hz).elim
    · exact hh
  have hJ : IsJordanCurve (f '' sphere 0 ρ) := hOeq.symm ▸ hO
  have hs := annulus_halves_opposite_sides ha haρ hρb hd.continuousOn hi hJ
  rw [hOeq] at hs
  have hW (z : ℂ) (hz : z ∈ annulus a b) : f z ∈ ringRegion O I ↔ f z ∈ filledHull O \ O :=
    ⟨fun h => h.1, fun h => ⟨h, hOutside (mem_image_of_mem f hz)⟩⟩
  have hEq (z : ℂ) (hz : ‖z‖ = ρ) : f z ∈ O :=
    hOeq.subset (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hz))
  suffices ∃ D : PlanarAnnularCollar (ringRegion O I) (f '' sphere 0 ρ),
      D.e '' annulus D.low D.high ⊆ f '' annulus a b by
    obtain ⟨D, hD⟩ := this
    subst O
    exact ⟨D, hD⟩
  rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · apply exists_planarAnnularCollar_of_sided ha haρ hρb hd hi false
    intro z hz
    refine (hW z hz).trans ⟨?_, fun h => hL (mem_image_of_mem f ⟨hz.1, h⟩)⟩
    intro h
    rcases lt_trichotomy ‖z‖ ρ with hh | hh | hh
    · exact hh
    · exact (h.2 (hEq z hh)).elim
    · exact (hR (mem_image_of_mem f ⟨hh, hz.2⟩) h.1).elim
  · apply exists_planarAnnularCollar_of_sided ha haρ hρb hd hi true
    intro z hz
    refine (hW z hz).trans ⟨?_, fun h => hR (mem_image_of_mem f ⟨h, hz.2⟩)⟩
    intro h
    rcases lt_trichotomy ‖z‖ ρ with hh | hh | hh
    · exact (hL (mem_image_of_mem f ⟨hz.1, hh⟩) h.1).elim
    · exact (h.2 (hEq z hh)).elim
    · exact hh

private theorem exists_inner_planarAnnularCollar
    {O I : Set ℂ} (hO : IsJordanCurve O) (hI : IsJordanCurve I) (hn : I ⊆ filledHull O \ O)
    {f : ℂ → ℂ} {a ρ b : ℝ} (ha : 0 < a) (haρ : a < ρ) (hρb : ρ < b)
    (hd : DifferentiableOn ℂ f (annulus a b)) (hi : InjOn f (annulus a b))
    (hIeq : f '' sphere 0 ρ = I) (hDis : Disjoint (f '' annulus a b) O) :
    ∃ D : PlanarAnnularCollar (ringRegion O I) I,
      D.e '' annulus D.low D.high ⊆ f '' annulus a b := by
  have hSI : sphere (0 : ℂ) ρ ⊆ annulus a b := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ haρ, hz ▸ hρb⟩
  have hIC : I ⊆ f '' annulus a b := hIeq.symm.subset.trans (image_mono hSI)
  have hInside : f '' annulus a b ⊆ filledHull O \ O := by
    rcases inside_or_outside hO (isPreconnected_annulus_image ha (haρ.trans hρb) hd.continuousOn)
      hDis with hh | hh
    · exact hh
    · obtain ⟨z, hz⟩ := hI.nonempty
      exact (hh (hIC hz) (hn hz).1).elim
  have hJ : IsJordanCurve (f '' sphere 0 ρ) := hIeq.symm ▸ hI
  have hs := annulus_halves_opposite_sides ha haρ hρb hd.continuousOn hi hJ
  rw [hIeq] at hs
  have hW (z : ℂ) (hz : z ∈ annulus a b) : f z ∈ ringRegion O I ↔ f z ∉ filledHull I :=
    ⟨fun h => h.2, fun h => ⟨hInside (mem_image_of_mem f hz), h⟩⟩
  have hEq (z : ℂ) (hz : ‖z‖ = ρ) : f z ∈ filledHull I :=
    subset_filledHull (hIeq.subset (mem_image_of_mem f (mem_sphere_zero_iff_norm.2 hz)))
  suffices ∃ D : PlanarAnnularCollar (ringRegion O I) (f '' sphere 0 ρ),
      D.e '' annulus D.low D.high ⊆ f '' annulus a b by
    obtain ⟨D, hD⟩ := this
    subst I
    exact ⟨D, hD⟩
  rcases hs with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · apply exists_planarAnnularCollar_of_sided ha haρ hρb hd hi true
    intro z hz
    refine (hW z hz).trans ⟨?_, fun h => hR (mem_image_of_mem f ⟨h, hz.2⟩)⟩
    intro h
    rcases lt_trichotomy ‖z‖ ρ with hh | hh | hh
    · exact (h (hL (mem_image_of_mem f ⟨hz.1, hh⟩)).1).elim
    · exact (h (hEq z hh)).elim
    · exact hh
  · apply exists_planarAnnularCollar_of_sided ha haρ hρb hd hi false
    intro z hz
    refine (hW z hz).trans ⟨?_, fun h => hL (mem_image_of_mem f ⟨hz.1, h⟩)⟩
    intro h
    rcases lt_trichotomy ‖z‖ ρ with hh | hh | hh
    · exact hh
    · exact (h (hEq z hh)).elim
    · exact (h (hR (mem_image_of_mem f ⟨hh, hz.2⟩)).1).elim

/-- Two nested analytic Jordan curves admit a single round conformal chart
extending past both curves. -/
theorem exists_joint_analytic_collar {V : Set ℂ} (hVo : IsOpen V)
    (a ρ b : Bool → ℝ) (ha : ∀ i, 0 < a i) (haρ : ∀ i, a i < ρ i) (hρb : ∀ i, ρ i < b i)
    (f : Bool → ℂ → ℂ) (hd : ∀ i, DifferentiableOn ℂ (f i) (annulus (a i) (b i)))
    (hi : ∀ i, InjOn (f i) (annulus (a i) (b i)))
    (hc : ∀ i, IsJordanCurve (f i '' sphere 0 (ρ i)))
    (hn : f true '' sphere 0 (ρ true) ⊆
      filledHull (f false '' sphere 0 (ρ false)) \ (f false '' sphere 0 (ρ false)))
    (hj : Disjoint (f false '' annulus (a false) (b false)) (f true '' annulus (a true) (b true)))
    (hV : ringRegion (f false '' sphere 0 (ρ false)) (f true '' sphere 0 (ρ true)) ∪
      (f false '' sphere 0 (ρ false)) ∪ (f true '' sphere 0 (ρ true)) ⊆ V) :
    ∃ p : Bool → Bool, Function.Injective p ∧ ∃ l R u : ℝ, 0 < l ∧ l < 1 ∧ 1 < R ∧ R < u ∧
      ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (annulus l u) ∧ InjOn E (annulus l u) ∧
        MapsTo E (annulus l u) V ∧
        ∀ i, E '' sphere 0 (if p i then (1 : ℝ) else R) = f i '' sphere 0 (ρ i) := by
  let C (i : Bool) := f i '' sphere 0 (ρ i)
  let W := ringRegion (C false) (C true)
  have hS (i : Bool) : sphere (0 : ℂ) (ρ i) ⊆ annulus (a i) (b i) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ haρ i, hz ▸ hρb i⟩
  obtain ⟨O, hO⟩ := exists_outer_planarAnnularCollar (hc false) (hc true) hn
    (ha false) (haρ false) (hρb false) (hd false) (hi false) rfl
    (hj.mono_right (image_mono (hS true)))
  obtain ⟨I, hI⟩ := exists_inner_planarAnnularCollar (hc false) (hc true) hn
    (ha true) (haρ true) (hρb true) (hd true) (hi true) rfl
    (hj.symm.mono_right (image_mono (hS false)))
  let D : ∀ i, PlanarAnnularCollar W (C i) := fun i => Bool.rec O I i
  have hNe : W.Nonempty := (show (O.innerNeighborhood 1).Nonempty from by
      obtain ⟨t, ht, ht'⟩ := exists_between (show 1 < min O.high (1 + 1) from
        lt_min O.one_lt_high (by norm_num))
      refine ⟨O.e (t : ℂ), (t : ℂ), ?_, rfl⟩
      show 1 < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < min O.high (1 + 1)
      simpa only [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans ht).le] using And.intro ht ht').mono (O.innerNeighborhood_subset 1)
  have hDC := isDoublyConnected_ringRegion (hc false) (hc true) hn hNe
  have hND := ringRegion_nondegenerate (hc false) (hc true) hn
  have hK : IsCompact (W ∪ C false ∪ C true) := by
    have heq : W ∪ C false ∪ C true = filledHull (C false) \ (filledHull (C true) \ C true) := by
      have hN := filledHull_subset_inside (hc false) (hc true) hn
      ext z
      constructor
      · rintro ((⟨⟨hz, hzo⟩, hzi⟩ | hz) | hz)
        · exact ⟨hz, fun h => hzi h.1⟩
        · exact ⟨subset_filledHull hz, fun h => (hN h.1).2 hz⟩
        · exact ⟨(hn hz).1, fun h => h.2 hz⟩
      · intro hz
        by_cases hI : z ∈ C true
        · exact Or.inr hI
        by_cases hO : z ∈ C false
        · exact Or.inl (Or.inr hO)
        · exact Or.inl (Or.inl ⟨⟨hz.1, hO⟩, fun h => hz.2 ⟨h, hI⟩⟩)
    rw [heq]
    apply (isCompact_filledHull_of_isJordanCurve (hc false)).diff
    rw [← (hc true).interior_filledHull]
    exact isOpen_interior
  obtain ⟨r, s, hr, hrs, hRS⟩ := thm2_1_canonical_form_annulus hDC hND
  obtain ⟨F, hF⟩ := hRS
  let R := s / r
  have hR : 1 < R := (one_lt_div hr).2 hrs
  let g (z : ℂ) := (r : ℂ)⁻¹ * z
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hgn (z : ℂ) : ‖g z‖ = ‖z‖ / r := by
    dsimp [g]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, div_eq_mul_inv, mul_comm]
  have hg : IsConformalOnto g (annulus r s) (annulus 1 R) := by
    refine ⟨((differentiable_const _).mul differentiable_id).differentiableOn,
      fun _ _ _ _ hh => mul_left_cancel₀ (inv_ne_zero hrC) hh, ?_⟩
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change 1 < ‖g w‖ ∧ ‖g w‖ < s / r
      rw [hgn, div_lt_div_iff_of_pos_right hr]
      exact ⟨(one_lt_div hr).2 hw.1, hw.2⟩
    · intro hz
      have hzn : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      refine ⟨(r : ℂ) * z, ?_, ?_⟩
      · change r < ‖(r : ℂ) * z‖ ∧ ‖(r : ℂ) * z‖ < s
        rw [hzn]
        refine ⟨?_, ?_⟩
        · simpa only [mul_one] using mul_lt_mul_of_pos_left hz.1 hr
        · rw [mul_comm]
          exact (lt_div_iff₀ hr).1 hz.2
      · simp [g, inv_mul_cancel_left₀ hrC]
  have hGF := hg.comp hF
  have hGFtop : IsHomeomorphOnto (g ∘ F) W (annulus 1 R) :=
    ⟨hGF.1.continuousOn, hGF.2.1, hGF.2.2, (hGF.symm hDC.1).1.continuousOn⟩
  obtain ⟨p, hp, l, u, hl, hl₁, hRu, E, hEd, hEi, hEm, hES⟩ :=
    exists_extended_collared_annulus D hDC.1 hVo hK hV (hj.mono hO hI) hR hGFtop hGF.1
  exact ⟨p, hp, l, R, u, hl, hl₁, hR, hRu, E, hEd, hEi, hEm, hES⟩

/-- Disjoint analytic collars enclosing the centre of a round annulus
admit joint holomorphic coordinates contained in that annulus. -/
theorem exists_joint_analytic_collar_of_enclosing {r s : ℝ} (hr : 0 ≤ r)
    (a ρ b : Bool → ℝ) (ha : ∀ i, 0 < a i) (haρ : ∀ i, a i < ρ i) (hρb : ∀ i, ρ i < b i)
    (f : Bool → ℂ → ℂ) (hd : ∀ i, DifferentiableOn ℂ (f i) (annulus (a i) (b i)))
    (hi : ∀ i, InjOn (f i) (annulus (a i) (b i)))
    (hc : ∀ i, IsJordanCurve (f i '' sphere 0 (ρ i)))
    (h0 : ∀ i, (0 : ℂ) ∈ filledHull (f i '' sphere 0 (ρ i)))
    (hj : Disjoint (f false '' annulus (a false) (b false)) (f true '' annulus (a true) (b true)))
    (hm : ∀ i, MapsTo (f i) (annulus (a i) (b i)) (annulus r s)) :
    ∃ p : Bool → Bool, Function.Injective p ∧ ∃ l R u : ℝ, 0 < l ∧ l < 1 ∧ 1 < R ∧ R < u ∧
      ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (annulus l u) ∧ InjOn E (annulus l u) ∧
        MapsTo E (annulus l u) (annulus r s) ∧
        ∀ i, E '' sphere 0 (if p i then (1 : ℝ) else R) = f i '' sphere 0 (ρ i) := by
  let C (i : Bool) := f i '' sphere 0 (ρ i)
  have hS (i : Bool) : sphere (0 : ℂ) (ρ i) ⊆ annulus (a i) (b i) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨hz ▸ haρ i, hz ▸ hρb i⟩
  have hC (i : Bool) : C i ⊆ f i '' annulus (a i) (b i) := image_mono (hS i)
  have hA (i : Bool) : C i ⊆ annulus r s := (hC i).trans (hm i).image_subset
  have hAll (i j : Bool) : ringRegion (C i) (C j) ∪ C i ∪ C j ⊆ annulus r s :=
    union_subset (union_subset (ringRegion_subset_annulus hr (hc i) (hc j) (hA i) (hA j) (h0 j))
      (hA i)) (hA j)
  rcases jordan_nested_of_disjoint (hc false) (hc true) (hj.mono (hC false) (hC true))
      (h0 false) (h0 true) with hn | hn
  · exact exists_joint_analytic_collar (isOpen_annulus _ _) a ρ b ha haρ hρb f hd hi hc hn hj
      (hAll false true)
  · obtain ⟨p, hp, l, R, u, hl, hl₁, hR, hRu, E, hEd, hEi, hEm, hES⟩ :=
      exists_joint_analytic_collar (isOpen_annulus _ _) (a ∘ Bool.not) (ρ ∘ Bool.not) (b ∘ Bool.not)
        (fun i => ha (!i)) (fun i => haρ (!i)) (fun i => hρb (!i)) (f ∘ Bool.not)
        (fun i => hd (!i)) (fun i => hi (!i)) (fun i => hc (!i)) hn hj.symm (hAll true false)
    refine ⟨p ∘ Bool.not, hp.comp (by intro i j h; cases i <;> cases j <;> simp_all), l, R, u, hl,
      hl₁, hR, hRu, E, hEd, hEi, hEm, ?_⟩
    intro i
    cases i
    · exact hES true
    · exact hES false

end Thurston
