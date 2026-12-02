module

public import Thurston.Modulus.CurveModulus

@[expose] public section

/-! # Topological correspondence of the two ends of an annulus -/

open Set Metric Function Topology LiZhongQC
noncomputable section

namespace Thurston

/-- Radial neighbourhoods of the inner and outer ends of an open round annulus. -/
def roundAnnulusEnd (r R : ℝ) (inner : Bool) (δ : ℝ) : Set ℂ :=
  annulus r R ∩ (if inner then {z | ‖z‖ < r + δ} else {z | R - δ < ‖z‖})

theorem roundAnnulusEnd_nonempty {r R : ℝ} (hr : 0 < r) (h : r < R) (i : Bool)
    {δ : ℝ} (hδ : 0 < δ) : (roundAnnulusEnd r R i δ).Nonempty := by
  cases i
  · let x := (max r (R - δ) + R) / 2
    have h₁ : max r (R - δ) < R := max_lt h (by linarith)
    have hx : max r (R - δ) < x := by dsimp [x]; linarith
    have hx' : x < R := by dsimp [x]; linarith
    have hpos : 0 < x := hr.trans ((le_max_left _ _).trans_lt hx)
    refine ⟨(x : ℂ), ?_⟩
    change (r < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < R) ∧ R - δ < ‖(x : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact ⟨⟨(le_max_left _ _).trans_lt hx, hx'⟩, (le_max_right _ _).trans_lt hx⟩
  · let x := (r + min R (r + δ)) / 2
    have h₁ : r < min R (r + δ) := lt_min h (by linarith)
    have hx : r < x := by dsimp [x]; linarith
    have hx' : x < min R (r + δ) := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ?_⟩
    change (r < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < R) ∧ ‖(x : ℂ)‖ < r + δ
    rw [Complex.norm_real, Real.norm_of_nonneg (hr.trans hx).le]
    exact ⟨⟨hx, hx'.trans_le (min_le_left _ _)⟩, hx'.trans_le (min_le_right _ _)⟩

theorem roundAnnulusEnd_mono {r R δ ε : ℝ} {i : Bool} (h : δ ≤ ε) :
    roundAnnulusEnd r R i δ ⊆ roundAnnulusEnd r R i ε := by
  cases i
  · exact fun _ hz => ⟨hz.1, (sub_le_sub_left h _).trans_lt hz.2⟩
  · exact fun _ hz => ⟨hz.1, hz.2.trans_le (add_le_add le_rfl h)⟩

private theorem roundAnnulusEnd_disjoint {r R δ ε : ℝ} {i j : Bool} (hij : i ≠ j)
    (h : δ + ε ≤ R - r) :
    Disjoint (roundAnnulusEnd r R i δ) (roundAnnulusEnd r R j ε) := by
  cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true,
    Bool.true_eq_false, not_false_eq_true] at hij
  · exact disjoint_left.2 fun z hz hw => by
      have h₁ : R - δ < ‖z‖ := hz.2
      have h₂ : ‖z‖ < r + ε := hw.2
      linarith
  · exact disjoint_left.2 fun z hz hw => by
      have h₁ : ‖z‖ < r + δ := hz.2
      have h₂ : R - ε < ‖z‖ := hw.2
      linarith

private theorem exists_roundAnnulusEnd_disjoint_of_compact {r R : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hsub : K ⊆ annulus r R) (i : Bool) :
    ∃ δ > 0, Disjoint (roundAnnulusEnd r R i δ) K := by
  rcases K.eq_empty_or_nonempty with rfl | hNe
  · exact ⟨1, one_pos, disjoint_empty _⟩
  cases i
  · obtain ⟨z, hz, hZ⟩ := hK.exists_isMaxOn hNe continuous_norm.continuousOn
    refine ⟨R - ‖z‖, sub_pos.2 (hsub hz).2, disjoint_left.2 fun w hw hwK => ?_⟩
    have h₁ : R - (R - ‖z‖) < ‖w‖ := hw.2
    have h₂ : ‖w‖ ≤ ‖z‖ := hZ hwK
    linarith
  · obtain ⟨z, hz, hZ⟩ := hK.exists_isMinOn hNe continuous_norm.continuousOn
    refine ⟨‖z‖ - r, sub_pos.2 (hsub hz).1, disjoint_left.2 fun w hw hwK => ?_⟩
    have h₁ : ‖w‖ < r + (‖z‖ - r) := hw.2
    have h₂ : ‖z‖ ≤ ‖w‖ := hZ hwK
    linarith

/-- A homeomorphism to a round annulus pairs a nested family of
neighbourhoods of its two ends with the two radial ends. A sufficient
description of the end neighbourhoods is that they escape every
compact subset and leave a compact complement. -/
theorem exists_roundAnnulusEnd_correspondence
    {W : Set ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : IsHomeomorphOnto f W (annulus r R))
    (U : Bool → ℝ → Set ℂ)
    (hSub : ∀ i δ, U i δ ⊆ W)
    (hMono : ∀ i {δ ε}, δ ≤ ε → U i δ ⊆ U i ε)
    (hNe : ∀ i δ, 0 < δ → (U i δ).Nonempty)
    (hCon : ∀ i δ, 0 < δ → IsPreconnected (U i δ))
    (hCore : ∀ δ ε, 0 < δ → 0 < ε → IsCompact (W \ (U false δ ∪ U true ε)))
    (hAway : ∀ i {K : Set ℂ}, IsCompact K → K ⊆ W → ∃ δ > 0, Disjoint (U i δ) K) :
    ∃ p : Bool → Bool, Function.Injective p ∧
      (∀ i δ, 0 < δ → ∃ ε > 0, MapsTo f (U i ε) (roundAnnulusEnd r R (p i) δ)) ∧
      ∀ i δ, 0 < δ → ∃ ε > 0, roundAnnulusEnd r R (p i) ε ⊆ f '' U i δ := by
  classical
  let A := annulus r R
  let g := invFunOn f W
  have hFA : f '' W = A := hf.2.2.1
  have hF (x : ℂ) (hx : x ∈ W) : f x ∈ A := hFA ▸ mem_image_of_mem f hx
  have hG (x : ℂ) (hx : x ∈ A) : g x ∈ W := by
    apply invFunOn_mem
    change x ∈ f '' W
    exact hFA.symm ▸ hx
  have hFg (x : ℂ) (hx : x ∈ A) : f (g x) = x := by
    apply invFunOn_eq
    change x ∈ f '' W
    exact hFA.symm ▸ hx
  have hGF (x : ℂ) (hx : x ∈ W) : g (f x) = x := hf.2.1.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g A := hf.2.2.2
  have hNear (i : Bool) (δ : ℝ) (hδ : 0 < δ) (hδR : δ + δ ≤ R - r) :
      ∃ j ε, 0 < ε ∧ MapsTo f (U i ε) (roundAnnulusEnd r R j δ) := by
    let K := {z : ℂ | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ R - δ}
    have hK : IsCompact K := by
      apply (isCompact_closedBall (0 : ℂ) (R - δ)).of_isClosed_subset
      · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      · exact fun z hz => mem_closedBall_zero_iff.2 hz.2
    have hKA : K ⊆ A := fun z hz => ⟨by have := hz.1; linarith, by have := hz.2; linarith⟩
    obtain ⟨ε, hε, hDis⟩ := hAway i (hK.image_of_continuousOn (hgc.mono hKA))
      (image_subset_iff.2 fun z hz => hG z (hKA hz))
    have hMiss (x : ℂ) (hx : x ∈ U i ε) : f x ∉ K := by
      intro h
      exact disjoint_left.1 hDis hx ⟨f x, h, hGF x (hSub _ _ hx)⟩
    let L := roundAnnulusEnd r R true δ
    let H := roundAnnulusEnd r R false δ
    have hL : IsOpen L := (isOpen_annulus r R).inter (isOpen_lt continuous_norm continuous_const)
    have hH : IsOpen H := (isOpen_annulus r R).inter (isOpen_lt continuous_const continuous_norm)
    have hIm : f '' U i ε ⊆ L ∪ H := by
      rintro _ ⟨x, hx, rfl⟩
      have hy := hF x (hSub _ _ hx)
      have hz := hMiss x hx
      by_cases hleft : ‖f x‖ < r + δ
      · exact Or.inl ⟨hy, hleft⟩
      · exact Or.inr ⟨hy, lt_of_not_ge fun h => hz ⟨not_lt.mp hleft, h⟩⟩
    have hConn := (hCon i ε hε).image f (hf.1.mono (hSub i ε))
    obtain ⟨x, hx⟩ := (hNe i ε hε).image f
    rcases hIm hx with h | h
    · exact ⟨true, ε, hε, image_subset_iff.1
        (hConn.subset_left_of_subset_union hL hH
          (roundAnnulusEnd_disjoint (by decide) hδR) hIm ⟨x, hx, h⟩)⟩
    · exact ⟨false, ε, hε, image_subset_iff.1
        (hConn.subset_left_of_subset_union hH hL
          (roundAnnulusEnd_disjoint (by decide) hδR) (union_comm H L ▸ hIm) ⟨x, hx, h⟩)⟩
  let b := (R - r) / 3
  have hb : 0 < b := by dsimp [b]; linarith
  have hbR : b + b ≤ R - r := by dsimp [b]; linarith
  choose p a ha hpa using fun i => hNear i b hb hbR
  have hFix (i : Bool) (δ : ℝ) (hδ : 0 < δ) :
      ∃ ε > 0, MapsTo f (U i ε) (roundAnnulusEnd r R (p i) δ) := by
    let t := min δ b
    have ht : 0 < t := lt_min hδ hb
    have htR : t + t ≤ R - r := (add_le_add (min_le_right _ _) (min_le_right _ _)).trans hbR
    obtain ⟨j, ε, hε, hj⟩ := hNear i t ht htR
    let e := min ε (a i)
    have he : 0 < e := lt_min hε (ha i)
    have hJ : j = p i := by
      by_contra hneq
      obtain ⟨x, hx⟩ := hNe i e he
      exact disjoint_left.1 (roundAnnulusEnd_disjoint (δ := t) (ε := b) hneq
        ((add_le_add (min_le_right _ _) le_rfl).trans hbR))
        (hj (hMono _ (min_le_left _ _) hx)) (hpa i (hMono _ (min_le_right _ _) hx))
    subst j
    exact ⟨ε, hε, fun _ hz => roundAnnulusEnd_mono (min_le_left _ _) (hj hz)⟩
  have hK (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
      ∃ K : Set ℂ, IsCompact K ∧ K ⊆ A ∧
        A ⊆ K ∪ (f '' U false δ ∪ f '' U true ε) := by
    let C := W \ (U false δ ∪ U true ε)
    refine ⟨f '' C, (hCore _ _ hδ hε).image_of_continuousOn (hf.1.mono sdiff_subset),
      image_subset_iff.2 fun x hx => hF x hx.1, ?_⟩
    intro y hy
    let x := g y
    have hx := hG y hy
    have hxy := hFg y hy
    by_cases h : x ∈ U false δ ∪ U true ε
    · rcases h with h | h
      · exact Or.inr (Or.inl ⟨x, h, hxy⟩)
      · exact Or.inr (Or.inr ⟨x, h, hxy⟩)
    · exact Or.inl ⟨x, ⟨hx, h⟩, hxy⟩
  have hDiff : p false ≠ p true := by
    intro heq
    obtain ⟨K, hKc, hKA, hC⟩ := hK (a false) (a true) (ha false) (ha true)
    obtain ⟨d, hd, hDis⟩ := exists_roundAnnulusEnd_disjoint_of_compact hKc hKA (Bool.not (p false))
    let t := min d b
    have ht : 0 < t := lt_min hd hb
    obtain ⟨x, hx⟩ := roundAnnulusEnd_nonempty hr hrR (Bool.not (p false)) ht
    have hne : Bool.not (p false) ≠ p false := by cases p false <;> decide
    have hD := roundAnnulusEnd_disjoint (δ := t) (ε := b) hne
      ((add_le_add (min_le_right _ _) le_rfl).trans hbR)
    rcases hC hx.1 with hk | (h | h)
    · exact disjoint_left.1 hDis (roundAnnulusEnd_mono (min_le_left _ _) hx) hk
    · exact disjoint_left.1 hD hx (image_subset_iff.2 (hpa false) h)
    · exact disjoint_left.1 hD hx (heq ▸ image_subset_iff.2 (hpa true) h)
  have hInj : Function.Injective p := by
    intro i j h
    cases i <;> cases j <;> try rfl
    · exact (hDiff h).elim
    · exact (hDiff h.symm).elim
  refine ⟨p, hInj, hFix, ?_⟩
  have hBack (i : Bool) (δ : ℝ) (hδ : 0 < δ) :
      ∃ ε > 0, roundAnnulusEnd r R (p i) ε ⊆ f '' U i δ := by
    obtain ⟨K, hKc, hKA, hC⟩ := hK (if i then a false else δ)
      (if i then δ else a true) (by cases i <;> simp [hδ, ha])
      (by cases i <;> simp [hδ, ha])
    obtain ⟨d, hd, hdC⟩ := exists_roundAnnulusEnd_disjoint_of_compact hKc hKA (p i)
    let ε := min d b
    have hε : 0 < ε := lt_min hd hb
    refine ⟨ε, hε, ?_⟩
    intro x hx
    have hLarge : x ∉ K := fun h => disjoint_left.1 hdC (roundAnnulusEnd_mono (min_le_left _ _) hx) h
    rcases (hC hx.1).resolve_left hLarge with h | h
    · cases i
      · exact h
      · have hJ := roundAnnulusEnd_disjoint (δ := ε) (ε := b) hDiff.symm
          ((add_le_add (min_le_right _ _) le_rfl).trans hbR)
        exact (disjoint_left.1 hJ hx (image_subset_iff.2 (hpa false) h)).elim
    · cases i
      · have hJ := roundAnnulusEnd_disjoint (δ := ε) (ε := b) hDiff
          ((add_le_add (min_le_right _ _) le_rfl).trans hbR)
        exact (disjoint_left.1 hJ hx (image_subset_iff.2 (hpa true) h)).elim
      · exact h
  exact hBack

end Thurston
