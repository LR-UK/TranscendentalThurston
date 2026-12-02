module

public import Thurston.Topology.RingRegion
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-! # The two halves of an embedded annulus lie on opposite sides of its middle curve

Let `f` be continuous and injective on the round annulus `a < |z| < b`, and let `C` be the image of
the middle circle `|z| = ρ`, assumed to be a Jordan curve.

**Theorem** (`annulus_halves_opposite_sides`). The images of `a < |z| < ρ` and `ρ < |z| < b`
lie on opposite sides of `C`: one inside, `filledHull C \ C`, and the other outside,
`(filledHull C)ᶜ`.

**Proof.** Each half is connected and misses `C` by injectivity, so it lies in one complementary
component of `C`. The image of the annulus is open (invariance of domain, Tau Ceti), hence a
neighbourhood of a point of `C`. Every point of `C` is a limit of inside points and of outside
points (`closure_filledHull_sdiff`, `closure_compl_filledHull`). So the image meets both sides,
and the two halves are on different sides.
-/

open Set Metric Topology TauCeti

noncomputable section

namespace Thurston

/-- A connected set missing a Jordan curve lies inside or outside it. -/
theorem inside_or_outside {C D : Set ℂ} (hC : IsJordanCurve C) (hD : IsPreconnected D)
    (hDC : Disjoint D C) : D ⊆ filledHull C \ C ∨ D ⊆ (filledHull C)ᶜ := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Or.inl (empty_subset _)
  have hpC : p ∉ C := disjoint_left.1 hDC hp
  have hsub : D ⊆ connectedComponentIn Cᶜ p :=
    hD.subset_connectedComponentIn hp fun z hz hzC => disjoint_left.1 hDC hz hzC
  rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl hpC with h | h
  · exact Or.inl (h ▸ hsub)
  · exact Or.inr (h ▸ hsub)

theorem isPreconnected_annulus_image {f : ℂ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hf : ContinuousOn f (LiZhongQC.annulus a b)) :
    IsPreconnected (f '' LiZhongQC.annulus a b) := by
  have hconn : IsPreconnected (LiZhongQC.annulus a b) := by
    have := (LiZhongQC.isOpen_annulus a b)
    -- the annulus is the image of the connected set `(a, b) × ℝ` under polar coordinates
    have hpre : LiZhongQC.annulus a b =
        (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
      ext z
      constructor
      · intro hz
        have hz0 : z ≠ 0 := fun h => by
          have := hz.1; rw [h, norm_zero] at this; linarith
        refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz.1, hz.2⟩, mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I z
      · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
        have hr0 : 0 < r := ha.trans hr.1
        show a < ‖_‖ ∧ ‖_‖ < b
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
        exact hr
    rw [hpre]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  exact hconn.image f hf

/-- **The two halves of an embedded annulus lie on opposite sides of the middle curve.** -/
theorem annulus_halves_opposite_sides {f : ℂ → ℂ} {a ρ b : ℝ} (ha : 0 < a) (haρ : a < ρ)
    (hρb : ρ < b) (hf : ContinuousOn f (LiZhongQC.annulus a b))
    (hinj : InjOn f (LiZhongQC.annulus a b)) (hC : IsJordanCurve (f '' sphere 0 ρ)) :
    (f '' LiZhongQC.annulus a ρ ⊆ filledHull (f '' sphere 0 ρ) \ f '' sphere 0 ρ ∧
      f '' LiZhongQC.annulus ρ b ⊆ (filledHull (f '' sphere 0 ρ))ᶜ) ∨
    (f '' LiZhongQC.annulus a ρ ⊆ (filledHull (f '' sphere 0 ρ))ᶜ ∧
      f '' LiZhongQC.annulus ρ b ⊆ filledHull (f '' sphere 0 ρ) \ f '' sphere 0 ρ) := by
  set C := f '' sphere 0 ρ with hCdef
  have hsub₁ : LiZhongQC.annulus a ρ ⊆ LiZhongQC.annulus a b := fun z hz => ⟨hz.1, hz.2.trans hρb⟩
  have hsub₂ : LiZhongQC.annulus ρ b ⊆ LiZhongQC.annulus a b := fun z hz => ⟨haρ.trans hz.1, hz.2⟩
  have hsph : sphere (0 : ℂ) ρ ⊆ LiZhongQC.annulus a b := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz; exact ⟨hz ▸ haρ, hz ▸ hρb⟩
  -- the halves miss `C`
  have hdisj : ∀ {S : Set ℂ}, S ⊆ LiZhongQC.annulus a b → (∀ z ∈ S, ‖z‖ ≠ ρ) →
      Disjoint (f '' S) C := fun {S} hS hSρ => by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have := hinj (hsph hw) (hS hz) hwz
    rw [mem_sphere_zero_iff_norm] at hw
    exact hSρ z hz (this ▸ hw)
  have hd₁ := hdisj hsub₁ fun z hz h => by have := hz.2; linarith
  have hd₂ := hdisj hsub₂ fun z hz h => by have := hz.1; linarith
  have hc₁ := isPreconnected_annulus_image ha haρ (hf.mono hsub₁)
  have hc₂ := isPreconnected_annulus_image (ha.trans haρ) hρb (hf.mono hsub₂)
  -- the image is a neighbourhood of a point of `C`
  have hρ0 : 0 < ρ := ha.trans haρ
  set p := f (ρ : ℂ)
  have hpC : p ∈ C := ⟨ρ, by simp [abs_of_pos hρ0], rfl⟩
  have himg_open : IsOpen (f '' LiZhongQC.annulus a b) :=
    (LiZhongQC.isOpen_annulus a b).image_of_continuousOn_of_injOn (M := ℂ) (E := ℂ) (F := ℂ)
      hf hinj rfl
  have hU : f '' LiZhongQC.annulus a b ∈ 𝓝 p :=
    himg_open.mem_nhds ⟨ρ, hsph (by simp [abs_of_pos hρ0]), rfl⟩
  have hin : (f '' LiZhongQC.annulus a b ∩ (filledHull C \ C)).Nonempty := by
    have : p ∈ closure (filledHull C \ C) := by
      rw [hC.closure_filledHull_sdiff]; exact subset_filledHull hpC
    exact mem_closure_iff_nhds.1 this _ hU
  have hout : (f '' LiZhongQC.annulus a b ∩ (filledHull C)ᶜ).Nonempty := by
    have : p ∈ closure (filledHull C)ᶜ := by
      rw [hC.closure_compl_filledHull]; exact fun h => h.2 hpC
    exact mem_closure_iff_nhds.1 this _ hU
  -- a point of the image off `C` lies in one of the halves
  have hsplit : ∀ q ∈ f '' LiZhongQC.annulus a b, q ∉ C →
      q ∈ f '' LiZhongQC.annulus a ρ ∨ q ∈ f '' LiZhongQC.annulus ρ b := by
    rintro _ ⟨z, hz, rfl⟩ hzC
    rcases lt_trichotomy ‖z‖ ρ with h | h | h
    · exact Or.inl ⟨z, ⟨hz.1, h⟩, rfl⟩
    · exact absurd ⟨z, by rw [mem_sphere_zero_iff_norm]; exact h, rfl⟩ hzC
    · exact Or.inr ⟨z, ⟨h, hz.2⟩, rfl⟩
  have hdis_io : Disjoint (filledHull C \ C) (filledHull C)ᶜ :=
    disjoint_left.2 fun x hx hx' => hx' hx.1
  obtain ⟨qi, hqiU, hqi⟩ := hin
  obtain ⟨qo, hqoU, hqo⟩ := hout
  rcases inside_or_outside hC hc₁ hd₁ with h₁ | h₁ <;>
    rcases inside_or_outside hC hc₂ hd₂ with h₂ | h₂
  · -- both inside: no outside point
    exfalso
    rcases hsplit qo hqoU (fun h => hqo (subset_filledHull h)) with h | h
    · exact disjoint_left.1 hdis_io (h₁ h) hqo
    · exact disjoint_left.1 hdis_io (h₂ h) hqo
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₁, h₂⟩
  · -- both outside: no inside point
    exfalso
    rcases hsplit qi hqiU hqi.2 with h | h
    · exact disjoint_left.1 hdis_io hqi (h₁ h)
    · exact disjoint_left.1 hdis_io hqi (h₂ h)

end Thurston
