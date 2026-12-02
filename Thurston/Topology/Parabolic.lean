module

public import Thurston.Topology.Horocycle

@[expose] public section

/-! # A parabolic deck element comes from a peripheral loop

Let `X` be a compact Riemann surface, `A ⊆ X` finite, and `π` a holomorphic disc cover of
`X ∖ A`. Let `γ` be a loop in `X ∖ A` with periodic lift `Γ` whose deck element `G` acts in
Cayley coordinates `M = cayleyAt ζ - x` as a translation `M ∘ G = M + t`, without fixed points.

**Theorem** (`IsHoloDiscCover.peripheral_of_parabolic`). `γ` is peripheral: there is a mark `a`
such that `γ` can be freely homotoped in `X ∖ A` into every neighbourhood of `a`.

**Proof.**
1. Separate the marks by disjoint open sets `W_a`.
2. The complement `K₀` of `⋃ W_a` is a compact core, so a high horoball misses it
   (`horoball_avoids_compact`).
3. The image of the horoball under `π` is connected, so it lies in a single `W_{a₀}`.
4. Given a neighbourhood `U` of `a₀`, apply step 2 to the compact core
   `(int U ∩ W_{a₀} ∪ ⋃_{b ≠ a₀} W_b)ᶜ`. This puts a still higher horocycle loop inside `U`.
5. Every horocycle loop is freely homotopic to `γ` (`exists_horocycle_homotopic`).
-/

open Set Metric Complex Topology TauCeti

noncomputable section

namespace Thurston.MS.IsHoloDiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {A : Set X} {π : ℂ → X}

/-- **Parabolic deck elements come from peripheral loops.** -/
theorem peripheral_of_parabolic [T2Space X] [CompactSpace X] (hA : A.Finite)
    (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X)))
    (Γ : C(ℝ, ball (0 : ℂ) 1)) (hΓ : ∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s)))
    {G : ℂ → ℂ} (hG : IsDiskAutPlus G) (hGπ : ∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z)
    (hfree : ∀ z : ℂ, ‖z‖ < 1 → G z ≠ z) (hGΓ : ∀ s, (Γ (s + 1) : ℂ) = G (Γ s))
    {ζ : ℂ} {x t : ℝ} (hζ : ‖ζ‖ = 1)
    (hM : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = cayleyAt ζ z - x + t) :
    ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
      ∀ θ, (γ' θ : X) ∈ U := by
  have hGd : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ < 1 := isDiskAutPlus_mapsTo_disk G hG
  obtain ⟨W, hW, hWd⟩ := hA.t2_separation
  -- the compact core away from all marks
  set O : Set X := ⋃ a ∈ A, W a with hO
  have hOo : IsOpen O := isOpen_biUnion fun a _ => (hW a).2
  have hK₀ : IsCompact Oᶜ := hOo.isClosed_compl.isCompact
  have hK₀A : ∀ y ∈ Oᶜ, y ∉ A := fun y hy hyA => hy (mem_biUnion hyA (hW y).1)
  obtain ⟨h₀, hh₀⟩ := hπ.horoball_avoids_compact hK₀ hK₀A hG hGπ hfree hζ hM
  set H₀ := max h₀ 1 with hH₀
  have hH₀pos : 0 < H₀ := lt_max_of_lt_right one_pos
  -- the horoball image
  set R : Set X := π '' (cayleyInv ζ x '' {v : ℂ | H₀ ≤ v.im}) with hR
  have hmem : ∀ v : ℂ, H₀ ≤ v.im → ‖cayleyInv ζ x v‖ < 1 ∧
      (cayleyAt ζ (cayleyInv ζ x v) - x).im = v.im := fun v hv => by
    have hvpos : 0 < v.im := hH₀pos.trans_le hv
    exact ⟨norm_cayleyInv_lt hζ hvpos, by rw [cayleyAt_cayleyInv hζ hvpos]⟩
  have hRO : R ⊆ O := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    by_contra h
    obtain ⟨h1, h2⟩ := hmem v hv
    exact hh₀ _ h1 (by rw [h2]; exact (le_max_left _ _).trans hv) h
  have hRconn : IsPreconnected R := by
    have hconv : IsPreconnected {v : ℂ | H₀ ≤ v.im} :=
      (convex_halfSpace_im_ge H₀).isPreconnected
    have h1 : IsPreconnected (cayleyInv ζ x '' {v : ℂ | H₀ ≤ v.im}) :=
      hconv.image _ (continuousOn_cayleyInv.mono fun v (hv : H₀ ≤ v.im) => hH₀pos.trans_le hv)
    refine h1.image _ (hπ.continuousOn_ball.mono ?_)
    rintro _ ⟨v, hv, rfl⟩
    exact mem_ball_zero_iff.2 (hmem v hv).1
  -- the mark whose neighbourhood contains the horoball image
  have hv₀ : H₀ ≤ (I * H₀ : ℂ).im := by simp
  have hp : π (cayleyInv ζ x (I * H₀)) ∈ R := ⟨_, ⟨_, hv₀, rfl⟩, rfl⟩
  obtain ⟨a₀, ha₀, hpa⟩ := mem_iUnion₂.1 (hRO hp)
  set O' : Set X := ⋃ b ∈ A \ {a₀}, W b with hO'
  have hO'o : IsOpen O' := isOpen_biUnion fun b _ => (hW b).2
  have hdisj : Disjoint (W a₀) O' := by
    rw [hO', disjoint_iUnion₂_right]
    intro b hb
    exact hWd ha₀ hb.1 (Ne.symm hb.2)
  have hsplit : O ⊆ W a₀ ∪ O' := by
    intro y hy
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
    by_cases hba : b = a₀
    · subst hba; exact Or.inl hyb
    · exact Or.inr (mem_iUnion₂.2 ⟨b, ⟨hb, hba⟩, hyb⟩)
  have hRW : R ⊆ W a₀ :=
    hRconn.subset_left_of_subset_union (hW a₀).2 hO'o hdisj (hRO.trans hsplit) ⟨_, hp, hpa⟩
  refine ⟨a₀, ha₀, fun U hU => ?_⟩
  -- a second compact core, inside `U` near `a₀`
  set P : Set X := (interior U ∩ W a₀) ∪ O' with hP
  have hPo : IsOpen P := (isOpen_interior.inter (hW a₀).2).union hO'o
  have hK₁ : IsCompact Pᶜ := hPo.isClosed_compl.isCompact
  have hK₁A : ∀ y ∈ Pᶜ, y ∉ A := fun y hy hyA => by
    by_cases hya : y = a₀
    · subst hya
      exact hy (Or.inl ⟨mem_interior_iff_mem_nhds.2 hU, (hW y).1⟩)
    · exact hy (Or.inr (mem_iUnion₂.2 ⟨y, ⟨hyA, hya⟩, (hW y).1⟩))
  obtain ⟨h₁, hh₁⟩ := hπ.horoball_avoids_compact hK₁ hK₁A hG hGπ hfree hζ hM
  set h := max H₀ h₁ with hh
  have hhpos : 0 < h := hH₀pos.trans_le (le_max_left _ _)
  obtain ⟨c, hc, hcθ⟩ := hπ.exists_horocycle_homotopic γ Γ hΓ hGd hGπ hGΓ hζ hM hhpos
  refine ⟨c, hc, fun θ => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp (2 * Real.pi * s) = θ :=
    ⟨Complex.arg θ / (2 * Real.pi), by
      rw [mul_div_cancel₀ _ (by positivity)]; exact Circle.exp_arg θ⟩
  rw [hcθ]
  set v : ℂ := I * h + t * s with hv
  have hvim : v.im = h := by simp [hv]
  have hvH : H₀ ≤ v.im := hvim ▸ le_max_left _ _
  have hinR : π (cayleyInv ζ x v) ∈ R := ⟨_, ⟨v, hvH, rfl⟩, rfl⟩
  have hinW := hRW hinR
  obtain ⟨h1, h2⟩ := hmem v hvH
  have hinP : π (cayleyInv ζ x v) ∈ P := by
    by_contra hn
    exact hh₁ _ h1 (by rw [h2, hvim]; exact le_max_right _ _) hn
  rcases hinP with h3 | h3
  · exact interior_subset h3.1
  · exact absurd h3 (disjoint_left.1 hdisj hinW)

/-- **The deck element of an essential nonperipheral loop is a dilation.** Under the hypotheses of
`exists_halfPlane_normal_form`, if moreover `X` is compact, `A` finite and `γ` not peripheral,
then the conformal map `M = cayleyAt ζ - x` conjugates the deck element to a dilation `z ↦ kz`,
`k ≠ 1`. -/
theorem exists_dilation_normal_form [T2Space X] [CompactSpace X] (hA : A.Finite)
    (hπ : IsHoloDiscCover A π) (γ : C(Circle, (Aᶜ : Set X))) (hess : IsEssentialLoop γ)
    (hnp : ¬ ∃ a ∈ A, ∀ U ∈ 𝓝 a, ∃ γ' : C(Circle, (Aᶜ : Set X)), γ'.Homotopic γ ∧
      ∀ θ, (γ' θ : X) ∈ U)
    (w₀ : ball (0 : ℂ) 1) (hw₀ : π w₀ = γ 1) :
    ∃ Γ : C(ℝ, ball (0 : ℂ) 1), Γ 0 = w₀ ∧ (∀ s, π (Γ s) = γ (Circle.exp (2 * Real.pi * s))) ∧
      ∃ G : ℂ → ℂ, IsDiskAutPlus G ∧ (∀ z : ℂ, ‖z‖ < 1 → π (G z) = π z) ∧
        (∀ s, (Γ (s + 1) : ℂ) = G (Γ s)) ∧
        ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∃ x : ℝ, ∃ k : ℝ, 0 < k ∧ k ≠ 1 ∧
          ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = k * (cayleyAt ζ z - x) := by
  obtain ⟨Γ, hΓ0, hΓ, G, hG, hGπ, hGΓ, M, -, -, -, ⟨ζ, hζ, x, hMf⟩, hM⟩ :=
    hπ.exists_halfPlane_normal_form γ hess w₀ hw₀
  refine ⟨Γ, hΓ0, hΓ, G, hG, hGπ, hGΓ, ζ, hζ, x, ?_⟩
  rcases hM with ⟨k, hk, hk1, hkM⟩ | ⟨t, ht, htM⟩
  · exact ⟨k, hk, hk1, fun z hz => by rw [← hMf, ← hMf]; exact hkM z hz⟩
  · exfalso
    have hM' : ∀ z : ℂ, ‖z‖ < 1 → cayleyAt ζ (G z) - x = cayleyAt ζ z - x + t := fun z hz => by
      rw [← hMf, ← hMf]; exact htM z hz
    have hfree : ∀ z : ℂ, ‖z‖ < 1 → G z ≠ z := fun z hz h => by
      have := hM' z hz
      rw [h] at this
      exact ht (by exact_mod_cast (add_eq_left.1 this.symm))
    exact hnp (hπ.peripheral_of_parabolic hA γ Γ hΓ hG hGπ hfree hGΓ hζ hM')

end Thurston.MS.IsHoloDiscCover
