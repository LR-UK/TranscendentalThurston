module

public import Thurston.Levy.PlacedSectionOverlap
public import Thurston.Levy.StableConformalPlacements
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Sequences

@[expose] public section

/-! # Disjoint compact chart pieces keep distinct sheets under placement -/

open Set Filter Function Metric Topology
noncomputable section
namespace Thurston

/-- Moving coordinates converge in the reference marking even when
the coordinate points vary along a converging sequence. -/
theorem StableConformalPlacements.tendsto_coordinate_of_tendsto
    {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    {b : B} (E : StableConformalPlacements (X := X) b) (a : B)
    {z : ℂ} (hz : z ∈ ball (chartAt ℂ a a) (E.radius a))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => E.coordinate (σ n) a (w n)) atTop (𝓝 ((chartAt ℂ a).symm z)) := by
  apply tendsto_def.2
  intro S hS
  obtain ⟨O, hOS, hO, hzO⟩ := mem_nhds_iff.1 hS
  let e := chartAt ℂ a
  let V := ball (e a) (E.radius a) ∩ (e.target ∩ e.symm ⁻¹' O)
  have hV : IsOpen V := isOpen_ball.inter (e.isOpen_inter_preimage_symm hO)
  have hzV : z ∈ V := ⟨hz, E.radius_chart a (ball_subset_closedBall hz), hzO⟩
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV z hzV
  let K := closedBall z (δ / 2)
  have hKV : K ⊆ V := (closedBall_subset_ball (by linarith)).trans hδV
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKO : e.symm '' K ⊆ O := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hKV hu).2.2
  have h := E.eventually_coordinate_mem_open a hK (hKV.trans inter_subset_left) hO hKO
  filter_upwards [hσ.eventually h, hw.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ)))]
    with n hn hwn
  exact hOS (hn (ball_subset_closedBall hwn)).1

/-- Disjoint compact reference pieces retain disjoint images in the
moving sheets. Only fixed overlap tests and the common marking
placement enter the argument. -/
theorem StableConformalPlacements.eventually_disjoint_placed_sheet_images
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyPathConnectedSpace B] [ChartedSpace ℂ B]
    {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, ChartedSpace ℂ (X n)]
    [∀ n, TopologicalSpace (Y n)]
    {b : B} (E : StableConformalPlacements (X := X) b)
    (p : (n : ℕ) → Y n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (a d : B) {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (ha : K ⊆ ball (chartAt ℂ a a) (E.radius a))
    (hd : L ⊆ ball (chartAt ℂ d d) (E.radius d))
    {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (hKU : (chartAt ℂ a).symm '' K ⊆ U) (hLV : (chartAt ℂ d).symm '' L ⊆ V)
    (S : (n : ℕ) → C(U, Y n)) (T : (n : ℕ) → C(V, Y n))
    (hST : ∀ᶠ n in atTop, ∃ (hu : U ⊆ E.core n) (hv : V ⊆ E.core n),
      (∀ z : U, p n (S n z) = E.place n ⟨z, hu z.2⟩) ∧
      (∀ z : V, p n (T n z) = E.place n ⟨z, hv z.2⟩))
    (hSep : ∀ x (hk : x ∈ (chartAt ℂ a).symm '' K) (hl : x ∈ (chartAt ℂ d).symm '' L),
      ∀ᶠ n in atTop, S n ⟨x, hKU hk⟩ ≠ T n ⟨x, hLV hl⟩)
    (C D : (n : ℕ) → ℂ → Y n)
    (hC : ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n a) K U,
      ∀ z (hz : z ∈ K), C n z = S n ⟨E.coordinate n a z, h hz⟩)
    (hD : ∀ᶠ n in atTop, ∃ h : MapsTo (E.coordinate n d) L V,
      ∀ z (hz : z ∈ L), D n z = T n ⟨E.coordinate n d z, h hz⟩) :
    ∀ᶠ n in atTop, Disjoint (C n '' K) (D n '' L) := by
  classical
  by_contra hbad
  have hbad' : ∃ᶠ n in atTop, ∃ u ∈ K, ∃ v ∈ L, C n u = D n v := by
    apply (not_eventually.mp hbad).mono
    intro n hn
    by_contra! h
    exact hn (Set.disjoint_left.2 (by
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
      exact h u hu v hv heq.symm))
  obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop hbad'
  choose u hu v hv he using hσbad
  obtain ⟨z, hz, τ, hτ, hzu⟩ := hK.tendsto_subseq hu
  obtain ⟨w, hw, ρ, hρ, hwv⟩ := hL.tendsto_subseq (fun n => hv (τ n))
  let χ := (σ ∘ τ) ∘ ρ
  have hχ : Tendsto χ atTop atTop := (hσ.comp hτ |>.comp hρ).tendsto_atTop
  let u' := (u ∘ τ) ∘ ρ
  let v' := (v ∘ τ) ∘ ρ
  let x := (chartAt ℂ a).symm z
  let y := (chartAt ℂ d).symm w
  have hU' : Tendsto (fun n => E.coordinate (χ n) a (u' n)) atTop (𝓝 x) :=
    E.tendsto_coordinate_of_tendsto a (ha hz) hχ (hzu.comp hρ.tendsto_atTop)
  have hV' : Tendsto (fun n => E.coordinate (χ n) d (v' n)) atTop (𝓝 y) :=
    E.tendsto_coordinate_of_tendsto d (hd hw) hχ hwv
  have hRefEq : ∀ᶠ n in atTop, E.coordinate (χ n) a (u' n) = E.coordinate (χ n) d (v' n) := by
    filter_upwards [hχ.eventually hC, hχ.eventually hD, hχ.eventually hST, hχ.eventually E.injective]
      with n hcc hdd hst hi
    obtain ⟨hcu, hc⟩ := hcc
    obtain ⟨hdv, hd⟩ := hdd
    obtain ⟨huK, hvK, hpS, hpT⟩ := hst
    have h₀ := he (τ (ρ n))
    change C (χ n) (u' n) = D (χ n) (v' n) at h₀
    rw [hc (u' n) (show u' n ∈ K from hu (τ (ρ n))),
      hd (v' n) (show v' n ∈ L from hv (τ (ρ n)))] at h₀
    have h₁ := congrArg (p (χ n)) h₀
    rw [hpS, hpT] at h₁
    exact congrArg Subtype.val (hi h₁)
  have hxy : x = y := tendsto_nhds_unique_of_eventuallyEq hU' hV' hRefEq
  have hxK : x ∈ (chartAt ℂ a).symm '' K := mem_image_of_mem _ hz
  have hxL : x ∈ (chartAt ℂ d).symm '' L := hxy.symm ▸ mem_image_of_mem _ hw
  obtain ⟨O, ⟨hOo, hxO, hOpc⟩, hO⟩ := (isOpen_isPathConnected_basis x).mem_iff.1
    ((hU.inter hV).mem_nhds ⟨hKU hxK, hLV hxL⟩)
  let : PathConnectedSpace O := isPathConnected_iff_pathConnectedSpace.mp hOpc
  have hOU : O ⊆ U := hO.trans inter_subset_left
  have hOV : O ⊆ V := hO.trans inter_subset_right
  have hFalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hχ.eventually hC, hχ.eventually hD, hχ.eventually hST, hRefEq,
      hχ.eventually (hSep x hxK hxL), hU'.eventually (hOo.mem_nhds hxO)] with n hcc hdd hst hr hs ho
    obtain ⟨hcu, hc⟩ := hcc
    obtain ⟨hdv, hd⟩ := hdd
    obtain ⟨huK, hvK, hpS, hpT⟩ := hst
    have h₀ := he (τ (ρ n))
    change C (χ n) (u' n) = D (χ n) (v' n) at h₀
    rw [hc (u' n) (show u' n ∈ K from hu (τ (ρ n))),
      hd (v' n) (show v' n ∈ L from hv (τ (ρ n)))] at h₀
    have h₁ : S (χ n) ⟨E.coordinate (χ n) a (u' n), hOU ho⟩ =
        T (χ n) ⟨E.coordinate (χ n) a (u' n), hOV ho⟩ :=
      h₀.trans (congrArg (T (χ n)) (Subtype.ext hr.symm))
    let c : Path (⟨E.coordinate (χ n) a (u' n), ho⟩ : O) ⟨x, hxO⟩ := PathConnectedSpace.somePath _ _
    exact hs (placed_sections_eq_along_path (hp (χ n)) (E.place (χ n)) huK hvK
      (S (χ n)) (T (χ n)) hpS hpT hOU hOV c h₁)
  exact (eventually_const.mp hFalse : False)

end Thurston
