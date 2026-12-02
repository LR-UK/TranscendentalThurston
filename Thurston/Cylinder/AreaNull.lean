module

public import Thurston.Cylinder.ExteriorConformal
public import LiZhongQC.Ch07.S26_TeichmullerUniqueness

@[expose] public section

/-! # Area-null sets on Riemann surfaces (Stage 5.2, step 3a)

A set `B` in a Riemann surface `X` is **area-null** (`IsAreaNull B`) if in every preferred chart almost
no point of the chart target lies over `B`. The statement is in almost-everywhere form, so no
measurability of `B` is needed.

* `isAreaNull_iUnion`, `Set.Countable.isAreaNull`: countable unions, countable sets.
* `isAreaNull_image`: the image of a planar null set under a holomorphic map `ℂ ⊇ U → X`. This
  applies to the singular vertical rays downstairs, which are countable unions of images of
  segments under inverse natural parameters.
* `IsAreaNull.preimage`: the preimage of an area-null set under a holomorphic map that is locally
  injective on an open set `O`. Over `O`, this is the step "lifts of the singular rays have area
  zero" upstairs. The composite of marked representatives is locally injective on its regular
  domain.

**Proof of `IsAreaNull.preimage`.** Near each point, the chart expression `H` of the map is an
injective holomorphic function. The bad set is the image of a null set under the holomorphic
inverse of `H`, hence null (`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`). The
local statements glue by a countable subcover (`s13x_ae_of_local`).
-/

open Set Filter Topology MeasureTheory LiZhongQC TauCeti Function
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- `B` has area zero: in every preferred chart, almost no point of the target lies over `B`. -/
def IsAreaNull (B : Set X) : Prop :=
  ∀ x, ∀ᵐ z ∂volume, z ∈ (chartAt ℂ x).target → (chartAt ℂ x).symm z ∉ B

theorem IsAreaNull.mono {B B' : Set X} (h : IsAreaNull B) (hB : B' ⊆ B) : IsAreaNull B' :=
  fun x => (h x).mono fun _ hz hzt hB' => hz hzt (hB hB')

theorem isAreaNull_empty : IsAreaNull (∅ : Set X) :=
  fun _ => Eventually.of_forall fun _ _ h => h

theorem isAreaNull_iUnion {ι : Type*} [Countable ι] {B : ι → Set X}
    (h : ∀ i, IsAreaNull (B i)) : IsAreaNull (⋃ i, B i) := fun x => by
  filter_upwards [ae_all_iff.2 fun i => h i x] with z hz hzt hmem
  obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
  exact hz i hzt hi

theorem IsAreaNull.union {B B' : Set X} (h : IsAreaNull B) (h' : IsAreaNull B') :
    IsAreaNull (B ∪ B') := fun x => by
  filter_upwards [h x, h' x] with z hz hz' hzt hmem
  rcases hmem with hm | hm
  · exact hz hzt hm
  · exact hz' hzt hm

/-- Countable sets have area zero. -/
theorem _root_.Set.Countable.isAreaNull {B : Set X} (hB : B.Countable) : IsAreaNull B :=
  fun x => by
  have h0 : volume (chartAt ℂ x '' B) = 0 := (hB.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzt hzB
  exact hz ⟨_, hzB, (chartAt ℂ x).right_inv hzt⟩

/-- **The image of a planar null set under a holomorphic map has area zero.** -/
theorem isAreaNull_image [IsManifold 𝓘(ℂ) 1 X] {g : ℂ → X} {U N : Set ℂ}
    (hg : ∀ w ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g w) (hN : volume N = 0) (hNU : N ⊆ U) :
    IsAreaNull (g '' N) := by
  intro x
  set e := chartAt ℂ x with he
  set N' := N ∩ g ⁻¹' e.source with hN'
  have hd : DifferentiableOn ℝ (e ∘ g) N' := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ g) w :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x) hw.2).comp w (hg w (hNU hw.1))
    exact ((mdifferentiableAt_iff_differentiableAt.1 h1).restrictScalars ℝ).differentiableWithinAt
  have h0 : volume ((e ∘ g) '' N') = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
      (measure_mono_null inter_subset_left hN)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzt hzB
  obtain ⟨w, hw, hwz⟩ := hzB
  refine hz ⟨w, ⟨hw, ?_⟩, ?_⟩
  · show g w ∈ e.source
    rw [hwz]; exact e.map_target hzt
  · show e (g w) = z
    rw [hwz]; exact e.right_inv hzt

/-- **Images of area-null sets under holomorphic maps between surfaces have area zero** (the source
second countable). -/
theorem IsAreaNull.image [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y]
    [SecondCountableTopology X] {B : Set X} (hB : IsAreaNull B) {g : X → Y} {O : Set X}
    (hg : ∀ p ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g p) (hBO : B ⊆ O) : IsAreaNull (g '' B) := by
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (chartAt ℂ x).source) fun x => (chartAt ℂ x).open_source
  have hcov : g '' B = ⋃ x : T, g '' (B ∩ (chartAt ℂ (x : X)).source) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have : p ∈ ⋃ x ∈ T, (chartAt ℂ x).source := by
        rw [hT]; exact mem_iUnion.2 ⟨p, mem_chart_source ℂ p⟩
      obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 this
      exact mem_iUnion.2 ⟨⟨x, hx⟩, p, ⟨hp, hpx⟩, rfl⟩
    · intro hy
      obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact ⟨p, hp.1, rfl⟩
  have : Countable T := hTc.to_subtype
  rw [hcov]
  refine isAreaNull_iUnion fun x => ?_
  set e := chartAt ℂ (x : X) with he
  set N := e '' (B ∩ e.source) with hN
  have hN0 : volume N = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (hB x))
    rintro _ ⟨p, ⟨hpB, hps⟩, rfl⟩
    simp only [mem_ofPred_eq, not_imp, not_not]
    exact ⟨e.map_source hps, by rw [e.left_inv hps]; exact hpB⟩
  have himg : g '' (B ∩ e.source) = (g ∘ e.symm) '' N := by
    rw [hN, image_image]
    refine image_congr fun p hp => ?_
    simp only [comp_apply, e.left_inv hp.2]
  rw [himg]
  refine isAreaNull_image (U := e.target ∩ e.symm ⁻¹' O) (fun z hz => ?_) hN0 ?_
  · exact (hg _ hz.2).comp z (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (x : X)) hz.1)
  · rintro _ ⟨p, ⟨hpB, hps⟩, rfl⟩
    exact ⟨e.map_source hps, by simp only [mem_preimage, e.left_inv hps]; exact hBO hpB⟩

/-- **Preimages of area-null sets under locally injective holomorphic maps have area zero.** -/
theorem IsAreaNull.preimage [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] {N : Set Y}
    (hN : IsAreaNull N) {h : X → Y} {O : Set X} (hO : IsOpen O)
    (hh : ∀ p ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h p)
    (hi : ∀ p ∈ O, ∃ V ∈ 𝓝 p, InjOn h V) : IsAreaNull (O ∩ h ⁻¹' N) := by
  intro x
  set e := chartAt ℂ x with he_def
  have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X := IsManifold.chart_mem_maximalAtlas x
  have hc : ContinuousOn h O := fun p hp => (hh p hp).continuousAt.continuousWithinAt
  set Ω₁ := e.target ∩ e.symm ⁻¹' O with hΩ₁def
  have hloc : ∀ z₀ ∈ Ω₁ \ ∅, ∃ V : Set ℂ, IsOpen V ∧ z₀ ∈ V ∧
      ∀ᵐ z ∂volume.restrict V, e.symm z ∉ O ∩ h ⁻¹' N := by
    intro z₀ hz₀
    obtain ⟨hz₀t, hp₀O⟩ := hz₀.1
    set p₀ := e.symm z₀ with hp₀
    set κ := chartAt ℂ (h p₀) with hκ
    have hκm : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y :=
      IsManifold.chart_mem_maximalAtlas (h p₀)
    obtain ⟨V₁, hV₁, hinj₁⟩ := hi p₀ hp₀O
    set O₁ := (O ∩ interior V₁) ∩ h ⁻¹' κ.source with hO₁def
    have hO₁ : IsOpen O₁ := (hc.mono inter_subset_left).isOpen_inter_preimage
      (hO.inter isOpen_interior) κ.open_source
    have hp₀O₁ : p₀ ∈ O₁ :=
      ⟨⟨hp₀O, mem_interior_iff_mem_nhds.2 hV₁⟩, mem_chart_source ℂ (h p₀)⟩
    set U₁ := e.target ∩ e.symm ⁻¹' O₁ with hU₁def
    have hU₁ : IsOpen U₁ := e.isOpen_inter_preimage_symm hO₁
    set H := chartExpr e κ h with hHdef
    have hH : DifferentiableOn ℂ H U₁ := fun z hz =>
      (differentiableAt_chartExpr hem hκm ⟨hz.1, hz.2.2⟩
        (hh _ hz.2.1.1)).differentiableWithinAt
    have hiH : InjOn H U₁ := by
      intro a ha b hb hab
      have h1 : h (e.symm a) = h (e.symm b) := κ.injOn ha.2.2 hb.2.2 hab
      have h2 : e.symm a = e.symm b :=
        hinj₁ (interior_subset ha.2.1.2) (interior_subset hb.2.1.2) h1
      exact e.symm.injOn ha.1 hb.1 h2
    set Nκ := {w | ¬(w ∈ κ.target → κ.symm w ∉ N)} with hNκ
    have hNκ0 : volume Nκ = 0 := ae_iff.1 (hN (h p₀))
    have hg : DifferentiableOn ℝ (invFunOn H U₁) (Nκ ∩ H '' U₁) :=
      ((hH.invFunOn hU₁ hiH).restrictScalars ℝ).mono inter_subset_right
    have h0 : volume (invFunOn H U₁ '' (Nκ ∩ H '' U₁)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hg
        (measure_mono_null inter_subset_left hNκ0)
    refine ⟨U₁, hU₁, ⟨hz₀t, hp₀O₁⟩, (ae_restrict_iff' hU₁.measurableSet).2 ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzU hbad
    apply hz
    refine ⟨H z, ⟨?_, z, hzU, rfl⟩, hiH.leftInvOn_invFunOn hzU⟩
    show ¬(H z ∈ κ.target → κ.symm (H z) ∉ N)
    intro himp
    apply himp (κ.map_source hzU.2.2)
    show κ.symm (κ (h (e.symm z))) ∈ N
    rw [κ.left_inv hzU.2.2]
    exact hbad.2
  have hae := s13x_ae_of_local (P := fun z => e.symm z ∉ O ∩ h ⁻¹' N) measure_empty hloc
  filter_upwards [ae_imp_of_ae_restrict hae] with z hz hzt hbad
  exact hz ⟨hzt, hbad.1⟩ hbad

/-- Chart-image form (as in Li–Zhong) implies area-null. -/
theorem isAreaNull_of_chart {B : Set X}
    (h : ∀ x, volume (chartAt ℂ x '' (B ∩ (chartAt ℂ x).source)) = 0) : IsAreaNull B := fun x => by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h x)] with z hz hzt hzB
  exact hz ⟨_, ⟨hzB, (chartAt ℂ x).map_target hzt⟩, (chartAt ℂ x).right_inv hzt⟩

/-- **The image of any piece of a trajectory has area zero** (Li–Zhong `s26v_b_image_null`; no
compactness). For vertical trajectories apply it to `-q`. -/
theorem isAreaNull_trajImage [IsManifold 𝓘(ℂ) ω X] {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q)
    {c : ℝ → X} {J : Set ℝ} (hc : ∀ t ∈ J, s26v_IsTrajAt q c t) : IsAreaNull (c '' J) :=
  isAreaNull_of_chart fun x => s26v_b_image_null hq hc x

/-- **The critical set of a holomorphic quadratic differential on a closed surface has area zero**
(Li–Zhong `s26v_E_null`). -/
theorem isAreaNull_s26v_E [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ω X] [CompactSpace X]
    {q : X → ℂ → ℂ} (hq : IsHolQuadDiff q) (hne : q ≠ 0) : IsAreaNull (s26v_E q) :=
  isAreaNull_of_chart (s26v_E_null hq hne)

section Lift

open SurfaceDynamics

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] {f : LocalMap S}

/-- **Lifts of area-null sets have area zero.** On the regular domain of the composite of `k` marked
representatives, the preimage of an area-null subset of `M 0` is area-null in `M k`. -/
theorem IsAreaNull.preimage_compMap {A : Set S} (hf : Continuous f.map) (hAc : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hA : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    {M : ℕ → MarkedStructure S} {k : ℕ} (hc : IsPullbackChain f M k)
    {N : Set (M 0).carrier} (hN : IsAreaNull N) :
    IsAreaNull (compDomain f A M k ∩ compMap f M k ⁻¹' N) := by
  have hloc : IsLocalHomeomorphOn (f.totalize^[k]) (f.iterateDomain k ∩ (f.totalize^[k]) ⁻¹' Aᶜ) :=
    f.isLocalHomeomorphOn_totalize_iterate hA
      (f.isCoveringMapOn_compl_singularValues.mono (compl_subset_compl.2 hsing)).isLocalHomeomorphOn
      k
  have hreg : IsOpen (f.iterateDomain k ∩ (f.totalize^[k]) ⁻¹' Aᶜ) :=
    (f.continuousOn_totalize_iterate hf k).isOpen_inter_preimage (f.isOpen_iterateDomain hf k)
      hAc.isOpen_compl
  refine hN.preimage (hreg.preimage (M k).marking.symm.continuous)
    (fun u hu => mdifferentiableAt_compMap hc u hu.1) fun u hu => ?_
  obtain ⟨e, hxe, he⟩ := hloc _ hu
  refine ⟨(M k).marking.symm ⁻¹' e.source,
    (M k).marking.symm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe),
    fun a ha b hb hab => ?_⟩
  have h1 : f.totalize^[k] ((M k).marking.symm a) = f.totalize^[k] ((M k).marking.symm b) :=
    (M 0).marking.injective hab
  rw [he] at h1
  exact (M k).marking.symm.injective (e.injOn ha hb h1)

end Lift

end Thurston
