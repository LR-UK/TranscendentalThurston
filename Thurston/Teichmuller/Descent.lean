module

public import Thurston.Teichmuller.Pullback
public import Thurston.Teichmuller.QCCalculus
public import Thurston.MS.D2
public import Thurston.MS.LocalInverse
public import Thurston.MS.HoloDiscCoverExists

@[expose] public section

/-! # Descent of the marked pullback to `Teich(S, A)` (§2, steps D1–D6)

**Main theorem** (`MarkedStructure.Equiv.of_isMarkedPullback`). Let `S` be a compact Riemann
surface, `A ⊂ S` finite, and `f` a continuous local map with `f.singularValues ⊆ A` and the
forward-marking condition. If `m₁ ~ m₂` relative to `A`, `m₁'` is a marked pullback of `m₁` and
`m₂'` one of `m₂`, then `m₁' ~ m₂'` relative to `A`.

Non-standard inputs, all explicit hypotheses:
* **Hyperbolicity** (option (a) of `docs/STATUS.md`, open point 5), via `IsHyperbolicCompl B`
  (`B` closed, `X ∖ B` connected and hyperbolic in the sense of RiemannDynamics):
  - `X₁ ∖ φ₁(A)` is hyperbolic, where `X₁ = m₁.carrier`;
  - every frontier point `p` of `U = ψ₁(W_reg)` in `Y = m₁'.carrier` has a set `B ∌ p`,
    disjoint from `U`, with `Y ∖ B` hyperbolic.
* **D4–D5** (`WeylDescentProperty`): a quasiconformal homeomorphism of Riemann surfaces which is
  holomorphic on an open set `U` and equals `ψ₂ ∘ ψ₁⁻¹` off `U`, where the `ψᵢ` are QC markings
  conformal a.e. on `S ∖ W` and `ψ₁⁻¹(Y₁ ∖ U) ∩ W` is countable, is a biholomorphism.
* **Countability**: `W ∩ f⁻¹(A)` is countable.

Proof (`W_reg = regDomain f A = W ∖ f⁻¹(A)`, `U = pbDomain f A m₁' = ψ₁(W_reg)`,
`g = pbMap f m₁ m₁' = φ₁ ∘ f ∘ ψ₁⁻¹`):
* **Transport.** `h = φ₁ ∘ H ∘ φ₁⁻¹` is QC and isotopic to the identity rel `φ₁(A)`, and
  `g|U : U → X₁ ∖ φ₁(A)` is a holomorphic covering with holomorphic local inverses
  (`isCoveringMap_pbMap`, `mdifferentiableAt_pbMap`, `exists_localInverse_pbMap`).
* **D2** (`MS.exists_qc_ambientIsotopy_of_isotopicToIdRel`) gives `Φ`, the identity off `U`,
  with `g ∘ Φ₁ = h ∘ g` on `U` and `Φ₁` quasiconformal.
* **D3.** `c' = ψ₂ ∘ ψ₁⁻¹ ∘ Φ₁` satisfies `g₂ ∘ c' = c ∘ g` on `U`, hence is holomorphic on `U`.
* **D4–D5.** `WeylDescentProperty` makes `c'` a biholomorphism.
* **D6.** `ψ₂⁻¹ ∘ c' ∘ ψ₁ = ψ₁⁻¹ ∘ Φ₁ ∘ ψ₁` is isotopic to the identity rel `A`.
-/

open Set Filter Topology TopologicalSpace TauCeti unitInterval SurfaceDynamics
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Thurston

/-! ### Hyperbolic complements -/

/-- `B` is closed and `X ∖ B` is a connected hyperbolic Riemann surface (RiemannDynamics'
`IsHyperbolic`: the universal path cover is biholomorphic to the disc). -/
def IsHyperbolicCompl {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (B : Set X) : Prop :=
  ∃ hB : IsClosed B, ConnectedSpace ↥(⟨Bᶜ, hB.isOpen_compl⟩ : Opens X) ∧
    RiemannDynamics.IsHyperbolic ↥(⟨Bᶜ, hB.isOpen_compl⟩ : Opens X)

theorem IsHyperbolicCompl.exists_isHoloDiscCover {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {B : Set X} (hB : IsHyperbolicCompl B) :
    ∃ π : ℂ → X, MS.IsHoloDiscCover B π := by
  obtain ⟨hc, hconn, hhyp⟩ := hB
  exact MS.exists_isHoloDiscCover hc hhyp

/-! ### The isolated analytic hypothesis (D4–D5) -/

/-- **D4–D5 (Weyl descent).** Let `ψᵢ : S ≃ₜ Yᵢ` be quasiconformal markings of Riemann surfaces,
conformal almost everywhere on `S ∖ W`, and `c' : Y₁ ≃ₜ Y₂` quasiconformal, holomorphic on an
open `U ⊆ Y₁`, with `c' = ψ₂ ∘ ψ₁⁻¹` on `Y₁ ∖ U`, and `ψ₁⁻¹(Y₁ ∖ U) ∩ W` countable. Then `c'` is
a biholomorphism.

Proof sketch (manuscript, D4–D5): the complex dilatation of `c'` vanishes a.e. on `U`
(holomorphy); a.e. on `ψ₁(S ∖ W) ∖ U`, where `c'` agrees with `ψ₂ ∘ ψ₁⁻¹` (equal derivatives at
density points, chain rule a.e., Lusin (N) for `ψ₁`); and the rest of `Y₁ ∖ U` is the countable,
hence null, set `ψ₁(ψ₁⁻¹(Y₁ ∖ U) ∩ W)`. A quasiconformal map with zero dilatation a.e. is
holomorphic (Weyl's lemma), and a holomorphic homeomorphism is a biholomorphism. -/
def WeylDescentProperty : Prop :=
  ∀ (S Y₁ Y₂ : Type u) [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] [IsManifold 𝓘(ℂ) ω Y₂]
    (ψ₁ : S ≃ₜ Y₁) (ψ₂ : S ≃ₜ Y₂) (W : Set S) (U : Set Y₁) (c' : Y₁ ≃ₜ Y₂),
    IsQuasiconformal ψ₁ → IsQuasiconformal ψ₂ →
    IsConformalAEOn ψ₁ Wᶜ → IsConformalAEOn ψ₂ Wᶜ →
    IsQuasiconformal c' → IsOpen U →
    (∀ y ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' y) →
    (∀ y, y ∉ U → c' y = ψ₂ (ψ₁.symm y)) →
    (ψ₁ ⁻¹' Uᶜ ∩ W).Countable →
    ∃ d : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y₂, ∀ y, d y = c' y

/-- The homeomorphism `S ∖ A ≃ₜ X ∖ φ(A)`. -/
def complEquiv {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (n : MarkedStructure S) (B : Set S) :
    (Bᶜ : Set S) ≃ₜ ((n.marking '' B)ᶜ : Set n.carrier) where
  toFun s := ⟨n.marking s, by
    rintro ⟨a, ha, he⟩
    have e : a = s := n.marking.injective he
    exact s.2 (by rw [← e]; exact ha)⟩
  invFun x := ⟨n.marking.symm x, fun h => x.2 ⟨_, h, n.marking.apply_symm_apply x⟩⟩
  left_inv s := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := (n.marking.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (n.marking.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-! ### The regular domain and the transported map -/

section Transport

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (f : LocalMap S) (A : Set S)

/-- The regular domain `W_reg = W ∖ f⁻¹(A)`, as a subset of `S`. -/
def regDomain : Set S := (f.source : Set S) ∩ f.totalize ⁻¹' Aᶜ

variable {f A}

omit [ChartedSpace ℂ S] in
theorem isOpen_regDomain (hf : Continuous f.map) (hA : IsClosed A) : IsOpen (regDomain f A) :=
  (f.continuousOn_totalize hf).isOpen_inter_preimage f.source.isOpen hA.isOpen_compl

omit [ChartedSpace ℂ S] in
/-- Under the forward-marking condition, no mark lies in the regular domain. -/
theorem not_mem_regDomain (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) {a : S}
    (ha : a ∈ A) : a ∉ regDomain f A := fun h => by
  have h2 := h.2
  simp only [mem_preimage, mem_compl_iff] at h2
  rw [f.totalize_eq h.1] at h2
  exact h2 (hfwd ⟨a, h.1⟩ ha)

variable (f A)

/-- `ψ(W_reg)` in `m'.carrier`, written `ψ⁻¹ ⁻¹' W_reg`. -/
def pbDomain (m' : MarkedStructure S) : Set m'.carrier :=
  m'.marking.symm ⁻¹' regDomain f A

/-- The transported map `φ ∘ f ∘ ψ⁻¹ : m'.carrier → m.carrier`. -/
def pbMap (m m' : MarkedStructure S) : m'.carrier → m.carrier :=
  m.marking ∘ f.totalize ∘ m'.marking.symm

variable {f A} {m m' : MarkedStructure S}

theorem isOpen_pbDomain (hf : Continuous f.map) (hA : IsClosed A) :
    IsOpen (pbDomain f A m') :=
  (isOpen_regDomain hf hA).preimage m'.marking.symm.continuous

theorem mapsTo_pbMap : MapsTo (pbMap f m m') (pbDomain f A m') (m.marking '' A)ᶜ := by
  rintro y hy ⟨a, ha, he⟩
  have e : a = f.totalize (m'.marking.symm y) := m.marking.injective he
  exact hy.2 (e ▸ ha)

/-- The homeomorphism `ψ(W_reg) ≃ₜ W_reg` (as the subtype `f.map ⁻¹' Aᶜ` of the source). -/
def pbDomainEquiv : pbDomain f A m' ≃ₜ (f.map ⁻¹' Aᶜ) where
  toFun u := ⟨⟨m'.marking.symm u, u.2.1⟩, by
    have h2 := u.2.2
    simp only [mem_preimage, mem_compl_iff] at h2 ⊢
    rwa [f.totalize_eq u.2.1] at h2⟩
  invFun e := ⟨m'.marking e.1.1, by
    refine ⟨?_, ?_⟩
    · simp only [Homeomorph.symm_apply_apply]; exact e.1.2
    · simp only [mem_preimage, mem_compl_iff, Homeomorph.symm_apply_apply]
      rw [f.totalize_eq e.1.2]; exact e.2⟩
  left_inv u := Subtype.ext (by simp)
  right_inv e := Subtype.ext (Subtype.ext (by simp))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact m'.marking.symm.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact m'.marking.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- **Transport of D1's covering**: `g|U : ψ(W_reg) → X ∖ φ(A)` is a covering map. -/
theorem isCoveringMap_pbMap (hsing : f.singularValues ⊆ A) :
    IsCoveringMap (MapsTo.restrict (pbMap f m m') (pbDomain f A m') _ mapsTo_pbMap) := by
  have h := ((isCoveringMap_regular f hsing).comp_homeomorph (pbDomainEquiv (m' := m'))
    ).homeomorph_comp (complEquiv m A)
  convert h using 1
  funext u
  apply Subtype.ext
  change m.marking (f.totalize (m'.marking.symm u)) = m.marking (f.map _)
  rw [f.totalize_eq u.2.1]
  rfl

/-- `g` is holomorphic on `ψ(W_reg)`, from the marked pullback condition. -/
theorem mdifferentiableAt_pbMap (hpb : IsMarkedPullback f m m') :
    ∀ u ∈ pbDomain f A m', MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pbMap f m m') u := by
  intro u hu
  have hO : IsOpen (m'.marking '' (f.source : Set S)) :=
    m'.marking.isOpenMap _ f.source.isOpen
  have hmem : u ∈ m'.marking '' (f.source : Set S) :=
    ⟨m'.marking.symm u, hu.1, m'.marking.apply_symm_apply u⟩
  exact hpb.1.mdifferentiableAt (hO.mem_nhds hmem)

/-- A map whose restriction to an open set is a covering is locally injective there. -/
theorem injOn_nhds_of_isCoveringMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {U : Set Y} (hU : IsOpen U) {B : Set X} {g : Y → X} (hgA : MapsTo g U B)
    (hgc : IsCoveringMap (MapsTo.restrict g U B hgA)) :
    ∀ u ∈ U, ∃ N ∈ 𝓝 u, InjOn g N := by
  intro u hu
  obtain ⟨V, hV, huV, hinj⟩ := hgc.isLocalHomeomorph.isLocallyInjective ⟨u, hu⟩
  refine ⟨Subtype.val '' V, (hU.isOpenMap_subtype_val V hV).mem_nhds ⟨_, huV, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  exact congrArg Subtype.val (hinj ha hb (Subtype.ext hab))

/-- Holomorphic local inverses of `g` on `ψ(W_reg)` (the hypothesis `hloc` of D2). -/
theorem exists_localInverse_pbMap [T2Space S] (hf : Continuous f.map) (hA : IsClosed A)
    (hsing : f.singularValues ⊆ A) (hpb : IsMarkedPullback f m m') :
    ∀ u ∈ pbDomain f A m', ∃ s : m.carrier → m'.carrier,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s (pbMap f m m' u) ∧ ∀ᶠ v in 𝓝 u, s (pbMap f m m' v) = v :=
  MS.exists_localInverse_of_isOpen (isOpen_pbDomain hf hA) (mdifferentiableAt_pbMap hpb)
    (injOn_nhds_of_isCoveringMap (isOpen_pbDomain hf hA) mapsTo_pbMap
      (isCoveringMap_pbMap hsing))

end Transport

/-! ### The descent theorem -/

/-- Comparison maps for marked pullbacks. The source comparison carries the
whole realised domain onto the other realised domain and intertwines the
two realised maps there. -/
theorem exists_biholomorphic_comparison_of_isMarkedPullback_disc
    {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite) (f : LocalMap S)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    (hD45 : WeylDescentProperty.{u})
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hπX : ∃ π : ℂ → m₁.carrier, MS.IsHoloDiscCover (m₁.marking '' A) π)
    (hfront : (∀ p ∈ frontier (pbDomain f A m₁'), ∃ (B : Set m₁'.carrier)
        (πp : ℂ → m₁'.carrier), p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ MS.IsHoloDiscCover B πp) ∨
      ∀ p ∈ frontier (pbDomain f A m₁'), ∀ᶠ y in 𝓝[≠] p, y ∈ pbDomain f A m₁') :
    ∃ (c : m₁.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ m₂.carrier)
      (d : m₁'.carrier ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ m₂'.carrier),
      IsotopicToIdRel A ((m₁.marking.trans c.toHomeomorph).trans m₂.marking.symm) ∧
      IsotopicToIdRel A ((m₁'.marking.trans d.toHomeomorph).trans m₂'.marking.symm) ∧
      (∀ y, m₂'.marking.symm (d y) ∈ (f.source : Set S) ↔
        m₁'.marking.symm y ∈ (f.source : Set S)) ∧
      ∀ y, m₁'.marking.symm y ∈ (f.source : Set S) →
        pbMap f m₂ m₂' (d y) = c (pbMap f m₁ m₁' y) := by
  obtain ⟨c, hc⟩ := h₁₂
  have : T2Space m₁.carrier := m₁.marking.t2Space
  have : T2Space m₁'.carrier := m₁'.marking.t2Space
  have : CompactSpace m₁.carrier := m₁.marking.compactSpace
  have hAc : IsClosed A := hA.isClosed
  set φ₁ := m₁.marking with hφ₁
  set φ₂ := m₂.marking with hφ₂
  set ψ₁ := m₁'.marking with hψ₁
  set ψ₂ := m₂'.marking with hψ₂
  set U := pbDomain f A m₁' with hUdef
  set U₂ := pbDomain f A m₂' with hU₂def
  set g := pbMap f m₁ m₁' with hgdef
  set g₂ := pbMap f m₂ m₂' with hg₂def
  -- Transport of the marking change: `h = φ₁ ∘ H ∘ φ₁⁻¹ = φ₁ ∘ φ₂⁻¹ ∘ c`.
  set h : m₁.carrier ≃ₜ m₁.carrier :=
    φ₁.symm.trans (((φ₁.trans c.toHomeomorph).trans φ₂.symm).trans φ₁) with hh
  have hiso : IsotopicToIdRel (φ₁ '' A) h := hc.conj φ₁
  obtain ⟨K₁, hK₁⟩ := m₁.isQuasiconformal
  obtain ⟨K₂, hK₂⟩ := m₂.isQuasiconformal
  have hK := hK₁.symm.trans
    (((hK₁.trans (isKQuasiconformal_one_of_biholomorph c)).trans hK₂.symm).trans hK₁)
  obtain ⟨π, hπ⟩ := hπX
  have hU : IsOpen U := isOpen_pbDomain hf hAc
  have hU₂ : IsOpen U₂ := isOpen_pbDomain hf hAc
  have hgd := mdifferentiableAt_pbMap (A := A) hpb₁
  -- D2: with comparison covers at the frontier, or with isolated punctures there.
  obtain ⟨Φ, hid, -, hcomm, hΦK, hΦiso⟩ := hfront.elim
    (fun hcomp => MS.exists_qc_ambientIsotopy_of_isotopicToIdRel
      (hA.image _) hπ hK hiso hU mapsTo_pbMap (isCoveringMap_pbMap hsing) hgd
      (exists_localInverse_pbMap hf hAc hsing hpb₁) hcomp)
    (fun hpunct => MS.exists_qc_ambientIsotopy_of_hasDeckLift_punctured
      (hA.image _) hπ hK (MS.hasDeckLift_of_isotopicToIdRel hπ hiso) hU mapsTo_pbMap
      (isCoveringMap_pbMap hsing) hgd (exists_localInverse_pbMap hf hAc hsing hpb₁) hpunct)
  set Φ₁ := Φ.finalHomeomorph with hΦ₁
  have hΦoff : ∀ y, y ∉ U → Φ₁ y = y := fun y hy =>
    (Φ.finalHomeomorph_apply y).trans ((Φ.final_apply y).trans (hid 1 y hy))
  have hΦU : ∀ u ∈ U, Φ₁ u ∈ U := fun u hu => by
    by_contra hn
    have h1 := hΦoff _ hn
    have h2 : Φ₁ u = u := Φ₁.injective h1
    rw [h2] at hn
    exact hn hu
  -- D3.
  set c' : m₁'.carrier ≃ₜ m₂'.carrier := Φ₁.trans (ψ₁.symm.trans ψ₂) with hc'
  have hc'U : ∀ u ∈ U, c' u ∈ U₂ := fun u hu => by
    show ψ₂.symm (ψ₂ (ψ₁.symm (Φ₁ u))) ∈ regDomain f A
    rw [Homeomorph.symm_apply_apply]
    exact hΦU u hu
  have hc'comm : ∀ u ∈ U, g₂ (c' u) = c (g u) := fun u hu => by
    have h1 : φ₁ (f.totalize (ψ₁.symm (Φ₁ u))) = φ₁ (φ₂.symm (c (g u))) := by
      have := hcomm u hu
      simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply,
        Diffeomorph.coe_toHomeomorph] at this
      exact this
    show φ₂ (f.totalize (ψ₂.symm (ψ₂ (ψ₁.symm (Φ₁ u))))) = c (g u)
    rw [Homeomorph.symm_apply_apply, φ₁.injective h1, Homeomorph.apply_symm_apply]
  have hc'd : ∀ u ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c' u := fun u hu => by
    obtain ⟨s, hs, hsg⟩ := exists_localInverse_pbMap hf hAc hsing hpb₂ (c' u) (hc'U u hu)
    rw [show pbMap f m₂ m₂' (c' u) = c (g u) from hc'comm u hu] at hs
    have hev : ∀ᶠ v in 𝓝 u, s (c (g v)) = c' v := by
      filter_upwards [hU.mem_nhds hu, c'.continuous.continuousAt.eventually hsg] with v hv hv'
      rw [← hc'comm v hv]
      exact hv'
    exact (hs.comp u ((c.mdifferentiable (by simp) _).comp u (hgd u hu))).congr_of_eventuallyEq
      (hev.mono fun v hv => hv.symm)
  -- D4–D5.
  obtain ⟨Kψ₁, hKψ₁⟩ := m₁'.isQuasiconformal
  obtain ⟨Kψ₂, hKψ₂⟩ := m₂'.isQuasiconformal
  have hc'qc : IsQuasiconformal c' := ⟨_, hΦK.trans (hKψ₁.symm.trans hKψ₂)⟩
  have hc'off : ∀ y, y ∉ U → c' y = ψ₂ (ψ₁.symm y) := fun y hy => by
    show ψ₂ (ψ₁.symm (Φ₁ y)) = ψ₂ (ψ₁.symm y)
    rw [hΦoff y hy]
  have hcnt : (ψ₁ ⁻¹' Uᶜ ∩ (f.source : Set S)).Countable := by
    refine hcount.mono ?_
    rintro x ⟨hxU, hxW⟩
    refine ⟨hxW, ?_⟩
    by_contra hxA
    apply hxU
    show ψ₁.symm (ψ₁ x) ∈ regDomain f A
    rw [Homeomorph.symm_apply_apply]
    exact ⟨hxW, hxA⟩
  obtain ⟨d, hd⟩ := hD45 S m₁'.carrier m₂'.carrier ψ₁ ψ₂ (f.source : Set S) U c'
    ⟨_, hKψ₁⟩ ⟨_, hKψ₂⟩ hpb₁.2 hpb₂.2 hc'qc hU hc'd hc'off hcnt
  -- D6.
  have hAU : ψ₁ '' A ⊆ Uᶜ := by
    rintro _ ⟨a, ha, rfl⟩ hmem
    have hmem' : ψ₁.symm (ψ₁ a) ∈ regDomain f A := hmem
    rw [Homeomorph.symm_apply_apply] at hmem'
    exact not_mem_regDomain hfwd ha hmem'
  have hiso' := (hΦiso _ hAU).conj ψ₁.symm
  rw [show ψ₁.symm '' (ψ₁ '' A) = A by simp [Set.image_image]] at hiso'
  refine ⟨c, d, hc, hiso'.congr (fun x => ?_), ?_, ?_⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_symm, Diffeomorph.coe_toHomeomorph, hd,
      hc']
    show ψ₁.symm (Φ₁ (ψ₁ x)) = ψ₂.symm (ψ₂ (ψ₁.symm (Φ₁ (ψ₁ x))))
    rw [Homeomorph.symm_apply_apply]
  · intro y
    rw [hd]
    by_cases hy : y ∈ U
    · exact iff_of_true (hc'U y hy).1 hy.1
    · rw [hc'off y hy, Homeomorph.symm_apply_apply]
  · intro y hyW
    rw [hd]
    by_cases hy : y ∈ U
    · exact hc'comm y hy
    · have ha : f.totalize (ψ₁.symm y) ∈ A := by
        by_contra ha
        exact hy ⟨hyW, ha⟩
      have hmark := hc.apply_eq ha
      change φ₂.symm (c (φ₁ (f.totalize (ψ₁.symm y)))) = f.totalize (ψ₁.symm y) at hmark
      have heq := congrArg φ₂ hmark
      rw [Homeomorph.apply_symm_apply] at heq
      change φ₂ (f.totalize (ψ₂.symm (c' y))) = c (φ₁ (f.totalize (ψ₁.symm y)))
      rw [hc'off y hy, Homeomorph.symm_apply_apply]
      exact heq.symm

/-- **Descent of the marked pullback** (§2, D1–D6). Let `S` be a compact Riemann surface,
`A ⊂ S` finite, and `f` a continuous local map with `f.singularValues ⊆ A`, the forward-marking
condition, and `W ∩ f⁻¹(A)` countable. If `m₁ ~ m₂` relative to `A`, `m₁'` is a marked pullback
of `m₁` and `m₂'` one of `m₂`, then `m₁' ~ m₂'` relative to `A`.

The analytic step D4–D5 enters as `hD45 : WeylDescentProperty`, hyperbolicity as `hhypX`
(of `X₁ ∖ φ₁(A)`) and `hhypY` (comparison sets at the frontier of `ψ₁(W_reg)`). -/
theorem MarkedStructure.Equiv.of_isMarkedPullback_disc
    {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite) (f : LocalMap S)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    (hD45 : WeylDescentProperty.{u})
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hπX : ∃ π : ℂ → m₁.carrier, MS.IsHoloDiscCover (m₁.marking '' A) π)
    (hfront : (∀ p ∈ frontier (pbDomain f A m₁'), ∃ (B : Set m₁'.carrier)
        (πp : ℂ → m₁'.carrier), p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ MS.IsHoloDiscCover B πp) ∨
      ∀ p ∈ frontier (pbDomain f A m₁'), ∀ᶠ y in 𝓝[≠] p, y ∈ pbDomain f A m₁') :
    MarkedStructure.Equiv A m₁' m₂' := by
  obtain ⟨_, d, _, hd, -, -⟩ := exists_biholomorphic_comparison_of_isMarkedPullback_disc
    hA f hf hsing hfwd hcount hD45 h₁₂ hpb₁ hpb₂ hπX hfront
  exact ⟨d, hd⟩

/-- Hyperbolic complements give the disc covers used by descent. -/
theorem exists_compCovers_of_hyperbolic
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S} {f : LocalMap S}
    {m' : MarkedStructure S}
    (hhypY : ∀ p ∈ frontier (pbDomain f A m'), ∃ B : Set m'.carrier,
      p ∉ B ∧ Disjoint (pbDomain f A m') B ∧ IsHyperbolicCompl B) :
    ∀ p ∈ frontier (pbDomain f A m'), ∃ (B : Set m'.carrier) (πp : ℂ → m'.carrier),
      p ∉ B ∧ Disjoint (pbDomain f A m') B ∧ MS.IsHoloDiscCover B πp := by
  intro p hp
  obtain ⟨B, hpB, hUB, hB⟩ := hhypY p hp
  obtain ⟨πp, hπp⟩ := hB.exists_isHoloDiscCover
  exact ⟨B, πp, hpB, hUB, hπp⟩

/-- **Descent of the marked pullback**, with hyperbolicity in the form of hyperbolic complements
(`IsHyperbolicCompl`). -/
theorem MarkedStructure.Equiv.of_isMarkedPullback
    {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {A : Set S} (hA : A.Finite) (f : LocalMap S)
    (hf : Continuous f.map) (hsing : f.singularValues ⊆ A)
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (hcount : ((f.source : Set S) ∩ f.totalize ⁻¹' A).Countable)
    (hD45 : WeylDescentProperty.{u})
    {m₁ m₂ m₁' m₂' : MarkedStructure S} (h₁₂ : MarkedStructure.Equiv A m₁ m₂)
    (hpb₁ : IsMarkedPullback f m₁ m₁') (hpb₂ : IsMarkedPullback f m₂ m₂')
    (hhypX : IsHyperbolicCompl (m₁.marking '' A))
    (hhypY : ∀ p ∈ frontier (pbDomain f A m₁'), ∃ B : Set m₁'.carrier,
      p ∉ B ∧ Disjoint (pbDomain f A m₁') B ∧ IsHyperbolicCompl B) :
    MarkedStructure.Equiv A m₁' m₂' :=
  MarkedStructure.Equiv.of_isMarkedPullback_disc hA f hf hsing hfwd hcount hD45 h₁₂ hpb₁ hpb₂
    hhypX.exists_isHoloDiscCover (Or.inl (exists_compCovers_of_hyperbolic hhypY))

end Thurston
