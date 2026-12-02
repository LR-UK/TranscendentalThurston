module

public import Thurston.Teichmuller.LZExtremal
public import Thurston.Teichmuller.PullbackMap
public import Thurston.Teichmuller.PullbackArea
public import Thurston.Teichmuller.OpensRestrict

@[expose] public section

/-! # Strict decrease of the pullback (SD5, `lem:strict-pullback`)

**Theorem** (`teichDist_lt_of_isMarkedPullback`). The data and hypotheses are those of
nonexpansion, together with:
* the non-exceptional type `(g, |A|, 0)`;
* the **infinite-degree hypothesis** `HasInfiniteSheets f V₀`: there are a connected open
  `V₀ ⊆ W_reg` and a nonempty open `D`, and for every `m` there are `m` disjoint open sheets
  `Ω_i ⊆ V₀`, each mapped injectively onto `D` by `f`.

Then the pullback strictly decreases nonzero Teichmüller distances: `d(σX, σY) < d(X, Y)`.

**Proof.**
- Suppose `d(n₁, n₂) = d(m₁, m₂) = d > 0`, and take an extremal `c : X₁ → X₂` (`exists_extremal`).
- By the equality clause (`extremal_isTeichmullerMap`), `c` restricts on the punctured surfaces
  to a Teichmüller map with initial differential `q ≠ 0`. Its dilatation is `k q̄/|q|`.
- The comparison `L` of the pulled-back structures is `K`-QC (nonexpansion). Since
  `d(n₁, n₂) = d`, it is extremal too, so a Teichmüller map with `r`, the same `k`, and finite
  `‖r‖`.
- On `V₀`, `G₃ ∘ L = c ∘ G` with `G = φ₁ ∘ f` and `G₃ = c ∘ φ₁ ∘ f` holomorphic. Hence:
  - SD2: `r` has the phase of `G^* q` (`exists_ae_phase_eq`);
  - SD3: `r = c₀ G^* q` (`exists_const_of_phase`);
  - SD4: `‖r‖ = ∞` (`quadDiffNorm_eq_top_of_sheets'`). Contradiction.
-/

universe u

open Set Filter Function TopologicalSpace LiZhongQC SurfaceDynamics
open scoped Topology Manifold ContDiff

noncomputable section

namespace Thurston

/-- **Infinitely many sheets** of `f` inside `V₀`, over one nonempty open set. -/
def HasInfiniteSheets {S : Type u} [TopologicalSpace S] (f : LocalMap S) (V₀ : Set S) : Prop :=
  ∃ D : Set S, IsOpen D ∧ D.Nonempty ∧ ∀ m : ℕ, ∃ Ω : Fin m → Set S,
    (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ V₀ ∧ InjOn f.totalize (Ω i) ∧ f.totalize '' Ω i = D) ∧
      Pairwise (Disjoint on Ω)

namespace MarkedStructure

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]

/-- Equal distances have equal extremal dilatations. -/
theorem extDil_eq_of_teichDist_eq {A : Set S} {a b a' b' : MarkedStructure S}
    (h : teichDist A a b = teichDist A a' b') : extDil A a b = extDil A a' b' := by
  have h1 := one_le_extDil (A := A) a b
  have h2 := one_le_extDil (A := A) a' b'
  simp only [teichDist] at h
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
    (by linarith)

end MarkedStructure

section Lift

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] {A : Finset S} {f : LocalMap S}

open MarkedStructure LZBridge

theorem mem_puncturedOpens_of_regDomain (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A)
    (m' : MarkedStructure S) {x : m'.carrier} (hx : m'.marking.symm x ∈ regDomain f (A : Set S)) :
    x ∈ puncturedOpens (m'.markImage A) := by
  rw [mem_puncturedOpens_iff]
  intro hmem
  have hx' : m'.marking (m'.marking.symm x) ∈ m'.markImage A := by
    rw [Homeomorph.apply_symm_apply]; exact hmem
  rw [mem_markImage] at hx'
  exact not_mem_regDomain hfwd hx' hx

theorem pbMap_mem_puncturedOpens (m m' : MarkedStructure S) {x : m'.carrier}
    (hx : m'.marking.symm x ∈ regDomain f (A : Set S)) :
    pbMap f m m' x ∈ puncturedOpens (m.markImage A) := by
  rw [mem_puncturedOpens_iff]
  intro hmem
  have h := hx.2
  simp only [mem_preimage, mem_compl_iff, Finset.mem_coe] at h
  have e : pbMap f m m' x = m.marking (f.totalize (m'.marking.symm x)) := rfl
  rw [e, mem_markImage] at hmem
  exact h hmem

end Lift

section Main

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

open MarkedStructure LZBridge

/-- Equality in pullback nonexpansion forces proportionality to the pullback
of a nonzero extremal differential. A contradiction to that proportionality
on the connected regular domain implies strict decrease. -/
theorem teichDist_lt_of_isMarkedPullback_of_no_proportional_differentials {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (f : LocalMap S) (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (hopen : IsOpenMap f.map)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hfqc : IsLocallyKQCOn K₀ f.totalize (regDomain f (A : Set S)))
    (hdisc : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hhyp : DescentHyp (A : Set S) f) {V₀ : Set S} (hV₀ : IsOpen V₀) (hV₀c : IsPreconnected V₀)
    (hV₀reg : V₀ ⊆ regDomain f (A : Set S)) (hV₀ne : V₀.Nonempty)
    {m₁ m₂ n₁ n₂ : MarkedStructure S}
    (hn₁ : IsMarkedPullback f m₁ n₁) (hn₂ : IsMarkedPullback f m₂ n₂)
    (hConflict : ∀ (D : MarkedStructure S)
      (G : (D.toLZ A hg).X.carrier → (m₁.toLZ A hg).X.carrier)
      (V : Set (D.toLZ A hg).X.carrier),
      IsMarkedPullback f m₁ D →
      (∀ p, p ∈ V ↔ D.marking.symm (D.toLZVal A hg p) ∈ V₀) →
      (∀ p ∈ V, m₁.toLZVal A hg (G p) = pbMap f m₁ D (D.toLZVal A hg p)) →
      IsOpen V → ContinuousOn G V →
      (∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p) →
      ∀ (q : (m₁.toLZ A hg).X.carrier → ℂ → ℂ) (r : (D.toLZ A hg).X.carrier → ℂ → ℂ),
      q ∈ admissibleQDInterior (m₁.toLZ A hg).X.structure' →
      IsHolQuadDiff q → q ≠ 0 → IsHolQuadDiff r → quadDiffNorm r < ⊤ →
      ∀ c : ℝ, 0 < c →
      (∀ p ∈ V, ∀ z ∈ pbDom G V p, r p z = c * pbQD q G p z) → False)
    (hd : 0 < teichDist (A : Set S) m₁ m₂) :
    teichDist (A : Set S) n₁ n₂ < teichDist (A : Set S) m₁ m₂ := by
  classical
  have hA : (A : Set S).Finite := A.finite_toSet
  have hle := teichDist_le_of_isMarkedPullback hA f hf hsing hfwd hopen hK₀ hfqc hdisc hhyp hn₁ hn₂
  refine lt_of_le_of_ne hle fun heq => ?_
  -- the extremal comparison and its Teichmüller form
  obtain ⟨c, hc, hiso⟩ := exists_extremal hg hex m₁ m₂
  set K := extDil (A : Set S) m₁ m₂ with hKdef
  obtain ⟨K₁, hφ₁⟩ := m₁.isQuasiconformal
  let m₃ : MarkedStructure S :=
    { carrier := m₂.carrier, marking := m₁.marking.trans c,
      isQuasiconformal := ⟨_, hφ₁.trans hc⟩ }
  have h₃₂ : MarkedStructure.Equiv (A : Set S) m₃ m₂ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) m₂.carrier ω, hiso.congr fun x => by simp [m₃]⟩
  have hd₃ : teichDist (A : Set S) m₁ m₃ = teichDist (A : Set S) m₁ m₂ := teichDist_congr_right h₃₂
  have hK₃ : K = extDil (A : Set S) m₁ m₃ := (extDil_eq_of_teichDist_eq hd₃).symm
  have hiso₃ : IsotopicToIdRel (A : Set S) ((m₁.marking.trans c).trans m₃.marking.symm) :=
    (IsotopicToIdRel.refl _).congr fun x => by simp [m₃]
  obtain ⟨c', k, q, q', hrel, hk, hKk, hadm, -⟩ :=
    extremal_isTeichmullerMap (m₂ := m₃) hg hex c hc hiso₃ hK₃ (by rw [hd₃]; exact hd)
  -- the pulled-back structures (as in nonexpansion)
  have hAc : IsClosed (A : Set S) := hA.isClosed
  have hV : IsOpen (regDomain f (A : Set S)) := isOpen_regDomain hf hAc
  have htot : ContinuousOn f.totalize (regDomain f (A : Set S)) :=
    (f.continuousOn_totalize hf).mono inter_subset_left
  have hdesc : ∀ {a b a' b' : MarkedStructure S}, MarkedStructure.Equiv (A : Set S) a b →
      IsMarkedPullback f a a' → IsMarkedPullback f b b' →
        MarkedStructure.Equiv (A : Set S) a' b' :=
    fun hab ha hb => MarkedStructure.Equiv.of_isMarkedPullback_of_isOpenMap_disc hA f hf hsing hfwd
      hopen hab ha hb (hhyp _ _ ha).1 (hhyp _ _ ha).2
  have hK₁' : 1 ≤ K₀ * K₁ := one_le_mul_of_one_le_of_one_le hK₀ hφ₁.1
  have hφ₃ : IsKQuasiconformal (K₁ * K) m₃.marking := hφ₁.trans hc
  have hK₃' : 1 ≤ K₀ * (K₁ * K) := one_le_mul_of_one_le_of_one_le hK₀ hφ₃.1
  have hp₁ := isMarkedPullback_pbData hAc f hf hfqc hdisc m₁ hφ₁ hK₁'
  have hp₃ := isMarkedPullback_pbData hAc f hf hfqc hdisc m₃ hφ₃ hK₃'
  set d₁ := pbData hK₁' hV (m₁.marking.continuous.comp_continuousOn htot)
    (hfqc.comp hφ₁) with hd₁
  set d₃ := pbData hK₃' hV (m₃.marking.continuous.comp_continuousOn htot)
    (hfqc.comp hφ₃) with hd₃'
  have hcmp : IsKQuasiconformal K (d₁.cmp d₃) :=
    isKQuasiconformal_cmp_pbData hK₁' hK₃' hV _ (hfqc.comp hφ₁) hc _ (hfqc.comp hφ₃)
  set D₁ := d₁.toMarkedStructure with hD₁
  set D₃ := d₃.toMarkedStructure with hD₃
  have e₁ : MarkedStructure.Equiv (A : Set S) n₁ D₁ :=
    hdesc (MarkedStructure.Equiv.refl m₁) hn₁ hp₁
  have e₃ : MarkedStructure.Equiv (A : Set S) D₃ n₂ := hdesc h₃₂ hp₃ hn₂
  have hDD : teichDist (A : Set S) D₁ D₃ = teichDist (A : Set S) m₁ m₂ := by
    rw [← teichDist_congr_left e₁, teichDist_congr_right e₃]; exact heq
  have hKL : K = extDil (A : Set S) D₁ D₃ := (extDil_eq_of_teichDist_eq hDD).symm
  have hisoL : IsotopicToIdRel (A : Set S) ((D₁.marking.trans (d₁.cmp d₃)).trans D₃.marking.symm) :=
    (IsotopicToIdRel.refl _).congr fun _ => rfl
  obtain ⟨L', k', r, r', hrelL, hk', hKk', hadmL, hfinL⟩ :=
    extremal_isTeichmullerMap hg hex (d₁.cmp d₃) hcmp hisoL hKL (by rw [hDD]; exact hd)
  have hkk : k' = k := by
    have h1 : k < 1 := hadm.2.k_lt_one
    have h2 : k' < 1 := hadmL.2.k_lt_one
    have e : (1 + k') / (1 - k') = (1 + k) / (1 - k) := by rw [← hKk', ← hKk]
    rw [div_eq_div_iff (by linarith) (by linarith)] at e
    nlinarith
  subst hkk
  -- the maps on the punctured surfaces
  haveI : Nonempty (m₁.toLZ A hg).X.carrier :=
    @ConnectedSpace.toNonempty _ _ (m₁.toLZ A hg).X.connectedSpace
  haveI : Nonempty (m₃.toLZ A hg).X.carrier :=
    @ConnectedSpace.toNonempty _ _ (m₃.toLZ A hg).X.connectedSpace
  set W₁ : Set D₁.carrier := D₁.marking.symm ⁻¹' V₀ with hW₁
  set W₃ : Set D₃.carrier := D₃.marking.symm ⁻¹' V₀ with hW₃
  have hW₁o : IsOpen W₁ := hV₀.preimage D₁.marking.symm.continuous
  have hW₃o : IsOpen W₃ := hV₀.preimage D₃.marking.symm.continuous
  have hW₁pb : W₁ ⊆ pbDomain f (A : Set S) D₁ := fun x hx => hV₀reg hx
  have hW₃pb : W₃ ⊆ pbDomain f (A : Set S) D₃ := fun x hx => hV₀reg hx
  have hW₁U : ∀ x ∈ W₁, pbMap f m₁ D₁ x ∈ puncturedOpens (m₁.markImage A) := fun x hx =>
    pbMap_mem_puncturedOpens m₁ D₁ (hV₀reg hx)
  have hW₃U : ∀ x ∈ W₃, pbMap f m₃ D₃ x ∈ puncturedOpens (m₃.markImage A) := fun x hx =>
    pbMap_mem_puncturedOpens m₃ D₃ (hV₀reg hx)
  have hF₁d : ∀ x ∈ W₁, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pbMap f m₁ D₁) x := fun x hx =>
    mdifferentiableAt_pbMap hp₁ x (hW₁pb hx)
  have hF₃d : ∀ x ∈ W₃, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pbMap f m₃ D₃) x := fun x hx =>
    mdifferentiableAt_pbMap hp₃ x (hW₃pb hx)
  have hF₁c : ContinuousOn (pbMap f m₁ D₁) W₁ := fun x hx =>
    (hF₁d x hx).continuousAt.continuousWithinAt
  have hF₃c : ContinuousOn (pbMap f m₃ D₃) W₃ := fun x hx =>
    (hF₃d x hx).continuousAt.continuousWithinAt
  have hF₁i : ∀ x ∈ W₁, ∃ N ∈ 𝓝 x, InjOn (pbMap f m₁ D₁) N := fun x hx =>
    injOn_nhds_of_isCoveringMap (isOpen_pbDomain hf hAc) mapsTo_pbMap
      (isCoveringMap_pbMap (m := m₁) (m' := D₁) hsing) x (hW₁pb hx)
  have hF₃i : ∀ x ∈ W₃, ∃ N ∈ 𝓝 x, InjOn (pbMap f m₃ D₃) N := fun x hx =>
    injOn_nhds_of_isCoveringMap (isOpen_pbDomain hf hAc) mapsTo_pbMap
      (isCoveringMap_pbMap (m := m₃) (m' := D₃) hsing) x (hW₃pb hx)
  set G : (D₁.toLZ A hg).X.carrier → (m₁.toLZ A hg).X.carrier :=
    opensRestrict (puncturedOpens (D₁.markImage A)) (puncturedOpens (m₁.markImage A))
      (pbMap f m₁ D₁) (Classical.arbitrary _) with hG
  set G₃ : (D₃.toLZ A hg).X.carrier → (m₃.toLZ A hg).X.carrier :=
    opensRestrict (puncturedOpens (D₃.markImage A)) (puncturedOpens (m₃.markImage A))
      (pbMap f m₃ D₃) (Classical.arbitrary _) with hG₃
  set V : Set (D₁.toLZ A hg).X.carrier :=
    (Subtype.val ⁻¹' W₁ : Set (puncturedOpens (D₁.markImage A))) with hVdef
  set V₃ : Set (D₃.toLZ A hg).X.carrier :=
    (Subtype.val ⁻¹' W₃ : Set (puncturedOpens (D₃.markImage A))) with hV₃def
  have hVo : IsOpen V := hW₁o.preimage continuous_subtype_val
  have hV₃o : IsOpen V₃ := hW₃o.preimage continuous_subtype_val
  have hGc : ContinuousOn G V := continuousOn_opensRestrict _ hF₁c hW₁U
  have hG₃c : ContinuousOn G₃ V₃ := continuousOn_opensRestrict _ hF₃c hW₃U
  have hGd : ∀ p ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G p := fun p hp =>
    mdifferentiableAt_opensRestrict _ hW₁o hF₁c hW₁U hp (hF₁d _ hp)
  have hG₃d : ∀ p ∈ V₃, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G₃ p := fun p hp =>
    mdifferentiableAt_opensRestrict _ hW₃o hF₃c hW₃U hp (hF₃d _ hp)
  have hGi : ∀ p ∈ V, ∃ N ∈ 𝓝 p, InjOn G N := fun p hp =>
    exists_injOn_opensRestrict _ hW₁o hW₁U hp (hF₁i _ hp)
  have hG₃i : ∀ p ∈ V₃, ∃ N ∈ 𝓝 p, InjOn G₃ N := fun p hp =>
    exists_injOn_opensRestrict _ hW₃o hW₃U hp (hF₃i _ hp)
  have hLV : MapsTo L' V V₃ := by
    intro x hx
    show D₃.marking.symm (D₃.toLZVal A hg (L' x)) ∈ V₀
    rw [hrelL x]
    exact hx
  have hcomm : ∀ x ∈ V, G₃ (L' x) = c' (G x) := by
    intro x hx
    apply Subtype.ext
    have h1 := hrel (G x)
    have h2 : m₃.toLZVal A hg (G₃ (L' x)) = pbMap f m₃ D₃ (D₃.toLZVal A hg (L' x)) :=
      val_opensRestrict (hW₃U _ (hLV hx))
    have h3 : m₁.toLZVal A hg (G x) = pbMap f m₁ D₁ (D₁.toLZVal A hg x) :=
      val_opensRestrict (hW₁U _ hx)
    change m₃.toLZVal A hg (G₃ (L' x)) = m₃.toLZVal A hg (c' (G x))
    rw [h1, h2, hrelL x, h3]
    rfl
  -- SD2: the phase identity
  have hTL := teichmullerMap_beltrami hadmL.2
  have hTc := teichmullerMap_beltrami hadm.2
  have hph : ∀ p ∈ V, ∃ N ∈ 𝓝 (chartAt ℂ p p), ∀ᵐ z ∂MeasureTheory.volume, z ∈ N →
      (starRingEnd ℂ) (r p z) / (‖r p z‖ : ℂ) =
        (starRingEnd ℂ) (pbQD q G p z) / (‖pbQD q G p z‖ : ℂ) := fun p hp =>
    exists_ae_phase_eq hVo hV₃o hLV hGc hGd hGi hG₃c hG₃d hG₃i hcomm hk.ne' hTL.1 hTc.1 hp
  -- connectedness and nonemptiness of `V`
  have hW₁mem : ∀ x ∈ W₁, x ∈ puncturedOpens (D₁.markImage A) := fun x hx =>
    mem_puncturedOpens_of_regDomain hfwd D₁ (hV₀reg hx)
  have hVimg : (Subtype.val '' V : Set D₁.carrier) = W₁ := by
    refine Subset.antisymm ?_ fun x hx => ⟨⟨x, hW₁mem x hx⟩, hx, rfl⟩
    rintro _ ⟨y, hy, rfl⟩; exact hy
  have hVc : IsPreconnected V := by
    refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
    change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' W₁ :
      Set (puncturedOpens (D₁.markImage A))))
    rw [show (Subtype.val '' (Subtype.val ⁻¹' W₁ : Set (puncturedOpens (D₁.markImage A))) :
      Set D₁.carrier) = W₁ from hVimg, hW₁, Homeomorph.preimage_symm]
    exact hV₀c.image _ D₁.marking.continuous.continuousOn
  have hVne : V.Nonempty := by
    obtain ⟨v, hv⟩ := hV₀ne
    have hvW : D₁.marking v ∈ W₁ := by simpa [hW₁] using hv
    exact ⟨⟨D₁.marking v, hW₁mem _ hvW⟩, hvW⟩
  -- SD3: the constant ratio
  obtain ⟨c₀, hc₀, hrc⟩ := exists_const_of_phase hadm.2.initial hadm.2.initial_ne
    hadmL.2.initial hVo hVc hVne hGc hGd hGi hph
  exact hConflict D₁ G V hp₁ (fun _ => Iff.rfl)
    (fun _ hp => val_opensRestrict (hW₁U _ hp)) hVo hGc hGd
    q r hadm.1 hadm.2.initial hadm.2.initial_ne hadmL.2.initial hfinL c₀ hc₀ hrc

/-- **Strict decrease of the pullback** (`lem:strict-pullback`). -/
theorem teichDist_lt_of_isMarkedPullback {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (f : LocalMap S) (hf : Continuous f.map)
    (hsing : f.singularValues ⊆ (A : Set S))
    (hfwd : ∀ x : f.source, (x : S) ∈ A → f.map x ∈ A) (hopen : IsOpenMap f.map)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀) (hfqc : IsLocallyKQCOn K₀ f.totalize (regDomain f (A : Set S)))
    (hdisc : ∀ x ∈ (f.source : Set S), f.totalize x ∈ (A : Set S) →
      ∀ᶠ y in 𝓝[≠] x, y ∈ regDomain f (A : Set S))
    (hhyp : DescentHyp (A : Set S) f) {V₀ : Set S} (hV₀ : IsOpen V₀) (hV₀c : IsPreconnected V₀)
    (hV₀reg : V₀ ⊆ regDomain f (A : Set S)) (hsh : HasInfiniteSheets f V₀)
    {m₁ m₂ n₁ n₂ : MarkedStructure S}
    (hn₁ : IsMarkedPullback f m₁ n₁) (hn₂ : IsMarkedPullback f m₂ n₂)
    (hd : 0 < teichDist (A : Set S) m₁ m₂) :
    teichDist (A : Set S) n₁ n₂ < teichDist (A : Set S) m₁ m₂ := by
  classical
  obtain ⟨D, hDo, hDne, hsheets⟩ := hsh
  obtain ⟨Ω₁, hΩ₁, -⟩ := hsheets 1
  have hV₀ne : V₀.Nonempty := by
    obtain ⟨y, hy⟩ := hDne
    rw [← (hΩ₁ 0).2.2.2] at hy
    obtain ⟨v, hv, -⟩ := hy
    exact ⟨v, (hΩ₁ 0).2.1 hv⟩
  refine teichDist_lt_of_isMarkedPullback_of_no_proportional_differentials hg hex f hf
    hsing hfwd hopen hK₀ hfqc hdisc hhyp hV₀ hV₀c hV₀reg hV₀ne hn₁ hn₂ ?_ hd
  intro D₁ G V _ hVeq hGval hVo hGc hGd q r _ hq hqne hr hfinL c₀ hc₀ hrc
  let W₁ : Set D₁.carrier := D₁.marking.symm ⁻¹' V₀
  have hW₁mem : ∀ x ∈ W₁, x ∈ puncturedOpens (D₁.markImage A) := fun x hx =>
    mem_puncturedOpens_of_regDomain hfwd D₁ (hV₀reg hx)
  have hVdef (p : (D₁.toLZ A hg).X.carrier) : p ∈ V ↔ D₁.toLZVal A hg p ∈ W₁ :=
    hVeq p
  -- SD4: the sheets in the punctured surfaces, and infinite area
  set DX : Set (m₁.toLZ A hg).X.carrier :=
    (Subtype.val ⁻¹' (m₁.marking '' D) : Set (puncturedOpens (m₁.markImage A))) with hDX
  have hDXo : IsOpen DX :=
    (m₁.marking.isOpenMap D hDo).preimage continuous_subtype_val
  have hDnA : ∀ y ∈ D, y ∉ (A : Set S) := by
    intro y hy hyA
    rw [← (hΩ₁ 0).2.2.2] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact ((hV₀reg ((hΩ₁ 0).2.1 hv)).2) hyA
  have hmemX : ∀ y ∈ D, m₁.marking y ∈ puncturedOpens (m₁.markImage A) := fun y hy => by
    rw [mem_puncturedOpens_iff, mem_markImage]; exact hDnA y hy
  have hDXne : DX.Nonempty := by
    obtain ⟨y, hy⟩ := hDne
    exact ⟨⟨m₁.marking y, hmemX y hy⟩, y, hy, rfl⟩
  have hsheetsY : ∀ m : ℕ, ∃ Ω : Fin m → Set (D₁.toLZ A hg).X.carrier,
      (∀ i, IsOpen (Ω i) ∧ Ω i ⊆ V ∧ InjOn G (Ω i) ∧ G '' Ω i = DX) ∧
        Pairwise (Disjoint on Ω) := by
    intro m
    obtain ⟨Ω, hΩ, hΩd⟩ := hsheets m
    have hlift : ∀ i, ∀ y ∈ D₁.marking '' Ω i, y ∈ W₁ := by
      rintro i _ ⟨v, hv, rfl⟩
      show D₁.marking.symm (D₁.marking v) ∈ V₀
      rw [Homeomorph.symm_apply_apply]; exact (hΩ i).2.1 hv
    refine ⟨fun i => (Subtype.val ⁻¹' (D₁.marking '' Ω i) :
      Set (puncturedOpens (D₁.markImage A))), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (D₁.marking.isOpenMap _ (hΩ i).1).preimage continuous_subtype_val
    · intro y hy; exact (hVdef y).2 (hlift i _ hy)
    · intro a ha b hb hab
      have ea : m₁.toLZVal A hg (G a) = pbMap f m₁ D₁ (D₁.toLZVal A hg a) :=
        hGval a ((hVdef a).2 (hlift i _ ha))
      have eb : m₁.toLZVal A hg (G b) = pbMap f m₁ D₁ (D₁.toLZVal A hg b) :=
        hGval b ((hVdef b).2 (hlift i _ hb))
      have e : m₁.toLZVal A hg (G a) = m₁.toLZVal A hg (G b) := by rw [hab]
      rw [ea, eb] at e
      obtain ⟨va, hva, hva'⟩ := ha
      obtain ⟨vb, hvb, hvb'⟩ := hb
      have e' : f.totalize va = f.totalize vb := by
        have h := m₁.marking.injective e
        have ha' : D₁.toLZVal A hg a = D₁.marking va := hva'.symm
        have hb' : D₁.toLZVal A hg b = D₁.marking vb := hvb'.symm
        rw [ha', hb', Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply,
          Homeomorph.symm_apply_apply] at h
        exact h
      have hv := (hΩ i).2.2.1 hva hvb e'
      apply Subtype.ext
      rw [← hva', ← hvb', hv]
    · refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨y, hy, rfl⟩
        have ey : m₁.toLZVal A hg (G y) = pbMap f m₁ D₁ (D₁.toLZVal A hg y) :=
          hGval y ((hVdef y).2 (hlift i _ hy))
        show m₁.toLZVal A hg (G y) ∈ m₁.marking '' D
        rw [ey]
        obtain ⟨v, hv, hv'⟩ := hy
        refine ⟨f.totalize v, ?_, ?_⟩
        · rw [← (hΩ i).2.2.2]; exact mem_image_of_mem _ hv
        · show _ = m₁.marking (f.totalize (D₁.marking.symm (D₁.toLZVal A hg y)))
          rw [show D₁.toLZVal A hg y = D₁.marking v from hv'.symm, Homeomorph.symm_apply_apply]
      · obtain ⟨y, hy, hyx⟩ := hx
        rw [← (hΩ i).2.2.2] at hy
        obtain ⟨v, hv, rfl⟩ := hy
        have hvW : D₁.marking v ∈ W₁ := hlift i _ ⟨v, hv, rfl⟩
        refine ⟨⟨D₁.marking v, hW₁mem _ hvW⟩, ⟨v, hv, rfl⟩, ?_⟩
        apply Subtype.ext
        have ey : m₁.toLZVal A hg (G ⟨D₁.marking v, hW₁mem _ hvW⟩) =
            pbMap f m₁ D₁ (D₁.marking v) := hGval _ ((hVdef _).2 hvW)
        change m₁.toLZVal A hg (G ⟨D₁.marking v, hW₁mem _ hvW⟩) = m₁.toLZVal A hg x
        rw [ey]
        exact (congrArg (fun z => m₁.marking (f.totalize z))
          (D₁.marking.symm_apply_apply v)).trans hyx
    · intro i j hij
      refine Set.disjoint_left.2 ?_
      rintro y ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
      have : v = w := D₁.marking.injective (hv'.trans hw'.symm)
      subst this
      exact Set.disjoint_left.1 (hΩd hij) hv hw
  haveI : SecondCountableTopology D₁.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ D₁.carrier
  haveI : SecondCountableTopology (D₁.toLZ A hg).X.carrier := by
    change SecondCountableTopology (puncturedOpens (D₁.markImage A))
    infer_instance
  have htop := quadDiffNorm_eq_top_of_sheets' hq hqne hr
    hVo hGc hGd hc₀ hrc hDXo hDXne hsheetsY
  rw [htop] at hfinL
  exact lt_irrefl _ hfinL

end Main

end Thurston

end
