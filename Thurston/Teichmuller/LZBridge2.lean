module

public import Thurston.Teichmuller.LZBridge
public import Thurston.Teichmuller.LZExtend
public import Thurston.Teichmuller.LZUniformization
public import Thurston.MS.BaerEpstein
public import LiZhongQC.Lemmas.BranchedLiftCore
public import LiZhongQC.Lemmas.UniformizedUniqueness

@[expose] public section

/-! # Bridge to Li–Zhong: extension direction and consequences (B3–B4)

Throughout, `(g, |A|, 0)` is non-exceptional, i.e. `2g - 2 + |A| > 0` apart from `(1, 0)`. This is
the manuscript's standing assumption.

* `kComparable_of_lzComparison` (B3): a Li–Zhong comparison of the punctured surfaces gives a
  comparison in our model with the same dilatation bound.
  - The comparison extends to a `K`-QC map of the compact surfaces (`s82lc_extend_homeomorph`,
    `isKQCRS_extend`).
  - Its homotopy on `S ∖ A` becomes an isotopy relative to `A` (`MS.isotopicToIdRel_of_homotopic'`,
    with the disc cover of `S ∖ A` from `exists_isHoloDiscCover_punctured`).
* `teichDist_eq_teichDistanceFT` (B4): the two Teichmüller distances agree.
* `equiv_of_teichDist_eq_zero` (B4): **`d = 0 ⇒` equivalence**, from Li–Zhong's distance separation
  (Teichmüller's existence and uniqueness theorem).
-/

universe u

open Set LiZhongQC unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

namespace MarkedStructure

open LZBridge

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]

/-- The disc cover of the base `S ∖ A`. -/
theorem exists_isHoloDiscCover_base {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) : ∃ π : ℂ → S, MS.IsHoloDiscCover (A : Set S) π :=
  exists_isHoloDiscCover_punctured (X := LZBridge.closedRS S) A hg rfl hex

/-- **B3: Li–Zhong comparisons give comparisons in our model.** -/
theorem kComparable_of_lzComparison {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {K : ℝ} {m₁ m₂ : MarkedStructure S}
    (c' : (m₁.toLZ A hg).X.carrier ≃ₜ (m₂.toLZ A hg).X.carrier) (hc' : IsKQCRS c' K)
    (hhom : ContinuousMap.Homotopic
        (((m₁.toLZ A hg).marking.trans c' : puncturedOpens A ≃ₜ (m₂.toLZ A hg).X.carrier) :
          C(puncturedOpens A, (m₂.toLZ A hg).X.carrier))
        ((m₂.toLZ A hg).marking : C(puncturedOpens A, (m₂.toLZ A hg).X.carrier))) :
    KComparable (A : Set S) K m₁ m₂ := by
  classical
  obtain ⟨fb, hfbι, hfbP⟩ :=
    s82lc_extend_homeomorph (m₁.toLZ A hg).X.structure' (m₂.toLZ A hg).X.structure' c'
  have hfbK : IsKQCRS fb K := isKQCRS_extend _ _ hc' hfbι
  set f : m₁.carrier ≃ₜ m₂.carrier := fb with hfdef
  have hfv : ∀ y : (m₁.toLZ A hg).X.carrier,
      f (m₁.toLZVal A hg y) = m₂.toLZVal A hg (c' y) := hfbι
  -- `f` maps `φ₁(A)` onto `φ₂(A)`
  have hP : f '' (↑(m₁.markImage A) : Set m₁.carrier) = ↑(m₂.markImage A) := hfbP
  have hfP : ∀ y : m₁.carrier, y ∈ m₁.markImage A ↔ f y ∈ m₂.markImage A := by
    intro y
    constructor
    · intro hy
      have : f y ∈ f '' (↑(m₁.markImage A) : Set m₁.carrier) := mem_image_of_mem f hy
      rw [hP] at this
      exact this
    · intro hy
      have : f y ∈ f '' (↑(m₁.markImage A) : Set m₁.carrier) := by rw [hP]; exact hy
      obtain ⟨y', hy', hyy'⟩ := this
      rw [← f.injective hyy']
      exact hy'
  -- the change of marking `H = φ₂⁻¹ ∘ f ∘ φ₁`
  set H : S ≃ₜ S := (m₁.marking.trans f).trans m₂.marking.symm with hHdef
  obtain ⟨K₁, h₁⟩ := m₁.isQuasiconformal
  obtain ⟨K₂, h₂⟩ := m₂.isQuasiconformal
  have hfK : IsKQuasiconformal K f := hfbK
  have hHK : IsKQuasiconformal (K₁ * K * K₂) H := (h₁.trans hfK).trans h₂.symm
  have hsA : ∀ x, x ∉ (A : Set S) → H.symm x ∉ (A : Set S) := by
    intro x hx hHx
    apply hx
    have h1 : m₁.marking (H.symm x) ∈ m₁.markImage A := (m₁.mem_markImage A _).2 hHx
    have h2 : m₁.marking (H.symm x) = f.symm (m₂.marking x) := by simp [hHdef]
    rw [h2, hfP, f.apply_symm_apply, m₂.mem_markImage] at h1
    exact h1
  -- the homotopy on `S ∖ A`
  obtain ⟨G⟩ := hhom
  have hmemA : ∀ x : ((A : Set S)ᶜ : Set S), (x : S) ∈ puncturedOpens A := fun x =>
    (mem_puncturedOpens_iff A _).2 x.2
  have hnot : ∀ y : (m₂.toLZ A hg).X.carrier,
      m₂.marking.symm (m₂.toLZVal A hg y) ∉ (A : Set S) := by
    intro y hy
    have h1 := (m₂.mem_markImage A _).2 hy
    rw [m₂.marking.apply_symm_apply] at h1
    exact m₂.toLZVal_not_mem A hg y h1
  have hvalc : Continuous (m₂.toLZVal A hg) := continuous_subtype_val
  let Hh : C(I × ((A : Set S)ᶜ : Set S), ((A : Set S)ᶜ : Set S)) :=
    ⟨fun q => ⟨m₂.marking.symm (m₂.toLZVal A hg (G (σ q.1, ⟨q.2, hmemA q.2⟩))), hnot _⟩, by
      refine Continuous.subtype_mk ?_ _
      refine m₂.marking.symm.continuous.comp (hvalc.comp ?_)
      exact G.continuous.comp ((continuous_symm.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))⟩
  have hH0 : ∀ x, Hh (0, x) = x := by
    intro x
    apply Subtype.ext
    show m₂.marking.symm (m₂.toLZVal A hg (G (σ 0, ⟨x, hmemA x⟩))) = x
    rw [symm_zero, G.apply_one]
    exact m₂.marking.symm_apply_apply x
  have hH1 : ∀ x, (Hh (1, x) : S) = H x := by
    intro x
    show m₂.marking.symm (m₂.toLZVal A hg (G (σ 1, ⟨x, hmemA x⟩))) = H x
    rw [symm_one, G.apply_zero]
    show m₂.marking.symm (m₂.toLZVal A hg (c' ((m₁.toLZ A hg).marking ⟨x, hmemA x⟩))) = H x
    rw [← hfv, m₁.toLZVal_marking]
    rfl
  obtain ⟨π, hπ⟩ := exists_isHoloDiscCover_base hg hex
  exact ⟨f, hfK, MS.isotopicToIdRel_of_homotopic' A.finite_toSet hπ hHK hsA hH0 hH1⟩

/-- **B4: our distance is at most Li–Zhong's.** -/
theorem teichDist_le_teichDistanceFT {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (m₁ m₂ : MarkedStructure S) :
    teichDist (A : Set S) m₁ m₂ ≤
      teichDistanceFT (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg)) := by
  obtain ⟨h, hh, hhom, hd, -⟩ := ft_attained hex (m₁.toLZ A hg) (m₂.toLZ A hg)
  haveI : Nonempty (m₁.toLZ A hg).X.carrier :=
    @ConnectedSpace.toNonempty _ _ (m₁.toLZ A hg).X.connectedSpace
  have hK1 : 1 ≤ (maxDilatationRS h).toReal := s29_m_one_le_toReal hh
  have hle : maxDilatationRS h ≤ ENNReal.ofReal (maxDilatationRS h).toReal := by
    rw [ENNReal.ofReal_toReal (s29_m_maxDilatationRS_ne_top hh)]
  have hKh := utm_d_isKQCRS_of_maxDil hh hK1 hle
  have hcomp := kComparable_of_lzComparison hg hex h hKh hhom
  rw [hd]
  have := teichDist_le hcomp
  linarith

/-- **B4: the two Teichmüller distances agree.** -/
theorem teichDist_eq_teichDistanceFT {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) (m₁ m₂ : MarkedStructure S) :
    teichDist (A : Set S) m₁ m₂ =
      teichDistanceFT (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg)) := by
  refine le_antisymm (teichDist_le_teichDistanceFT hg hex m₁ m₂) ?_
  set t := teichDistanceFT (Quot.mk _ (m₁.toLZ A hg)) (Quot.mk _ (m₂.toLZ A hg))
  have hpos : 0 < extDil (A : Set S) m₁ m₂ := lt_of_lt_of_le one_pos (one_le_extDil m₁ m₂)
  have hexp : Real.exp (2 * t) ≤ extDil (A : Set S) m₁ m₂ := by
    refine le_csInf (dilSet_nonempty m₁ m₂) fun K hK => ?_
    have h1 := teichDistanceFT_le_of_kComparable hg hK
    have hK1 : (0 : ℝ) < K := lt_of_lt_of_le one_pos (KComparable.one_le hK)
    rw [← Real.exp_log hK1]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := (Real.le_log_iff_exp_le hpos).2 hexp
  simp only [teichDist]
  linarith

/-- **B4: `d = 0 ⇒` equivalence** (Teichmüller's theorem, through Li–Zhong). -/
theorem equiv_of_teichDist_eq_zero {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (hex : ¬ IsExceptionalType g A.card 0) {m₁ m₂ : MarkedStructure S}
    (h0 : teichDist (A : Set S) m₁ m₂ = 0) : Equiv (A : Set S) m₁ m₂ := by
  rw [teichDist_eq_teichDistanceFT hg hex] at h0
  have hq := ft_teichDistanceFT_eq_zero hex _ _ h0
  obtain ⟨c', hbih, hhom⟩ := ft_equiv_of_eq hq
  have hc'1 : IsKQCRS c' 1 := (isKQCRS_one_iff c').2 hbih
  obtain ⟨f, hf1, hiso⟩ := kComparable_of_lzComparison hg hex c' hc'1 hhom
  have hbf : IsBiholomorphic f := (isKQCRS_one_iff f).1 hf1
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := hbf.1
  have hsymm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm := (IsBiholomorphic.homeomorph_symm hbf).1
  exact ⟨{ toEquiv := f.toEquiv
           contMDiff_toFun := hmd.contMDiff
           contMDiff_invFun := hsymm.contMDiff }, hiso.congr fun _ => rfl⟩

/-- `s31hy_homeo_punctured` with the identification `e = ι` made explicit. -/
theorem exists_biholomorphic_punctured {T : Type u} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ) ω T] {X : ClosedRS.{u}} (P : Finset X.carrier) (ι : T → X.carrier)
    (hemb : Topology.IsOpenEmbedding ι) (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ι)
    (hrange : range ι = (↑P : Set X.carrier)ᶜ) :
    ∃ e : T ≃ₜ puncturedOpens P, IsBiholomorphic e ∧ ∀ s, (e s : X.carrier) = ι s := by
  have hmem : ∀ s, ι s ∈ puncturedOpens P := fun s => by
    have : ι s ∈ range ι := mem_range_self s
    rw [hrange] at this
    exact this
  set ι' : T → puncturedOpens P := fun s => ⟨ι s, hmem s⟩ with hι'
  have hbij : Function.Bijective ι' :=
    ⟨fun a b h => hemb.injective (congrArg Subtype.val h), fun t => by
      have : (t : X.carrier) ∈ range ι := by rw [hrange]; exact t.2
      obtain ⟨s, hs⟩ := this
      exact ⟨s, Subtype.ext hs⟩⟩
  have hc : Continuous ι' := hemb.continuous.subtype_mk hmem
  have ho : IsOpenMap ι' := by
    intro U hU
    have : ι' '' U = Subtype.val ⁻¹' (ι '' U) := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, hst⟩
        exact ⟨s, hs, Subtype.ext hst⟩
    rw [this]
    exact (hemb.isOpenMap U hU).preimage continuous_subtype_val
  set e : T ≃ₜ puncturedOpens P :=
    (Equiv.ofBijective ι' hbij).toHomeomorphOfContinuousOpen hc ho with he
  have hι : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ι := (k22u_mdifferentiable_contMDiff hhol).of_le le_top
  have hι'' : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ ι' := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff (puncturedOpens P) ι' x).1 (hι x)
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e := hι''.mdifferentiable (by simp)
  exact ⟨e, (isKQCRS_one_iff e).1 ⟨le_rfl, s23_h_isKQC_one hdiff⟩, fun s => rfl⟩

/-- **B5a: every Li–Zhong marked surface comes from a marked structure**, with the markings
identified pointwise: the compactifying embedding `ι : B.X → m.carrier` is a holomorphic open
embedding with `ι ∘ B.marking = m.marking` on `S ∖ A`. This carries coordinate formulas for
Li–Zhong's Teichmüller maps (e.g. the stretch `e^{2t}x + iy` in natural parameters) across to marked
structures. -/
theorem exists_toLZ_equiv_marking {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) :
    ∃ m : MarkedStructure S, MarkedFiniteTypeRS.Equiv (m.toLZ A hg) B ∧
      ∃ ι : B.X.carrier → m.carrier, Topology.IsOpenEmbedding ι ∧
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ι ∧ ∀ s : puncturedOpens A, ι (B.marking s) = m.marking s := by
  classical
  set F := B.X.structure' with hF
  obtain ⟨fb, hfbι, hfbP⟩ := s82lc_extend_homeomorph (baseStructure S A hg) F B.marking
  obtain ⟨K, hK⟩ := B.qc
  have hfbK : IsKQCRS fb K := isKQCRS_extend _ _ hK hfbι
  let m : MarkedStructure S := ⟨F.X.carrier, fb, ⟨K, hfbK⟩⟩
  refine ⟨m, ?_, F.ι, F.embedding, F.holomorphic, fun s => ?_⟩
  swap
  · first | exact (hfbι s).symm | exact hfbι s
  -- `φ(A) = P`
  have hP : m.markImage A = F.P := by
    apply Finset.coe_injective
    have : (↑(m.markImage A) : Set m.carrier) = fb '' (↑A : Set S) := by
      ext y; simp only [markImage, Finset.coe_image]; rfl
    rw [this]
    exact hfbP
  have hrange : range F.ι = (↑F.P : Set F.X.carrier)ᶜ := by
    rw [F.range_ι]; simp
  obtain ⟨e, he, heι⟩ := exists_biholomorphic_punctured F.P F.ι F.embedding F.holomorphic hrange
  have hle : puncturedOpens (m.markImage A) ≤ puncturedOpens F.P := by
    rw [hP]
  set c : (m.toLZ A hg).X.carrier ≃ₜ B.X.carrier :=
    (Homeomorph.setCongr (show ((puncturedOpens (m.markImage A) : Set m.carrier)) =
      (puncturedOpens F.P : Set F.X.carrier) by rw [hP])).trans e.symm with hc
  have hcmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c := by
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (TopologicalSpace.Opens.inclusion hle : puncturedOpens (m.markImage A) → puncturedOpens F.P) :=
      (contMDiff_inclusion (n := 1) hle).mdifferentiable one_ne_zero
    have h2 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm := (IsBiholomorphic.homeomorph_symm he).1
    exact h2.comp h1
  have hcsymm : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) c.symm := by
    have hle' : puncturedOpens F.P ≤ puncturedOpens (m.markImage A) := by rw [hP]
    have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (TopologicalSpace.Opens.inclusion hle' : puncturedOpens F.P → puncturedOpens (m.markImage A)) :=
      (contMDiff_inclusion (n := 1) hle').mdifferentiable one_ne_zero
    exact h1.comp he.1
  refine ⟨c, ⟨hcmd, c.symm, hcsymm, c.symm_apply_apply, c.apply_symm_apply⟩, ?_⟩
  -- the markings agree exactly
  have heq : ∀ s : puncturedOpens A, c ((m.toLZ A hg).marking s) = B.marking s := by
    intro s
    show e.symm ⟨fb (s : S), _⟩ = B.marking s
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [heι]
    exact hfbι s
  have hfun : (((m.toLZ A hg).marking.trans c : puncturedOpens A ≃ₜ B.X.carrier) :
      C(puncturedOpens A, B.X.carrier)) = (B.marking : C(puncturedOpens A, B.X.carrier)) :=
    ContinuousMap.ext fun s => heq s
  rw [hfun]

/-- **B5a**: every Li–Zhong marked surface comes from a marked structure. -/
theorem exists_toLZ_equiv {A : Finset S} {g : ℕ} (hg : HasGenus S g)
    (B : MarkedFiniteTypeRS (puncturedOpens A) g A.card 0) :
    ∃ m : MarkedStructure S, MarkedFiniteTypeRS.Equiv (m.toLZ A hg) B :=
  let ⟨m, h, _⟩ := exists_toLZ_equiv_marking hg B
  ⟨m, h⟩

end MarkedStructure

end Thurston

end
