module

public import Thurston.Topology.CommonConformalAnnulus
public import Thurston.Topology.EssentialAnnularJordan
public import Thurston.Topology.JointAnalyticCollar
public import Thurston.Modulus.AnnulusTransition
public import Thurston.Topology.AnnulusNearCore

@[expose] public section

/-! # A conformal chart containing two prescribed essential radial cores -/

open Set Function Metric Topology TauCeti LiZhongQC
open scoped Manifold ContDiff

noncomputable section

namespace Thurston

/-- Two disjoint annuli with the same essential nonperipheral core class
have a joint conformal chart across any chosen radial core of each. -/
theorem exists_conformal_band_of_radial_cores
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {P : Finset X} {π : ℂ → X} (hπ : MS.IsHoloDiscCover (P : Set X) π)
    {γ : C(Circle, puncturedOpens P)} (hEss : IsEssentialLoop γ) (hNon : ¬ IsPeripheralLoop P γ)
    (A : Bool → ConfAnnulus (puncturedOpens P)) (hA : ∀ i, (A i).HasCore γ)
    (hDis : Disjoint (A false).image (A true).image)
    (hCore : ∀ i, IsEssentialLoop (A i).core) (ρ : Bool → ℝ)
    (hρ : ∀ i, (A i).r₁ < ρ i ∧ ρ i < (A i).r₂) :
    ∃ p : Bool → Bool, Function.Injective p ∧ ∃ l R u : ℝ, 0 < l ∧ l < 1 ∧ 1 < R ∧ R < u ∧
      ∃ E : ℂ → puncturedOpens P,
        (∀ z ∈ annulus l u, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E z) ∧ InjOn E (annulus l u) ∧
        ∀ i, E '' sphere 0 (if p i then (1 : ℝ) else R) = (A i).e '' sphere 0 (ρ i) := by
  let K (i : Bool) := (A i).e '' sphere 0 (ρ i)
  have hS (i : Bool) : sphere (0 : ℂ) (ρ i) ⊆ (A i).dom := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.1 hz
    exact ⟨hn ▸ (hρ i).1, hn ▸ (hρ i).2⟩
  have hKc (i : Bool) : IsCompact (K i) :=
    (isCompact_sphere _ _).image_of_continuousOn ((A i).continuousOn_e.mono (hS i))
  have hKA (i : Bool) : K i ⊆ (A i).image := image_mono (hS i)
  have hDis' : Pairwise fun i j => Disjoint (A i).image (A j).image := by
    intro i j h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hDis
    · exact hDis.symm
    · exact (h rfl).elim
  obtain ⟨B, hB⟩ := exists_common_confAnnulus_containing_compact_parts hπ hEss hNon A K hA hDis' hKc hKA
  have hO (i : Bool) : sphere 0 (ρ i) ⊆ (A i).overlap B :=
    fun z hz => ⟨hS i hz, hB i (mem_image_of_mem _ hz)⟩
  choose a b ha haρ hρb hAB using fun i => exists_round_annulus_subset_open_of_sphere_subset
    ((A i).isOpen_overlap B) ((A i).pos.trans (hρ i).1) (hO i)
  let f (i : Bool) := (A i).transition B
  have hFd (i : Bool) : DifferentiableOn ℂ (f i) (annulus (a i) (b i)) :=
    fun z hz => (ConfAnnulus.differentiableAt_transition (hAB i hz)).differentiableWithinAt
  have hFi (i : Bool) : InjOn (f i) (annulus (a i) (b i)) := ((A i).transition_injOn B).mono (hAB i)
  have hFm (i : Bool) : MapsTo (f i) (annulus (a i) (b i)) B.dom :=
    fun _ hz => ConfAnnulus.transition_mem (hAB i hz)
  have hS' (i : Bool) : sphere (0 : ℂ) (ρ i) ⊆ annulus (a i) (b i) := by
    intro z hz
    have hn := mem_sphere_zero_iff_norm.1 hz
    exact ⟨hn ▸ haρ i, hn ▸ hρb i⟩
  have hCircles (i : Bool) : ∃ α : C(Circle, ℂ), range α = f i '' sphere 0 (ρ i) ∧
      Function.Injective α ∧ ∀ θ, B.e (α θ) = (A i).radialLoop (ρ i) (hρ i) θ := by
    have hρ₀ := (A i).pos.trans (hρ i).1
    obtain ⟨α, hαr, hα⟩ := exists_circle_loop hρ₀ ((hFd i).continuousOn.mono (hS' i))
    have hMem (θ : Circle) : ((ρ i : ℝ) : ℂ) * (θ : ℂ) ∈ sphere 0 (ρ i) := by
      rw [← range_complex_mul_circle hρ₀]
      exact mem_range_self θ
    refine ⟨α, hαr, ?_, ?_⟩
    · intro θ ξ he
      have h := hFi i (hS' i (hMem θ)) (hS' i (hMem ξ)) (by simpa only [hα] using he)
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ₀.ne') h)
    · intro θ
      rw [hα]
      exact ConfAnnulus.transition_apply (hO i (hMem θ))
  have hJ (i : Bool) : IsJordanCurve (f i '' sphere 0 (ρ i)) := by
    obtain ⟨α, hαr, hαi, -⟩ := hCircles i
    exact hαr ▸ isJordanCurve_range α.continuous hαi
  have h0 (i : Bool) : (0 : ℂ) ∈ filledHull (f i '' sphere 0 (ρ i)) := by
    obtain ⟨α, hαr, hαi, hα⟩ := hCircles i
    have hMap : range α ⊆ B.dom := hαr.subset.trans (((image_mono (hS' i)).trans (hFm i).image_subset))
    have hE : IsEssentialLoop ((A i).radialLoop (ρ i) (hρ i)) := fun y hy =>
      hCore i y (((A i).radialLoop_homotopic (hρ i) (A i).coreRadius_mem).symm.trans hy)
    exact hαr ▸ zero_mem_filledHull_of_essential_annular_loop B.pos.le B.continuousOn_e α hαi hMap hE hα
  have hFDis : Disjoint (f false '' annulus (a false) (b false))
      (f true '' annulus (a true) (b true)) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact disjoint_left.1 hDis (mem_image_of_mem _ (hAB false hz).1)
      ⟨w, (hAB true hw).1, (ConfAnnulus.transition_apply (hAB true hw)).symm.trans
        ((congrArg B.e h).trans (ConfAnnulus.transition_apply (hAB false hz)))⟩
  obtain ⟨p, hp, l, R, u, hl, hl₁, hR, hRu, E, hEd, hEi, hEm, hES⟩ :=
    exists_joint_analytic_collar_of_enclosing B.pos.le a ρ b ha haρ hρb f hFd hFi hJ h0 hFDis hFm
  refine ⟨p, hp, l, R, u, hl, hl₁, hR, hRu, B.e ∘ E, ?_, B.inj.comp hEi hEm, ?_⟩
  · intro z hz
    exact (B.holo _ (hEm hz)).comp z
      ((hEd z hz).differentiableAt ((isOpen_annulus _ _).mem_nhds hz)).mdifferentiableAt
  · intro i
    calc
      (B.e ∘ E) '' sphere 0 (if p i then (1 : ℝ) else R) =
          B.e '' (E '' sphere 0 (if p i then (1 : ℝ) else R)) := (image_image B.e E _).symm
      _ = B.e '' (f i '' sphere 0 (ρ i)) := congrArg (fun s => B.e '' s) (hES i)
      _ = (B.e ∘ f i) '' sphere 0 (ρ i) := image_image B.e (f i) _
      _ = (A i).e '' sphere 0 (ρ i) := EqOn.image_eq
        (fun _ hz => ConfAnnulus.transition_apply (hO i hz))

end Thurston
