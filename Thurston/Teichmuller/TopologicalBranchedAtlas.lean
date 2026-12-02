module

public import Thurston.Teichmuller.BranchedPullbackAtlas
public import Thurston.Teichmuller.CentredTargetChart
public import Thurston.Topology.RecoordinatePowerMap
public import TauCeti.Topology.Covering.LocalPower

@[expose] public section

/-! # Pulling a Riemann surface structure back through a topological power map -/

open Set Function Metric Topology TauCeti
open scoped Manifold ContDiff

noncomputable section
namespace Thurston

/-- A topological local power chart can be chosen with holomorphic
target chart, while retaining the centre and the same local degree. -/
theorem exists_analyticTarget_localPowerChart
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {f : X → Y} {x : X} {d : ℕ} (h : IsLocalPowerAt f x d) :
    ∃ (c : OpenPartialHomeomorph X ℂ) (b : OpenPartialHomeomorph Y ℂ),
      x ∈ c.source ∧ c x = 0 ∧ b (f x) = 0 ∧
      b ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω Y ∧ MapsTo f c.source b.source ∧
      ∀ z ∈ c.target, b (f (c.symm z)) = z ^ d := by
  have hd := h.ne_zero
  obtain ⟨φ, ψ, hx, hf, hφ, hψ, hp⟩ := isLocalPowerAt_iff.1 h
  obtain ⟨b, hbx, hbψ, hbt, hb0, hba⟩ := exists_centred_targetDiscChart ψ.open_source (hf hx)
  let V := ψ '' b.source
  have hV : IsOpen V :=
    (ψ.isOpen_image_iff_of_subset_source hbψ).2 b.open_source
  have hV0 : 0 ∈ V := ⟨f x, hbx, hψ⟩
  let ψb := ψ.homeomorphOfImageSubsetSource hbψ (rfl : ψ '' b.source = V)
  let A : V ≃ₜ ball (0 : ℂ) 1 :=
    ψb.symm.trans (b.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hbt))
  have hA (y : Y) (hy : y ∈ b.source) (z : V) (hz : ψ y = (z : ℂ)) : (A z : ℂ) = b y := by
    have he : ψb ⟨y, hy⟩ = z := Subtype.ext hz
    rw [← he]
    change b ((ψb.symm (ψb ⟨y, hy⟩) : b.source) : Y) = b y
    rw [ψb.symm_apply_apply]
  have hA0 : (A ⟨0, hV0⟩ : ℂ) = 0 := (hA (f x) hbx ⟨0, hV0⟩ hψ).trans hb0
  obtain ⟨E, hEpow, hE0⟩ := exists_homeomorph_recoordinate_npow hV hV0 A hA0 hd
  let W : Set ℂ := (fun z : ℂ => z ^ d) ⁻¹' V
  have hWo : IsOpen W := (continuous_pow d).isOpen_preimage _ hV
  have hW0 : (0 : ℂ) ∈ W := by change (0 : ℂ) ^ d ∈ V; rwa [zero_pow hd]
  let U : TopologicalSpace.Opens ℂ := ⟨W, hWo⟩
  let D : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let I := U.openPartialHomeomorphSubtypeCoe ⟨⟨0, hW0⟩⟩
  let J := D.openPartialHomeomorphSubtypeCoe ⟨⟨0, mem_ball_self one_pos⟩⟩
  let μ := (I.symm.trans E.toOpenPartialHomeomorph).trans J
  have hμs : μ.source = W := by simp [μ, I, J, U, D]
  have hμ (z : ℂ) (hz : z ∈ W) : μ z = (E ⟨z, hz⟩ : ℂ) := by
    have hz' : z ∈ I.target := by simpa [I, U] using hz
    have he : I.symm z = ⟨z, hz⟩ := Subtype.ext (I.right_inv hz')
    change (E (I.symm z) : ℂ) = (E ⟨z, hz⟩ : ℂ)
    rw [he]
  let c := φ.trans μ
  have hcs (y : X) (hy : y ∈ c.source) : y ∈ φ.source ∧ φ y ∈ W := by
    simpa only [c, OpenPartialHomeomorph.trans_source, hμs, mem_inter_iff, mem_preimage] using hy
  have hcx : x ∈ c.source := by
    change x ∈ φ.source ∩ φ ⁻¹' μ.source
    exact ⟨hx, by rw [hμs]; change φ x ∈ W; rw [hφ]; exact hW0⟩
  have hcx0 : c x = 0 := by
    change μ (φ x) = 0
    rw [hμ _ (hcs x hcx).2]
    exact hE0 _ hφ
  have hfC (y : X) (hy : y ∈ c.source) : f y ∈ b.source := by
    obtain ⟨hyφ, hyW⟩ := hcs y hy
    have hpy : ψ (f y) = (φ y) ^ d := by
      simpa only [φ.left_inv hyφ] using hp (φ y) (φ.map_source hyφ)
    obtain ⟨v, hv, he⟩ : ψ (f y) ∈ V := hpy.symm ▸ hyW
    exact (ψ.injOn (hbψ hv) (hf hyφ) he) ▸ hv
  refine ⟨c, b, hcx, hcx0, hb0, hba, hfC, fun z hz => ?_⟩
  let y := c.symm z
  have hy := c.map_target hz
  obtain ⟨hyφ, hyW⟩ := hcs y hy
  have hpy : ψ (f y) = (φ y) ^ d := by
    simpa only [φ.left_inv hyφ] using hp (φ y) (φ.map_source hyφ)
  have hbEq : b (f y) = (c y) ^ d := by
    change b (f y) = (μ (φ y)) ^ d
    rw [hμ _ hyW, hEpow]
    exact (hA (f y) (hfC y hy) ⟨(φ y) ^ d, hyW⟩ hpy).symm
  rw [show c y = z from c.right_inv hz] at hbEq
  exact hbEq

/-- A map locally given by power maps pulls back the target Riemann
surface structure, and is holomorphic in the resulting atlas. -/
theorem nonempty_branchedPullbackAtlas_of_localPower
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] {f : X → Y} (d : X → ℕ)
    (h : ∀ x, IsLocalPowerAt f x (d x)) : Nonempty (BranchedPullbackAtlas f) := by
  classical
  choose c b hx _ _ hb hmap hpow using fun x => exists_analyticTarget_localPowerChart (h x)
  exact ⟨⟨c, b, d, hx, hb, fun x => (h x).ne_zero, hmap, hpow⟩⟩

end Thurston
