module

public import Thurston.Levy.ComplementaryCappingCut

@[expose] public section

/-! # The original bordered region inside its analytic capping -/

open Set Function Metric Topology TopologicalSpace LiZhongQC

noncomputable section

namespace Thurston

local notation "𝔻" => Opens.mk (ball (0 : ℂ) 1) isOpen_ball

variable {I V X Y : Type*} [TopologicalSpace X] {B : Set X}

/-- Cutting a cap at the reciprocal of the original collar boundary
leaves the image of the original closure. The cap circle is precisely
the corresponding original boundary. -/
theorem old_closure_after_original_round_cap_cut
    (C : I → AnnularCappingCollar B) {c : I → ℝ}
    (hc : ∀ i, (C i).mid < c i) (hHigh : ∀ i, c i < (C i).high)
    (src : V → X) (core : V → Y) (cap : I → 𝔻 → Y)
    (hSrc : Injective src)
    (hOld : ∀ v : V, src v ∈ B ∨ ∃ i z, z ∈ annulus (C i).low (c i) ∧
      (C i).chart z = src v)
    (hCover : ∀ p : Y, p ∈ range core ∨ ∃ i, p ∈ range (cap i))
    (hGlue : ∀ i z, z ∈ annulus (C i).low (c i) →
      ∃ (v : V) (w : 𝔻), src v = (C i).chart z ∧
        (w : ℂ) = ((C i).low : ℂ) / z ∧ core v = cap i w)
    (hOverlap : ∀ i (v : V) (w : 𝔻), cap i w = core v →
      ∃ z ∈ annulus (C i).low (c i), (C i).chart z = src v ∧
        (w : ℂ) = ((C i).low : ℂ) / z)
    (hCircle : ∀ i z, ‖z‖ = (C i).mid → (C i).chart z ∈ frontier B) :
    let ρ (i : I) := (C i).low / (C i).mid
    let L := core '' (src ⁻¹' closure B)
    L = (⋃ i, cap i '' {w : 𝔻 | ‖(w : ℂ)‖ < ρ i})ᶜ ∧
      ∀ i, cap i '' {w : 𝔻 | ‖(w : ℂ)‖ = ρ i} =
        core '' (src ⁻¹' ((C i).chart '' sphere 0 (C i).mid)) := by
  let ρ (i : I) := (C i).low / (C i).mid
  let L := core '' (src ⁻¹' closure B)
  have hRad (i : I) {z : ℂ} (hz : z ∈ annulus (C i).low (c i)) :
      ‖((C i).low : ℂ) / z‖ = (C i).low / ‖z‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (C i).low_pos]
  have hMid₀ (i : I) : 0 < (C i).mid := (C i).low_pos.trans (C i).low_lt_mid
  have hN₀ (i : I) (z : ℂ) (hz : z ∈ annulus (C i).low (c i)) : 0 < ‖z‖ :=
    (C i).low_pos.trans hz.1
  have hOuter (i : I) (z : ℂ) (hz : z ∈ annulus (C i).low (c i))
      (h : (C i).mid < ‖z‖) : (C i).chart z ∉ closure B := by
    intro hCl
    let U := annulus (C i).mid (C i).high
    let W := annulus (C i).low (C i).high
    let f (w : W) := (C i).chart w
    have hU : (C i).chart '' U = f '' ((Subtype.val : W → ℂ) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨⟨w, (annulus_subset_annulus (C i).low_lt_mid.le le_rfl) hw⟩, hw, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
    have hO : IsOpen ((C i).chart '' U) := by
      rw [hU]
      exact (C i).openEmbedding.isOpenMap _ ((isOpen_annulus _ _).preimage continuous_subtype_val)
    have hx : (C i).chart z ∈ (C i).chart '' U :=
      mem_image_of_mem _ (show z ∈ U from ⟨h, hz.2.trans (hHigh i)⟩)
    obtain ⟨p, ⟨w, hw, hwp⟩, hp⟩ := mem_closure_iff.1 hCl _ hO hx
    exact (C i).outer w hw.1.le hw.2.le (hwp ▸ hp)
  have hBound (i : I) (z : ℂ) (hz : z ∈ annulus (C i).low (c i))
      (h : ‖z‖ ≤ (C i).mid) : (C i).chart z ∈ closure B := by
    rcases h.lt_or_eq with hl | he
    · exact subset_closure ((C i).inner ⟨hz.1, hl⟩)
    · exact frontier_subset_closure (hCircle i z he)
  refine ⟨?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨v, hv, rfl⟩ hp
      obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hp
      obtain ⟨z, hz, he', hW⟩ := hOverlap i v w he
      have hz' : (C i).mid < ‖z‖ := by
        change ‖(w : ℂ)‖ < ρ i at hw
        rw [hW, hRad i hz] at hw
        exact (div_lt_div_iff_of_pos_left (C i).low_pos (hN₀ i z hz) (hMid₀ i)).1 hw
      exact hOuter i z hz hz' (he'.symm ▸ hv)
    · intro hp
      have hIn : p ∈ range core := by
        rcases hCover p with h | ⟨i, w, rfl⟩
        · exact h
        · have hw : ρ i ≤ ‖(w : ℂ)‖ := le_of_not_gt fun h =>
            hp (mem_iUnion.2 ⟨i, w, h, rfl⟩)
          obtain ⟨z, hz, -, hzEq⟩ := exists_round_cap_overlap_of_radius_ge (C i).low_pos
            (C i).low_lt_mid (hc i) w hw
          obtain ⟨v, w', -, hw', he⟩ := hGlue i z hz
          exact ⟨v, he.trans (congrArg (cap i) (Subtype.ext (hw'.trans hzEq.symm)))⟩
      obtain ⟨v, rfl⟩ := hIn
      refine ⟨v, ?_, rfl⟩
      rcases hOld v with h | ⟨i, z, hz, he⟩
      · exact subset_closure h
      · change src v ∈ closure B
        suffices h : ‖z‖ ≤ (C i).mid from he ▸ hBound i z hz h
        by_contra! hz'
        obtain ⟨w, u, hW, hU, hGlue'⟩ := hGlue i z hz
        have hev : w = v := hSrc (hW.trans he)
        have hu : ‖(u : ℂ)‖ < ρ i := by
          rw [hU, hRad i hz]
          exact (div_lt_div_iff_of_pos_left (C i).low_pos (hN₀ i z hz) (hMid₀ i)).2 hz'
        exact hp (mem_iUnion.2 ⟨i, u, hu, hGlue'.symm.trans (congrArg core hev)⟩)
  · intro i
    ext p
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, -, he⟩ := exists_round_cap_overlap_of_radius_ge (C i).low_pos
        (C i).low_lt_mid (hc i) w (show ρ i ≤ ‖(w : ℂ)‖ from le_of_eq hw.symm)
      have hz' : ‖z‖ = (C i).mid := by
        change ‖(w : ℂ)‖ = ρ i at hw
        rw [he, hRad i hz] at hw
        have h := (div_eq_div_iff (hN₀ i z hz).ne' (hMid₀ i).ne').1 hw
        exact (mul_left_cancel₀ (C i).low_pos.ne' h).symm
      obtain ⟨v, u, hv, hu, he'⟩ := hGlue i z hz
      exact ⟨v, ⟨z, mem_sphere_zero_iff_norm.2 hz', hv.symm⟩,
        he'.trans (congrArg (cap i) (Subtype.ext (hu.trans he.symm)))⟩
    · rintro ⟨v, ⟨z, hz, he⟩, rfl⟩
      have hz' : ‖z‖ = (C i).mid := mem_sphere_zero_iff_norm.1 hz
      have hzU : z ∈ annulus (C i).low (c i) :=
        ⟨hz'.symm ▸ (C i).low_lt_mid, hz'.symm ▸ hc i⟩
      obtain ⟨v', w, hv, hw, h⟩ := hGlue i z hzU
      have hV : v' = v := hSrc (hv.trans he)
      refine ⟨w, ?_, h.symm.trans (congrArg core hV)⟩
      change ‖(w : ℂ)‖ = ρ i
      rw [hw, hRad i hzU, hz']

end Thurston
