module

public import Thurston.Proof.ChallengeStableCompactAdapter
public import Thurston.Proof.ChallengeStableReindex
public import Thurston.Proof.ChallengeModulusAdapter
public import Thurston.Proof.BufferedNeckTrim
public import Thurston.Proof.PuncturedMarkedCusp
public import Thurston.Levy.StableRayCollarGeometry

@[expose] public section

open Set Filter Function Metric Topology TopologicalSpace LiZhongQC Thurston
open scoped Manifold ContDiff

noncomputable section

namespace TranscendentalThurston

set_option backward.isDefEq.respectTransparency false

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {A : Finset S}

/-- Move a buffered neck with its original trimmed regions to the
punctured component. The same logarithmic coordinate is used in both
the collar bound and the compact-cover bound. -/
theorem PlumbingNeck.exists_puncturedBuffer
    {P : SurfacePredicates.{u}} {X : ℕ → MarkedSurface P S}
    (N : PlumbingNeck P X) (n : ℕ)
    (V : Opens (X n).surface.carrier)
    (hV : (N.annulus n).embedding '' (N.annulus n).domain ⊆ V)
    (hGap : 4 * (N.annulus n).innerRadius < (N.annulus n).outerRadius) :
    let D := (N.annulus n).toNative
    let L := Real.log (D.r₂ / (4 * D.r₁))
    ∃ E : ConfAnnulus V,
      0 < L ∧
      (closedBall (0 : ℂ) (Real.exp L) \ ball 0 1 ⊆ E.dom) ∧
      (∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp L →
        closedBall z ((1 / 4 : ℝ) * ‖z‖) ⊆ E.dom) ∧
      ∀ T ≥ (1 : ℝ),
        (Subtype.val : V → (X n).surface.carrier) ''
            (E.e '' LiZhongQC.annulus (Real.exp T) (Real.exp (L - T))) =
          (N.annulus n).embedding '' LiZhongQC.annulus
            (Real.exp (T + Real.log 2) * (N.annulus n).innerRadius)
            ((N.annulus n).outerRadius / Real.exp (T + Real.log 2)) := by
  dsimp only
  let D := (N.annulus n).toNative
  let L := Real.log (D.r₂ / (4 * D.r₁))
  have hRatio : 1 < D.r₂ / (4 * D.r₁) :=
    (one_lt_div (mul_pos (by norm_num) D.pos)).2 hGap
  have hLen : 0 < L := Real.log_pos hRatio
  let DV := D.toOpens V (fun z hz => hV (mem_image_of_mem D.e hz))
  obtain ⟨E, _, _, hEq, hBand, hBuffer⟩ := DV.exists_buffered_neck hGap
  have hExp : Real.exp L = D.r₂ / (4 * D.r₁) := Real.exp_log (zero_lt_one.trans hRatio)
  refine ⟨E, hLen, ?_, ?_, ?_⟩
  · change closedBall (0 : ℂ) (Real.exp L) \ ball 0 1 ⊆ E.dom
    rw [hExp]
    exact hBand
  · change ∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp L → _
    rw [hExp]
    exact hBuffer
  · intro T hT
    refine (congrArg (fun S : Set V => (Subtype.val : V → (X n).surface.carrier) '' S)
      (buffered_plumbing_neck_trim DV E T hEq)).trans ?_
    change (Subtype.val : V → _) '' (DV.e '' LiZhongQC.annulus
      (Real.exp (T + Real.log 2) * D.r₁) (D.r₂ / Real.exp (T + Real.log 2))) =
        D.e '' LiZhongQC.annulus (Real.exp (T + Real.log 2) * D.r₁) (D.r₂ / Real.exp (T + Real.log 2))
    rw [image_image]
    apply Set.image_congr
    intro z hz
    have hExpT : 1 < Real.exp (T + Real.log 2) :=
      Real.one_lt_exp_iff.2 (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    have hD : z ∈ D.dom := by
      change D.r₁ < ‖z‖ ∧ ‖z‖ < D.r₂
      exact ⟨(by nlinarith [hz.1, D.pos]), (by
        have h := (div_lt_iff₀ (Real.exp_pos (T + Real.log 2))).2
          (by nlinarith [D.pos, D.lt] : D.r₂ < D.r₂ * Real.exp (T + Real.log 2))
        exact hz.2.trans h)⟩
    exact val_codRestrictOpens (hV (mem_image_of_mem D.e hD))

variable [ConnectedSpace S] [CompactSpace S]

/-- Assemble a common stable cover after discarding the finite prefix
before all chosen basepoints and all buffered necks are available.
The cusp disks are the disjoint marked disks of the plumbing family. -/
theorem StableLimit.nativeRayCollars
    (m₀ : MarkedStructure S) (m : ℝ → MarkedStructure S) (t : ℕ → ℝ)
    (G : StableLimit surfacePredicates (A : Set S) (fun n => publicMarkedStructure (m (t n).toNNReal)))
    (b : ∀ j, let _ : T2Space (G.component j).limit.carrier := (G.component j).hausdorff
      puncturedOpens (G.component j).ends)
    (hb : ∀ j n, (b j : (G.component j).limit.carrier) ∈ (G.component j).core n)
    (hGap : ∀ i n, 4 * ((G.neck i).annulus n).innerRadius < ((G.neck i).annulus n).outerRadius)
    (hCusp : ∀ n (a : A),
      G.cusp n a '' (ball (0 : ℂ) G.cuspRadius \ {0}) ⊆
        (((m (t n).toNNReal).marking '' (A : Set S)))ᶜ) :
    let φ (s : ℝ) := (m₀.puncturedMarking A).symm.trans ((m s.toNNReal).puncturedMarking A)
    Nonempty (StableRayCollarGeometry φ (StableMarkedCompactParts.{u} φ) t) := by
  classical
  dsimp only
  let φ (s : ℝ) := (m₀.puncturedMarking A).symm.trans ((m s.toNNReal).puncturedMarking A)
  let V (n : ℕ) := puncturedOpens ((m (t n).toNNReal).markImage A)
  have hV (n : ℕ) : (V n).carrier =
        ((m (t n).toNNReal).marking '' (A : Set S))ᶜ := by
    change (((m (t n).toNNReal).markImage A : Set (m (t n).toNNReal).carrier))ᶜ = _
    rw [MarkedStructure.markImage, Finset.coe_image]
  have hCoreV (j : Fin G.componentCount) (n : ℕ) (z : (G.component j).core n) :
      (G.component j).place n z ∈ V n := by
    change (show (m (t n).toNNReal).carrier from (G.component j).place n z) ∈ (V n).carrier
    rw [hV n]
    exact (G.component j).place_avoids_marks n z
  let length (i : Fin G.neckCount) (n : ℕ) :=
    Real.log (((G.neck i).annulus n).outerRadius / (4 * ((G.neck i).annulus n).innerRadius))
  have neck (i : Fin G.neckCount) (n : ℕ) :
      ∃ E : ConfAnnulus (V n),
        0 < length i n ∧
        (closedBall (0 : ℂ) (Real.exp (length i n)) \ ball 0 1 ⊆ E.dom) ∧
        (∀ z : ℂ, ‖z‖ = 1 ∨ ‖z‖ = Real.exp (length i n) →
          closedBall z ((1 / 4 : ℝ) * ‖z‖) ⊆ E.dom) ∧
        ∀ T ≥ (1 : ℝ), (Subtype.val : V n → _) ''
            (E.e '' LiZhongQC.annulus (Real.exp T) (Real.exp (length i n - T))) =
          ((G.neck i).annulus n).embedding '' LiZhongQC.annulus
            (Real.exp (T + Real.log 2) * ((G.neck i).annulus n).innerRadius)
            (((G.neck i).annulus n).outerRadius / Real.exp (T + Real.log 2)) :=
    (G.neck i).exists_puncturedBuffer n (V n) (by
      change _ ⊆ (V n).carrier
      rw [hV n]
      exact G.neck_avoids_marks i n) (hGap i n)
  choose E hLen hBand hBuffer hTrim using neck
  let a := (Fintype.equivFin A).symm
  have cusp (j : Fin (Fintype.card A)) (n : ℕ) :
      ∃ c : ℂ → V n,
        (∀ z ∈ ball (0 : ℂ) G.cuspRadius \ {0}, (c z : (m (t n).toNNReal).carrier) = G.cusp n (a j) z) ∧
        (∀ z ∈ ball (0 : ℂ) G.cuspRadius \ {0}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c z) ∧
        InjOn c (ball (0 : ℂ) G.cuspRadius \ {0}) :=
    exists_puncturedMarkedCusp (V n) (G.cusp n (a j)) G.cuspRadius_pos
      (G.cusp_source n (a j)) (G.cusp_holomorphic n (a j)) (by
        intro z hz
        change (show (m (t n).toNNReal).carrier from G.cusp n (a j) z) ∈ (V n).carrier
        rw [hV n]
        exact hCusp n (a j) (mem_image_of_mem (G.cusp n (a j)) hz))
  choose c hRead hHol hInj using cusp
  refine ⟨{ collars := G.neckCount
            cusps := Fintype.card A
            E := E
            length := length
            length_limit := fun i => (G.neck i).tendsto_bufferedLength
            length_pos := hLen
            buffer := fun _ => 1 / 4
            buffer_pos := fun _ => by norm_num
            collar_band := hBand
            collar_buffer := hBuffer
            cuspRadius := G.cuspRadius
            cuspRadius_pos := G.cuspRadius_pos
            cusp := c
            cusp_holomorphic := hHol
            cusp_injective := hInj
            compact_cover := ?_ }⟩
  intro T hT r hr hSmall
  have hCut : 1 ≤ T + Real.log 2 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  obtain ⟨L, hL, hCover⟩ := G.compact_cover _ hCut r hr hSmall
  let K (n : ℕ) : Set (V n) :=
    if h : ∀ j, L j ⊆ (G.component j).core n then
      ⋃ j : Fin G.componentCount, range fun z : L j =>
        (⟨(G.component j).place n ⟨z, h j z.2⟩, hCoreV j n ⟨z, h j z.2⟩⟩ : V n)
    else ∅
  have hK (n : ℕ) : IsCompact (K n) := by
    dsimp [K]
    split
    next h =>
      apply isCompact_iUnion
      intro j
      letI : CompactSpace (↥(L j)) := isCompact_iff_compactSpace.mp (hL j).1
      exact isCompact_range ((((G.component j).place n).continuous.comp (continuous_inclusion (h j))).subtype_mk _)
    next => exact isCompact_empty
  have hEx : ∀ᶠ n in atTop, ∀ j, L j ⊆ (G.component j).core n :=
    (Filter.eventually_all).2 fun j => (G.component j).exhausts _ (hL j).2 (hL j).1
  have hMark : StableMarkedCompactParts.{u} φ t (fun n => (φ (t n)).symm '' K n) := by
    unfold StableMarkedCompactParts
    have hId : (fun n => φ (t n) '' ((φ (t n)).symm '' K n)) = K := by
      funext n
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa only [Homeomorph.apply_symm_apply] using hz
      · intro hx
        exact ⟨(φ (t n)).symm x, ⟨x, hx, rfl⟩, (φ (t n)).apply_symm_apply x⟩
    rw [hId]
    apply G.nativeCompactComponents V hCoreV b hb L hL K
    filter_upwards [hEx] with n hn y hy
    have hy' : y ∈ ⋃ j : Fin G.componentCount, range fun z : L j =>
        (⟨(G.component j).place n ⟨z, hn j z.2⟩, hCoreV j n ⟨z, hn j z.2⟩⟩ : V n) := by
      change y ∈ K n at hy
      unfold K at hy
      rwa [dite_eq_left hn] at hy
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy'
    exact ⟨j, ⟨z, hn j z.2⟩, z.2, rfl⟩
  refine ⟨K, hMark, hK, ?_⟩
  filter_upwards [hCover, hEx] with n hn hX y hy
  have hyv : (y : (m (t n).toNNReal).carrier) ∈ ((m (t n).toNNReal).marking '' (A : Set S))ᶜ := by
    rw [← hV n]
    exact y.2
  rcases hn hyv with (hPieces | hNeck) | hCusps
  · exfalso
    apply hy
    obtain ⟨j, z, hzL, he⟩ := mem_iUnion.1 hPieces
    change y ∈ K n
    unfold K
    rw [dite_eq_left hX]
    exact mem_iUnion.2 ⟨j, ⟨z, hzL⟩, Subtype.ext he⟩
  · left
    obtain ⟨i, hi⟩ := mem_iUnion.1 hNeck
    have hImage : (y : (m (t n).toNNReal).carrier) ∈
        (Subtype.val : V n → _) '' ((E i n).e '' LiZhongQC.annulus (Real.exp T) (Real.exp (length i n - T))) := by
      rw [hTrim i n T hT]
      exact hi
    obtain ⟨x, hx, he⟩ := hImage
    exact mem_iUnion.2 ⟨i, (Subtype.ext he : x = y) ▸ hx⟩
  · right
    obtain ⟨a₀, z, hz, he⟩ := mem_iUnion.1 hCusps
    let j := Fintype.equivFin A a₀
    have hja : a j = a₀ := Equiv.symm_apply_apply _ _
    have hz₀ : z ≠ 0 := by
      intro hz0
      apply hyv
      rw [← he, hz0, G.cusp_center]
      exact mem_image_of_mem _ a₀.2
    have hZR : z ∈ ball (0 : ℂ) G.cuspRadius \ {0} :=
      ⟨ball_subset_ball (hSmall.trans (by linarith [G.cuspRadius_pos])) hz, by simpa using hz₀⟩
    refine mem_iUnion.2 ⟨j, z, ⟨hz, by simpa using hz₀⟩, Subtype.ext ?_⟩
    exact (hRead j n z hZR).trans (by rwa [hja])

end TranscendentalThurston


