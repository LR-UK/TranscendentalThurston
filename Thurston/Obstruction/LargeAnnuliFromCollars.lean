module

public import Thurston.Modulus.DisjointAnnulusStretch
public import Thurston.Modulus.DisjointAxisCollars
public import Thurston.Teichmuller.LZBridge2

@[expose] public section

/-! # Prescribing large moduli on a finite multicurve -/

open Set Function Topology LiZhongQC
open scoped Manifold ContDiff ENNReal BigOperators
noncomputable section

namespace Thurston.TeichM

/-- Start with disjoint geodesic collars, and apply one marked deformation
whose radial power is large enough for all prescribed moduli. -/
theorem exists_largeMarkedAnnuli_of_nonexceptional
    {S : Type*} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
    [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {A : Finset S} {g : ℕ} (hg : HasGenus S g) (hex : ¬ IsExceptionalType g A.card 0)
    {ι : Type*} [Fintype ι] (c : ι → CurveRep A)
    (hDistinct : Injective (fun j => (Quotient.mk _ (c j) : SimpleClass A)))
    (hZero : Pairwise fun i j => loopInt (c i).loop (c j).loop = 0)
    (v : ι → ℝ) (hv : 0 ≤ v) :
    ∃ (m : MarkedStructure S) (D : {j // 0 < v j} → ConfAnnulus (puncturedOpens (m.markImage A))),
      (∀ j, (D j).HasCore ((m.puncturedMarking A : C(_, _)).comp (c j.1).loop)) ∧
      (Pairwise fun i j => Disjoint (D i).image (D j).image) ∧
      ∀ j, ENNReal.ofReal (v j.1) ≤ (D j).mod := by
  classical
  have hCover : ∃ p : ℂ → S, MS.IsHoloDiscCover (A : Set S) p :=
    exists_isHoloDiscCover_punctured (X := LZBridge.closedRS S) A hg rfl hex
  obtain ⟨p, hp⟩ := hCover
  obtain ⟨B, hR, hDisjoint, hB⟩ :=
    exists_disjoint_confAnnuli_of_pairwise_int_eq_zero hp c hDistinct hZero
  let L (j : ι) : ℝ := Real.log ((B j).r₂ / (B j).r₁) / (2 * Real.pi)
  have hL (j : ι) : 0 < L j :=
    div_pos (Real.log_pos ((one_lt_div (B j).pos).2 (B j).lt)) (by positivity)
  let K := 1 + ∑ j : ι, v j / L j
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ => div_nonneg (hv j) (hL j).le)
  have hKV (j : ι) : v j ≤ K * L j := by
    apply (div_le_iff₀ (hL j)).1
    exact (Finset.single_le_sum (f := fun j : ι => v j / L j)
      (fun k _ => div_nonneg (hv k) (hL k).le) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨m, E, hRadius, hEImage, hEComp⟩ :=
    exists_marked_stretch_disjoint_annuli B hR hDisjoint hK
  choose hP hCore using hB
  have hPE (j : ι) (z : ℂ) (hz : z ∈ (E j).dom) :
      (E j).e z ∈ puncturedOpens (m.markImage A) := by
    have hImg := mem_image_of_mem (E j).e hz
    rw [hEImage] at hImg
    obtain ⟨y, ⟨w, hw, rfl⟩, he⟩ := hImg
    rw [← he]
    exact (m.puncturedMarking A ⟨(B j).e w, hP j w hw⟩).2
  let D (j : ι) := (E j).toOpens (puncturedOpens (m.markImage A)) (hPE j)
  refine ⟨m, fun j => D j.1, ?_, ?_, ?_⟩
  · intro j
    let ρ := (B j.1).coreRadius
    have hρ := (B j.1).coreRadius_mem
    have hρ₀ := (B j.1).pos.trans hρ.1
    have hK₀ := zero_lt_one.trans_le hK
    have hρ' : (D j.1).r₁ < ρ ^ K ∧ ρ ^ K < (D j.1).r₂ := by
      change (E j.1).r₁ < ρ ^ K ∧ ρ ^ K < (E j.1).r₂
      rw [(hRadius j.1).1, (hRadius j.1).2]
      exact ⟨Real.rpow_lt_rpow (B j.1).pos.le hρ.1 hK₀,
        Real.rpow_lt_rpow hρ₀.le hρ.2 hK₀⟩
    let τ : C(puncturedOpens A, puncturedOpens (m.markImage A)) :=
      (m.puncturedMarking A : C(puncturedOpens A, puncturedOpens (m.markImage A)))
    have hLoop : (D j.1).radialLoop (ρ ^ K) hρ' =
        τ.comp ((B j.1).toOpens (puncturedOpens A) (hP j.1)).core := by
      ext t
      have h := hEComp j.1 ((B j.1).mem_dom_of_norm hρ t)
      rw [comp_apply, radialAnnulusStretch_mul_circle hρ₀, comp_apply] at h

      have hz := (D j.1).mem_dom_of_norm hρ' t
      have hVal := ConfAnnulus.val_toOpens_e (E j.1) (puncturedOpens (m.markImage A))
        (hPE j.1) hz
      have hBase := ConfAnnulus.val_toOpens_e (B j.1) (puncturedOpens A)
        (hP j.1) ((B j.1).mem_dom_of_norm hρ t)
      change ((D j.1).e (((ρ ^ K : ℝ) : ℂ) * (t : ℂ)) : m.carrier) =
        m.marking (((B j.1).toOpens (puncturedOpens A) (hP j.1)).e ((ρ : ℂ) * (t : ℂ)) : S)
      exact hVal.trans (h.trans (congrArg m.marking hBase.symm))
    have hHom : (D j.1).core.Homotopic
        (τ.comp ((B j.1).toOpens (puncturedOpens A) (hP j.1)).core) := by
      rw [← hLoop]
      exact (D j.1).radialLoop_homotopic (D j.1).coreRadius_mem hρ'
    rcases hCore j.1 with h | h
    · exact Or.inl (hHom.trans ((ContinuousMap.Homotopic.refl τ).comp h))
    · have hRev : τ.comp (reverseLoop (c j.1).loop) = reverseLoop (τ.comp (c j.1).loop) := by
        ext t
        rfl
      refine Or.inr (hHom.trans ?_)
      rw [← hRev]
      exact (ContinuousMap.Homotopic.refl τ).comp h
  · intro i j hij
    apply Set.disjoint_left.2
    rintro z ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩
    have ha' : (z : m.carrier) ∈ (E i.1).e '' (E i.1).dom :=
      ⟨a, ha, (ConfAnnulus.val_toOpens_e (E i.1) (puncturedOpens (m.markImage A))
        (hPE i.1) ha).symm.trans (congrArg Subtype.val hza)⟩
    have hb' : (z : m.carrier) ∈ (E j.1).e '' (E j.1).dom :=
      ⟨b, hb, (ConfAnnulus.val_toOpens_e (E j.1) (puncturedOpens (m.markImage A))
        (hPE j.1) hb).symm.trans (congrArg Subtype.val hzb)⟩
    rw [hEImage] at ha' hb'
    obtain ⟨x, hx, he⟩ := ha'
    obtain ⟨y, hy, he'⟩ := hb'
    have hxy := m.marking.injective (he.trans he'.symm)
    exact Set.disjoint_left.1 (hDisjoint (fun h => hij (Subtype.ext h))) hx (hxy.symm ▸ hy)
  · intro j
    calc
      ENNReal.ofReal (v j.1) ≤ ENNReal.ofReal (K * L j.1) := ENNReal.ofReal_le_ofReal (hKV j.1)
      _ = (D j.1).mod := by
        change _ = confMod (annulus (E j.1).r₁ (E j.1).r₂)
        rw [(hRadius j.1).1, (hRadius j.1).2,
          confMod_stretched_round_annulus (B j.1).pos (B j.1).lt hK,
          confMod_annulus (B j.1).pos (B j.1).lt, ← ENNReal.ofReal_mul (zero_le_one.trans hK)]

end Thurston.TeichM

