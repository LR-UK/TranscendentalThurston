module

public import Thurston.Proof.ChallengeQuadraticAmbient
public import Thurston.Analysis.BranchProjectionTransport
public import Thurston.Levy.FiniteAreaCusp
public import LiZhongQC.Lemmas.SchottkyDirectD3a

@[expose] public section

open Set Function Filter Topology TopologicalSpace MeasureTheory Thurston LiZhongQC
open scoped Manifold ContDiff ENNReal

noncomputable section
namespace TranscendentalThurston

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [CompactSpace S]
  [SecondCountableTopology S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  (A : Finset S) {g : ℕ} (hg : HasGenus S g)

/-- Integrable holomorphic differentials on the marked surface are
admissible. The chart expansion is furnished by the finite-area
simple-pole theorem at each of the marked punctures. -/
theorem admissibleQDInterior_of_finite_area
    {q : puncturedOpens A → ℂ → ℂ} (hq : IsHolQuadDiff q) (hFin : quadDiffNorm q ≠ ⊤) :
    q ∈ admissibleQDInterior (LZBridge.baseStructure S A hg) := by
  classical
  let F := LZBridge.baseStructure S A hg
  let V := puncturedOpens A
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : SecondCountableTopology V := inferInstanceAs (SecondCountableTopology (puncturedOpens A))
  apply s82dx_extend_qd F hq
  intro p hp a ha
  let c := chartAt ℂ a
  let x := c p
  let D := c.target ∩ c.symm ⁻¹' ((A.erase p : Finset S) : Set S)ᶜ
  have hD : IsOpen D := c.isOpen_inter_preimage_symm (A.erase p).finite_toSet.isClosed.isOpen_compl
  have hX : x ∈ D := by
    refine ⟨c.map_source ha, ?_⟩
    change c.symm (c p) ∈ ((A.erase p : Finset S) : Set S)ᶜ
    rw [c.left_inv ha]
    exact Finset.notMem_erase _ _
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.1 (hD.mem_nhds hX)
  have hBall' : Metric.ball x R \ {x} ⊆ differentialChartDomain V a := by
    intro z hz
    have hZ := hBall hz.1
    refine ⟨hZ.1, ?_⟩
    change c.symm z ∉ A
    intro hMark
    have hne : c.symm z ≠ p := fun h => hz.2 (by
      change z = c p
      rw [← h, c.right_inv hZ.1])
    exact hZ.2 (Finset.mem_erase.2 ⟨hne, hMark⟩)
  let e := differentialInverseChart V a
  have he (z : ℂ) (hz : z ∈ Metric.ball x R \ {x}) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e z :=
    mdifferentiableAt_differentialInverseChart V a (hBall' hz)
  obtain ⟨k, r, hr, hEq⟩ := exists_simple_pole_of_finite_area_puncture_chart_at
    hq hFin hR he ((injOn_differentialInverseChart V a).mono hBall')
  refine ⟨k, r, hr.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)), ?_⟩
  have hN : ∀ᶠ z in 𝓝[≠] x, z ∈ Metric.ball x R \ {x} := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hR), self_mem_nhdsWithin] with z h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hN] with z hz
  have hzD := hBall' hz
  let b := e z
  have hVal : F.ι b = c.symm z := val_differentialInverseChart V a hzD
  have hInv : Function.invFun F.ι (c.symm z) = b := by
    rw [← hVal, Function.leftInverse_invFun F.embedding.injective b]
  have hb : F.ι b ∈ c.source := hVal ▸ c.map_target hzD.1
  let T (v : ℂ) := c (F.ι ((chartAt ℂ b).symm v))
  let B (v : ℂ) := chartAt ℂ b (e v)
  have hChart : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ b : V → ℂ) b :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) (mem_chart_source ℂ b)
  have hBd : DifferentiableAt ℂ B z :=
    mdifferentiableAt_iff_differentiableAt.1
      ((hChart.mdifferentiableAt (by simp)).comp z (he z hz))
  have hTd : DifferentiableAt ℂ T (B z) :=
    s32p_T_differentiableAt F a b (mem_chart_target ℂ b)
      (by change F.ι ((chartAt ℂ b).symm (chartAt ℂ b b)) ∈ c.source
          rwa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)])
  have hNear : T ∘ B =ᶠ[𝓝 z] id := by
    have hE : ContinuousAt e z := (he z hz).continuousAt
    filter_upwards [(isOpen_differentialChartDomain V a).mem_nhds hzD,
      hE.preimage_mem_nhds ((chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b))] with w hw hs
    change c (F.ι ((chartAt ℂ b).symm (chartAt ℂ b (e w)))) = w
    rw [(chartAt ℂ b).left_inv hs]
    change c (e w : S) = w
    rw [val_differentialInverseChart V a hw]
    exact c.right_inv hw.1
  have hDeriv : deriv T (B z) * deriv B z = 1 := by
    rw [← deriv_comp z hTd hBd, hNear.deriv_eq, deriv_id]
  rw [hInv]
  change q b (B z) / deriv T (B z) ^ 2 = k / (z - x) + r z
  rw [← hEq z hz, pbQD_diagonal_in_chart hq (he z hz) b (mem_chart_source ℂ b)]
  change q b (B z) / deriv T (B z) ^ 2 = q b (B z) * deriv B z ^ 2
  have hNe : deriv T (B z) ≠ 0 := by
    intro hZ
    rw [hZ, zero_mul] at hDeriv
    exact zero_ne_one hDeriv
  have hB' : deriv B z = (deriv T (B z))⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hNe).2
    rw [mul_comm]
    exact hDeriv
  rw [hB', inv_pow, div_eq_mul_inv]

end TranscendentalThurston

