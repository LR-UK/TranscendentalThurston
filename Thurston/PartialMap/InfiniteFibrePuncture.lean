module

public import Thurston.PartialMap.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

/-! # An infinite regular fibre forces a nonremovable puncture -/

open Set Filter Topology Function

namespace SurfaceDynamics.LocalMap

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]

/-- If the map has a limit at its only omitted point, the value of
any infinite fibre must be that limit. -/
theorem eq_puncture_limit_of_infinite_fibre (f : LocalMap S)
    (hf : Continuous f.map) {e L y : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x)
    (hlim : Tendsto f.totalize (𝓝[(f.source : Set S)] e) (𝓝 L))
    (hinf : ((f.source : Set S) ∩ f.totalize ⁻¹' {y}).Infinite) : y = L := by
  let F := (f.source : Set S) ∩ f.totalize ⁻¹' {y}
  obtain ⟨x, hx⟩ := hinf.exists_accPt_principal
  let l := 𝓝[≠] x ⊓ 𝓟 F
  haveI : NeBot l := hx
  have hly : Tendsto f.totalize l (𝓝 y) := by
    apply tendsto_const_nhds.congr'
    exact (show ∀ᶠ z in 𝓟 F, (fun _ => y) z = f.totalize z from
      eventually_principal.2 fun _ hz => hz.2.symm).filter_mono inf_le_right
  have hx' : x = e := by
    by_contra hne
    have hxs : x ∈ (f.source : Set S) := by simpa [hsource] using hne
    have hxC := (f.continuousOn_totalize hf).continuousAt (f.source.isOpen.mem_nhds hxs)
    have h := tendsto_nhds_unique (hxC.tendsto.mono_left (inf_le_left.trans nhdsWithin_le_nhds)) hly
    have hd := (hdiscrete x hxs).filter_mono (show l ≤ 𝓝[≠] x from inf_le_left)
    have heq : ∀ᶠ z in l, f.totalize z = y := (show ∀ᶠ z in 𝓟 F, f.totalize z = y from
      eventually_principal.2 fun _ hz => hz.2).filter_mono inf_le_right
    obtain ⟨z, hz, hz'⟩ := (hd.and heq).exists
    exact hz (hz'.trans h.symm)
  have hl : l ≤ 𝓝[(f.source : Set S)] e := by
    rw [hsource, ← hx']
    exact inf_le_left
  exact tendsto_nhds_unique hly (hlim.mono_left hl)

/-- Even covering near an infinite regular fibre produces infinite
fibres at two different values. A limit at the puncture is impossible. -/
theorem no_puncture_limit_of_infinite_regular_fibre (f : LocalMap S)
    (hf : Continuous f.map) {e y : S} (hsource : (f.source : Set S) = {e}ᶜ)
    (hdiscrete : ∀ x ∈ (f.source : Set S), ∀ᶠ z in 𝓝[≠] x, f.totalize z ≠ f.totalize x)
    (hy : y ∈ f.regularValues) (hyAcc : NeBot (𝓝[≠] y))
    (hinf : ((f.source : Set S) ∩ f.totalize ⁻¹' {y}).Infinite) :
    ¬ ∃ L : S, Tendsto f.totalize (𝓝[(f.source : Set S)] e) (𝓝 L) := by
  classical
  rintro ⟨L, hlim⟩
  have hyL := f.eq_puncture_limit_of_infinite_fibre hf hsource hdiscrete hlim hinf
  obtain ⟨V, _, hyv, hV⟩ := hy
  obtain ⟨_, U, hyU, hU, _, H, hH⟩ := hV y hyv
  haveI : NeBot (𝓝[≠] y) := hyAcc
  have hNear : ∀ᶠ z in 𝓝 y, z ∈ U := hU.mem_nhds hyU
  obtain ⟨z, hzU, hzy⟩ := ((hNear.filter_mono
    (show 𝓝[≠] y ≤ 𝓝 y from nhdsWithin_le_nhds)).and (show ∀ᶠ z in 𝓝[≠] y, z ∈ ({y}ᶜ : Set S) from self_mem_nhdsWithin)).exists
  let I := f.map ⁻¹' ({y} : Set S)
  haveI : Infinite (↥((f.source : Set S) ∩ f.totalize ⁻¹' {y})) := hinf.to_subtype
  let B : ((f.source : Set S) ∩ f.totalize ⁻¹' {y} : Set S) → I := fun x =>
    ⟨⟨x, x.2.1⟩, (f.totalize_eq x.2.1).symm.trans x.2.2⟩
  have hB : Injective B := fun _ _ hb =>
    Subtype.ext (congrArg (fun t : I => (t.1 : S)) hb)
  haveI : Infinite I := Infinite.of_injective B hB
  let b (i : I) : S := (H.symm (⟨z, hzU⟩, i)).1
  have hb : Injective b := by
    intro i j hij
    exact congrArg Prod.snd (H.symm.injective (Subtype.ext (Subtype.ext hij)))
  have hbi : range b ⊆ (f.source : Set S) ∩ f.totalize ⁻¹' {z} := by
    rintro _ ⟨i, rfl⟩
    have hbs : b i ∈ (f.source : Set S) := (H.symm (⟨z, hzU⟩, i)).1.2
    refine ⟨hbs, ?_⟩
    change f.totalize (b i) = z
    rw [f.totalize_eq hbs]
    have he := (hH (H.symm (⟨z, hzU⟩, i))).symm
    rwa [H.apply_symm_apply] at he
  have hzL := f.eq_puncture_limit_of_infinite_fibre hf hsource hdiscrete hlim
    ((infinite_range_of_injective hb).mono hbi)
  exact hzy (hzL.trans hyL.symm)

end SurfaceDynamics.LocalMap
