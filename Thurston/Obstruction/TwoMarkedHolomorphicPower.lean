module

public import Thurston.Obstruction.TwoMarkedSpherePower
public import Thurston.Obstruction.SphereUnramifiedPreimages
public import TauCeti.Geometry.Manifold.Complex.Analytic
public import TauCeti.Geometry.Manifold.Complex.Chart
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

@[expose] public section

/-! # Holomorphic power coordinates in the twice-marked rational case -/

open Set Filter Function Topology OnePoint TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff Matrix

noncomputable section
namespace Thurston

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
theorem mdifferentiable_sphereInversion :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (RiemannSphere.invHomeomorph : OnePoint ℂ → OnePoint ℂ) := by
  classical
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
  have hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun x : OnePoint ℂ => G • x) := contMDiff_const_smul G
  have he : (fun x : OnePoint ℂ => G • x) = RiemannSphere.invHomeomorph :=
    OnePoint.denseRange_coe.equalizer hG.continuous RiemannSphere.invHomeomorph.continuous (by
      funext z
      change G • (z : OnePoint ℂ) = RiemannSphere.invHomeomorph z
      rw [← OnePoint.invChart_symm_eq_smul z, RiemannSphere.invHomeomorph_apply]
      by_cases hz : z = 0
      · subst z
        rw [OnePoint.invChart_symm_zero]
        simp
      · rw [OnePoint.invChart_symm_of_ne_zero hz, RiemannSphere.inv_coe hz])
  rw [← he]
  exact hG.mdifferentiable (by simp)

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
/-- Both signed power maps are holomorphic on the whole sphere. -/
theorem mdifferentiable_sphereSignedPower (swap : Bool) {d : ℕ} (hd : 0 < d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (sphereSignedPower swap d) := by
  have h := TauCeti.RiemannSurface.mdifferentiable_onePointMap_pow hd.ne'
  cases swap
  · exact h
  · exact mdifferentiable_sphereInversion.comp h

theorem sphereSignedPower_zero (swap : Bool) {d : ℕ} (hd : 0 < d) :
    sphereSignedPower swap d ((0 : ℂ) : OnePoint ℂ) =
      if swap then OnePoint.infty else ((0 : ℂ) : OnePoint ℂ) := by
  have h : OnePoint.map (fun z : ℂ => z ^ d) ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    change ((↑((0 : ℂ) ^ d)) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ)
    rw [zero_pow hd.ne']
  cases swap
  · exact h
  · change RiemannSphere.invHomeomorph (OnePoint.map (fun z : ℂ => z ^ d) ((0 : ℂ) : OnePoint ℂ)) =
      OnePoint.infty
    rw [h]
    exact RiemannSphere.inv_zero'

theorem sphereSignedPower_infty (swap : Bool) (d : ℕ) :
    sphereSignedPower swap d OnePoint.infty =
      if swap then ((0 : ℂ) : OnePoint ℂ) else OnePoint.infty := by
  cases swap <;> simp [sphereSignedPower, RiemannSphere.invHomeomorph_apply]

/-- A surjection with totally invariant marked ends either preserves
them individually or interchanges them. -/
theorem exists_swap_eqOn_sphereSignedPower
    {f : OnePoint ℂ → OnePoint ℂ} (hs : Surjective f) (hf : f ⁻¹' sphereEnds = sphereEnds)
    {d : ℕ} (hd : 0 < d) : ∃ swap : Bool, EqOn f (sphereSignedPower swap d) sphereEnds := by
  let a : OnePoint ℂ := (0 : ℂ)
  have hav : a ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
  have ha : a ∈ sphereEnds := by simp [a, sphereEnds]
  have hv : (OnePoint.infty : OnePoint ℂ) ∈ sphereEnds := by simp [sphereEnds]
  have hs' : SurjOn f sphereEnds sphereEnds := by
    intro y hy
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, hf ▸ (show x ∈ f ⁻¹' sphereEnds from hy), rfl⟩
  have hfa : f a ∈ sphereEnds := show a ∈ f ⁻¹' sphereEnds from hf.symm ▸ ha
  have cases_ends {x : OnePoint ℂ} (hx : x ∈ sphereEnds) : x = a ∨ x = OnePoint.infty := by
    simpa only [sphereEnds, mem_insert_iff, mem_singleton_iff, a] using hx
  rcases cases_ends hfa with h₀ | h₀
  · obtain ⟨x, hx, hxv⟩ := hs' hv
    have hinfty : f OnePoint.infty = OnePoint.infty := by
      rcases cases_ends hx with rfl | rfl
      · exact (hav (h₀.symm.trans hxv)).elim
      · exact hxv
    refine ⟨false, fun x hx => ?_⟩
    rcases cases_ends hx with rfl | rfl
    · exact h₀.trans (sphereSignedPower_zero false hd).symm
    · exact hinfty.trans (sphereSignedPower_infty false d).symm
  · obtain ⟨x, hx, hxa⟩ := hs' ha
    have hinfty : f OnePoint.infty = a := by
      rcases cases_ends hx with rfl | rfl
      · exact (hav (hxa.symm.trans h₀)).elim
      · exact hxa
    refine ⟨true, fun x hx => ?_⟩
    rcases cases_ends hx with rfl | rfl
    · exact h₀.trans (sphereSignedPower_zero true hd).symm
    · exact hinfty.trans (sphereSignedPower_infty true d).symm

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
/-- An actual holomorphic sphere map with two forward-invariant marks
containing the branch values has a biholomorphic signed power coordinate. -/
theorem exists_twoMarked_biholomorphic_power_coordinate
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hfwd : MapsTo f sphereEnds sphereEnds) (hbranch : f.branchValues ⊆ sphereEnds) :
    ∃ (swap : Bool) (E : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ),
      EqOn E id sphereEnds ∧ sphereSignedPower swap (degree f) ∘ E = f := by
  classical
  let A : Finset (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), OnePoint.infty}
  have hA : (A : Set (OnePoint ℂ)) = sphereEnds := by ext x; simp [A, sphereEnds]
  have hcard : A.card = 2 := by simp [A]
  have hpre : f ⁻¹' sphereEnds = sphereEnds := by
    rw [← hA]
    exact preimage_eq_of_two_marks_on_sphere f A hcard
      (by
        intro x hx
        change f x ∈ (A : Set (OnePoint ℂ))
        rw [hA]
        exact hfwd (hA ▸ (show x ∈ (A : Set (OnePoint ℂ)) from hx)))
      (hA.symm ▸ hbranch)
  have hpreC : f ⁻¹' sphereEndsᶜ = sphereEndsᶜ := by rw [preimage_compl, hpre]
  have hcov : IsCoveringMapOn f sphereEndsᶜ :=
    (f.isCoveringMapOn_iff _).2 (compl_subset_compl.2 hbranch)
  have hdeg : Nat.card (f ⁻¹' {((1 : ℂ) : OnePoint ℂ)}) = degree f := by
    rw [Nat.card_coe_set_eq, ncard_eq_toFinset_card _ (f.finite_fiber _)]
    exact (f.card_fiber_eq_degree_iff _).2 (fun h => by simpa [sphereEnds] using hbranch h)
  have hd : 0 < degree f := TauCeti.RiemannSurface.degree_pos f
  obtain ⟨swap, hm⟩ := exists_swap_eqOn_sphereSignedPower f.surjective hpre hd
  obtain ⟨E, hfix, hE⟩ := exists_twoMarked_sphere_power_coordinate_of_coveringOn
    f.holomorphic.continuous f.surjective hpreC hcov swap hd hdeg hm
  have hcomp : f ∘ E.symm = sphereSignedPower swap (degree f) := by
    funext x
    simpa only [Function.comp_apply, E.apply_symm_apply] using (congrFun hE (E.symm x)).symm
  have hHol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E.symm : OnePoint ℂ → OnePoint ℂ) := by
    have hne (x : OnePoint ℂ) (hx : x ∉ sphereEnds) :
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E.symm x := by
      have ho : E.symm x ∉ sphereEnds := by
        intro h
        have he : E.symm x = x := (hfix _ h).symm.trans (E.apply_symm_apply x)
        exact hx (he ▸ h)
      have hfu : f (E.symm x) ∉ f.branchValues := fun h => ho (hpre ▸ (show E.symm x ∈ f ⁻¹' sphereEnds from hbranch h))
      refine mdifferentiableAt_of_comp_of_injOn E.symm.continuous.continuousAt (.of_forall f.holomorphic)
        ((localMultiplicity_eq_one_iff (.of_forall f.holomorphic)).1
          ((f.notMem_branchValues_iff _).1 hfu _ rfl)) ?_
      rw [hcomp]
      exact .of_forall (mdifferentiable_sphereSignedPower swap hd)
    intro x
    have hfin : sphereEnds.Finite := (Set.finite_singleton _).union (Set.finite_singleton _)
    refine mdifferentiableAt_of_continuousAt_of_eventually_nhdsNE E.symm.continuous.continuousAt ?_
    filter_upwards [nhdsWithin_le_nhds <|
      (hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp), self_mem_nhdsWithin]
      with y hy hyx
    exact hne y fun h => hy ⟨h, hyx⟩
  have heq : E.symm.isHomeomorph.homeomorph = E.symm := Homeomorph.ext fun _ => rfl
  have hEhol := E.symm.isHomeomorph.mdifferentiable_symm hHol
  rw [heq, Homeomorph.symm_symm] at hEhol
  let D : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toEquiv := E.toEquiv
      contMDiff_toFun := hEhol.contMDiff
      contMDiff_invFun := hHol.contMDiff }
  exact ⟨swap, D, hfix, hE⟩

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
/-- The normalised finite holomorphic map is a nonzero scalar
times a signed monomial, with sign determined by the endpoints. -/
theorem exists_twoMarked_monomial
    (f : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hfwd : MapsTo f sphereEnds sphereEnds) (hbranch : f.branchValues ⊆ sphereEnds) :
    ∃ (swap : Bool) (a : ℂ), a ≠ 0 ∧ EqOn f (sphereSignedPower swap (degree f)) sphereEnds ∧
      ∀ z : ℂ, z ≠ 0 →
        f (z : OnePoint ℂ) =
          ((a * z ^ (if swap then -(degree f : ℤ) else (degree f : ℤ)) : ℂ) : OnePoint ℂ) := by
  obtain ⟨swap, E, hfix, hE⟩ := exists_twoMarked_biholomorphic_power_coordinate f hfwd hbranch
  obtain ⟨c, b, hc, hcb⟩ := E.exists_apply_coe_eq_mul_add (by simp)
    (hfix (by simp [sphereEnds] : (OnePoint.infty : OnePoint ℂ) ∈ sphereEnds))
  have hz₀ : E ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
    hfix (by simp [sphereEnds])
  have hb₀ : b = 0 := by
    apply OnePoint.coe_injective
    simpa only [mul_zero, zero_add] using (hcb 0).symm.trans hz₀
  let k : ℤ := if swap then -(degree f : ℤ) else (degree f : ℤ)
  refine ⟨swap, c ^ k, zpow_ne_zero _ hc, ?_, ?_⟩
  · intro x hx
    exact (congrFun hE x).symm.trans (congrArg (sphereSignedPower swap (degree f)) (hfix hx))
  · intro z hz
    let w : PuncturedComplex := ⟨c * z, mul_ne_zero hc hz⟩
    have hz' : E (z : OnePoint ℂ) = (puncturedComplexSphere w : OnePoint ℂ) := by
      simpa only [hb₀, add_zero, coe_puncturedComplexSphere] using hcb z
    calc
      f (z : OnePoint ℂ) = sphereSignedPower swap (degree f) (E (z : OnePoint ℂ)) :=
        (congrFun hE (z : OnePoint ℂ)).symm
      _ = (puncturedComplexSphere (PuncturedComplex.signedPower swap (degree f) w) : OnePoint ℂ) := by
        rw [hz', sphereSignedPower_punctured]
      _ = ((c ^ k * z ^ k : ℂ) : OnePoint ℂ) := by
        rw [coe_puncturedComplexSphere]
        exact congrArg OnePoint.some (mul_zpow c z k)

/-- A nonzero scale conjugates any two nonzero coefficients with the
same signed exponent, provided the exponent differs from one. -/
theorem exists_scaling_conjugating_monomials {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {k : ℤ} (hk : k ≠ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z : ℂ, c * (a * z ^ k) = b * (c * z) ^ k := by
  have hkn : ((k - 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.mpr hk)
  let u := Complex.log (a / b) / ((k - 1 : ℤ) : ℂ)
  let c := Complex.exp u
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  have he : c ^ (k - 1) = a / b := by
    rw [← Complex.exp_int_mul]
    have h : ((k - 1 : ℤ) : ℂ) * u = Complex.log (a / b) := by
      dsimp [u]
      field_simp
    rw [h, Complex.exp_log (div_ne_zero ha hb)]
  have hck : c ^ k = c * (a / b) := by
    calc
      c ^ k = c ^ ((k - 1) + 1) := by rw [sub_add_cancel]
      _ = c * (a / b) := by rw [zpow_add₀ hc, he, zpow_one, mul_comm]
  refine ⟨c, hc, fun z => ?_⟩
  rw [mul_zpow, hck]
  field_simp

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
/-- Multiplication by a nonzero number extends to a biholomorphism
fixing infinity. -/
theorem exists_sphere_biholomorphic_scaling {c : ℂ} (hc : c ≠ 0) :
    ∃ E : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ, E OnePoint.infty = OnePoint.infty ∧
      ∀ z : ℂ, E (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ) := by
  classical
  let M := Matrix.GeneralLinearGroup.mkOfDetNeZero (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)
    (by simp [hc])
  let E : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ :=
    { toEquiv := MulAction.toPerm M
      contMDiff_toFun := contMDiff_const_smul M
      contMDiff_invFun := contMDiff_const_smul M⁻¹ }
  have hE (z : ℂ) : E (z : OnePoint ℂ) = ((c * z : ℂ) : OnePoint ℂ) := by
    change M • (z : OnePoint ℂ) = _
    rw [OnePoint.smul_some_eq_ite]
    simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  refine ⟨E, ?_, hE⟩
  by_contra h
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
  have hf : E ((c⁻¹ * z : ℂ) : OnePoint ℂ) = E OnePoint.infty := by
    rw [hE, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, hz]
  exact OnePoint.coe_ne_infty _ (E.injective hf)

attribute [-instance] RiemannSphere.instChartedSpaceComplexOnePoint_functionTheory in
/-- Normalised two-marked holomorphic maps of the same degree and
with the same marked end permutation are conformally conjugate. -/
theorem exists_conjugacy_of_twoMarked_finiteHolomorphicMaps
    (f g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ))
    (hfwd : MapsTo f sphereEnds sphereEnds) (hgwd : MapsTo g sphereEnds sphereEnds)
    (hfbranch : f.branchValues ⊆ sphereEnds) (hgbranch : g.branchValues ⊆ sphereEnds)
    (hdegree : degree f = degree g) (hd : 2 ≤ degree f) (hends : EqOn f g sphereEnds) :
    ∃ E : OnePoint ℂ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ,
      EqOn E id sphereEnds ∧ (E : OnePoint ℂ → OnePoint ℂ) ∘ f = g ∘ E := by
  obtain ⟨sf, a, ha, hfe, hf⟩ := exists_twoMarked_monomial f hfwd hfbranch
  obtain ⟨sg, b, hb, hge, hg⟩ := exists_twoMarked_monomial g hgwd hgbranch
  have hz₀ : ((0 : ℂ) : OnePoint ℂ) ∈ sphereEnds := by simp [sphereEnds]
  have hsf : sf = sg := by
    have hh := (hfe hz₀).symm.trans ((hends hz₀).trans (hge hz₀))
    rw [sphereSignedPower_zero sf (by omega),
      sphereSignedPower_zero sg (by omega)] at hh
    cases sf <;> cases sg
    · rfl
    · exact (OnePoint.coe_ne_infty _ hh).elim
    · exact (OnePoint.coe_ne_infty _ hh.symm).elim
    · rfl
  subst sg
  let k : ℤ := if sf then -(degree f : ℤ) else (degree f : ℤ)
  have hk : k ≠ 1 := by
    cases sf <;> simp [k] <;> omega
  obtain ⟨c, hc, hscale⟩ := exists_scaling_conjugating_monomials ha hb hk
  obtain ⟨E, hEi, hE⟩ := exists_sphere_biholomorphic_scaling hc
  have hE0 : E ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [hE, mul_zero]
  have hfix : EqOn E id sphereEnds := by
    intro x hx
    have hx' : x = ((0 : ℂ) : OnePoint ℂ) ∨ x = OnePoint.infty := by simpa [sphereEnds] using hx
    rcases hx' with rfl | rfl
    · exact hE0
    · exact hEi
  have hmarked (x : OnePoint ℂ) (hx : x ∈ sphereEnds) : E (f x) = g (E x) := by
    rw [hfix (hfwd hx), hfix hx]
    exact hends hx
  refine ⟨E, hfix, funext fun x => ?_⟩
  change E (f x) = g (E x)
  induction x using OnePoint.rec with
  | infty => exact hmarked _ (by simp [sphereEnds])
  | coe z =>
      by_cases hz : z = 0
      · subst z
        exact hmarked _ hz₀
      · rw [hf z hz, hE, hE, hg (c * z) (mul_ne_zero hc hz), ← hdegree]
        exact congrArg OnePoint.some (hscale z)

end Thurston
