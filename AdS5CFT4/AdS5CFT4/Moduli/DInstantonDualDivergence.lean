import AdS5CFT4.Moduli.DInstantonDualLocal
/-! The actual BPS volume density is a divergence, including its precise
nonlinear inverse-dilaton factor. Both scalar and RR currents are real
coordinate derivatives of the same localized field. This proves the
local reduction previously supplied as a BPS surface-action input. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set Finset
open scoped BigOperators Topology
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS AdS5CFT4.Localization.DInstantonFluxJet

theorem actual_H_jet {a x:X}{g c:ℝ}(Q:q a x≠0)(i:I):
    HasDerivAt (fun t=>field a g c (line x i t)) (derivative i (field a g c) x) 0:=by
  have h:=((first (s_D x i) (q_D a x i) (by simpa using Q)).const_mul ((s a)^2)).const_mul c
  exact (h.const_add g).differentiableAt.hasDerivAt

theorem affine_H_current(a x:X)(g c:ℝ)(i:I):current (field a g c) i x=c*current (green a) i x:=by
  exact affine_current _ _ _ _ _

theorem actual_H_current_jet {a x:X}{g c:ℝ}(S:s x≠0)(Q:q a x≠0)(i:I):
    HasDerivAt (fun t=>current (field a g c) i (line x i t))
      (derivative i (current (field a g c) i) x) 0:=by
  have es:∀ᶠt in 𝓝 (0:ℝ),s (line x i t)≠0 := (s_D x i).continuousAt.eventually_ne (by simpa using S)
  have eq:∀ᶠt in 𝓝 (0:ℝ),q a (line x i t)≠0 := (q_D a x i).continuousAt.eventually_ne (by simpa using Q)
  have E:(fun t:ℝ=>current (field a g c) i (line x i t))=ᶠ[𝓝 0]
      (fun t=>c*(s a)^2*flux (s (line x i t)) (q a (line x i t)) (ds (line x i t) i) (dq a (line x i t) i)):=by
    filter_upwards [es,eq] with t hs hq
    rw [affine_H_current,value hs hq]
    ring
  have h:=variation (s:=fun t=>s (line x i t)) (q:=fun t=>q a (line x i t))
    (a:=fun t=>ds (line x i t) i) (b:=fun t=>dq a (line x i t) i)
    (by simpa using s_D x i) (by simpa using q_D a x i) (ds_D x i) (dq_D a x i) (by simpa using S) (by simpa using Q)
  exact ((h.const_mul (c*(s a)^2)).congr_of_eventuallyEq E).differentiableAt.hasDerivAt

def boundaryCurrent(a:X)(g c:ℝ)(i:I)(x:X):ℝ:=(field a g c x)⁻¹*dualCurrent a g c i x

theorem actual_product_divergence {a x:X}{g c:ℝ}(S:s x≠0)(G:0<g)(C:0≤c)(Q:q a x≠0)(i:I):
    derivative i (boundaryCurrent a g c i) x=
      derivative i (field a g c) x*current (field a g c) i x/(field a g c x)^2-
      derivative i (current (field a g c) i) x/field a g c x:=by
  have pos:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have h:field a g c (line x i 0)≠0:=by simpa using pos.ne'
  have j:=((actual_H_jet Q i).inv h).mul (actual_H_current_jet (g:=g) (c:=c) S Q i).neg
  change deriv (((fun t:ℝ=>field a g c (line x i t))⁻¹)*(-(fun t:ℝ=>current (field a g c) i (line x i t)))) 0=_
  rw [j.deriv]
  simp only [line0,Pi.neg_apply,Pi.inv_apply]
  ring

theorem actual_volume_surface_identity {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    dualDensity a g c x=∑i,derivative i (boundaryCurrent a g c i) x:=by
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have h:=exp_harmonic (a:=a) S.ne' Q g c
  unfold lap at h
  have v:volume x≠0:=by unfold volume;positivity
  have z:∑i,derivative i (current (field a g c) i) x=0:=
    (mul_eq_zero.mp h).resolve_left (inv_ne_zero v)
  simp_rw [actual_product_divergence S.ne' G C Q,Finset.sum_sub_distrib,←Finset.sum_div,z,zero_div,sub_zero]
  rw [actual_dual_density S G C Q,zpow_neg,Finset.mul_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [current_formula S.ne']
  field_simp [S.ne',hp.ne'] <;>ring

/-- The independently varied Euclidean dilaton equation has negative
F9 contribution, Δφ=−e⁻²φ|F9|². In the true BPS profile its measured
current is the negative of the boundary current. -/
theorem dilaton_current_inverse {a x:X}{g c:ℝ}(S:s x≠0)(G:0<g)(C:0≤c)(Q:q a x≠0)(i:I):
    current (phi a g c) i x= -boundaryCurrent a g c i x:=by
  rw [current_formula S,(gradients G C Q i).1,boundaryCurrent,dualCurrent,current_formula S]
  ring

theorem true_dilaton_equation_measured {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    volume x*lap (phi a g c) x= -dualDensity a g c x:=by
  have hp:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have ev(i:I):(fun t=>current (phi a g c) i (line x i t))=ᶠ[𝓝 0]
      (fun t=> -boundaryCurrent a g c i (line x i t)):=by
    have es:∀ᶠt in 𝓝 (0:ℝ),s (line x i t)≠0 := (s_D x i).continuousAt.eventually_ne (by simpa using S.ne')
    have eq:∀ᶠt in 𝓝 (0:ℝ),q a (line x i t)≠0 := (q_D a x i).continuousAt.eventually_ne (by simpa using Q)
    filter_upwards [es,eq] with t hs hq
    exact dilaton_current_inverse hs G C hq i
  have d(i:I):derivative i (current (phi a g c) i) x= -derivative i (boundaryCurrent a g c i) x:=by
    unfold derivative
    rw [(ev i).deriv_eq]
    exact deriv.neg
  unfold lap
  simp_rw [d]
  rw [Finset.sum_neg_distrib,←actual_volume_surface_identity S G C Q]
  have v:volume x≠0:=by unfold volume;positivity
  field_simp [v]

/-- The dual nine-form norm equals the scalar gradient norm in the BPS
profile after its dilaton weighting, hence the measured equation above
is the literal canonical scalar Euler equation. -/
theorem actual_dual_Nine_norm {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    dualDensity a g c x=volume x*exp (-2*phi a g c x)*inner9 (actualNine a g c x) (actualNine a g c x):=by
  have h:0<field a g c x:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have e:inner1 (frameGrad (phi a g c) x) (frameGrad (phi a g c) x)=
      exp (-2*phi a g c x)*inner9 (actualNine a g c x) (actualNine a g c x):=by
    rw [actualNine,hodge_isometry]
    simp only [inner1,dualVector,Hfield,frameGrad]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(gradients G C Q _).1,phi,show -2*log (field a g c x)=-(log (field a g c x)+log (field a g c x)) by ring,
      exp_neg,exp_add,exp_log h]
    field_simp [h.ne']
    <;>ring
  unfold dualDensity kinetic
  rw [e]
  ring

theorem actual_dilaton_Euler {a x:X}{g c:ℝ}(S:0<s x)(G:0<g)(C:0≤c)(Q:q a x≠0):
    lap (phi a g c) x= -exp (-2*phi a g c x)*inner9 (actualNine a g c x) (actualNine a g c x):=by
  have h:=true_dilaton_equation_measured S G C Q
  rw [actual_dual_Nine_norm S G C Q] at h
  have v:volume x≠0:=by unfold volume;positivity
  apply mul_left_cancel₀ v
  linarith
#print axioms actual_volume_surface_identity
#print axioms actual_dilaton_Euler
end AdS5CFT4.Moduli.IIB.DualInstanton
