import AdS5CFT4.Localization.CurvatureNotebookProjectionMonomial
import AdS5CFT4.Localization.CurvatureNotebookAngleRatios
/-! Actual weak-g boundary of the already full angular
coefficient functions. Here the true normalized sinh
generator has become Y+Y⁻¹; its finite Laurent moments
are evaluated against the actual inner-circle/Cauchy measure. -/
noncomputable section
open Complex Real Set MeasureTheory
namespace AdS5CFT4.Localization.CurvatureNotebookBessel
open AdS5CFT4.Localization.CurvatureWeakJet
open AdS5CFT4.Localization.CurvatureContour (z z_ne circle_int)
open AdS5CFT4.Localization.SchurGas (circle)

abbrev InnerPoly:=List (ℂ×ℤ)
def innerEval(L:InnerPoly)(s:ℝ):ℂ:=(L.map (fun m=>m.1*inner s^m.2)).sum
lemma innerEval_cont(L:InnerPoly):Continuous (innerEval L):=by
  induction L with
  | nil=>exact continuous_const
  | cons m L ih=>
    change Continuous (fun s=>m.1*inner s^m.2+innerEval L s)
    exact ((inner_monomial_cont m.2).const_mul _).add ih

theorem actual_innerEval_int(L:InnerPoly):
    (∫s,innerEval L s ∂circle)=(L.map (fun m=>if m.2=0 then m.1 else 0)).sum:=by
  induction L with
  | nil=>simp [innerEval]
  | cons m L ih=>
    change (∫s,m.1*inner s^m.2+innerEval L s ∂circle)=_
    have A:Integrable (fun s=>m.1*inner s^m.2) circle:=circle_int _ ((inner_monomial_cont m.2).const_mul _)
    have B:Integrable (innerEval L) circle:=circle_int _ (innerEval_cont L)
    rw [integral_add A B,integral_const_mul,inner_monomial_int,ih]
    by_cases H:m.2=0 <;>simp [H]
attribute [local irreducible] projectionWeight

theorem actual_innerEval_project(L:InnerPoly)(t:ℝ):
    projectionOf (innerEval L) t=(L.map (fun m=>if m.2<0 then m.1*z t^m.2 else 0)).sum:=by
  induction L with
  | nil=>simp [projectionOf,innerEval]
  | cons m L ih=>
    have D:Continuous (fun s:ℝ=>(t,s)):=continuous_const.prodMk continuous_id
    have W:Continuous (projectionWeight t):=projection_cont.comp D
    have A:Integrable (fun s=>m.1*(inner s^m.2*projectionWeight t s)) circle:=
      circle_int _ (((inner_monomial_cont m.2).mul W).const_mul _)
    have B:Integrable (fun s=>innerEval L s*projectionWeight t s) circle:=
      circle_int _ ((innerEval_cont L).mul W)
    unfold projectionOf at *
    have E(s:ℝ):innerEval (m::L) s*projectionWeight t s=
        m.1*(inner s^m.2*projectionWeight t s)+innerEval L s*projectionWeight t s:=by
      change (m.1*inner s^m.2+innerEval L s)*projectionWeight t s=_
      ring
    simp_rw [E]
    rw [integral_add A B,integral_const_mul,ih]
    change m.1*projectionOf (fun s=>inner s^m.2) t+_=_
    rw [actual_monomial_projection]
    by_cases H:m.2<0 <;>simp [H]

def inner0:InnerPoly:=[(1,1),(1,-1)]
def inner1:InnerPoly:=[(-2,2),(2,-2)]
def inner2:InnerPoly:=[(2,3),(-2,1),(-2,-1),(2,-3)]
lemma base0_poly(s:ℝ):baseNormalized 0 s=innerEval inner0 s:=by
  rw [baseNormalized_zero]
  simp [innerU,innerEval,inner0,zpow_neg]
lemma base1_poly(s:ℝ):baseNormalized 0 s*tiltV s=innerEval inner1 s:=by
  rw [baseNormalized_zero]
  unfold innerU tiltV innerJ innerEval inner1
  norm_num [zpow_neg,zpow_ofNat]
  field_simp [inner_ne s] <;> ring
lemma base2_poly(s:ℝ):baseNormalized 0 s*(tiltV s)^2/2=innerEval inner2 s:=by
  rw [baseNormalized_zero]
  unfold innerU tiltV innerJ innerEval inner2
  norm_num [zpow_neg,zpow_ofNat]
  field_simp [inner_ne s] <;> ring

lemma qS0_zero(p:Point):q0 0 qS p=(z p.1)⁻¹:=by
  unfold q0 expM0 qWeight qS
  simp_rw [base0_poly]
  change projectionOf (innerEval inner0) p.1=_
  rw [actual_innerEval_project]
  norm_num [inner0,zpow_neg]
lemma qS1_zero(p:Point):q1 0 qS p=2*(z p.1)⁻¹^2:=by
  unfold q1 expM1 qWeight qS
  have E(s:ℝ):baseNormalized 0 s*projectionWeight p.1 s*tiltV s=
      innerEval inner1 s*projectionWeight p.1 s:=by rw [←base1_poly];ring
  simp_rw [E]
  change projectionOf (innerEval inner1) p.1=_
  rw [actual_innerEval_project]
  norm_num [inner1,zpow_neg,inv_pow]
lemma qS2_zero(p:Point):q2 0 qS p=2*((z p.1)⁻¹^3-(z p.1)⁻¹):=by
  unfold q2 expM2 qWeight qS
  have E(s:ℝ):baseNormalized 0 s*projectionWeight p.1 s*(tiltV s)^2/2=
      innerEval inner2 s*projectionWeight p.1 s:=by rw [←base2_poly];ring
  simp_rw [E]
  change projectionOf (innerEval inner2) p.1=_
  rw [actual_innerEval_project]
  norm_num [inner2,zpow_neg,inv_pow] <;> ring

-- Explicit actual Laurent moments of the two scalar Fourier
-- insertion weights Y and Y² at the same weak boundary.
lemma qA0_zero(p:Point):q0 0 qA p=1:=by
  unfold q0 expM0 qWeight qA
  have E(s:ℝ):baseNormalized 0 s*inner s=innerEval [(1,2),(1,0)] s:=by
    rw [baseNormalized_zero];unfold innerU innerEval
    norm_num [zpow_ofNat];field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num
lemma qA1_at_zero(p:Point):q1 0 qA p=0:=by
  unfold q1 expM1 qWeight qA
  have E(s:ℝ):baseNormalized 0 s*inner s*tiltV s=innerEval [(-2,3),(2,-1)] s:=by
    rw [show baseNormalized 0 s*inner s*tiltV s=(baseNormalized 0 s*tiltV s)*inner s by ring,base1_poly]
    norm_num [innerEval,inner1,zpow_neg,zpow_ofNat]
    field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num
lemma qA2_zero(p:Point):q2 0 qA p= -2:=by
  unfold q2 expM2 qWeight qA
  have E(s:ℝ):baseNormalized 0 s*inner s*(tiltV s)^2/2=
      innerEval [(2,4),(-2,2),(-2,0),(2,-2)] s:=by
    rw [show baseNormalized 0 s*inner s*(tiltV s)^2/2=(baseNormalized 0 s*(tiltV s)^2/2)*inner s by ring,base2_poly]
    norm_num [innerEval,inner2,zpow_neg,zpow_ofNat]
    field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num
lemma qB0_at_zero(p:Point):q0 0 qB p=0:=by
  unfold q0 expM0 qWeight qB
  have E(s:ℝ):baseNormalized 0 s*(inner s)^2=innerEval [(1,3),(1,1)] s:=by
    rw [baseNormalized_zero];unfold innerU innerEval
    norm_num [zpow_ofNat];field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num
lemma qB1_zero(p:Point):q1 0 qB p=2:=by
  unfold q1 expM1 qWeight qB
  have E(s:ℝ):baseNormalized 0 s*(inner s)^2*tiltV s=innerEval [(-2,4),(2,0)] s:=by
    rw [show baseNormalized 0 s*(inner s)^2*tiltV s=(baseNormalized 0 s*tiltV s)*(inner s)^2 by ring,base1_poly]
    norm_num [innerEval,inner1,zpow_neg,zpow_ofNat]
    field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num
lemma qB2_at_zero(p:Point):q2 0 qB p=0:=by
  unfold q2 expM2 qWeight qB
  have E(s:ℝ):baseNormalized 0 s*(inner s)^2*(tiltV s)^2/2=
      innerEval [(2,5),(-2,3),(-2,1),(2,-1)] s:=by
    rw [show baseNormalized 0 s*(inner s)^2*(tiltV s)^2/2=(baseNormalized 0 s*(tiltV s)^2/2)*(inner s)^2 by ring,base2_poly]
    norm_num [innerEval,inner2,zpow_neg,zpow_ofNat]
    field_simp [inner_ne s] <;> ring
  simp_rw [E]
  rw [actual_innerEval_int];norm_num

theorem actual_r_weak_coeffs(p:Point):
    nq0 0 qS p=(z p.1)⁻¹ ∧ nq1 0 qS p=2*(z p.1)⁻¹^2 ∧ nq2 0 qS p=2*(z p.1)⁻¹^3:=by
  unfold nq0 nq1 nq2
  rw [qS0_zero,qS1_zero,qS2_zero,qA1_at_zero,qA2_zero]
  constructor
  · rfl
  · constructor <;>ring
theorem actual_rho_weak_coeffs(p:Point):
    nq0 0 qB p=0 ∧ nq1 0 qB p=2 ∧ nq2 0 qB p=0:=by
  unfold nq0 nq1 nq2
  rw [qB0_at_zero,qB1_zero,qB2_at_zero,qA1_at_zero,qA2_zero]
  norm_num

#print axioms actual_r_weak_coeffs
#print axioms actual_rho_weak_coeffs
end AdS5CFT4.Localization.CurvatureNotebookBessel
