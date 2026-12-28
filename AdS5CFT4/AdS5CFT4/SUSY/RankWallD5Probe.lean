import AdS5CFT4.SUSY.RankWallD5Angle
import AdS5CFT4.Localization.RankJumpD5Probe
/-! Actual calibrated source D5 geometry: x³=x₀−q/u, u>0
with unit AdS radius and outward u. The orthonormal radial
pullback (after universal measure factors) is q Γ₃+Γ₄.
The existing rank-jump DBI normalization is re-used exactly;
q=−κ when one changes to the project's inward y=1/u and
positive slope x³=x₀+κ y. Input is the physical D5 magnetic
κ law Eq.(4.19) of Skenderis--Taylor hep-th/0204054, with
the chosen WZ/magnetic orientation, not a new DBI action.
-/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.RankWall
open AdS5CFT4.Localization.RankJumpD5Probe

def profile(x0 q u:ℝ):ℝ:=x0-q/u
theorem profile_derivative(x0 q:ℝ){u:ℝ}(hu:u≠0):
 HasDerivAt (profile x0 q) (q/u^2) u:=by
 unfold profile
 convert (hasDerivAt_const u x0).sub ((hasDerivAt_const u q).div (hasDerivAt_id u) hu) using 1
 <;>try rfl
 simp;ring
theorem actual_slope(x0 q:ℝ){u:ℝ}(hu:0<u):
 u^2*deriv (profile x0 q) u=q:=by
 rw [(profile_derivative x0 q hu.ne').deriv]
 field_simp [hu.ne']
theorem inward_profile(x0 κ u:ℝ):profile x0 (-κ) u=x0+κ/u:=by unfold profile;ring
theorem calibrated_DBI(q:ℝ):DBI q q=1+q^2:=by
 rw [DBI,←pow_two,Real.sqrt_sq (by positivity)]
def sourceT:M32:= -(GA 0*GA 1*GA 2)
def sourceRadial(p:ℝ):M32:=(p:ℂ) • N+R
lemma P_source:sourceT*N=P:=by unfold sourceT P;noncomm_ring
lemma tangent_product(q:ℝ):sourceT*sourceRadial q=P*(qId q+Lb):=by
 rw [sourceRadial,mul_add,mul_smul_comm,P_source,qId,Lb,mul_add,mul_smul_comm,mul_one]
 have E:P*(N*R)=sourceT*R:=by rw [←P_source,mul_assoc,←mul_assoc N N R,w_sq 0,one_mul]
 rw [E]
def actualProbeK(p q:ℝ)(v:V32):V32:=
 (Complex.I/(DBI p q:ℂ)) • ((sourceT*sourceRadial p) *ᵥ
   (Sb *ᵥ majoranaC v-(q:ℂ) • v))
theorem on_calibrated_D5(q:ℝ)(v:V32):actualProbeK q q v=d5K P Lb Sb q v:=by
 rw [actualProbeK,calibrated_DBI,tangent_product,d5K,d5RawK,smul_smul,qNorm]
 congr 1
 ring
theorem physical_tangent_dictionary(q:ℝ)(w:V32)(hw:majoranaC w=w):
 actualProbeK q q (pLift P (angleH *ᵥ w))=pLift P (angleH *ᵥ w)↔wallH *ᵥ w= -w:=by
 rw [on_calibrated_D5,source_tangent_dictionary q w hw]
#print axioms actual_slope
#print axioms calibrated_DBI
#print axioms physical_tangent_dictionary
end AdS5CFT4.SUSY.IIBSpin.RankWall
