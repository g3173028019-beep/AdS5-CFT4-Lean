import AdS5CFT4.Gauge.KIChargedScalarFullDeform
import AdS5CFT4.Gauge.KIChargedScalarCanonical
/-! The further S-shape is the actual smooth positive radial
field multiplier; its endpoint values and derivatives are finite
for each strictly subextremal background, not uniformly at extremality. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Set
def Q(P:Parameters)(u:ℝ):ℝ:=2-A P*u^4
def alpha(P:Parameters):ℝ:=P.m*A P/(4*(1+P.m))
def multiplier(P:Parameters)(j:Branch)(u:ℝ):ℝ:=
  match j with
  | .gravity=>Real.exp (-alpha P*Real.log (Q P u))
  | .electric=>1
def corr(P:Parameters)(j:Branch):ℝ→ℝ:=
  match j with
  | .gravity=>extra P
  | .electric=>fun _=>0
def corrD(P:Parameters)(j:Branch):ℝ→ℝ:=
  match j with
  | .gravity=>extraD P
  | .electric=>fun _=>0
theorem Qpos(P:Parameters)(hA:A P<2){u:ℝ}(hu:0≤u)(hu':u≤1):0<Q P u:=by
  have h4:u^4≤1:=pow_le_one₀ hu hu'
  unfold Q
  nlinarith only [mul_nonneg (A_nn P) (sub_nonneg.mpr h4),hA]
theorem Qjet(P:Parameters)(u:ℝ):HasDerivAt (Q P) (-4*A P*u^3) u:=by
  unfold Q
  convert (hasDerivAt_const u (2:ℝ)).sub ((hasDerivAt_pow 4 u).const_mul (A P)) using 1 <;>ring
theorem multiplier_pos(P:Parameters)(j:Branch)(u:ℝ):0<multiplier P j u:=by
  cases j <;>simp [multiplier,Real.exp_pos]
theorem mult_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:0≤u)(hu':u≤1):
    HasDerivAt (multiplier P j) (multiplier P j u*corr P j u) u:=by
  cases j
  · have N:Q P u≠0:=(Qpos P hA hu hu').ne'
    apply ((((Qjet P u).log N).const_mul (-alpha P)).exp).congr_deriv
    simp only [multiplier,corr]
    unfold extra denU den alpha
    have D:1+P.m≠0:=by have hm:=P.hm;positivity
    unfold Q at N ⊢
    field_simp [N,D] <;>ring
  · change HasDerivAt (fun _ : ℝ => (1:ℝ)) _ u
    simpa [multiplier,corr] using hasDerivAt_const u (1:ℝ)
theorem corr_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (corr P j) (corrD P j u) u:=by
  cases j
  · exact extra_jet P hA hu
  · exact hasDerivAt_const u (0:ℝ)
def logD(P:Parameters)(j:Branch)(u:ℝ):ℝ:=KICharged.logD P j u+corr P j u
def logDD(P:Parameters)(j:Branch)(u:ℝ):ℝ:=KICharged.logDD P j u+corrD P j u
def lift(P:Parameters)(j:Branch)(u:ℝ):ℝ:=KICharged.lift P j u*multiplier P j u
def weight(P:Parameters)(j:Branch)(u:ℝ):ℝ:=KICharged.weight P j u*multiplier P j u^2
def effective(P:Parameters):Branch→ℝ→ℝ
  | .gravity=>effFull P
  | .electric=>effPlus P
theorem shape_pos(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    0<shape P j u:=by
  cases j
  · exact minus_H_pos P u
  · exact plus_H_pos P hA hu
theorem effective_positive(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    0<effective P j u:=by
  cases j
  · exact effFull_positive P hA hu
  · exact chosen_plus_positive P hA hu
theorem actual_deformed(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    pot P j u-black P u*(blackD P u*logD P j u+black P u*logDD P j u)
      -(black P u*logD P j u)^2=effective P j u:=by
  cases j
  · exact actual_full_deformation P hA hu
  · simpa [logD,logDD,corr,corrD,KICharged.logD,KICharged.logDD,pot,a,e,c,effective,Sdnew,Snew]
      using plus_unchanged P hu.1 (plus_H_pos P hA hu).ne'
theorem lift_pos(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):0<lift P j u:=by
  unfold lift KICharged.lift
  exact mul_pos (div_pos (mul_pos (Real.sqrt_pos.mpr hu.1) (v_pos (c_nn P j) u))
    (shape_pos P hA j hu)) (multiplier_pos P j u)
theorem weight_pos(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):0<weight P j u:=by
  unfold weight KICharged.weight
  exact mul_pos (div_pos (mul_pos hu.1 (sq_pos_of_pos (v_pos (c_nn P j) u)))
    (sq_pos_of_pos (shape_pos P hA j hu))) (sq_pos_of_pos (multiplier_pos P j u))
theorem base_log_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (KICharged.logD P j) (KICharged.logDD P j u) u:=
  gnew_jet (c_nn P j) hu.1 (shape_pos P hA j hu).ne'
theorem log_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (logD P j) (logDD P j u) u:=
  (base_log_jet P hA j hu).add (corr_jet P hA j hu)
theorem base_lift_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (KICharged.lift P j) (KICharged.lift P j u*KICharged.logD P j u) u:=by
  have N:H (a P j) (e P j) u≠0:=(shape_pos P hA j hu).ne'
  have V:v (c P j) u≠0:=(v_pos (c_nn P j) u).ne'
  have R:Real.sqrt u≠0:=(Real.sqrt_pos.mpr hu.1).ne'
  apply (((Real.hasDerivAt_sqrt hu.1.ne').fun_mul (v_jet (c P j) u)).div
    (H_jet (a P j) (e P j) u) N).congr_deriv
  unfold KICharged.lift factor shape KICharged.logD gnew vv g dv
  field_simp [N,V,R,hu.1.ne']
  rw [Real.sq_sqrt hu.1.le];ring
theorem base_weight_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (KICharged.weight P j) (2*KICharged.logD P j u*KICharged.weight P j u) u:=by
  have N:H (a P j) (e P j) u≠0:=(shape_pos P hA j hu).ne'
  have V:v (c P j) u≠0:=(v_pos (c_nn P j) u).ne'
  apply (((hasDerivAt_id' u).fun_mul ((v_jet (c P j) u).pow 2)).div
    ((H_jet (a P j) (e P j) u).pow 2) (pow_ne_zero _ N)).congr_deriv
  simp only [Pi.pow_apply]
  unfold KICharged.weight shape factor KICharged.logD gnew vv g dv
  field_simp [N,V,hu.1.ne'];ring
theorem lift_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (lift P j) (lift P j u*logD P j u) u:=by
  apply ((base_lift_jet P hA j hu).fun_mul (mult_jet P hA j hu.1.le hu.2.le)).congr_deriv
  unfold lift logD;ring
theorem weight_jet(P:Parameters)(hA:A P<2)(j:Branch){u:ℝ}(hu:u∈exterior):
    HasDerivAt (weight P j) (2*logD P j u*weight P j u) u:=by
  apply ((base_weight_jet P hA j hu).fun_mul ((mult_jet P hA j hu.1.le hu.2.le).pow 2)).congr_deriv
  simp only [Pi.pow_apply]
  unfold weight logD;ring
#print axioms lift_jet
#print axioms weight_jet
#print axioms actual_deformed
end AdS5CFT4.Gauge.KICharged.Full
