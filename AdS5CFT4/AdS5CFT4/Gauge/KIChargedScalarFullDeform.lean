import AdS5CFT4.Gauge.KIChargedScalarFullPositive
/-! Genuine new logarithmic derivative on the original charged KI
gravitational scalar master, regular for every subextremal A<2.
The physical scalar master potential is not modified by hand. -/
noncomputable section
namespace AdS5CFT4.Gauge.KICharged.Full
open KICharged Real Set
def denU(P:Parameters)(u:ℝ):ℝ:=den (A P) P.m (u^2)
def extra(P:Parameters)(u:ℝ):ℝ:=P.m*(A P)^2*u^3/denU P u
def extraD(P:Parameters)(u:ℝ):ℝ:=
  P.m*(A P)^2*(3*u^2/denU P u+
    4*A P*(1+P.m)*u^6/denU P u^2)
def gfull(P:Parameters)(u:ℝ):ℝ:=gnew P.m P.d (P.m/4) u+extra P u
def dgfull(P:Parameters)(u:ℝ):ℝ:=dgnew P.m P.d (P.m/4) u+extraD P u
def effFull(P:Parameters)(u:ℝ):ℝ:=
  black P u*P.m*u^2*poly (A P) P.d P.m (u^2)/
    (H P.m P.d u*(4+P.m*u^2)*denU P u^2)
theorem denU_pos(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):0<denU P u:=
  denominator_pos hA (A_nn P) P.hm (sq_nonneg u) (pow_lt_one₀ hu.1.le hu.2 (by norm_num))
theorem denU_jet(P:Parameters)(u:ℝ):HasDerivAt (denU P) (-4*A P*(1+P.m)*u^3) u:=by
  have E:denU P=(fun t:ℝ=>(1+P.m)*(2-A P*t^4)):=by
    ext t;unfold denU den;ring
  rw [E]
  convert (((hasDerivAt_const u (2:ℝ)).sub ((hasDerivAt_pow 4 u).const_mul (A P))).const_mul (1+P.m)) using 1 <;>ring
theorem extra_jet(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    HasDerivAt (extra P) (extraD P u) u:=by
  apply (((hasDerivAt_pow 3 u).const_mul (P.m*(A P)^2)).div
    (denU_jet P u) (denU_pos P hA hu).ne').congr_deriv
  unfold extraD
  field_simp [(denU_pos P hA hu).ne'];ring
theorem gfull_jet(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    HasDerivAt (gfull P) (dgfull P u) u:=
  (gnew_jet (by linarith [P.hm]) hu.1 (minus_H_pos P u).ne').add (extra_jet P hA hu)
theorem effFull_positive(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    0<effFull P u:=by
  have B:=black_pos P hA hu
  have H0:=minus_H_pos P u
  have D:=denU_pos P hA hu
  have N:=physical_numerator P hA hu
  have hm:=P.hm
  unfold effFull
  exact div_pos (mul_pos (mul_pos (mul_pos B hm) (sq_pos_of_pos hu.1)) N)
    (mul_pos (mul_pos H0 (by positivity)) (sq_pos_of_pos D))
theorem algebra_full(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    effMinus P u-black P u*(blackD P u*extra P u+black P u*extraD P u)
      -black P u^2*(2*gnew P.m P.d (P.m/4) u*extra P u+extra P u^2)=effFull P u:=by
  have NH: H P.m P.d u≠0:=(minus_H_pos P u).ne'
  have NV: v (P.m/4) u≠0:=(v_pos (by linarith [P.hm]) u).ne'
  have NM: 4+P.m*u^2≠0:=by have hm:=P.hm;positivity
  have ND:denU P u≠0:=(denU_pos P hA hu).ne'
  unfold effMinus extra extraD gnew g vv dv effFull certificate
  unfold v at NV ⊢
  field_simp [NH,NV,NM,ND,hu.1.ne']
  unfold poly denU black blackD H
  rw [C_eq]
  ring
theorem actual_full_deformation(P:Parameters)(hA:A P<2){u:ℝ}(hu:u∈exterior):
    potentialMinus P u-black P u*(blackD P u*gfull P u+black P u*dgfull P u)
      -(black P u*gfull P u)^2=effFull P u:=by
  have E:=minus_improved P hu.1
  have F:=algebra_full P hA hu
  unfold Snew Sdnew at E
  unfold gfull dgfull
  linear_combination E+F
#print axioms gfull_jet
#print axioms actual_full_deformation
#print axioms effFull_positive
end AdS5CFT4.Gauge.KICharged.Full
