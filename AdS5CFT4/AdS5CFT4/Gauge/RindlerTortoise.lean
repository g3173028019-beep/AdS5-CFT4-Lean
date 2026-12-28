import AdS5CFT4.Gauge.RindlerKGCompact
/-! Real tortoise coordinate and actual ingoing EF clock in the
physical AdS boost wedge. Its derivative is 1/f and its logarithm
expressions are independent of the frequency. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex
def tortoise(L r:ℝ):ℝ:=L/2*(Real.log (r-L)-Real.log (r+L))
theorem tortoise_jet {L r:ℝ}(lp:0<L)(rp:L<r):HasDerivAt (tortoise L) (1/lapse L r) r:=by
  have A:0<r-L:=sub_pos.mpr rp
  have B:0<r+L:=by linarith
  have H:HasDerivAt (fun t:ℝ=>Real.log (t-L)) (1/(r-L)) r:=by
    apply ((Real.hasDerivAt_log A.ne').comp r ((hasDerivAt_id' r).sub_const L)).congr_deriv
    simp [one_div]
  have J:HasDerivAt (fun t:ℝ=>Real.log (t+L)) (1/(r+L)) r:=by
    apply ((Real.hasDerivAt_log B.ne').comp r ((hasDerivAt_id' r).add_const L)).congr_deriv
    simp [one_div]
  unfold tortoise
  apply ((H.fun_sub J).const_mul (L/2)).congr_deriv
  unfold lapse
  field_simp [lp.ne',A.ne',B.ne',(radicand_pos lp rp).ne']
  ring
theorem clock_EF_metric {L r dv dr:ℝ}(lp:0<L)(rp:L<r):
    -(lapse L r)*(dv-dr/lapse L r)^2+dr^2/lapse L r=
      -(lapse L r)*dv^2+2*dv*dr:=by
  field_simp [(lapse_pos lp rp).ne'];ring
theorem true_clock_change {L u dr dv:ℝ}{r v:ℝ→ℝ}(lp:0<L)(rp:L<r u)
    (R:HasDerivAt r dr u)(V:HasDerivAt v dv u):
    HasDerivAt (fun t=>v t-tortoise L (r t)) (dv-dr/lapse L (r u)) u:=by
  apply (V.fun_sub ((tortoise_jet lp rp).comp u R)).congr_deriv
  ring
theorem log_compact {L r:ℝ}(lp:0<L)(rp:L<r):
    Real.log (compact L r)=Real.log (r-L)+Real.log (r+L)-2*Real.log r:=by
  have P:0<r:=lp.trans rp
  have A:0<r-L:=sub_pos.mpr rp
  have B:0<r+L:=by linarith
  unfold compact
  rw [show 1-L^2/r^2=(r-L)*(r+L)/r^2 by field_simp [P.ne'];ring,
    Real.log_div (mul_ne_zero A.ne' B.ne') (pow_ne_zero 2 P.ne'),Real.log_mul A.ne' B.ne',Real.log_pow]
  norm_num
theorem complementary_log {L r:ℝ}(lp:0<L)(rp:L<r):
    Real.log (1-compact L r)=2*Real.log (L/r):=by
  unfold compact
  rw [show 1-(1-L^2/r^2)=(L/r)^2 by ring,Real.log_pow]
  norm_num
#print axioms true_clock_change
#print axioms log_compact
end AdS5CFT4.Gauge.Rindler
