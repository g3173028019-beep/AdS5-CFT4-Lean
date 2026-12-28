import AdS5CFT4.Gauge.VaidyaStripArea
/-! Differential of the original spacelike strip area. The two
cyclic/normal canonical momenta and the time momentum are computed
from the same induced density, with the actual mass-source term.
The local Euler–Lagrange/Beltrami law is valid on any regular
monotone-v branch. No global minimizer or crossing assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Vaidya.Strip
open Real Set Filter AdS5CFT4.Gauge.Vaidya
open scoped Topology
def pref (L m r u w:ℝ):ℝ:=A L r/sqrt (q L m r u w)
def pX (L m r u w:ℝ):ℝ:=pref L m r u w*A L r*u
def pR (L m r u w:ℝ):ℝ:=pref L m r u w
def pV (L m r u w:ℝ):ℝ:=pref L m r u w*(-f L m r+w)
def forceR (L m r u w:ℝ):ℝ:=(2*r/L^2)*sqrt (q L m r u w)+
  pref L m r u w*(2*r/L^2*u^2-fr L m r)/2
def forceM (L m r u w:ℝ):ℝ:=1/(2*L^4*sqrt (q L m r u w))
theorem areaFactor_jet (L:ℝ) {r:ℝ→ℝ} {t dr:ℝ} (R:HasDerivAt r dr t):
    HasDerivAt (fun s=>A L (r s)) (2*r t*dr/L^2) t:=by
  apply ((R.pow 2).div_const (L^2)).congr_deriv;ring
theorem lapse_path_jet {L:ℝ} (hl:0<L) {m r:ℝ→ℝ} {t dm dr:ℝ}
    (M:HasDerivAt m dm t) (R:HasDerivAt r dr t) (hr:0<r t):
    HasDerivAt (fun s=>f L (m s) (r s)) (fr L (m t) (r t)*dr-dm/(L^2*(r t)^2)) t:=by
  apply (((R.pow 2).fun_sub (M.fun_div (R.pow 2) (pow_ne_zero 2 hr.ne'))).div_const (L^2)).congr_deriv
  unfold fr
  simp only [Pi.pow_apply]
  field_simp [hl.ne',hr.ne'] <;>ring
theorem q_path_jet {L:ℝ} (hl:0<L) {m r u w:ℝ→ℝ} {t dm dr du dw:ℝ}
    (M:HasDerivAt m dm t) (R:HasDerivAt r dr t) (U:HasDerivAt u du t) (W:HasDerivAt w dw t)
    (hr:0<r t):
    HasDerivAt (fun s=>q L (m s) (r s) (u s) (w s))
      ((2*r t/L^2*(u t)^2-fr L (m t) (r t))*dr+2*A L (r t)*u t*du+
        2*dw+dm/(L^2*(r t)^2)) t:=by
  apply ((((areaFactor_jet L R).fun_mul (U.pow 2)).fun_sub (lapse_path_jet hl M R hr)).fun_add
    (W.const_mul 2)).congr_deriv
  simp only [Pi.pow_apply]
  ring
theorem action_differential {L:ℝ} (hl:0<L) {m r u w:ℝ→ℝ} {t dm dr du dw:ℝ}
    (M:HasDerivAt m dm t) (R:HasDerivAt r dr t) (U:HasDerivAt u du t) (W:HasDerivAt w dw t)
    (hr:0<r t) (Q:0<q L (m t) (r t) (u t) (w t)):
    HasDerivAt (fun s=>lag L (m s) (r s) (u s) (w s))
      (forceR L (m t) (r t) (u t) (w t)*dr+
      pX L (m t) (r t) (u t) (w t)*du+
      pR L (m t) (r t) (u t) (w t)*dw+
      forceM L (m t) (r t) (u t) (w t)*dm) t:=by
  apply ((areaFactor_jet L R).fun_mul ((q_path_jet hl M R U W hr).sqrt Q.ne')).congr_deriv
  unfold forceR pX pR forceM pref A
  field_simp [hl.ne',hr.ne',(sqrt_pos.mpr Q).ne'] <;>ring
theorem energy_legendre {L m r u w:ℝ} (hl:0<L) (hr:0<r) (Q:0<q L m r u w):
    pX L m r u w*u+pR L m r u w*w-lag L m r u w= -pV L m r u w:=by
  let S:=sqrt (q L m r u w)
  have SP:0<S:=sqrt_pos.mpr Q
  have SQ:S^2=q L m r u w:=sq_sqrt Q.le
  unfold pX pR pV lag pref
  change A L r/S*A L r*u*u+A L r/S*w-A L r*S= -(A L r/S*(-f L m r+w))
  field_simp [SP.ne']
  unfold q at SQ
  linear_combination -A L r*SQ
theorem time_momentum_jet {L:ℝ} (hl:0<L) {m r u w:ℝ→ℝ} {t dm du dw:ℝ}
    (M:HasDerivAt m dm t) (R:HasDerivAt r (w t) t) (U:HasDerivAt u du t) (W:HasDerivAt w dw t)
    (hr:0<r t) (Q:0<q L (m t) (r t) (u t) (w t))
    (EX:HasDerivAt (fun s=>pX L (m s) (r s) (u s) (w s)) 0 t)
    (ER:HasDerivAt (fun s=>pR L (m s) (r s) (u s) (w s)) (forceR L (m t) (r t) (u t) (w t)) t):
    HasDerivAt (fun s=>pV L (m s) (r s) (u s) (w s)) (forceM L (m t) (r t) (u t) (w t)*dm) t:=by
  have DL:=action_differential hl M R U W hr Q
  have Y:=(((EX.fun_mul U).fun_add (ER.fun_mul W)).fun_sub DL).neg
  have P:∀ᶠ s in 𝓝 t,0<r s:=R.continuousAt.tendsto.eventually (Ioi_mem_nhds hr)
  have V:∀ᶠ s in 𝓝 t,0<q L (m s) (r s) (u s) (w s):=
    (q_path_jet hl M R U W hr).continuousAt.tendsto.eventually (Ioi_mem_nhds Q)
  apply (Y.congr_of_eventuallyEq ?_).congr_deriv
  · ring
  · filter_upwards [P,V] with s hs hq
    simpa only [Pi.neg_apply,neg_neg] using (congrArg Neg.neg (energy_legendre hl hs hq)).symm
theorem positive_mass_force {L m r u w:ℝ} (hl:0<L) (Q:0<q L m r u w):
    0<forceM L m r u w:=by unfold forceM;positivity [sqrt_pos.mpr Q]
#print axioms action_differential
#print axioms energy_legendre
#print axioms time_momentum_jet
end AdS5CFT4.Gauge.Vaidya.Strip
