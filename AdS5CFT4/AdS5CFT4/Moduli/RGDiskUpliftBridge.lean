import AdS5CFT4.Moduli.RGDiskEllipsoid
import AdS5CFT4.Moduli.RGDiskWallSolution
import AdS5CFT4.Moduli.RGDiskSL6
/-! Match the independently solved canonical five-dimensional
Coulomb wall to the true sourced ten-dimensional disk metric.
The proper radial coordinate is differentiated in the actual
ellipsoidal variable r. This is not the complete IIB F5 reduction. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk.CB
open Real Set
def vOfR(a r:ℝ):ℝ:=r^2/(r^2+a^2)
def xOfR(a r:ℝ):ℝ:=exp (log (vOfR a r)/3)
theorem vpos {a r:ℝ}(rp:0<r):0<vOfR a r:=by unfold vOfR;positivity
theorem vlt {a r:ℝ}(rp:0<r)(ap:0<a):vOfR a r<1:=by
  unfold vOfR;apply (div_lt_one (by positivity)).mpr;linarith [sq_pos_of_pos ap]
theorem x_cube {a r:ℝ}(rp:0<r):xOfR a r^3=vOfR a r:=by
  unfold xOfR;rw [←exp_nat_mul];norm_num
  rw [show 3*(log (vOfR a r)/3)=log (vOfR a r) by ring,exp_log (vpos rp)]
theorem x_bounds {a r:ℝ}(ap:0<a)(rp:0<r):0<xOfR a r ∧ xOfR a r<1:=by
  constructor
  · unfold xOfR;positivity
  · unfold xOfR;rw [←exp_zero,exp_lt_exp];have p:=log_neg (vpos rp) (vlt rp ap);linarith
theorem actual_v_jet {a r:ℝ}(rp:0<r):
    HasDerivAt (vOfR a) (2*r*a^2/(r^2+a^2)^2) r:=by
  unfold vOfR
  apply (((hasDerivAt_id r).pow 2).div (((hasDerivAt_id r).pow 2).add_const (a^2)) (show r^2+a^2≠0 by positivity)).congr_deriv
  simp only [id_eq,Pi.pow_apply];field_simp [show r^2+a^2≠0 by positivity] <;>ring
theorem actual_x_jet {a r:ℝ}(rp:0<r):
    HasDerivAt (xOfR a) (2*a^2*xOfR a r/(3*r*(r^2+a^2))) r:=by
  apply (((((actual_v_jet rp (a:=a)).log (vpos rp).ne').div_const 3).exp)).congr_deriv
  change xOfR a r*((2*r*a^2/(r^2+a^2)^2)/(vOfR a r)/3)=_
  unfold vOfR;field_simp [rp.ne',show r^2+a^2≠0 by positivity] <;>ring
theorem radius_relation {a r:ℝ}(rp:0<r):xOfR a r^3*(r^2+a^2)=r^2:=by
  rw [x_cube rp];unfold vOfR;field_simp [show r^2+a^2≠0 by positivity]
theorem actual_proper_r_jet {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:0<r):
    HasDerivAt (fun r=>proper L (xOfR a r)) (properRJet L a r (xOfR a r)) r:=by
  have x:=x_bounds ap rp
  have e:1-xOfR a r^3≠0:=by nlinarith [pow_lt_pow_left₀ x.2 x.1.le (by decide:3≠0)]
  apply ((proper_jet lp x.1.le x.2).comp r (actual_x_jet rp)).congr_deriv
  unfold properRJet
  have rel:=radius_relation (a:=a) rp
  have f: r=xOfR a r*sqrt ((r^2+a^2)*xOfR a r):=(real_delta_factor rp x.1 rel 0).2
  have s:0<sqrt ((r^2+a^2)*xOfR a r):=by positivity [x.1]
  rw [x_cube rp]
  unfold vOfR
  field_simp [rp.ne',ap.ne',s.ne',show r^2+a^2≠0 by positivity]
  linear_combination -a^2*f
theorem actual_warp_factor {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:0<r):
    exp (2*warp L a (xOfR a r))=E L a r (xOfR a r):=by
  have x:=x_bounds ap rp
  have e:0<1-xOfR a r^3:=by nlinarith [pow_lt_pow_left₀ x.2 x.1.le (by decide:3≠0)]
  unfold warp E
  rw [show 2*(log (a/L)+log (xOfR a r)-log (1-xOfR a r^3)/2)=
    (log (a/L)+log (a/L))+(log (xOfR a r)+log (xOfR a r))-log (1-xOfR a r^3) by ring]
  rw [exp_sub,exp_add,exp_add,exp_add,exp_log (by positivity : 0<a/L),exp_log x.1,exp_log e,x_cube rp]
  unfold vOfR
  field_simp [lp.ne',ap.ne',show r^2+a^2≠0 by positivity] <;>ring
theorem actual_inverse_chart {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:0<r):
    let u:=proper L (xOfR a r)
    0<u ∧ flowX L u=xOfR a r:=by
  dsimp only
  have x:=x_bounds ap rp
  have up:0<proper L (xOfR a r):=by
    rw [←proper_zero L];exact proper_strict lp ⟨le_rfl,zero_lt_one⟩ ⟨x.1.le,x.2⟩ x.1
  have h:=flowX_spec lp up
  constructor
  · exact up
  · exact (proper_strict lp).injOn ⟨h.1.1.le,h.1.2⟩ ⟨x.1.le,x.2⟩ h.2
theorem actual_wall_readout {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:0<r):
    let u:=proper L (xOfR a r)
    exp (2*A L a u)=E L a r (xOfR a r) ∧
    T (flowX L u)=T (xOfR a r) ∧
    satisfies (A L a) u (V L (field L u)) (![speedP L u]:Fin 1→ℝ):=by
  dsimp only
  have h:=actual_inverse_chart lp ap rp
  constructor
  · unfold A;rw [h.2,actual_warp_factor lp ap rp]
  · exact ⟨congrArg T h.2,(genuine_CB_wall (a:=a) lp h.1).1⟩
#print axioms actual_proper_r_jet
#print axioms actual_warp_factor
#print axioms actual_wall_readout
end AdS5CFT4.Moduli.RGWall.Disk.CB
