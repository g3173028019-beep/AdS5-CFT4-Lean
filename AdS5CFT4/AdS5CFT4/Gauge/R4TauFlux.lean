import AdS5CFT4.Gauge.R4KappaStaticFlux
/-! Buchel–Paulos arXiv:0806.0788 Eq3.21 at zero spatial
momentum, through first γ and second frequency order.
Use z=i w as a formal frequency parameter and L=φ′/φ;
the true radial integrating factor is p=f/u. A log-slope
calculation avoids introducing a dilogarithm primitive or
assuming the paper's final relaxation time. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Tau
open Real Set Filter
open AdS5CFT4.Gauge.R4Current (f interior_f actual_f_jet)
open AdS5CFT4.Gauge.R4Kappa (PA PB0 bD bDD b_jet op src0 original_lower_rows actual_flux_jet)
open scoped Topology
abbrev wt:=AdS5CFT4.Gauge.R4Kappa.weight
def PBw(u:ℝ):ℝ:=600-2856*u^2+2136*u^4
def drag(u:ℝ):ℝ:=2*bD u+u*PA u/4
theorem drag_poly(u:ℝ):drag u=774*u^5+564*u^3-150*u:=by unfold drag bD PA;ring
def l1(u:ℝ):ℝ:=u/f u
def dPoly(u:ℝ):ℝ:=129*u^5+270*u^3+195*u
def l11(u:ℝ):ℝ:= -15*u/f u+dPoly u
def flux1(u:ℝ):ℝ:=1
def flux11(u:ℝ):ℝ:= -15+f u*(129*u^4+270*u^2+195)
def flux11D(u:ℝ):ℝ:= -774*u^5-564*u^3+150*u
def flux2(u:ℝ):ℝ:= -1/u+log (1+u)+1-log 2
def flux2D(u:ℝ):ℝ:=1/u^2+1/(1+u)
def P(u:ℝ):ℝ:= -301*u^6/2+129*u^5-417*u^4/2-80*u^3-45*u^2/2-165*u
def PD(u:ℝ):ℝ:= -903*u^5+645*u^4-834*u^3-240*u^2-45*u-165
def Q(u:ℝ):ℝ:=129*u^6+141*u^4-75*u^2
def QD(u:ℝ):ℝ:=774*u^5+564*u^3-150*u
def primitive21(u:ℝ):ℝ:=P u+Q u*log 2+(165-Q u)*log (1+u)
def flux21(u:ℝ):ℝ:=primitive21 u-primitive21 1
def flux21D(u:ℝ):ℝ:=PD u+QD u*(log 2-log (1+u))+(165-Q u)/(1+u)
def l2(u:ℝ):ℝ:=flux2 u/wt u
def l21(u:ℝ):ℝ:=flux21 u/wt u
theorem weight_pos {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):0<wt u:=div_pos (interior_f hu) hu.1
theorem actual_l1_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):wt u*l1 u=flux1 u:=by
  unfold wt AdS5CFT4.Gauge.R4Kappa.weight l1 flux1;field_simp [hu.1.ne',(interior_f hu).ne']
theorem actual_l11_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):wt u*l11 u=flux11 u:=by
  unfold wt AdS5CFT4.Gauge.R4Kappa.weight l11 flux11 dPoly
  field_simp [hu.1.ne',(interior_f hu).ne'] <;>ring
theorem actual_l2_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):wt u*l2 u=flux2 u:=by
  unfold l2;field_simp [(weight_pos hu).ne']
theorem actual_l21_flux {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):wt u*l21 u=flux21 u:=by
  unfold l21;field_simp [(weight_pos hu).ne']
theorem actual_flux11_jet(u:ℝ):HasDerivAt flux11 (flux11D u) u:=by
  have C:=((((hasDerivAt_pow 4 u).const_mul 129).add ((hasDerivAt_pow 2 u).const_mul 270)).add_const 195)
  apply (((actual_f_jet u).fun_mul C).const_add (-15)).congr_deriv
  unfold flux11D f
  norm_num;ring
theorem actual_flux2_jet {u:ℝ}(up:0<u):HasDerivAt flux2 (flux2D u) u:=by
  have L:HasDerivAt (fun t:ℝ=>log (1+t)) (1/(1+u)) u:=by
    convert ((hasDerivAt_id' u).const_add 1).log (by positivity:1+u≠0) using 1 <;>simp [add_comm]
  apply ((((hasDerivAt_const u (-1:ℝ)).div (hasDerivAt_id' u) up.ne').add L).add_const 1 |>.sub_const (log 2)).congr_deriv
  unfold flux2D
  ring
theorem P_jet(u:ℝ):HasDerivAt P (PD u) u:=by
  have J:=(((((((hasDerivAt_pow 6 u).const_mul (-301)).div_const 2).add ((hasDerivAt_pow 5 u).const_mul 129)).sub
    (((hasDerivAt_pow 4 u).const_mul 417).div_const 2)).sub ((hasDerivAt_pow 3 u).const_mul 80)).sub
    (((hasDerivAt_pow 2 u).const_mul 45).div_const 2)).sub ((hasDerivAt_id' u).const_mul 165)
  apply J.congr_deriv
  unfold PD;norm_num;ring
theorem Q_jet(u:ℝ):HasDerivAt Q (QD u) u:=by
  apply ((((hasDerivAt_pow 6 u).const_mul 129).add ((hasDerivAt_pow 4 u).const_mul 141)).sub ((hasDerivAt_pow 2 u).const_mul 75)).congr_deriv
  unfold QD;norm_num;ring
theorem actual_flux21_jet {u:ℝ}(up: -1<u):HasDerivAt flux21 (flux21D u) u:=by
  have E:1+u≠0:=by linarith
  have L:HasDerivAt (fun t:ℝ=>log (1+t)) (1/(1+u)) u:=by
    convert ((hasDerivAt_id' u).const_add 1).log (by simpa [add_comm] using E) using 1 <;>simp [add_comm]
  apply ((((P_jet u).add ((Q_jet u).mul_const (log 2))).add
    (((Q_jet u).const_sub 165).fun_mul L)).sub_const (primitive21 1)).congr_deriv
  unfold flux21D
  ring
theorem actual_flux11_equation (u:ℝ):flux11D u= -drag u:=by rw [drag_poly];unfold flux11D;ring
theorem actual_flux2_equation {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    flux2D u=wt u*(1/(u*(f u)^2)-(l1 u)^2):=by
  have P:1+u≠0:=by linarith [hu.1]
  unfold flux2D wt AdS5CFT4.Gauge.R4Kappa.weight l1
  field_simp [P,hu.1.ne',(interior_f hu).ne'];unfold f;ring
theorem actual_flux21_equation {u:ℝ}(hu:u∈Ioo (0:ℝ) 1):
    flux21D u=PBw u/(4*f u)-drag u*flux2 u-2*l11 u:=by
  have J:1+u≠0:=by linarith [hu.1]
  rw [drag_poly]
  unfold flux21D PD QD Q PBw flux2 l11 dPoly
  field_simp [J,hu.1.ne',(interior_f hu).ne'];unfold f;ring
theorem actual_horizon_fluxes:flux2 1=0∧flux21 1=0∧flux11 1= -15:=by
  norm_num [flux2,flux21,flux11,f]
theorem actual_UV_primitive:flux21 0=995/2-165*log 2:=by
  unfold flux21 primitive21 P Q
  norm_num;ring
#print axioms actual_flux2_jet
#print axioms actual_flux21_jet
#print axioms actual_flux21_equation
#print axioms actual_UV_primitive
end AdS5CFT4.Gauge.R4Tau
