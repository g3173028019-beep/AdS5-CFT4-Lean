import AdS5CFT4.Moduli.D3BlackDecouplingEinsteinFrame
/-! First five-dimensional Einstein-frame perturbation as a
literal background pullback. Extremal h=0 is pure radial
diffeomorphism. For h>0 the same infinitesimal radial chart
also shifts the black family parameter and a constant time
normalization. All coefficients are actual derivatives at
e=0, not a linearized metric ansatz chosen after comparison.
-/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.Decoupling
open Real
def shiftR(lam uH u:ℝ):ℝ:=2*(u*leadingU lam uH u)/3
def shiftD(lam uH u:ℝ):ℝ:=2*(leadingU lam uH u+u^4/lam)/3
def shiftH(lam uH:ℝ):ℝ:=uH^5/(12*lam)
def shiftTime(lam uH:ℝ):ℝ:=-uH^4/(3*lam)
def chartR(lam uH u e:ℝ):ℝ:=u+e*shiftR lam uH u
def chartJac(lam uH u e:ℝ):ℝ:=1+e*shiftD lam uH u
def chartH(lam uH e:ℝ):ℝ:=uH+e*shiftH lam uH
def chartTime(lam uH e:ℝ):ℝ:=1+e*shiftTime lam uH
def pulledOuter(lam uH u e:ℝ):ℝ:=(chartR lam uH u e)^2/sqrt lam
def pulledF(lam uH u e:ℝ):ℝ:=blackf ((chartH lam uH e)^4) (chartR lam uH u e)
def pulledTime(lam uH u e:ℝ):ℝ:= -pulledOuter lam uH u e*pulledF lam uH u e*(chartTime lam uH e)^2
def pulledRadial(lam uH u e:ℝ):ℝ:=sqrt lam*(chartJac lam uH u e)^2/
    ((chartR lam uH u e)^2*pulledF lam uH u e)
theorem shiftR_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (shiftR lam uH) (shiftD lam uH u) u:=by
  unfold shiftR shiftD
  apply ((((hasDerivAt_id u).fun_mul (leadingU_jet lp uH u)).const_mul 2).div_const 3).congr_deriv
  simp only [id_eq]
  ring
theorem genuine_chart_jacobian {lam:ℝ}(lp:0<lam)(uH u e:ℝ):
    HasDerivAt (fun z=>chartR lam uH z e) (chartJac lam uH u e) u:=by
  unfold chartR chartJac
  exact (hasDerivAt_id u).fun_add ((shiftR_jet lp uH u).const_mul e)
theorem R_e_jet(lam uH u:ℝ):HasDerivAt (chartR lam uH u) (shiftR lam uH u) 0:=by
  unfold chartR
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (shiftR lam uH u)).const_add u
theorem D_e_jet(lam uH u:ℝ):HasDerivAt (chartJac lam uH u) (shiftD lam uH u) 0:=by
  unfold chartJac
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (shiftD lam uH u)).const_add 1
theorem H_e_jet(lam uH:ℝ):HasDerivAt (chartH lam uH) (shiftH lam uH) 0:=by
  unfold chartH
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (shiftH lam uH)).const_add uH
theorem time_e_jet(lam uH:ℝ):HasDerivAt (chartTime lam uH) (shiftTime lam uH) 0:=by
  unfold chartTime
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (shiftTime lam uH)).const_add 1
theorem pulled_outer_jet {lam:ℝ}(lp:0<lam)(uH u:ℝ):
    HasDerivAt (pulledOuter lam uH u) (u^2/sqrt lam*(4*leadingU lam uH u/3)) 0:=by
  unfold pulledOuter
  apply (((R_e_jet lam uH u).pow 2).div_const (sqrt lam)).congr_deriv
  simp [chartR,shiftR]
  ring
theorem pulled_F_jet {lam u:ℝ}(lp:0<lam)(up:0<u)(uH:ℝ):
    HasDerivAt (pulledF lam uH u) (-2*shiftTime lam uH*blackf (uH^4) u) 0:=by
  unfold pulledF blackf
  apply ((((H_e_jet lam uH).pow 4).div ((R_e_jet lam uH u).pow 4)
    (show (chartR lam uH u 0)^4≠0 by simp [chartR,up.ne'])).const_sub 1).congr_deriv
  simp [chartR,chartH]
  unfold shiftR shiftH shiftTime leadingU
  field_simp [lp.ne',up.ne'] <;>ring
theorem pulled_time_jet {lam u:ℝ}(lp:0<lam)(up:0<u)(uH:ℝ):
    HasDerivAt (pulledTime lam uH u) (-(u^2/sqrt lam*(4*leadingU lam uH u/3))*blackf (uH^4) u) 0:=by
  unfold pulledTime
  apply ((((pulled_outer_jet lp uH u).neg).fun_mul (pulled_F_jet lp up uH)).fun_mul
    ((time_e_jet lam uH).pow 2)).congr_deriv
  simp [pulledOuter,pulledF,chartR,chartH,chartTime]
  ring
theorem pulled_radial_jet {lam uH u:ℝ}(lp:0<lam)(hp:0≤uH)(hu:uH<u):
    HasDerivAt (pulledRadial lam uH u) (sqrt lam/(u^2*blackf (uH^4) u)*(16*leadingU lam uH u/3)) 0:=by
  have up:=hp.trans_lt hu
  have f:=blackf_pos up (pow_lt_pow_left₀ hu hp (by norm_num))
  have den:(chartR lam uH u 0)^2*pulledF lam uH u 0≠0:=by simp [chartR,chartH,pulledF,up.ne',f.ne']
  unfold pulledRadial
  apply ((((D_e_jet lam uH u).pow 2).const_mul (sqrt lam)).div
    (((R_e_jet lam uH u).pow 2).fun_mul (pulled_F_jet lp up uH)) den).congr_deriv
  simp [chartR,chartH,chartJac,pulledF]
  unfold shiftR shiftD shiftTime leadingU
  field_simp [lp.ne',up.ne',f.ne'] <;>ring
theorem true_first_metric_pullback {lam uH u:ℝ}(lp:0<lam)(hp:0≤uH)(hu:uH<u):
    deriv (fiveOuter lam uH u) 0=deriv (pulledOuter lam uH u) 0∧
    deriv (fun e=> -fiveOuter lam uH u e*blackf (uH^4) u) 0=deriv (pulledTime lam uH u) 0∧
    deriv (fiveRadial lam uH u) 0=deriv (pulledRadial lam uH u) 0:=by
  have J:HasDerivAt (fun e=> -fiveOuter lam uH u e*blackf (uH^4) u)
    (-(u^2/sqrt lam*(4*leadingU lam uH u/3))*blackf (uH^4) u) 0:=
      ((five_outer_jet lp uH u).neg).mul_const (blackf (uH^4) u)
  rw [(five_outer_jet lp uH u).deriv,(pulled_outer_jet lp uH u).deriv,
    J.deriv,
    (pulled_time_jet lp (hp.trans_lt hu) uH).deriv,(five_radial_jet lp uH u).deriv,(pulled_radial_jet lp hp hu).deriv]
  simp
theorem extremal_pure_radial(lam e:ℝ):chartH lam 0 e=0∧chartTime lam 0 e=1:=by
  simp [chartH,chartTime,shiftH,shiftTime]
theorem extremal_positive_jacobian {lam u e:ℝ}(lp:0<lam)(up:0<u)(ep:0≤e):
    0<chartJac lam 0 u e:=by
  unfold chartJac shiftD leadingU
  norm_num
  positivity
#print axioms true_first_metric_pullback
#print axioms genuine_chart_jacobian
#print axioms extremal_pure_radial
end AdS5CFT4.Moduli.FullBlackD3.Decoupling
