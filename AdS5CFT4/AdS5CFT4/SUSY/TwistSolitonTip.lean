import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
/-! Actual supersymmetric spatial-circle soliton metric function
and diagonal S5 connection, arXiv:2405.03739 (3.1)–(3.6).
The tip coefficients are factored before taking the limit, so one
does not evaluate a singular metric at its coordinate endpoint.
This is spatial-circle regularity, not a thermal identification.
-/
noncomputable section
open Real Filter Topology
namespace AdS5CFT4.SUSY.SpatialSoliton
def f(r0 r:ℝ):ℝ:=1-r0^6/r^6
def K(L r0 r:ℝ):ℝ:=r^2/L^2*f r0 r
def A(L Q r:ℝ):ℝ:=Q^3*L^4/r^2-Q
def r0(L Q:ℝ):ℝ:=Q*L^2
def a(L r:ℝ):ℝ:=6*r/L^2
def factor(L r0 r:ℝ):ℝ:=
 (r^5+r^4*r0+r^3*r0^2+r^2*r0^3+r*r0^4+r0^5)/(L^2*r^4)
theorem f_pos{r0 r:ℝ}(h0:0<r0)(h:r0<r):0<f r0 r:=by
 unfold f
 have E:r0^6<r^6:=pow_lt_pow_left₀ h h0.le (by decide)
 apply sub_pos.mpr
 exact (div_lt_one (pow_pos (lt_trans h0 h) _)).mpr E
theorem f_zero(r:ℝ)(h:0<r):f r r=0:=by unfold f;rw [div_self (pow_ne_zero _ h.ne'),sub_self]
theorem K_factored{L r0 r:ℝ}(hL:0<L)(hr:0<r):
 K L r0 r=(r-r0)*factor L r0 r:=by
 unfold K f factor
 field_simp [hL.ne',hr.ne'] <;>ring
lemma factor_tip{L r0:ℝ}(hL:0<L)(h0:0<r0):factor L r0 r0=a L r0:=by
 unfold factor a
 field_simp [hL.ne',h0.ne'] <;>ring
theorem K_tip_derivative{L r0:ℝ}(hL:0<L)(h0:0<r0):
 HasDerivAt (K L r0) (a L r0) r0:=by
 have H:HasDerivAt (f r0) (6/r0) r0:=by
  have D:=((((hasDerivAt_id' r0).pow 6).inv (pow_ne_zero _ h0.ne')).const_mul (r0^6)).const_sub 1
  convert D using 1
  · funext r; simp [f,div_eq_mul_inv]
  · simp only [Pi.pow_apply,id_eq,Nat.cast_ofNat] 
    field_simp [h0.ne'] <;>ring
 have E:=(((hasDerivAt_id' r0).pow 2).div_const (L^2)).mul H
 convert E using 1
 · funext t;simp [K,Pi.mul_apply,Pi.pow_apply]
 · simp [a,f_zero _ h0,Pi.pow_apply]
   field_simp [hL.ne',h0.ne'] <;>ring
def radial(L r0 ρ:ℝ):ℝ:=r0+a L r0/4*ρ^2
def dRadial(L r0 ρ:ℝ):ℝ:=a L r0/2*ρ
lemma radial_gt{L r0 ρ:ℝ}(hL:0<L)(h0:0<r0)(hρ:ρ≠0):r0<radial L r0 ρ:=by
 unfold radial a
 have E:0< (6*r0/L^2)/4*ρ^2:=by positivity
 linarith
theorem radial_derivative(L r0 ρ:ℝ):HasDerivAt (radial L r0) (dRadial L r0 ρ) ρ:=by
 unfold radial dRadial
 convert (((hasDerivAt_id ρ).pow 2).const_mul (a L r0/4)).const_add r0 using 1 <;>simp <;>ring
/-- Actual nonsingular extension of the transformed radial coefficient. -/
def gr(L r0 ρ:ℝ):ℝ:=a L r0/factor L r0 (radial L r0 ρ)
def gφScaled(L r0 ρ:ℝ):ℝ:=a L r0/4*factor L r0 (radial L r0 ρ)
theorem actual_radial{L r0 ρ:ℝ}(hL:0<L)(h0:0<r0)(hρ:ρ≠0):
 dRadial L r0 ρ^2/K L r0 (radial L r0 ρ)=gr L r0 ρ:=by
 have HR:0<radial L r0 ρ:=lt_trans h0 (radial_gt hL h0 hρ)
 have HF:0<factor L r0 (radial L r0 ρ):=by unfold factor;positivity
 rw [K_factored hL HR]
 unfold gr dRadial radial a
 field_simp [hL.ne',h0.ne',hρ,show (factor L r0 (r0+(6*r0/L^2)/4*ρ^2))≠0 from HF.ne']
 ring
theorem actual_angular{L r0 ρ:ℝ}(hL:0<L)(h0:0<r0)(hρ:ρ≠0):
 K L r0 (radial L r0 ρ)/ρ^2=gφScaled L r0 ρ:=by
 rw [K_factored hL (lt_trans h0 (radial_gt hL h0 hρ))]
 unfold gφScaled radial
 field_simp [hρ] <;>ring
theorem tip_values{L r0:ℝ}(hL:0<L)(h0:0<r0):
 gr L r0 0=1 ∧ gφScaled L r0 0=(a L r0/2)^2:=by
 have E:radial L r0 0=r0:=by simp [radial]
 rw [gr,gφScaled,E,factor_tip hL h0]
 constructor
 · exact div_self (by unfold a;positivity)
 · ring
theorem tip_continuous{L r0:ℝ}(hL:0<L)(h0:0<r0):
 ContinuousAt (gr L r0) 0 ∧ ContinuousAt (gφScaled L r0) 0:=by
 have E:radial L r0 0=r0:=by simp [radial]
 have C:Continuous (radial L r0):=by
  unfold radial
  exact continuous_const.add (continuous_const.mul (continuous_id.pow 2))
 have N:Continuous (fun r:ℝ=>r^5+r^4*r0+r^3*r0^2+r^2*r0^3+r*r0^4+r0^5):=
  (((((continuous_id.pow 5).add ((continuous_id.pow 4).mul continuous_const)).add
       ((continuous_id.pow 3).mul continuous_const)).add ((continuous_id.pow 2).mul continuous_const)).add
       (continuous_id.mul continuous_const)).add continuous_const
 have D:Continuous (fun r:ℝ=>L^2*r^4):=continuous_const.mul (continuous_id.pow 4)
 have F:ContinuousAt (factor L r0) r0:=by
  unfold factor
  exact N.continuousAt.div D.continuousAt (by positivity)
 have H:ContinuousAt (fun ρ=>factor L r0 (radial L r0 ρ)) 0:=by
  have F':ContinuousAt (factor L r0) (radial L r0 0):=by simpa only [E] using F
  exact F'.comp C.continuousAt
 have Z:factor L r0 (radial L r0 0)≠0:=by rw [E,factor_tip hL h0];unfold a;positivity
 constructor
 · exact continuousAt_const.div H Z
 · exact continuousAt_const.mul H
def κ(L Q:ℝ):ℝ:=a L (r0 L Q)/2
theorem kappa_formula{L Q:ℝ}(hL:0<L):κ L Q=3*Q:=by
 unfold κ a r0;field_simp [hL.ne'] <;>ring
theorem smooth_period{L Q:ℝ}(hL:0<L)(hQ:0<Q):
 2*π/κ L Q=2*π*(1/(3*Q)):=by rw [kappa_formula hL] <;>ring
theorem match_radius{L R:ℝ}(hL:0<L)(hR:0<R):
 κ L (1/(3*R))*R=1:=by rw [kappa_formula hL];field_simp [hR.ne']
theorem connection_tip{L Q:ℝ}(hL:0<L)(hQ:0<Q):
 A L Q (r0 L Q)=0:=by unfold A r0;field_simp [hL.ne',hQ.ne'] <;>ring
#print axioms K_factored
#print axioms K_tip_derivative
#print axioms actual_radial
#print axioms actual_angular
#print axioms tip_values
#print axioms tip_continuous
#print axioms match_radius
#print axioms connection_tip
end AdS5CFT4.SUSY.SpatialSoliton
