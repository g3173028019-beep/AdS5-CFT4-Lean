import AdS5CFT4.Moduli.TrailingHorizon
/-! Intrinsic Killing horizon of the actual induced stationary string,
not the background horizon. Surface gravity is obtained from the
gradient of the Killing norm with the bulk EF time normalized to
boundary time. κ/(2π) is the geometric worldsheet Hawking temperature;
quantum fluctuation/dissipation does not follow solely from this. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing
open Matrix Real Black
def KillingNorm(L H β r:ℝ):ℝ:=(induced L H r β (slope L H β r)) 0 0
def cross(L H β r:ℝ):ℝ:=(induced L H r β (slope L H β r)) 1 0
def surfaceK(L H β:ℝ):ℝ:= -(deriv (KillingNorm L H β) (rs H β))/(2*cross L H β (rs H β))
theorem stationary_K(L H β r:ℝ):KillingNorm L H β r= -lapse L H r+B L r*β^2:=by rw [KillingNorm,genuine];rfl
theorem genuine_horizon{L H β:ℝ}(hL:0<L)(hH:0<H)(speed:β^2<1):KillingNorm L H β (rs H β)=0:=by rw [stationary_K,horizon_location hL hH speed];ring
theorem cross_horizon{L H β:ℝ}(hL:0<L)(hH:0<H)(speed:β^2<1):cross L H β (rs H β)=c β:=by
  have cp:=c_pos speed;have co:=c_sq speed
  rw [cross,genuine]
  change 1+B L (rs H β)*β*slope L H β (rs H β)=_
  rw [B,slope,rs_sq speed]
  have e:0<H^2/c β+H^2:=by positivity
  field_simp;nlinarith only [co]
theorem Killing_derivative(L H β:ℝ){r:ℝ}(hr:0<r):
    HasDerivAt (KillingNorm L H β) (-lapseD L H r+(2*r/L^2)*β^2) r:=by
  have k:=((lapse_derivative L H hr).neg).add ((((hasDerivAt_id r).pow 2).div_const (L^2)).mul_const (β^2))
  rw [show KillingNorm L H β=fun x↦ -lapse L H x+B L x*β^2 from funext (stationary_K L H β)]
  apply k.congr_deriv;simp
theorem genuine_temperature{L H β:ℝ}(hL:0<L)(hH:0<H)(speed:β^2<1):
    surfaceK L H β/(2*Real.pi)=hawkingT L H*sqrt (c β):=by
  let R:=rs H β
  have rp:0<R:=rs_pos hH speed;have cp:=c_pos speed
  have v:=horizon_location hL hH speed
  change (R^2-H^4/R^2)/L^2=R^2/L^2*β^2 at v
  have rel:H^4=R^4*(1-β^2):=by field_simp at v;linear_combination -v
  have d: -lapseD L H R+2*R/L^2*β^2= -4*R*(c β)^2/L^2:=by
    rw [lapseD,rel,c_sq speed];field_simp;ring
  rw [surfaceK,(Killing_derivative L H β rp).deriv,cross_horizon hL hH speed,d,hawkingT]
  have sPos:=sqrt_pos_of_pos cp;have ss:=sq_sqrt cp.le
  dsimp [R,rs];field_simp;nlinarith only [ss]
#print axioms genuine_horizon
#print axioms genuine_temperature
end AdS5CFT4.Moduli.Trailing
