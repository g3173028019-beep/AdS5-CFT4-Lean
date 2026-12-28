import AdS5CFT4.Protected.GlobalCoOrbitGravityBinding
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoOrbit
open Real Filter
open scoped Topology
/-- Standard isolated stress lightcone inversion, same Gamma continued
readout as historic LorentzInversionGamma (equal external dimensions).
Physical use is the selected stress contribution, not dominance. -/
def gammaCoef(h d:ℝ):ℝ:=Gamma h^2*Gamma (h+d-1)/(Gamma (2*h-1)*Gamma (h+1-d)*Gamma d^2)
theorem shifted_gamma(h d:ℝ)(hd:1<d)(hh:d<h+1)(h2:1/2<h)(ha:0<h+d-2):
 gammaCoef h (d-1)/gammaCoef h d=(d-1)^2/((h+d-2)*(h+1-d)):=by
 have A:0<h+d-2:=ha
 have B:0<h+1-d:=by linarith
 have D:0<d-1:=by linarith
 have K:0<2*h-1:=by linarith
 have P:0<h:=by linarith
 unfold gammaCoef
 rw [show h+(d-1)-1=h+d-2 by ring,show h+1-(d-1)=(h+1-d)+1 by ring,
  show h+d-1=(h+d-2)+1 by ring,show (Gamma d)=Gamma ((d-1)+1) by congr 1;ring,
  Gamma_add_one A.ne',Gamma_add_one B.ne',Gamma_add_one D.ne']
 field_simp [(Gamma_pos_of_pos A).ne',(Gamma_pos_of_pos B).ne',(Gamma_pos_of_pos D).ne',(Gamma_pos_of_pos K).ne',(Gamma_pos_of_pos P).ne',A.ne',B.ne',D.ne'] <;>ring_nf
 have K':0< -1+h*2:=by linarith
 exact mul_inv_cancel₀ (Gamma_pos_of_pos K').ne'
/-- Physical CT=40c/π⁴, Cartesian OOT=−2Δ/(3π²), spin-two STF→DO factor 1/4. -/
def stressWeight(d c:ℝ):ℝ:=(-2*d/(3*π^2))^2/(4*(40*c/π^4))
lemma stress_weight_read(d c:ℝ)(hc:0<c):stressWeight d c=d^2/(360*c):=by unfold stressWeight;field_simp [hc.ne',Real.pi_ne_zero] <;>ring
def stressRead(d c l:ℝ):ℝ:= -60*stressWeight d c*(gammaCoef (l+d) (d-1)/gammaCoef (l+d) d)
theorem stress_high_spin(d c:ℝ)(hd:1<d)(hc:0<c):
 Tendsto (fun l=>l^2*stressRead d c l) atTop (𝓝 (-d^2*(d-1)^2/(6*c))):=by
 have T:=(rational_limit (2*d-2) 1).const_mul (-d^2*(d-1)^2/(6*c))
 simp only [mul_one] at T;apply T.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with l L
 unfold stressRead;rw [stress_weight_read d c hc,shifted_gamma (l+d) d hd (by linarith) (by linarith) (by linarith)]
 rw [show l+d+d-2=l+(2*d-2) by ring,show l+d+1-d=l+1 by ring];ring
theorem semiclassical_match(N:ℝ)(hN:0<N)(d:ℝ)(hd:1<d):
 (-d^2*(d-1)^2/(6*(N^2/4)))/(-2*d^4/(3*N^2))=(1-1/d)^2:=by
 have D:0<d:=by linarith
 field_simp [D.ne',hN.ne'] <;>ring
theorem heavy_limit(N:ℝ)(hN:0<N):Tendsto (fun d:ℝ=>(-d^2*(d-1)^2/(6*(N^2/4)))/(-2*d^4/(3*N^2))) atTop (𝓝 1):=by
 have H:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_sub 1).pow 2
 simp only [sub_zero,one_pow] at H
 apply H.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with d hd
 rw [semiclassical_match N hN d hd,one_div]
#print axioms shifted_gamma
#print axioms stress_high_spin
#print axioms heavy_limit
end AdS5CFT4.Protected.GlobalCoOrbit
