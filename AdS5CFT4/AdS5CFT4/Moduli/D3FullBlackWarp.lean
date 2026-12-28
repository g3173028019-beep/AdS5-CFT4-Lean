import AdS5CFT4.Moduli.D3VolumeTauBlackInner
import AdS5CFT4.Moduli.D3VolumeWarpFullMetric
/-! The asymptotically flat nonextremal D3 exterior, distinguished
from the decoupled black throat. H=1+C/r⁴ and f=1−B/r⁴.
Independent fixed F5 magnetic charge length L need not equal C^(1/4).
The actual ten-dimensional metric is pulled back to the just
verified breathing black ansatz, and the literal electric potential
is normalized against the same actual fixed RR flux form. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3
open Real VolumeWarp Filter
open scoped Topology
def H (C r:ℝ):ℝ:=1+C/r^4
def blackf (B r:ℝ):ℝ:=1-B/r^4
def U (L C r:ℝ):ℝ:=log ((r^4+C)/L^4)/4
def A (L C r:ℝ):ℝ:=log (r/L)+2*U L C r/3
def slope (L C r:ℝ):ℝ:=L/r*exp (8*U L C r/3)
theorem U_exp {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    exp (4*U L C r)=(r^4+C)/L^4:=by unfold U;rw [show 4*(log ((r^4+C)/L^4)/4)=log ((r^4+C)/L^4) by ring,exp_log (by positivity)]
theorem U_neg_exp {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    exp (-8*U L C r)=L^8/(r^4+C)^2:=by
  rw [show -8*U L C r= -(2*(4*U L C r)) by ring,exp_neg,two_mul,exp_add,U_exp lp Cp rp]
  field_simp [lp.ne',show r^4+C≠0 by positivity]<;>ring
theorem Hsqrt {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    sqrt (H C r)=L^2/r^2*exp (2*U L C r):=by
  apply (sqrt_eq_iff_eq_sq (by unfold H;positivity) (by positivity)).mpr
  rw [mul_pow,←exp_natCast_mul]
  push_cast
  rw [show 2*(2*U L C r)=4*U L C r by ring,U_exp lp Cp rp]
  unfold H;field_simp [lp.ne',rp.ne'] <;>ring
theorem outer_coeff {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    exp (-10*U L C r/3)*exp (2*A L C r)=(sqrt (H C r))⁻¹:=by
  unfold A
  rw [Hsqrt lp Cp rp,←exp_add,
    show -10*U L C r/3+2*(log (r/L)+2*U L C r/3)=2*log (r/L)-2*U L C r by ring,
    exp_sub,two_mul,exp_add,exp_log (by positivity :0<r/L)]
  field_simp [lp.ne',rp.ne',(exp_pos (2*U L C r)).ne'] <;>ring
theorem radial_coeff {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    exp (-10*U L C r/3)*slope L C r^2=sqrt (H C r):=by
  rw [Hsqrt lp Cp rp]
  unfold slope
  rw [mul_pow,←exp_natCast_mul];push_cast
  have h:exp (-10*U L C r/3)*exp (2*(8*U L C r/3))=exp (2*U L C r):=by
    rw [←exp_add];congr 1;ring
  rw [show exp (-10*U L C r/3)*((L/r)^2*exp (2*(8*U L C r/3)))=
    (L/r)^2*(exp (-10*U L C r/3)*exp (2*(8*U L C r/3))) by ring,h]
  ring
theorem sphere_coeff {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    (L*exp (U L C r))^2=r^2*sqrt (H C r):=by
  rw [Hsqrt lp Cp rp,mul_pow,←exp_natCast_mul];push_cast
  field_simp [rp.ne']
def blackMink (f:ℝ)(v w:FourTangent):ℝ:=
    ∑μ:Fin 4,((if μ=0 then -f else 1):ℝ)*v μ*w μ
theorem exact_nonextremal_metric {L C B r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r)
    (v w:FourTangent)(dr ds:ℝ)(u V:D3Transverse):
    (sqrt (H C r))⁻¹*blackMink (blackf B r) v w+
      sqrt (H C r)*(dr*ds/blackf B r+r^2*inner ℝ u V)=
    exp (-10*U L C r/3)*(exp (2*A L C r)*blackMink (blackf B r) v w+
      (slope L C r*dr)*(slope L C r*ds)/blackf B r)+
      (L*exp (U L C r))^2*inner ℝ u V:=by
  rw [sphere_coeff lp Cp rp,←outer_coeff lp Cp rp,←radial_coeff lp Cp rp]
  ring
theorem slope_positive {L C r:ℝ}(lp:0<L)(rp:0<r):0<slope L C r:=by unfold slope;positivity
theorem electricPotential_jet {L C r:ℝ}(Cp:0<C)(rp:0<r):
    HasDerivAt (fun x=>L^4/C*(H C x)⁻¹) (4*L^4*r^3/(r^4+C)^2) r:=by
  have eq: (fun x=>L^4/C*(H C x)⁻¹)=ᶠ[𝓝 r] (fun x=>L^4/C*x^4/(x^4+C)):=by
    filter_upwards [lt_mem_nhds rp] with x xp
    unfold H;field_simp [xp.ne',Cp.ne',show x^4+C≠0 by positivity]
  have J:=((((hasDerivAt_pow 4 r).const_mul (L^4/C)).div
    ((hasDerivAt_pow 4 r).add_const C) (show r^4+C≠0 by positivity)))
  apply (J.congr_of_eventuallyEq eq).congr_deriv
  field_simp [Cp.ne',show r^4+C≠0 by positivity]<;>ring
theorem actual_electric_flux_factor {L C r:ℝ}(lp:0<L)(Cp:0<C)(rp:0<r):
    deriv (fun x=>L^4/C*(H C x)⁻¹) r=
      (4/L)*exp (4*A L C r-40*U L C r/3)*slope L C r:=by
  rw [(electricPotential_jet (L:=L) Cp rp).deriv]
  unfold A slope
  rw [show 4*(log (r/L)+2*U L C r/3)-40*U L C r/3=4*log (r/L)-32*U L C r/3 by ring,
    exp_sub,show exp (4*log (r/L))=(r/L)^4 by rw [show (4:ℝ)=(4:ℕ) by norm_num,exp_natCast_mul,exp_log (by positivity)]]
  have h:(exp (32*U L C r/3))⁻¹*exp (8*U L C r/3)=exp (-8*U L C r):=by rw [←exp_neg,←exp_add];congr 1;ring
  calc _=4*r^3/L^4*exp (-8*U L C r):=by rw [U_neg_exp lp Cp rp];field_simp [lp.ne'] <;>ring
    _=_:=by rw [div_eq_mul_inv,show exp (-8*U L C r)=(exp (32*U L C r/3))⁻¹*exp (8*U L C r/3) from h.symm];field_simp [lp.ne',rp.ne'] <;>ring
#print axioms exact_nonextremal_metric
#print axioms electricPotential_jet
#print axioms actual_electric_flux_factor
end AdS5CFT4.Moduli.FullBlackD3
