import AdS5CFT4.Gauge.RNOffshellBolt
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Fixed actual Euclidean electric flux away from the saddle.
Wick continuation is imaginary Aτ=i p; it is not a real
Euclidean Maxwell field. Original charge parameter a remains
fixed under all horizon variations. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real Complex Set
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open scoped Topology
def p(L h a K r:ℝ):ℝ:=
  a*(1/h^2-1/r^2)+a*(c0 L h a K-1)*h^4/3*(1/h^6-1/r^6)
def pd(L h a K r:ℝ):ℝ:=2*a*n L h a K r/r^3
theorem n_radial {L h a K r:ℝ}(hp:0<h)(rp:0<r):
    n L h a K r=1+(c0 L h a K-1)*h^4/r^4:=by unfold n n0;ring
theorem p_jet(L h a K:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (p L h a K) (pd L h a K r) r:=by
  unfold p
  have D2:=((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne')).const_sub (1/h^2)
  have D6:=((hasDerivAt_const r (1:ℝ)).div ((hasDerivAt_id' r).pow 6) (pow_ne_zero _ rp.ne')).const_sub (1/h^6)
  apply ((D2.const_mul a).add (D6.const_mul (a*(c0 L h a K-1)*h^4/3))).congr_deriv
  unfold pd n n0
  rw [show h^2+(r^2-h^2)=r^2 by ring]
  simp only [Pi.pow_apply,id_eq]
  field_simp [rp.ne'];ring
theorem p_bolt(L h a K:ℝ):p L h a K h=0:=by unfold p;ring
def pCartFactor(L h a K s:ℝ):ℝ:=
  a/(h^2*(h^2+s))+
    a*(c0 L h a K-1)*h^4/3*((h^2+s)^2+h^2*(h^2+s)+h^4)/(h^6*(h^2+s)^3)
theorem actual_p_polar{L h a K ρ:ℝ}(hp:0<h):
    p L h a K (sqrt (h^2+ρ^2))=ρ^2*pCartFactor L h a K (ρ^2):=by
  have r0:0<sqrt (h^2+ρ^2):=sqrt_pos.mpr (by positivity)
  have R:sqrt (h^2+ρ^2)^2=h^2+ρ^2:=sq_sqrt (by positivity)
  have R6:sqrt (h^2+ρ^2)^6=(h^2+ρ^2)^3:=by rw [show (6:ℕ)=2*3 by norm_num,pow_mul,R]
  unfold p pCartFactor
  rw [R6,R]
  field_simp [hp.ne',show h^2+ρ^2≠0 by positivity]
  ring
def diskPotential(L h a K x y U V:ℝ):ℂ:=
  Complex.I*((pCartFactor L h a K (x^2+y^2)/K*(-y*U+x*V):ℝ):ℂ)
theorem actual_disk_oneform{L h a K ρ:ℝ}(hp:0<h)(kp:0<K)(θ U V:ℝ):
    diskPotential L h a K (ρ*Real.cos θ) (ρ*Real.sin θ) (Real.cos θ*U-ρ*Real.sin θ*V) (Real.sin θ*U+ρ*Real.cos θ*V)=
      Complex.I*((p L h a K (sqrt (h^2+ρ^2))/K*V:ℝ):ℂ):=by
  have I:=Real.cos_sq_add_sin_sq θ
  have E:(ρ*Real.cos θ)^2+(ρ*Real.sin θ)^2=ρ^2:=by linear_combination ρ^2*I
  have F: -(ρ*Real.sin θ)*(Real.cos θ*U-ρ*Real.sin θ*V)+(ρ*Real.cos θ)*(Real.sin θ*U+ρ*Real.cos θ*V)=ρ^2*V:=by
    linear_combination ρ^2*V*I
  unfold diskPotential
  rw [E,F,actual_p_polar hp]
  push_cast;ring
theorem disk_potential_smooth{L h a K:ℝ}(hp:0<h)(kp:0<K)(U V:ℝ):
    ContDiffAt ℝ ⊤ (fun xy:ℝ×ℝ=>pCartFactor L h a K (xy.1^2+xy.2^2)/K*(-xy.2*U+xy.1*V)) (0,0):=by
  unfold pCartFactor
  fun_prop (disch:=first | exact hp.ne' | positivity)
theorem n_positive{L h a K r:ℝ}(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h≤r):0<n L h a K r:=by
  have R:0≤r^2-h^2:=by nlinarith [sq_nonneg (r-h),mul_nonneg hp.le (sub_nonneg.mpr hr)]
  exact n0_pos hp (c0_pos hp T kp) R
theorem N_positive{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):0<N L h a K r:=
  mul_pos (n_positive hp kp T hr.le) (sqrt_pos.mpr (f_ext_pos lp hp T hr))
def electricForm(L h a K r:ℝ)(i j:Ix):ℂ:=
  if i=.r ∧ j=.v then Complex.I*pd L h a K r else if i=.v ∧ j=.r then -Complex.I*pd L h a K r else 0
def inverseDiag(L h a K r:ℝ):Ix→ℝ
  | .v=>((N L h a K r)^2)⁻¹
  | .r=>f L h a r
  | .x _=>(r^2)⁻¹
def raised(L h a K r:ℝ)(i j:Ix):ℂ:=
  (inverseDiag L h a K r i:ℂ)*(inverseDiag L h a K r j:ℂ)*electricForm L h a K r i j
def volume(L h a K r:ℝ):ℝ:=n L h a K r*r^3
def flux(L h a K r:ℝ):ℂ:=volume L h a K r*raised L h a K r .r .v
theorem actual_electric_squared{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    (∑(i:Fin 2),if i=0 then electricForm L h a K r .r .v*raised L h a K r .r .v
      else electricForm L h a K r .v .r*raised L h a K r .v .r)=((-8*a^2/r^6:ℝ):ℂ):=by
  have F:=f_ext_pos lp hp T hr
  have N0:=n_positive hp kp T hr.le
  have rp:=hp.trans hr
  simp [Fin.sum_univ_two,electricForm,raised,inverseDiag,N,pd,mul_pow,sq_sqrt F.le]
  push_cast
  field_simp [ofReal_ne_zero.mpr F.ne',ofReal_ne_zero.mpr N0.ne',ofReal_ne_zero.mpr rp.ne']
  ring_nf
  rw [Complex.I_sq]
  ring
theorem actual_flux{L h a K r:ℝ}(lp:0<L)(hp:0<h)(kp:0<K)(T:0<d0 L h a)(hr:h<r):
    flux L h a K r=Complex.I*(2*a:ℂ):=by
  have F:=f_ext_pos lp hp T hr
  have NN:=n_positive hp kp T hr.le
  have rp:=hp.trans hr
  unfold flux volume
  simp [raised,inverseDiag,electricForm,N,pd,mul_pow,sq_sqrt F.le]
  push_cast
  field_simp [ofReal_ne_zero.mpr F.ne',ofReal_ne_zero.mpr NN.ne',ofReal_ne_zero.mpr rp.ne'] <;>ring
#print axioms actual_p_polar
#print axioms disk_potential_smooth
#print axioms actual_electric_squared
#print axioms actual_flux
end AdS5CFT4.Gauge.RNOffshell
