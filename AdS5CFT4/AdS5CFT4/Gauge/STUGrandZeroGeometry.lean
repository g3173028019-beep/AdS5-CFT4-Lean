import AdS5CFT4.Gauge.STUGrandZeroThermo
import AdS5CFT4.Moduli.STUHorizon
/-! Bind the fixed mass three-charge parameter curve to the
original physical STU metric, Hawking temperature, horizon
electric gauge, and all conserved charges, with no fitted
thermodynamic source. L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
local notation "sB" => AdS5CFT4.Moduli.STU.B
local notation "sP" => AdS5CFT4.Moduli.STU.P
local notation "sD" => AdS5CFT4.Moduli.STU.D
def Q(K:ℝ)(x:Charge):Charge:=fun i=>h K x^2*x i^2
def M(K:ℝ):ℝ:=K^4
def r(K R:ℝ)(x:Charge):ℝ:=h K x+R
theorem Q_nn(K:ℝ)(x:Charge)(i:Fin 3):0≤Q K x i:=by unfold Q;positivity
theorem physical_mass(K:ℝ)(x:Charge):h K x^4*prod x=M K:=by
  unfold h M
  rw [mul_pow,←Real.exp_nat_mul]
  norm_num
  rw [show 4*(-log (prod x)/4)= -log (prod x) by ring,Real.exp_neg,Real.exp_log (prod_pos x)]
  field_simp [(prod_pos x).ne']
theorem physical_scale {K:ℝ}(hK:0<K)(x:Charge):h K x*scale K x=K^2:=by
  unfold h scale
  calc K*exp (-log (prod x)/4)*(K*exp (log (prod x)/4))=
      K^2*exp (-log (prod x)/4+log (prod x)/4):=by rw [exp_add];ring
    _=_:=by rw [show -log (prod x)/4+log (prod x)/4=0 by ring,exp_zero,mul_one]
theorem scale_alt(K:ℝ)(x:Charge):h K x*sqrt (prod x)=scale K x:=by
  have H:sqrt (prod x)=exp (log (prod x)/2):=by
    apply (sqrt_eq_iff_eq_sq (prod_pos x).le (exp_pos _).le).mpr
    rw [←exp_nat_mul]
    norm_num
    rw [show 2*(log (prod x)/2)=log (prod x) by ring,exp_log (prod_pos x)]
  unfold h scale;rw [H,mul_assoc,←exp_add];congr 2;ring
theorem horizon_B(K:ℝ)(x:Charge)(i:Fin 3):sB (Q K x) (h K x) i=h K x^2*den x i:=by
  unfold AdS5CFT4.Moduli.STU.B Q den;ring
theorem horizon_P(K:ℝ)(x:Charge):sP (Q K x) (h K x)=h K x^6*prod x:=by
  unfold AdS5CFT4.Moduli.STU.P
  rw [horizon_B,horizon_B,horizon_B]
  unfold prod;ring
theorem horizon_M {K:ℝ}(hK:0<K)(x:Charge):
    AdS5CFT4.Moduli.STU.horizonM (Q K x) (h K x)=M K:=by
  unfold AdS5CFT4.Moduli.STU.horizonM
  rw [horizon_P,←physical_mass K x]
  field_simp [(h_pos hK x).ne'] <;>ring
theorem horizon_entropy {K:ℝ}(hK:0<K)(x:Charge):
    AdS5CFT4.Moduli.STU.entropy0 (Q K x) (h K x)=h K x^3*sqrt (prod x):=by
  unfold AdS5CFT4.Moduli.STU.entropy0
  rw [horizon_P]
  have H:=h_pos hK x
  have E:(h K x^3*sqrt (prod x))^2=h K x^6*prod x:=by
    rw [mul_pow,sq_sqrt (prod_pos x).le];ring
  exact (sqrt_eq_iff_eq_sq (by positivity [prod_pos x]) (by positivity)).mpr E.symm
theorem raw_charge {K:ℝ}(hK:0<K){x:Charge}(hx:∀i,0≤x i)(i:Fin 3):
    sqrt (M K*Q K x i)=K^2*h K x*x i:=by
  have H:=h_pos hK x
  have M0:0≤M K:=by unfold M;positivity
  apply (sqrt_eq_iff_eq_sq (mul_nonneg M0 (Q_nn K x i)) (mul_nonneg (mul_nonneg (sq_nonneg K) H.le) (hx i))).mpr
  unfold M Q;ring
theorem actual_mu {K:ℝ}(hK:0<K){x:Charge}(hx:∀i,0≤x i)(i:Fin 3):
    AdS5CFT4.Moduli.STU.chem (Q K x) 1 (h K x) i=mu K x i:=by
  unfold AdS5CFT4.Moduli.STU.chem AdS5CFT4.Moduli.STU.j0 mu
  rw [horizon_M hK,raw_charge hK hx,horizon_B,one_mul,←physical_scale hK x]
  field_simp [(h_pos hK x).ne',(den_pos x i).ne'] <;>ring
theorem actual_charge {K:ℝ}(hK:0<K){x:Charge}(hx:∀i,0≤x i)(i:Fin 3):
    AdS5CFT4.Moduli.STU.stateCharge (Q K x) 1 (h K x) i=charge K x i:=by
  unfold AdS5CFT4.Moduli.STU.stateCharge AdS5CFT4.Moduli.STU.j0 charge
  rw [horizon_M hK,raw_charge hK hx,div_one];ring
theorem actual_scaled_numerator {K:ℝ}(hK:0<K)(x:Charge):
    sP (Q K x) (h K x)*AdS5CFT4.Moduli.STU.c (Q K x) (h K x)-M K
      =h K x^4*prod x*D x:=by
  unfold AdS5CFT4.Moduli.STU.c AdS5CFT4.Moduli.STU.w
  rw [horizon_P,horizon_B,horizon_B,horizon_B,←physical_mass K x]
  unfold D den prod
  field_simp [(h_pos hK x).ne',show 1+x 0^2≠0 by positivity,
    show 1+x 1^2≠0 by positivity,show 1+x 2^2≠0 by positivity]
  ring
theorem actual_T {K:ℝ}(hK:0<K)(x:Charge):
    2*Real.pi*AdS5CFT4.Moduli.STU.Temp (Q K x) 1 (h K x)=twoPiT K x:=by
  unfold AdS5CFT4.Moduli.STU.Temp twoPiT
  rw [horizon_M hK,actual_scaled_numerator hK,horizon_entropy hK,←scale_alt K x]
  have H:=h_pos hK x
  have S:=sqrt_pos.mpr (prod_pos x)
  field_simp [H.ne',S.ne',Real.pi_ne_zero]
  rw [sq_sqrt (prod_pos x).le];ring
theorem actual_temperature_pos{K:ℝ}(hK:0<K)(x:Charge)(T:0<D x):
    0<AdS5CFT4.Moduli.STU.Temp (Q K x) 1 (h K x):=by
  have E:=actual_T hK x
  have B:0<twoPiT K x:=mul_pos (scale_pos hK x) T
  exact (mul_pos_iff_of_pos_left (by positivity:0<2*Real.pi)).mp (E ▸ B)
theorem actual_horizon_zero {K:ℝ}(hK:0<K)(x:Charge):sD (Q K x) (M K) (h K x)=0:=by
  rw [←horizon_M hK]
  exact AdS5CFT4.Moduli.STU.horizon_zero (h_pos hK x)
theorem actual_exterior_pos {K R:ℝ}(hK:0<K)(hR:0<R){x:Charge}(T:0<D x):
    0<r K R x∧0<sD (Q K x) (M K) (r K R x):=by
  let H:=h K x
  let y:ℝ:=(r K R x)^2
  have hp:0<H:=h_pos hK x
  have rp:0<r K R x:=by unfold r;linarith [h_pos hK x]
  have Y:H^2<y:=by dsimp [y,H,r];nlinarith only [hp,hR,mul_pos hp hR,sq_pos_of_pos hR]
  have B0:0<2+x 0^2+x 1^2+x 2^2-x 0^2*x 1^2*x 2^2:=by
    have E:prod x*D x=2+x 0^2+x 1^2+x 2^2-x 0^2*x 1^2*x 2^2:=by
      unfold prod D den
      field_simp [show 1+x 0^2≠0 by positivity,show 1+x 1^2≠0 by positivity,show 1+x 2^2≠0 by positivity]
      ring
    rw [←E];exact mul_pos (prod_pos x) T
  have L:0<y^2+H^2*(1+x 0^2+x 1^2+x 2^2)*y-H^4*(x 0^2*x 1^2*x 2^2):=by
    have C:0≤H^2*(1+x 0^2+x 1^2+x 2^2)*(y-H^2):=by positivity [sub_pos.mpr Y]
    have E:0≤y^2-H^4:=by nlinarith only [Y,mul_nonneg (sub_nonneg.mpr Y.le) (add_nonneg (sq_nonneg H) (by dsimp [y];positivity:0≤y))]
    have S:=mul_pos (pow_pos hp 4) B0
    linarith
  refine ⟨rp,?_⟩
  have E:sD (Q K x) (M K) (r K R x)=
      (y-H^2)*(y^2+H^2*(1+x 0^2+x 1^2+x 2^2)*y-H^4*(x 0^2*x 1^2*x 2^2)):=by
    unfold AdS5CFT4.Moduli.STU.D AdS5CFT4.Moduli.STU.P AdS5CFT4.Moduli.STU.B Q
    rw [←physical_mass K x]
    unfold prod den
    dsimp [H,y];ring
  rw [E];exact mul_pos (sub_pos.mpr Y) L
#print axioms actual_mu
#print axioms actual_charge
#print axioms actual_T
#print axioms actual_exterior_pos
end AdS5CFT4.Gauge.STUGrandZero
