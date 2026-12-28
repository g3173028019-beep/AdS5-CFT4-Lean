import AdS5CFT4.Gauge.CartanChiralKinetic
import AdS5CFT4.Moduli.STUStateInverse
/-! Chiral response on an actual singly charged STU background:
only the second Cartan has finite electric charge. The first Cartan
response and third Cartan weak magnetic source are distinct flavors.
The radial coefficient and chemical potential are derived from the
checked original STU functions, including their horizon zero.
The other two charge parameters are literally zero, not equal-charge
RN with a guessed kinetic coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def singleQ (q:ℝ):Charge:=fun i=>if i=1 then q else 0
def singleM (H q:ℝ):ℝ:=H^2*(H^2+q)
theorem single_nonneg {q:ℝ} (qp:0≤q):∀i:Fin 3,0≤singleQ q i:=by intro i;unfold singleQ;split_ifs <;>simp_all
theorem single_horizon_mass {H q:ℝ} (hp:0<H):
    horizonM (singleQ q) H=singleM H q:=by
  unfold horizonM P B singleQ singleM
  norm_num
  field_simp [hp.ne'] <;>ring
theorem single_D (H q r:ℝ):D (singleQ q) (singleM H q) r=
    r^2*(r^2-H^2)*(r^2+H^2+q):=by unfold D P B singleQ singleM;norm_num;ring
theorem single_exterior {H q r:ℝ} (hp:0<H) (qp:0≤q) (hr:H<r):
    0<D (singleQ q) (singleM H q) r:=by
  have rp:=hp.trans hr
  have Dp:0<r^2-H^2:=sub_pos.mpr ((sq_lt_sq₀ hp.le rp.le).mpr hr)
  rw [single_D]
  positivity
def singleK (L H q r:ℝ):ℝ:=r*(r^2-H^2)*(r^2+H^2+q)/(L^3*(r^2+q))
theorem actual_singleK {L H q r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (hr:H<r):
    radialK (U (singleQ q) (singleM H q) L r) (V (singleQ q) (singleM H q) L r)
      (W (singleQ q) L r) (lX (singleQ q) 0 r)=singleK L H q r:=by
  rw [STU_radialK lp (hp.trans hr) (single_nonneg qp) (single_exterior hp qp hr),single_D]
  unfold singleK P B singleQ
  norm_num
  have h:0<r:=hp.trans hr
  have p:0<r^2+q:=by positivity
  field_simp [lp.ne',h.ne',p.ne'] <;>ring
def canonicalMu (L H q:ℝ):ℝ:=sqrt (singleM H q*q)/(L*(H^2+q))
def electricPot (L H q r:ℝ):ℝ:=canonicalMu L H q*(r^2-H^2)/(r^2+q)
theorem actual_electricPot {L H q r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (hr:0<r):
    A0 (singleQ q) (singleM H q) L H 1 r=electricPot L H q r:=by
  unfold A0 w B singleQ electricPot canonicalMu
  norm_num
  have h0:0<H^2+q:=by positivity
  have h1:0<r^2+q:=by positivity
  field_simp [lp.ne',h0.ne',h1.ne'] <;>ring
theorem canonicalMu_pos {L H q:ℝ} (lp:0<L) (hp:0<H) (qp:0<q):
    0<canonicalMu L H q:=by unfold canonicalMu singleM;positivity
theorem electric_horizon (L H q:ℝ):electricPot L H q H=0:=by unfold electricPot;rw [sub_self,mul_zero,zero_div]
theorem electric_uv (L H q:ℝ):
    Tendsto (electricPot L H q) atTop (𝓝 (canonicalMu L H q)):=by
  have A:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0))
  have B:=A.pow 2
  have D:=((tendsto_const_nhds (x:= (1:ℝ))).sub (B.const_mul (H^2))).div
      ((tendsto_const_nhds (x:=(1:ℝ))).add (B.const_mul q)) (by norm_num)
  have E:Tendsto (fun r:ℝ=>canonicalMu L H q*((1-H^2*(1/r)^2)/(1+q*(1/r)^2))) atTop (𝓝 (canonicalMu L H q)):=by
    simpa using D.const_mul (canonicalMu L H q)
  apply E.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  unfold electricPot
  have K:1+q*(1/r)^2=(r^2+q)/r^2:=by field_simp [rp.ne'] <;>ring
  have N:1-H^2*(1/r)^2=(r^2-H^2)/r^2:=by field_simp [rp.ne'] <;>ring
  rw [K,N,div_div_div_cancel_right₀ (pow_ne_zero 2 rp.ne')]
  ring
theorem singleK_horizon (L H q:ℝ):singleK L H q H=0:=by unfold singleK;rw [sub_self,mul_zero,zero_mul,zero_div]
theorem single_actual_temp {L H q:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q):
    Temp (singleQ q) L H=(2*H^2+q)/(2*Real.pi*L^2*sqrt (H^2+q)):=by
  have P0:0<H^2+q:=by positivity
  have E:P (singleQ q) H*c (singleQ q) H-horizonM (singleQ q) H=H^2*(2*H^2+q):=by
    rw [P_times_c hp (single_nonneg qp),single_horizon_mass hp]
    unfold B singleQ singleM
    norm_num;ring
  have S:entropy0 (singleQ q) H=H^2*sqrt (H^2+q):=by
    unfold entropy0 P B singleQ
    norm_num
    rw [show H^2*(H^2+q)*H^2=H^4*(H^2+q) by ring,sqrt_mul (by positivity :0≤H^4),
      show H^4=(H^2)^2 by ring,sqrt_sq (sq_nonneg H)]
  unfold Temp
  rw [E,S]
  field_simp [hp.ne',(sqrt_pos.mpr P0).ne',lp.ne',Real.pi_ne_zero] <;>ring
#print axioms actual_singleK
#print axioms actual_electricPot
#print axioms electric_uv
#print axioms single_actual_temp
end AdS5CFT4.Gauge.CartanChiral
