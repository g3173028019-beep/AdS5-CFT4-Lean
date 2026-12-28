import AdS5CFT4.Gauge.NCD3Volume
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! True normalized Einstein t,u block of the noncommutative black
D3. The unchanged physical Euclidean inverse period follows from
Killing nonaffinity at the actual regular EF horizon. Hawking
T=κ/(2π) and Bekenstein--Hawking area are external classical inputs.
The fixed deformation and fixed open coupling are held in the first law. -/
noncomputable section
namespace AdS5CFT4.Gauge.NCD3
open Real Matrix Filter Set
open scoped BigOperators Topology
def F(K β H u:ℝ):ℝ:=einsteinWarp β u*K*(u^2-H^4/u^2)
def cross(K β u:ℝ):ℝ:=einsteinWarp β u*K
def ef2(F C:ℝ):M2:=!![-F,C;C,0]
def ef2Inv(F C:ℝ):M2:=!![0,1/C;1/C,F/C^2]
theorem actual_ef2Inv {c:ℝ}(cn:c≠0)(f:ℝ):ef2 f c*ef2Inv f c=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [ef2,ef2Inv,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
    field_simp [cn] <;>ring
theorem actual_static_pullback {K H u:ℝ}(kp:0<K)(hp:0≤H)(up:H<u)(β dt du:ℝ):
    einsteinDiag K β H u 0*(dt+du/(u^2*black H u))^2+
      2*cross K β u*(dt+du/(u^2*black H u))*du=
    einsteinDiag K β H u 0*dt^2+einsteinDiag K β H u 4*du^2:=by
  have U:=hp.trans_lt up
  have f:=black_pos hp up
  norm_num [einsteinDiag,stringDiag,cross]
  field_simp [U.ne',f.ne'] <;>ring
theorem lapse_horizon {K H:ℝ}(hp:0<H)(β:ℝ):F K β H H=0:=by
  unfold F
  rw [show H^2-H^4/H^2=0 by field_simp [hp.ne'] <;>ring,mul_zero]
theorem warp_diff(β u:ℝ):DifferentiableAt ℝ (einsteinWarp β) u:=by
  unfold einsteinWarp
  have A:DifferentiableAt ℝ (fun x:ℝ=>1+β^2*x^4) u:=by fun_prop
  have P:0<1+β^2*u^4:=by positivity
  exact (A.sqrt P.ne').sqrt (sqrt_pos.mpr P).ne'
theorem lapse_jet {K H:ℝ}(hp:0<H)(β:ℝ):
    HasDerivAt (F K β H) (4*H*cross K β H) H:=by
  have J:HasDerivAt (fun u:ℝ=>u^2-H^4/u^2) (4*H) H:=by
    apply ((hasDerivAt_pow 2 H).sub ((hasDerivAt_const H (H^4)).div (hasDerivAt_pow 2 H) (by positivity))).congr_deriv
    norm_num
    field_simp [hp.ne'] <;>ring
  apply (((warp_diff β H).hasDerivAt.mul_const K).fun_mul J).congr_deriv
  rw [show H^2-H^4/H^2=0 by field_simp [hp.ne'] <;>ring]
  unfold cross
  ring
def connectionVV(f c:ℝ→ℝ)(u:ℝ)(i:Fin 2):ℝ:=
  ∑j:Fin 2,ef2Inv (f u) (c u) i j/2*
    (-(if j=1 then deriv (fun r=>ef2 (f r) (c r) 0 0) u else 0))
theorem original_nonaffinity {K H:ℝ}(kp:0<K)(hp:0<H)(β:ℝ)(i:Fin 2):
    connectionVV (F K β H) (cross K β) H i=(if i=0 then 2*H else 0):=by
  have J:HasDerivAt (fun u=>ef2 (F K β H u) (cross K β u) 0 0) (-(4*H*cross K β H)) H:=by
    convert (lapse_jet hp (K:=K) β).neg using 1
    funext u; simp [ef2]
  have Cpos:0<cross K β H:=by unfold cross;positivity [warp_pos β H]
  unfold connectionVV
  rw [J.deriv,lapse_horizon hp]
  fin_cases i <;>norm_num [ef2Inv,Fin.sum_univ_two] <;>field_simp [Cpos.ne'] <;>ring
def temperature(H:ℝ):ℝ:=H/π
theorem temperature_exact {K H:ℝ}(kp:0<K)(hp:0<H)(β:ℝ):
    connectionVV (F K β H) (cross K β) H 0/(2*π)=temperature H:=by
  rw [original_nonaffinity kp hp];norm_num [temperature];ring
def entropy(K β H G:ℝ):ℝ:=π^3*horizonArea K β H/(4*G)
def Eexcess(K H G:ℝ):ℝ:=3*π^2*K^4*H^4/(16*G)
def Fexcess(K H G:ℝ):ℝ:= -π^2*K^4*H^4/(16*G)
/- Units: E = ∫ T dS, with zero-temperature subtraction E(0)=0.
The coefficient contains π² because T=H/π rather than H/(πL²). -/
theorem physical_first_law {K H G:ℝ}(kp:0<K)(hp:0<H)(gp:0<G)(β:ℝ):
    deriv (Eexcess K · G) H =
      temperature H*deriv (entropy K β · G) H :=by
  have eq:∀ᶠ r in 𝓝 H,entropy K β r G=π^3*K^4*r^3/(4*G):=by
    filter_upwards [(isOpen_Ioi.mem_nhds (show H∈Ioi (0:ℝ) from hp))] with r hr
    unfold entropy;rw [actual_horizon_area kp (show 0<r from hr)];ring
  have S:=(((hasDerivAt_pow 3 H).const_mul (π^3*K^4)).div_const (4*G)).congr_of_eventuallyEq eq
  have EE:=(((hasDerivAt_pow 4 H).const_mul (3*π^2*K^4)).div_const (16*G))
  rw [S.deriv]
  rw [show deriv (Eexcess K · G) H=(3*π^2*K^4)*(4*H^3)/(16*G) by
      exact EE.deriv]
  unfold temperature
  norm_num
  field_simp [gp.ne',pi_ne_zero] <;>ring
theorem free_energy_exact {K H G:ℝ}(kp:0<K)(hp:0<H)(gp:0<G)(β:ℝ):
    Eexcess K H G-temperature H*entropy K β H G=Fexcess K H G:=by
  unfold Eexcess temperature entropy Fexcess
  rw [actual_horizon_area kp hp]
  field_simp [gp.ne',pi_ne_zero] <;>ring
#print axioms actual_static_pullback
#print axioms original_nonaffinity
#print axioms physical_first_law
#print axioms free_energy_exact
end AdS5CFT4.Gauge.NCD3
