import AdS5CFT4.Gauge.CAChargedLegendrePatch
import AdS5CFT4.Moduli.D3ChargedThermo

/-! Independent thermal and neutral-limit check of the genuine charged
late action coefficient. Root identity removes the seemingly
singular 1/r_-²; near extremality the Dirichlet rate divided by the
boundary-time geometric temperature tends to 2 times horizon entropy.
The electric Legendre choice multiplies it by (1−γ).
No exchange of the exact-extremal and late-time limits is claimed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CACharged
open Real Filter Set
open AdS5CFT4.Moduli.Charge (Tcharged horizonM energyR jetF)
open AdS5CFT4.Moduli.Black (horizonEntropy horizon_entropy_exact)
open scoped Topology

def lateCoeff (L G u v:ℝ):ℝ:=3*(v^4-u^4)/(8*π*G*L^5)
def ratio (L G u v:ℝ):ℝ:=3*v^3/(4*G*L^3)*(u^2+v^2)/(u^2+2*v^2)

theorem physical_late_coeff {L G u v a:ℝ}(hL:0<L)(hG:0<G)(hu:0<u)(huv:u<v)
    (ha:a^2=chargeSq L u v):
    Q L G a*potentialDiff a u v=lateCoeff L G u v:=by
  have hv:0<v:=hu.trans huv
  unfold Q potentialDiff lateCoeff
  field_simp [hL.ne',hG.ne',hu.ne',hv.ne',Real.pi_ne_zero]
  rw [ha]
  unfold chargeSq
  field_simp [hL.ne']
  ring

theorem true_temperature {L u v a:ℝ}(hL:0<L)(hu:0<u)(huv:u<v)(ha:a^2=chargeSq L u v):
    Tcharged L v a=(v^2-u^2)*(u^2+2*v^2)/(2*π*L^2*v^3):=by
  unfold Tcharged
  rw [ha]
  unfold chargeSq
  field_simp [hL.ne',(hu.trans huv).ne',Real.pi_ne_zero]
  ring

theorem true_rate_temperature_ratio {L G u v a:ℝ}(hL:0<L)(hG:0<G)(hu:0<u)(huv:u<v)
    (ha:a^2=chargeSq L u v):
    Q L G a*potentialDiff a u v/Tcharged L v a=ratio L G u v:=by
  rw [physical_late_coeff hL hG hu huv ha,true_temperature hL hu huv ha]
  have hv:0<v:=hu.trans huv
  have P:v^2-u^2≠0:=(sub_pos.2 (sq_lt_sq' (by linarith) huv)).ne'
  have J:u^2+2*v^2≠0:=by positivity
  unfold lateCoeff ratio
  field_simp [hL.ne',hG.ne',hv.ne',Real.pi_ne_zero,P,J]
  ring

theorem neutral_limit {L G v:ℝ}(hL:0<L)(hG:0<G)(hv:0<v):
    Tendsto (fun u=>lateCoeff L G u v) (𝓝[>] 0) (𝓝 (2*energyR L G v 0)):=by
  have C:ContinuousAt (fun u=>lateCoeff L G u v) 0:=by unfold lateCoeff;fun_prop
  have E:lateCoeff L G 0 v=2*energyR L G v 0:=by
    unfold lateCoeff energyR horizonM
    simp
    field_simp [hL.ne',hG.ne',Real.pi_ne_zero]
    ring
  rw [←E]
  exact C.tendsto.mono_left nhdsWithin_le_nhds

theorem near_extremal_ratio {L G v:ℝ}(hL:0<L)(hG:0<G)(hv:0<v):
    Tendsto (fun u=>ratio L G u v) (𝓝[<] v) (𝓝 (2*horizonEntropy L v G)):=by
  have C:ContinuousAt (fun u=>ratio L G u v) v:=by
    unfold ratio
    have C1:ContinuousAt (fun u:ℝ=>3*v^3/(4*G*L^3)*(u^2+v^2)) v:=by fun_prop
    have C2:ContinuousAt (fun u:ℝ=>u^2+2*v^2) v:=by fun_prop
    exact C1.div C2 (by change v^2+2*v^2≠0;positivity)
  have E:ratio L G v v=2*horizonEntropy L v G:=by
    rw [horizon_entropy_exact hL hv]
    unfold ratio
    field_simp [hL.ne',hG.ne',hv.ne',show v^2+2*v^2≠0 by positivity]
    ring
  rw [←E]
  exact C.tendsto.mono_left nhdsWithin_le_nhds

#print axioms physical_late_coeff
#print axioms true_rate_temperature_ratio
#print axioms neutral_limit
#print axioms near_extremal_ratio
end AdS5CFT4.Gauge.CACharged
