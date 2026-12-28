import AdS5CFT4.Gauge.CAPlanarGeometry
/-! Original spacelike interior regulator GHY density, not a
thermodynamic inference; actual invariant normal and divergence.
Orientation n^r=−√(−f), spacelike boundary sign ε_n=−1. -/
noncomputable section
namespace AdS5CFT4.Gauge.CAPlanar
open Real Matrix Filter
open AdS5CFT4.Moduli.Black
open scoped Topology BigOperators

def hMetric (L r f:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal ![-f,r^2/L^2,r^2/L^2,r^2/L^2]
def normalR (L H r:ℝ):ℝ:= -sqrt (-F L H r)
def normalVolume (L H r:ℝ):ℝ:=vol5 L r*normalR L H r
def traceK (L H r:ℝ):ℝ:= FD L H r/(2*sqrt (-F L H r))-3*sqrt (-F L H r)/r

theorem actual_surface_induced (L r f:ℝ):
    hMetric L r f = (staticMetric L r f).submatrix (fun i:Fin 4=>![0,2,3,4] i) (fun i:Fin 4=>![0,2,3,4] i):=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hMetric,staticMetric,diag,Matrix.diagonal_apply]

theorem actual_surface_volume {L r f:ℝ}(Lp:0<L)(rp:0<r)(fn:f<0):
    sqrt (hMetric L r f).det=vol5 L r*sqrt (-f):=by
  rw [hMetric,det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [show -(f*(r^2/L^2*(r^2/L^2*(r^2/L^2))))=(r^3/L^3)^2*(-f) by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  rfl

theorem actual_normal_unit {L H r:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H):
    staticMetric L r (F L H r) 1 1*normalR L H r^2= -1:=by
  norm_num [staticMetric,diag,normalR,Matrix.diagonal_apply]
  rw [sq_sqrt (neg_nonneg.mpr (f_inside Lp rp rh).le)]
  field_simp [(f_inside Lp rp rh).ne]

theorem actual_normal_volume_jet {L H r:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H):
    HasDerivAt (normalVolume L H) (vol5 L r*traceK L H r) r:=by
  have fN:=f_inside Lp rp rh
  have B:=((lapse_derivative L H rp).neg.sqrt (neg_ne_zero.mpr fN.ne)).neg
  have A:=((hasDerivAt_id' r).fun_pow 3).div_const (L^3)
  apply (A.mul B).congr_deriv
  simp only [vol5,traceK,normalR,F,FD,Pi.neg_apply]
  field_simp [Lp.ne',rp.ne',sqrt_ne_zero'.2 (neg_pos.mpr fN)]
  ring

def surfaceRate (L H G r:ℝ):ℝ:= -sqrt (hMetric L r (F L H r)).det*traceK L H r/(8*π*G)

theorem exact_surface_rate {L H G r:ℝ}(Lp:0<L)(rp:0<r)(rh:r<H)(Gp:0<G):
    surfaceRate L H G r=(H^4-2*r^4)/(4*π*G*L^5):=by
  rw [surfaceRate,actual_surface_volume Lp rp (f_inside Lp rp rh)]
  have N:0<sqrt (-F L H r):=sqrt_pos_of_pos (neg_pos.mpr (f_inside Lp rp rh))
  unfold traceK vol5
  field_simp [Lp.ne',rp.ne',Gp.ne',pi_ne_zero,N.ne']
  rw [sq_sqrt (neg_nonneg.mpr (f_inside Lp rp rh).le)]
  simp only [F,FD,lapse,lapseD]
  field_simp [Lp.ne',rp.ne']
  ring

theorem singularity_rate {L H G:ℝ}(Lp:0<L)(Hp:0<H)(Gp:0<G):
    Tendsto (surfaceRate L H G) (𝓝[>] 0) (𝓝 (H^4/(4*π*G*L^5))):=by
  have E:surfaceRate L H G=ᶠ[𝓝[>] 0](fun r:ℝ=>(H^4-2*r^4)/(4*π*G*L^5)):=by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds Hp)] with r rp hr
    exact exact_surface_rate Lp rp hr Gp
  apply Tendsto.congr' E.symm
  have C:Continuous (fun r:ℝ=>(H^4-2*r^4)/(4*π*G*L^5)):=
    ((continuous_const (y:=H^4)).sub ((continuous_id.pow 4).const_mul 2)).div_const _
  have T:Tendsto (fun r:ℝ=>(H^4-2*r^4)/(4*π*G*L^5)) (𝓝[>] 0)
    (𝓝 ((H^4-2*(0:ℝ)^4)/(4*π*G*L^5))):=C.continuousAt.continuousWithinAt
  simpa only [zero_pow (by decide:4≠0),mul_zero,sub_zero] using T

#print axioms actual_surface_induced
#print axioms actual_normal_unit
#print axioms actual_normal_volume_jet
#print axioms singularity_rate
end AdS5CFT4.Gauge.CAPlanar
