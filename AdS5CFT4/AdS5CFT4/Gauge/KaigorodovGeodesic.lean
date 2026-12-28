import AdS5CFT4.Gauge.KaigorodovEntropy
/-! True selected null geodesic reaching the Kaigorodov interior in
finite affine time. The coordinate wave metric is the independently
checked exact Einstein solution; no assertion about other null
geodesics or event horizon structure. z is a positive monotonically
increasing curve parameter and the affine clock is explicit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kaigorodov
open Real Filter Set
open scoped Topology BigOperators

def speed(L μ p:ℝ):ℝ:=sqrt μ*p/L^2
def K(L μ p z:ℝ):X:=![speed L μ p*z^4,p*z^2/L^2,μ*p*z^6/L^2,0,0]
def dK(L μ p z:ℝ):X:=![4*speed L μ p*z^3,2*p*z/L^2,6*μ*p*z^5/L^2,0,0]

theorem actual_k_jet(L μ p z:ℝ)(i:Fin 5):HasDerivAt (fun r=>K L μ p r i) (dK L μ p z i) z:=by
  fin_cases i
  · change HasDerivAt (fun r:ℝ=>speed L μ p*r^4) (4*speed L μ p*z^3) z
    convert ((hasDerivAt_id' z).pow 4).const_mul (speed L μ p) using 1
    ring
  · change HasDerivAt (fun r:ℝ=>p*r^2/L^2) (2*p*z/L^2) z
    convert (((hasDerivAt_id' z).pow 2).const_mul p).div_const (L^2) using 1
    ring
  · change HasDerivAt (fun r:ℝ=>μ*p*r^6/L^2) (6*μ*p*z^5/L^2) z
    convert (((hasDerivAt_id' z).pow 6).const_mul (μ*p)).div_const (L^2) using 1
    ring
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _

def nullNorm(L μ p z:ℝ):ℝ:=∑i:Fin 5,∑j:Fin 5,NullWave.metric L μ z i j*K L μ p z i*K L μ p z j
theorem actual_null {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(p:ℝ):nullNorm L μ p z=0:=by
  unfold nullNorm
  norm_num [K,speed,NullWave.metric,NullWave.eta,NullWave.delta,Fin.sum_univ_succ]
  have S:(sqrt μ)^2=μ:=sq_sqrt mp.le
  field_simp [lp.ne',zp.ne']
  ring_nf;rw [S];ring

/-- Affine acceleration k^z d_z k^i plus true connection equals zero,
so this is a geodesic once the independently constructed clock is used. -/
theorem actual_geodesic_equation {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(p:ℝ)(i:Fin 5):
    K L μ p z 0*deriv (fun r=>K L μ p r i) z+
      ∑a:Fin 5,∑b:Fin 5,NullWave.actualConnection L μ z i a b*K L μ p z a*K L μ p z b=0:=by
  rw [(actual_k_jet L μ p z i).deriv]
  simp_rw [NullWave.actual_connection lp zp]
  have S:(sqrt μ)^2=μ:=sq_sqrt mp.le
  fin_cases i <;>norm_num [K,dK,speed,NullWave.coeff,NullWave.eta,NullWave.delta,Fin.sum_univ_succ]
  all_goals try ring
  all_goals field_simp [lp.ne',zp.ne']
  all_goals try ring
  all_goals try ring_nf
  all_goals rw [S] <;>ring

/-- Explicit coordinate trajectory, with the physical affine clock
τ(z) obtained by integrating 1/k^z. The spatial transverse coordinates
are fixed and irrelevant offsets are chosen to vanish at reference z0. -/
def clock(L μ p z0 z:ℝ):ℝ:=
    L^2/(3*sqrt μ*p)*(1/z0^3-1/z^3)
def clockMax(L μ p z0:ℝ):ℝ:=L^2/(3*sqrt μ*p*z0^3)

def trace(μ z0 z:ℝ):X:=
  ![z,(1/z0-1/z)/sqrt μ,sqrt μ/3*(z^3-z0^3),0,0]

theorem actual_affine_clock {L μ p z:ℝ}(lp:0<L)(mp:0<μ)(pp:0<p)(zp:0<z)(z0:ℝ):
    HasDerivAt (clock L μ p z0) (1/(K L μ p z 0)) z:=by
  have H:=((hasDerivAt_const z (1:ℝ)).div ((hasDerivAt_id' z).pow 3) (pow_ne_zero _ zp.ne')).const_sub (1/z0^3)
  convert H.const_mul (L^2/(3*sqrt μ*p)) using 1
  · rfl
  · unfold K speed
    simp only [Matrix.cons_val_zero,Pi.pow_apply]
    field_simp [lp.ne',pp.ne',zp.ne',(sqrt_pos.mpr mp).ne'] <;>ring

theorem actual_coordinate_trace {L μ p z:ℝ}(lp:0<L)(mp:0<μ)(pp:0<p)(zp:0<z)(z0:ℝ)(i:Fin 5):
    HasDerivAt (fun z=>trace μ z0 z i) (K L μ p z i/K L μ p z 0) z:=by
  have S:0<sqrt μ:=sqrt_pos.mpr mp
  have SS:(sqrt μ)^2=μ:=sq_sqrt mp.le
  fin_cases i
  · change HasDerivAt (fun x:ℝ=>x) ((speed L μ p*z^4)/(speed L μ p*z^4)) z
    rw [div_self (mul_ne_zero (by unfold speed;positivity) (pow_ne_zero _ zp.ne'))]
    exact hasDerivAt_id' z
  · change HasDerivAt (fun x:ℝ=>(1/z0-1/x)/sqrt μ) ((p*z^2/L^2)/(speed L μ p*z^4)) z
    convert (((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id' z) zp.ne').const_sub (1/z0)).div_const (sqrt μ) using 1
    unfold speed;field_simp [lp.ne',pp.ne',zp.ne',S.ne'] <;>ring
  · change HasDerivAt (fun x:ℝ=>sqrt μ/3*(x^3-z0^3)) ((μ*p*z^6/L^2)/(speed L μ p*z^4)) z
    convert (((hasDerivAt_id' z).pow 3).sub_const (z0^3)).const_mul (sqrt μ/3) using 1
    unfold speed;field_simp [lp.ne',pp.ne',zp.ne',S.ne']
    ring_nf;rw [SS];ring
  · change HasDerivAt (fun _:ℝ=>0) (0/(speed L μ p*z^4)) z
    simpa using hasDerivAt_const z (0:ℝ)
  · change HasDerivAt (fun _:ℝ=>0) (0/(speed L μ p*z^4)) z
    simpa using hasDerivAt_const z (0:ℝ)

theorem clock_limit(L μ p z0:ℝ):Tendsto (clock L μ p z0) atTop (𝓝 (clockMax L μ p z0)):=by
  have X:Tendsto (fun z:ℝ=>z⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  have T:=(((X.pow 3).const_sub (1/z0^3)).const_mul (L^2/(3*sqrt μ*p)))
  change Tendsto (fun z=>L^2/(3*sqrt μ*p)*(1/z0^3-1/z^3)) atTop
    (𝓝 (L^2/(3*sqrt μ*p*z0^3)))
  convert T using 1
  · funext z;ring
  · norm_num;ring

theorem finite_positive_affine_time {L μ p z0:ℝ}(lp:0<L)(mp:0<μ)(pp:0<p)(zp:0<z0):
    clock L μ p z0 z0=0 ∧ 0<clockMax L μ p z0 ∧
      ∀z:ℝ,z0≤z→clock L μ p z0 z<clockMax L μ p z0:=by
  refine ⟨by simp [clock],by unfold clockMax;positivity,?_⟩
  intro z hz
  have hp:0<z:=lt_of_lt_of_le zp hz
  have H:clockMax L μ p z0-clock L μ p z0 z=L^2/(3*sqrt μ*p)* (1/z^3):=by
    unfold clockMax clock;ring
  have P:0<L^2/(3*sqrt μ*p)*(1/z^3):=by positivity
  linarith
#print axioms actual_null
#print axioms actual_geodesic_equation
#print axioms actual_coordinate_trace
#print axioms clock_limit
#print axioms finite_positive_affine_time
end AdS5CFT4.Gauge.Kaigorodov
