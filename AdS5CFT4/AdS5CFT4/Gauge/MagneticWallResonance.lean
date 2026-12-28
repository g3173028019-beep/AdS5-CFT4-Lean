import AdS5CFT4.Gauge.MagneticWallRates
/-! # Nonlinear resonant normal form of the UV wall equations
The UV Jacobian has a repeated −4 exponent. We retain the actual nonlinear
remainder, not a formal linear-solution substitution. m is strictly
positive along the shooting solution, so the transformed variable is legal. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter
open scoped Topology
def S (m v:ℝ):=sqrt (rad m v)
def den (v:ℝ):=2+v^2+v*S 0 v
def gain (v:ℝ):=4*(1+v)*(2+v^2)/(den v)
def H (v:ℝ):=4*(1+v)*(2+3*v^2/(3+S 0 v))/(den v)
def K (m v:ℝ):= -1/3+v/(2*(S 0 v+S m v))
private theorem facts {m v:ℝ} (hm:0≤m) (mx:m≤12) (hv:0≤v) (vx:v≤1):
    1≤S m v ∧ S m v≤3 ∧ 2≤den v ∧ 1≤S 0 v ∧ S 0 v≤3:=by
  have z (m:ℝ) (q:0≤m) (x:m≤12):1≤S m v ∧ S m v≤3:=by
    have a:0≤S m v:=sqrt_nonneg _;have b:(S m v)^2=6+3*v^2-m/4:=sq_sqrt (rad_pos (v:=v) x).le
    constructor <;>nlinarith [sq_nonneg v,mul_nonneg hv (sub_nonneg.mpr vx)]
  exact ⟨(z m hm mx).1,(z m hm mx).2,by unfold den;nlinarith [mul_nonneg hv (show 0≤S 0 v from sqrt_nonneg _),sq_nonneg v],z 0 le_rfl (by norm_num)⟩
theorem neutral_force {v:ℝ} (a:0≤v) (b:v≤1):vEq (U 0 v) v 0=gain v*(1-v):=by
  have p:=facts (m:=0) le_rfl (by norm_num) a b
  have sq:(S 0 v)^2=6+3*v^2:=by unfold S;rw [sq_sqrt (rad_pos (v:=v) (by norm_num:(0:ℝ)≤12)).le];unfold rad;ring
  change 4-0/3-2*(-2*v+S 0 v+v)*v=_;unfold gain
  field_simp [show den v≠0 by linarith [p.2.2.1]];unfold den;ring_nf;rw [sq];ring
theorem exact_gain {v:ℝ} (a:0≤v) (b:v≤1):gain v-4*v=(1-v)*H v:=by
  have p:=facts (m:=0) le_rfl (by norm_num) a b
  have sq:(S 0 v)^2=6+3*v^2:=by unfold S;rw [sq_sqrt (rad_pos (v:=v) (by norm_num:(0:ℝ)≤12)).le];unfold rad;ring
  unfold gain H;field_simp [show den v≠0 by linarith [p.2.2.1],show 3+S 0 v≠0 by linarith [p.2.2.2.1]];unfold den
  ring_nf;rw [sq];ring
theorem magnetic_force {m v:ℝ} (hm:0≤m) (mx:m≤12) (hv:0≤v) (vx:v≤1):
    vEq (U m v) v m=gain v*(1-v)+m*K m v:=by
  have p:=facts hm mx hv vx
  have s:(S 0 v+S m v)*(S 0 v-S m v)=m/4:=by
    have a:=sq_sqrt (rad_pos (v:=v) mx).le;have b:=sq_sqrt (rad_pos (v:=v) (by norm_num:(0:ℝ)≤12)).le
    unfold S;unfold rad at *;nlinarith
  rw [←neutral_force hv vx];unfold K vEq U;change 4-m/3-2*(-2*v+S m v+v)*v=4-0/3-2*(-2*v+S 0 v+v)*v+m*(-1/3+v/(2*(S 0 v+S m v)))
  field_simp [show S 0 v+S m v≠0 by linarith [p.1,p.2.2.2.1]]
  linear_combination (norm:=ring_nf) 12*v*s
theorem errors {m v:ℝ} (hm:0≤m) (mx:m≤12) (hv:0≤v) (vx:v≤1):
    0≤H v ∧ H v≤12 ∧ |K m v+1/4|≤11*(1-v+m) ∧
    |S m v-3*v|≤5*(1-v)+m/12:=by
  have p:=facts hm mx hv vx
  have d:0<den v:=by linarith [p.2.2.1]
  have r:0<3+S 0 v:=by linarith [p.2.2.2.1]
  have D:0<2*(S 0 v+S m v):=by linarith [p.1,p.2.2.2.1]
  have s (n:ℝ) (n0:0≤n) (n1:n≤12):3-S n v≤2*(1-v)+n/12:=by
    have q:=facts n0 n1 hv vx;have sq:(S n v)^2=6+3*v^2-n/4:=sq_sqrt (rad_pos (v:=v) n1).le
    nlinarith [mul_nonneg (show 0≤S n v by linarith [q.1]) (sub_nonneg.mpr q.2.1),sq_nonneg (1-v)]
  have h3:3*v^2/(3+S 0 v)≤1:=by apply (div_le_iff₀ r).2;nlinarith [mul_nonneg hv (sub_nonneg.mpr vx),p.2.2.2.1]
  constructor
  · unfold H;positivity
  constructor
  · unfold H;apply (div_le_iff₀ d).2;nlinarith [mul_nonneg (show 0≤1+v by linarith) (sub_nonneg.mpr h3),p.2.2.1]
  constructor
  · have eq:K m v+1/4=(6*v-(S 0 v+S m v))/(12*(S 0 v+S m v)):=by unfold K;field_simp [D.ne',show S 0 v+S m v≠0 by linarith];ring
    rw [eq,abs_div,abs_of_pos (show 0<12*(S 0 v+S m v) by linarith),div_le_iff₀ (by linarith),abs_le]
    have big:=mul_nonneg (show 0≤1-v+m by linarith) (show 0≤12*(S 0 v+S m v)-1 by linarith [p.1,p.2.2.2.1])
    have s0:=s 0 le_rfl (by norm_num);have sm:=s m hm mx
    constructor <;>nlinarith [p.2.1,p.2.2.2.2]
  · rw [abs_le];constructor <;>linarith [s m hm mx,p.2.1]
def zeta (t:ℝ):=(V0 t-1)/M0 t
theorem resonance (t:ℝ):HasDerivAt zeta (H (V0 t)*((1-V0 t)^2/M0 t)+K (M0 t) (V0 t)) t:=by
  have d:=data.2.2 t;have f:=magnetic_force (m:=M0 t) (v:=V0 t) d.1.1.1 d.1.2.1 d.1.1.2 d.1.2.2
  change vEq (A0 t) (V0 t) (M0 t)=_ at f
  have a:=exact_gain (v:=V0 t) d.1.1.2 d.1.2.2
  apply (((everywhere t).2.sub_const 1).div (everywhere t).1 (magnetic_positive t).ne').congr_deriv
  change (vEq (A0 t) (V0 t) (M0 t)*M0 t-(V0 t-1)*(-4*M0 t*V0 t))/(M0 t)^2=_
  rw [f,show gain (V0 t)=4*V0 t+(1-V0 t)*H (V0 t) by linarith [a]];field_simp [(magnetic_positive t).ne'];ring
#print axioms magnetic_force
#print axioms errors
#print axioms resonance
end AdS5CFT4.Gauge.MagneticWall.Flow
