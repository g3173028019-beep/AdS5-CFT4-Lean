import AdS5CFT4.Moduli.ThermalBaryonVertex
/-! Actual boundary radial momentum of the NG string with general
parametrization; no force angle supplied as a new normalization.
Symmetric outward strings with canceled horizontal momenta share a
local radial slope. Horizon strings are straight inward. Only the
local junction force law is asserted, not a global embedding. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalBaryon
open Real ThermalSchwinger
def F1density(P:Params)(r v w:ℝ):ℝ:=P.T*speed P r v w

theorem radial_momentum(P:Params){r v w:ℝ}(hr:P.H<r)(wp:0<w):
    HasDerivAt (fun q=>F1density P r v q) (P.T*w/speed P r v w) w:=by
  have E:(fun q:ℝ=>F1density P r v q)=fun q=>P.T*sqrt (opt P r^2*v^2+q^2):=by
    funext q;rw [F1density,actual_speed P hr]
  rw [E]
  have D:HasDerivAt (fun q:ℝ=>opt P r^2*v^2+q^2) (2*w) w:=by
    simpa using ((hasDerivAt_id' w).pow 2).const_add (opt P r^2*v^2)
  have A:0<opt P r^2*v^2+w^2:=by positivity
  have S:=sqrt_pos.mpr A
  apply ((D.sqrt A.ne').const_mul P.T).congr_deriv
  rw [actual_speed P hr]
  field_simp [S.ne'] <;>ring

def cosAngle(P:Params)(r v:ℝ):ℝ:=1/speed P r v 1

theorem angle_bounds(P:Params){r:ℝ}(hr:P.H<r)(v:ℝ):
    0<cosAngle P r v ∧ cosAngle P r v≤1:=by
  unfold cosAngle
  rw [actual_speed P hr]
  have A:0<opt P r^2*v^2+1^2:=by positivity
  have S:sqrt (opt P r^2*v^2+1^2)≥1:=by
    have E: (1:ℝ)^2≤opt P r^2*v^2+1^2:=by linarith [mul_nonneg (sq_nonneg (opt P r)) (sq_nonneg v)]
    exact (le_sqrt (by norm_num) A.le).mpr E
  exact ⟨one_div_pos.mpr (sqrt_pos.mpr A), (div_le_iff₀ (sqrt_pos.mpr A)).mpr (by simpa using S)⟩

theorem straight_radial_force(P:Params){r:ℝ}(hr:P.H<r):
    deriv (fun q=>F1density P r 0 q) 1=P.T:=by
  rw [(radial_momentum P (v:=0) hr (by norm_num:0<(1:ℝ))).deriv,straight_actual P hr]
  ring

theorem outward_force(P:Params){r:ℝ}(hr:P.H<r)(v:ℝ):
    deriv (fun q=>F1density P r v q) 1=P.T*cosAngle P r v:=by
  rw [(radial_momentum P hr (by norm_num:0<(1:ℝ))).deriv]
  unfold cosAngle;ring

/-- k outward strings and N−k straight strings to the horizon.
In radial variation stationary energy requires (sum of outward
momenta)−(inward momenta)−actual wrapped D5 derivative=0. -/
def netForce(P:Params)(N k r v:ℝ):ℝ:=
  k*P.T*cosAngle P r v-(N-k)*P.T-N*P.T/4*forceFactor P r

def requiredAngle(P:Params)(a r:ℝ):ℝ:=(1-a)/a+forceFactor P r/(4*a)
theorem actual_balance(P:Params){N k r v:ℝ}(Np:0<N)(kp:0<k):
    netForce P N k r v=0↔cosAngle P r v=requiredAngle P (k/N) r:=by
  unfold netForce requiredAngle
  constructor
  · intro E
    have H: k*P.T*cosAngle P r v=(N-k)*P.T+N*P.T/4*forceFactor P r:=by linarith
    field_simp [Np.ne',kp.ne']
    have J:0<P.T:=P.Tp
    apply (mul_right_inj' J.ne').1
    linear_combination 4*H
  · intro E
    field_simp [Np.ne',kp.ne'] at E
    linear_combination (P.T/4)*E

theorem angular_force_realized(P:Params){r c:ℝ}(hr:P.H<r)(cp:0<c)(c1:c≤1):
    ∃v:ℝ,0≤v ∧ cosAngle P r v=c:=by
  have O:=optPos P hr
  have D:0≤1/c^2-1:=by
    apply sub_nonneg.mpr
    rw [le_div_iff₀ (sq_pos_of_pos cp)]
    nlinarith [mul_nonneg (sub_nonneg.mpr c1) (show 0≤1+c by positivity)]
  let v:=sqrt (1/c^2-1)/opt P r
  have E:opt P r^2*v^2+1^2=1/c^2:=by
    unfold v
    rw [div_pow,sq_sqrt D]
    field_simp [O.ne',cp.ne'] <;>ring
  refine ⟨v,by unfold v; positivity,?_⟩
  unfold cosAngle
  rw [actual_speed P hr,E,show 1/c^2=(1/c)^2 by ring,sqrt_sq (by positivity)]
  field_simp [cp.ne']

#print axioms radial_momentum
#print axioms straight_radial_force
#print axioms actual_balance
#print axioms angular_force_realized
end AdS5CFT4.Moduli.ThermalBaryon
