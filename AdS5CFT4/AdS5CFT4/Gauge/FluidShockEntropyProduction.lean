import AdS5CFT4.Gauge.FluidShockEntropy
/-! The real local entropy production of the exact selected
first-order conformal shock, independent of the endpoint
entropy condition. Differentiate the actual p and s(T) and
original normalized velocity rather than assign an entropy
production coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Filter Set
open scoped Topology
theorem actual_pOf_jet(F G:ℝ){v:ℝ}(hv:0<v):
    HasDerivAt (pOf F G) (-F/(3*v^2)) v:=by
  unfold pOf
  apply ((((hasDerivAt_const v F).div (hasDerivAt_id' v) hv.ne').sub_const G).div_const 3).congr_deriv
  norm_num
  field_simp [hv.ne'] <;>ring
theorem true_entropyFlux_jet {c F G v:ℝ}(hc:0<c)(hv:0<v)(hv1:v<1)(hp:0<pOf F G v):
    HasDerivAt (entropyFlux c F G)
      ((4*pOf F G v-F*(1-v^2)/v)/(temperature c F G v*(b v)^3)) v:=by
  have T:=temperature_pos hc hp
  have P:=actual_pOf_jet F G hv
  have θ:(DifferentiableAt ℝ (temperature c F G) v):=by
    unfold temperature
    exact ((P.div_const c).rpow_const (Or.inl (by positivity : pOf F G v/c≠0))).differentiableAt
  have J:=θ.hasDerivAt
  let dt:=deriv (temperature c F G) v
  have JT:HasDerivAt (temperature c F G) dt v:=J
  have K:HasDerivAt (pOf F G) (c*(4*temperature c F G v^3*dt)) v:=by
    apply (((JT.pow 4).const_mul c).congr_deriv (by norm_num)).congr_of_eventuallyEq
    filter_upwards [P.continuousAt (Ioi_mem_nhds hp)] with t ht
    change 0<pOf F G t at ht
    rw [Pi.pow_apply,actual_temperature hc ht]
    field_simp [hc.ne']
  have Q:c*(4*temperature c F G v^3*dt)= -F/(3*v^2):=K.deriv.symm.trans P.deriv
  have S:=((JT.pow 3).const_mul (4*c))
  have U:=actual_wOf_jet hv hv1
  have Z:=actual_temperature hc hp
  have W:=bpos hv hv1
  unfold entropyFlux entropy
  apply (S.mul U).congr_deriv
  norm_num
  change (4*c*(3*temperature c F G v^2*dt))*wOf v+4*c*temperature c F G v^3*(b v^3)⁻¹=_
  have A:temperature c F G v*(4*c*(3*temperature c F G v^2*dt))= -F/v^2:=by
    calc
      _=3*(c*(4*temperature c F G v^3*dt)):=by ring
      _=_:=by rw [Q];ring
  have B:temperature c F G v*(4*c*temperature c F G v^3)=4*pOf F G v:=(actual_thermal_norm hc hp).1
  apply (eq_div_iff (mul_ne_zero T.ne' (pow_ne_zero _ W.ne'))).mpr
  calc
    _= ((temperature c F G v*(4*c*(3*temperature c F G v^2*dt)))*wOf v)*(b v)^3+
       (temperature c F G v*(4*c*temperature c F G v^3)):=by
        field_simp [W.ne'] <;>ring
    _=_:=by rw [A,B];unfold wOf;field_simp [hv.ne',W.ne'];rw [bsq hv hv1];ring

theorem actual_local_entropy_production {c F G x d:ℝ}{v:ℝ→ℝ}(hc:0<c)
    (hv:0<v x)(hv1:v x<1)(hp:0<pOf F G (v x))(D:HasDerivAt v d x)
    (flux:stress (wOf (v x)) (deriv (fun t=>wOf (v t)) x) (pOf F G (v x))
        (viscosity c F G (v x)) 1 0=F ∧
      stress (wOf (v x)) (deriv (fun t=>wOf (v t)) x) (pOf F G (v x))
        (viscosity c F G (v x)) 1 1=G):
    temperature c F G (v x)*deriv (fun t=>entropyFlux c F G (v t)) x=
      4/3*viscosity c F G (v x)*(deriv (fun t=>wOf (v t)) x)^2:=by
  have E:=((true_entropyFlux_jet hc hv hv1 hp).comp x D).deriv
  have W:=((actual_wOf_jet hv hv1).comp x D).deriv
  change deriv (fun t=>entropyFlux c F G (v t)) x=_ at E
  change deriv (fun t=>wOf (v t)) x=_ at W
  have H:=((flux_elimination hv hv1).mp flux).2
  rw [W] at H
  rw [E,W]
  have P:0<temperature c F G (v x):=temperature_pos hc hp
  have Q:=bpos hv hv1
  have A:4*pOf F G (v x)-F*(1-v x^2)/(v x)=4/3*drive F G (v x):=by
    unfold pOf drive
    field_simp [hv.ne'] <;>ring
  rw [A,←H]
  field_simp [P.ne',Q.ne'] <;>ring
#print axioms true_entropyFlux_jet
#print axioms actual_local_entropy_production
end AdS5CFT4.Gauge.FluidShock
