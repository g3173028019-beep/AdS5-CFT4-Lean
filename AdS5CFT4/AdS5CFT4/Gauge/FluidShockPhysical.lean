import AdS5CFT4.Gauge.FluidShockEntropy
import AdS5CFT4.Gauge.FluidShockHeteroclinic
/-! A real monotone, everywhere regular selected stationary
first-order conformal SYM shock. Uses the actual stress and
temperature-dependent physical viscosity, not constant η or a
leading logistic fit. Validity as microscopic hydrodynamics
requires weak gradients; no claim of full strong shock gravity. -/
noncomputable section
namespace AdS5CFT4.Gauge.FluidShock
open Real Filter Set
open scoped Topology
def mobility(c F G v:ℝ):ℝ:=3*F*(b v)^3/(4*v*viscosity c F G v)
theorem mobility_pos {a z c F v:ℝ}(ha:0<a)(hz:z<1)(hc:0<c)(hF:0<F)(hab:a*z=1/3)
    (hv:v∈Icc a z):0<mobility c F (F*momentumRatio a z) v:=by
  have hp:=positive_pressure ha hz hF hv hab
  have vp:=ha.trans_le hv.1
  have v1:=hv.2.trans_lt hz
  unfold mobility
  positivity [bpos vp v1,(actual_thermal_norm hc hp).2.2.1]
theorem mobility_cont {a z c F:ℝ}(ha:0<a)(hz:z<1)(hc:0<c)(hF:0<F)(hab:a*z=1/3):
    ContinuousOn (mobility c F (F*momentumRatio a z)) (Icc a z):=by
  let G:=F*momentumRatio a z
  intro v hv
  have hp:=positive_pressure ha hz hF hv hab
  have vp:=ha.trans_le hv.1
  have v1:=hv.2.trans_lt hz
  have P:ContinuousAt (pOf F G) v:=by
    unfold pOf
    exact (((continuousAt_const.div continuousAt_id vp.ne').sub continuousAt_const).div_const 3)
  have T:ContinuousAt (temperature c F G) v:=by
    unfold temperature
    exact (P.div_const c).rpow_const (Or.inr (by norm_num))
  have S:ContinuousAt (entropy c F G) v:=by
    unfold entropy
    exact (T.pow 3).const_mul _
  have V:ContinuousAt (viscosity c F G) v:=by unfold viscosity;exact S.div_const _
  have W:ContinuousAt b v:=by
    unfold b
    exact continuous_sqrt.continuousAt.comp ((continuousAt_id.pow 2).const_sub 1)
  have C:ContinuousAt (mobility c F G) v:=by
    unfold mobility
    exact ((W.pow 3).const_mul _).div ((continuousAt_id.const_mul 4).mul V)
      (by positivity [(actual_thermal_norm hc hp).2.2.1])
  exact C.continuousWithinAt
/-- Existence in the exact first-order constitutive model, with
arbitrary strictly positive coefficient c and physically
normalized η/s. Actual ordinary u^x derivative enters stress. -/
theorem actual_shock_profile {a z c F:ℝ}(ha:0<a)(hlt:a<z)(hz:z<1)(hc:0<c)(hF:0<F)(hab:a*z=1/3):
    ∃v:ℝ→ℝ,StrictAnti v ∧ Tendsto v atBot (𝓝 z) ∧ Tendsto v atTop (𝓝 a) ∧
      ∀x,v x∈Ioo a z ∧
        HasDerivAt v (mobility c F (F*momentumRatio a z) (v x)*(v x-a)*(v x-z)) x ∧
        stress (wOf (v x)) (deriv (fun t=>wOf (v t)) x) (pOf F (F*momentumRatio a z) (v x))
          (viscosity c F (F*momentumRatio a z) (v x)) 1 0=F ∧
        stress (wOf (v x)) (deriv (fun t=>wOf (v t)) x) (pOf F (F*momentumRatio a z) (v x))
          (viscosity c F (F*momentumRatio a z) (v x)) 1 1=F*momentumRatio a z:=by
  obtain ⟨v,H,lo,hi,mono⟩:=exact_heteroclinic hlt (mobility_cont ha hz hc hF hab)
    (fun y hy=>mobility_pos ha hz hc hF hab hy)
  refine ⟨v,mono,lo,hi,fun x=>⟨(H x).1,(H x).2,?_⟩⟩
  have vp:=ha.trans (H x).1.1
  have v1: v x<1:=(H x).1.2.trans hz
  have D:=((actual_wOf_jet vp v1).comp x (H x).2)
  change HasDerivAt (fun t=>wOf (v t)) _ x at D
  have P:=positive_pressure ha hz hF (Ioo_subset_Icc_self (H x).1) hab
  have E:= (actual_thermal_norm hc P).2.2.1
  apply (flux_elimination vp v1).mpr
  refine ⟨rfl,?_⟩
  rw [D.deriv,drive_factored vp hab]
  unfold mobility
  field_simp [vp.ne',(bpos vp v1).ne',E.ne'] <;>ring
#print axioms mobility_cont
#print axioms actual_shock_profile
end AdS5CFT4.Gauge.FluidShock
