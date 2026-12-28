import AdS5CFT4.Gauge.KerrExtremeFixedJDerivative
/-! Measured entropy/temperature on the actual fixed-J curve.
The original horizon area density and surface gravity formulas
were verified independently in EqualSpinKerrHorizon. We use those
two explicit physical readouts (rather than rebuilding its whole
angular cache closure) and bind the radial squashing here. The
unit S³ volume is 2π², and G=G₅. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open AdS5CFT4.Moduli.EqualSpin Real Filter Set
open scoped Topology
def radiusFactor(u0 u:ℝ):ℝ:=sqrt (2*(1+u)/hAt u0 u)
def sPref(L G:ℝ):ℝ:=π^2*L^3/(2*G)
def pathEntropy(L G u0 u:ℝ):ℝ:=sPref L G*u*sqrt u*radiusFactor u0 u
def pathTemperature(L u0 u:ℝ):ℝ:=(hAt u0 u-1)*radiusFactor u0 u/(2*π*L*sqrt u)
theorem actual_path_squashing {u0 u:ℝ}(h0:0<u0)(hu:0<u):
    squashing u (wAt u0 u) u=2*(1+u)/hAt u0 u:=by
  unfold squashing
  rw [fiber_exact hu,actual_cap h0 hu,w_sq h0 hu]
  field_simp [hu.ne',(h_positive h0 hu).ne'] <;>ring
theorem actual_area_entropy {L G u0 u:ℝ}(h0:0<u0)(hu:0<u):
    2*π^2*(L^3*u*sqrt u*sqrt (squashing u (wAt u0 u) u))/(4*G)=pathEntropy L G u0 u:=by
  rw [actual_path_squashing h0 hu]
  unfold pathEntropy sPref radiusFactor
  ring
theorem actual_surface_temperature {L u0 u:ℝ}(h0:0<u0)(hu:0<u):
    nonext u (wAt u0 u)*sqrt ((1+u)/cap u (wAt u0 u))/(2*π*L*sqrt u)=pathTemperature L u0 u:=by
  rw [actual_nonext h0 hu,actual_cap h0 hu]
  unfold pathTemperature radiusFactor
  rw [show (1+u)/(hAt u0 u/2)=2*(1+u)/hAt u0 u by ring]
theorem radiusFactor_at_extreme {u0:ℝ}(h0:0<u0):
    radiusFactor u0 u0=sqrt (2*(1+u0)):=by unfold radiusFactor;rw [h_at_extreme h0,div_one]
def factorD(u:ℝ):ℝ:= -(2*u+1)/(u*sqrt (2*(1+u)))
theorem factor_jet {u0:ℝ}(h0:0<u0):HasDerivAt (radiusFactor u0) (factorD u0) u0:=by
  have D:HasDerivAt (fun u:ℝ=>2*(1+u)) 2 u0:=by simpa using (((hasDerivAt_id' u0).const_add 1).const_mul 2)
  have J:=D.div (h_jet h0) (by rw [h_at_extreme h0];norm_num)
  have P:0<2*(1+u0):=by positivity
  have N:2*(1+u0)/hAt u0 u0≠0:=by rw [h_at_extreme h0,div_one];exact P.ne'
  have H:=J.sqrt N
  apply H.congr_deriv
  simp only [Pi.div_apply,h_at_extreme h0,div_one,one_pow,mul_one]
  change (2-2*(1+u0)*hD u0)/(2*sqrt (2*(1+u0)))=factorD u0
  unfold factorD hD
  field_simp [h0.ne',show u0+1≠0 by positivity,(sqrt_pos.2 P).ne'] <;>ring
def entropySlope(L G u:ℝ):ℝ:=sPref L G*sqrt u*(u+2)/sqrt (2*(1+u))
def temperatureSlope(L u:ℝ):ℝ:=hD u*sqrt (2*(1+u))/(2*π*L*sqrt u)
theorem entropy_jet {L G u0:ℝ}(h0:0<u0):
    HasDerivAt (pathEntropy L G u0) (entropySlope L G u0) u0:=by
  have U:=hasDerivAt_id' u0
  have A:=Real.hasDerivAt_sqrt h0.ne'
  have R:=factor_jet h0
  apply (((U.const_mul (sPref L G)).mul A).mul R).congr_deriv
  simp only [Pi.mul_apply,radiusFactor_at_extreme h0]
  unfold factorD entropySlope
  have P:0<2*(1+u0):=by positivity
  field_simp [h0.ne',(sqrt_pos.2 h0).ne',(sqrt_pos.2 P).ne']
  rw [Real.sq_sqrt h0.le,Real.sq_sqrt P.le]
  ring
theorem temperature_jet {L u0:ℝ}(hL:0<L)(h0:0<u0):
    HasDerivAt (pathTemperature L u0) (temperatureSlope L u0) u0:=by
  have A:=((h_jet h0).sub_const 1).mul (factor_jet h0)
  have B:HasDerivAt (fun t:ℝ=>2*π*L*sqrt t) (2*π*L*(1/(2*sqrt u0))) u0:=(Real.hasDerivAt_sqrt h0.ne').const_mul _
  apply (A.div B (by positivity)).congr_deriv
  simp only [Pi.mul_apply,h_at_extreme h0,radiusFactor_at_extreme h0,sub_self,zero_mul,add_zero]
  unfold temperatureSlope
  norm_num
  field_simp [hL.ne',Real.pi_ne_zero,(sqrt_pos.2 h0).ne']
theorem temperature_extreme(L u0:ℝ)(h0:0<u0):pathTemperature L u0 u0=0:=by unfold pathTemperature;rw [h_at_extreme h0,sub_self,zero_mul,zero_div]
theorem temperatureSlope_pos {L u0:ℝ}(hL:0<L)(h0:0<u0):0<temperatureSlope L u0:=by unfold temperatureSlope;positivity [hD_positive h0]
def heatSlope(L G u:ℝ):ℝ:=π^3*L^4*u^2*(u+2)/(2*G*(3*u+1))
theorem heatSlope_identity {L G u0:ℝ}(hL:0<L)(hG:0<G)(h0:0<u0):
    entropySlope L G u0/temperatureSlope L u0=heatSlope L G u0:=by
  unfold entropySlope temperatureSlope hD sPref heatSlope
  have P:0<2*(1+u0):=by positivity
  field_simp [hL.ne',hG.ne',h0.ne',Real.pi_ne_zero,(sqrt_pos.2 h0).ne',(sqrt_pos.2 P).ne',
    show 3*u0+1≠0 by positivity,show u0+1≠0 by positivity]
  rw [Real.sq_sqrt h0.le,Real.sq_sqrt P.le]
  ring
theorem true_fixed_J_heat {L G u0:ℝ}(hL:0<L)(hG:0<G)(h0:0<u0):
    Tendsto (fun u=>(pathEntropy L G u0 u-pathEntropy L G u0 u0)/pathTemperature L u0 u)
      (𝓝[>] u0) (𝓝 (heatSlope L G u0)):=by
  have A:=(entropy_jet (L:=L) (G:=G) h0).tendsto_slope
  have B:=(temperature_jet hL h0).tendsto_slope
  have Slope:=(A.div B (temperatureSlope_pos hL h0).ne').mono_left
    (nhdsWithin_mono _ (show Ioi u0⊆({u0}:Set ℝ)ᶜ from fun t ht=>ne_of_gt ht))
  rw [heatSlope_identity hL hG h0] at Slope
  apply Slope.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi u0)] with u hu
  have h:0<u-u0:=sub_pos.mpr hu
  change slope (pathEntropy L G u0) u0 u / slope (pathTemperature L u0) u0 u=_
  rw [slope_def_field,slope_def_field,temperature_extreme _ _ h0,sub_zero]
  field_simp [h.ne'] <;>ring
theorem heat_positive {L G u:ℝ}(hL:0<L)(hG:0<G)(hu:0<u):0<heatSlope L G u:=by unfold heatSlope;positivity
#print axioms true_fixed_J_heat
#print axioms heat_positive
end AdS5CFT4.Gauge.KerrExtreme
