import AdS5CFT4.Gauge.STUUpliftHorizon
/-! Original ten-dimensional horizon co-rotating norm derivative and
chemical frequency shift for the three independent internal angles.
The Killing identity ∇_χ χ_a=−(1/2)∂_aχ² and Hawking T=κ/(2π)
are the ordinary geometric inputs. The radial derivative comes from
the real original warp, gauge zero at horizon and EF lapse. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift
open Real Filter Set AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUShock
open scoped BigOperators Topology
def chiNorm(Q:Charge)(L h r:ℝ)(μ:Charge):ℝ:=gram Q L h r μ (χ Q L h) (χ Q L h)
def regularAngle(Q:Charge)(L h r:ℝ)(i:Fin 3):ℝ:=A0 Q (horizonM Q h) L h i r/L
def angularNorm(Q:Charge)(L h r:ℝ)(μ:Charge):ℝ:=
  ∑i:Fin 3,μ i^2*(regularAngle Q L h r i)^2/scalarX Q r i
theorem actual_norm(Q:Charge)(L h r:ℝ)(μ:Charge):
    chiNorm Q L h r μ= -(sqrt (delta Q r μ)*fEF Q (horizonM Q h) L r)+
      L^2/sqrt (delta Q r μ)*angularNorm Q L h r μ:=by
  have E:∀i,covAngle Q L h r (χ Q L h) i=regularAngle Q L h r i:=by
    intro i;unfold covAngle χ regularAngle nonrotGauge;ring
  unfold chiNorm gram angularNorm
  simp_rw [E]
  simp [χ,pow_two,mul_assoc]
theorem scalar_diff {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    DifferentiableAt ℝ (fun u=>scalarX Q u i) r:=by
  unfold scalarX
  exact ((root_jet rp qp).differentiableAt.pow 2).div (B_jet Q r i).differentiableAt (Bpos rp qp i).ne'
theorem delta_diff {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(μ:Charge):
    DifferentiableAt ℝ (fun u=>delta Q u μ) r:=by
  unfold delta
  simp only [Fin.sum_univ_three]
  exact (((scalar_diff rp qp 0).mul_const (μ 0^2)).add ((scalar_diff rp qp 1).mul_const (μ 1^2))).add
    ((scalar_diff rp qp 2).mul_const (μ 2^2))
theorem sqrtDelta_diff {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i){μ:Charge}(unit:∑i,μ i^2=1):
    DifferentiableAt ℝ (fun u=>sqrt (delta Q u μ)) r:=(delta_diff rp qp μ).sqrt (delta_pos rp qp unit).ne'
theorem actually_angular_zero(Q:Charge)(L h:ℝ)(μ:Charge):
    angularNorm Q L h h μ=0:=by simp [angularNorm,regularAngle,horizon_gauge]
theorem angle_jet_zero {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(μ:Charge)(i:Fin 3):
    HasDerivAt (fun r=>μ i^2*(regularAngle Q L h r i)^2/scalarX Q r i) 0 h:=by
  have D:=((true_Ajet hp qp (horizonM Q h) L h i).div_const L).pow 2
  have X:=scalar_diff hp qp i
  apply (((D.const_mul (μ i^2)).div X.hasDerivAt (scalar_pos hp qp i).ne')).congr_deriv
  simp [horizon_gauge]
theorem actual_angular_jet {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(μ:Charge):
    HasDerivAt (fun r=>angularNorm Q L h r μ) 0 h:=by
  unfold angularNorm
  simp only [Fin.sum_univ_three]
  simpa using ((angle_jet_zero lp hp qp μ 0).fun_add (angle_jet_zero lp hp qp μ 1)).fun_add (angle_jet_zero lp hp qp μ 2)
theorem physical_f_jet {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i):
    HasDerivAt (fEF Q (horizonM Q h) L) (2*kappa Q L h*cEF Q h) h:=by
  apply (horizon_f_jet lp hp qp).congr_deriv
  unfold DD kappa Temp cEF
  rw [←root_three hp qp]
  field_simp [lp.ne',pi_ne_zero,(root_pos Q h).ne'] <;>ring
theorem actual_chiNorm_jet {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1):
    HasDerivAt (fun r=>chiNorm Q L h r μ)
      (-2*kappa Q L h*sqrt (delta Q h μ)*cEF Q h) h:=by
  simp_rw [actual_norm]
  have W:=sqrtDelta_diff hp qp unit
  have Wp:0<sqrt (delta Q h μ):=sqrt_pos.mpr (delta_pos hp qp unit)
  have F:fEF Q (horizonM Q h) L h=0:=by unfold fEF;rw [horizon_zero hp,zero_div]
  have J:=((W.hasDerivAt.mul (physical_f_jet lp hp qp)).neg)
  have D:=((hasDerivAt_const h (L^2)).div W.hasDerivAt Wp.ne').fun_mul (actual_angular_jet lp hp qp μ)
  apply (J.fun_add D).congr_deriv
  simp [F,actually_angular_zero]
  ring
theorem independent_surface_gravity {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i){μ:Charge}
    (unit:∑i:Fin 3,μ i^2=1):
      -deriv (fun r=>chiNorm Q L h r μ) h/(2*gram Q L h h μ (χ Q L h) ⟨0,1,0,0,0⟩)
        =2*π*Temp Q L h:=by
  rw [(actual_chiNorm_jet lp hp qp unit).deriv,actual_horizon_dual hp]
  have D:0<sqrt (delta Q h μ):=sqrt_pos.mpr (delta_pos hp qp unit)
  have C:0<cEF Q h:=by unfold cEF;positivity [root_pos Q h]
  norm_num
  unfold kappa
  field_simp [D.ne',C.ne'] <;>ring
def angularMode(m:Fin 3→ℤ)(ω t:ℝ)(φ:Charge):ℂ:=
  Complex.exp (Complex.I*((-ω*t+∑i:Fin 3,(m i:ℝ)*φ i):ℝ))
theorem measured_frequency(Q:Charge)(L h:ℝ)(m:Fin 3→ℤ)(ω v:ℝ)(φ:Charge):
    HasDerivAt (fun u=>angularMode m ω (v+u) (fun i=>φ i+omega Q L h i*u))
      ((-Complex.I*((ω-∑i:Fin 3,(m i:ℝ)*boundaryChem Q L h i):ℝ))*
        angularMode m ω v φ) 0:=by
  let A:ℝ:= -ω*v+∑i:Fin 3,(m i:ℝ)*φ i
  let B:ℝ:= -ω+∑i:Fin 3,(m i:ℝ)*omega Q L h i
  have E:∀u:ℝ,(-ω*(v+u)+∑i:Fin 3,(m i:ℝ)*(φ i+omega Q L h i*u))=A+B*u:=by
    intro u;unfold A B
    norm_num [Fin.sum_univ_three]
    ring
  unfold angularMode
  simp_rw [E]
  have D:=((((hasDerivAt_id' (0:ℝ)).const_mul B).const_add A).ofReal_comp.const_mul Complex.I).cexp
  apply D.congr_deriv
  simp [A,B,omega]
  push_cast
  ring
#print axioms actual_chiNorm_jet
#print axioms independent_surface_gravity
#print axioms measured_frequency
end AdS5CFT4.Gauge.STUUplift
