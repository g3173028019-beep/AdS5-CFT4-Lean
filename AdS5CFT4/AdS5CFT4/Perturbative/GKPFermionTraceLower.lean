import AdS5CFT4.Perturbative.GKPFermionPositiveSeries

/-! Positive trace at every genuine Euclidean frequency h>0.
The exact second ordered moment equals h times the independently
measured pair of zero-wave integrals; later moments cannot subtract. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

def primA(p:Modulus)(s x:ℝ):ℝ:=∫y in 0..x,fluxA p s y
def primB(p:Modulus)(s h x:ℝ):ℝ:=∫y in 0..x,fluxB p s h y

theorem primA_jet(p:Modulus)(s x:ℝ):HasDerivAt (primA p s) (fluxA p s x) x:=by
  exact intervalIntegral.integral_hasDerivAt_right ((fluxA_cont p s).intervalIntegrable 0 x)
    (fluxA_cont p s).aestronglyMeasurable.stronglyMeasurableAtFilter (fluxA_cont p s).continuousAt

theorem primB_jet(p:Modulus)(s h x:ℝ):HasDerivAt (primB p s h) (fluxB p s h x) x:=by
  exact intervalIntegral.integral_hasDerivAt_right ((fluxB_cont p s h).intervalIntegrable 0 x)
    (fluxB_cont p s h).aestronglyMeasurable.stronglyMeasurableAtFilter (fluxB_cont p s h).continuousAt

theorem second_term_trace(p:Modulus)(s h x:ℝ):
    (term (weightedGen p s h) (1,0) 2 x).1+
      (term (weightedGen p s h) (0,1) 2 x).2=primA p s x*primB p s h x:=by
  have A(y:ℝ):(term (weightedGen p s h) (0,1) 1 y).1=primA p s y:=by
    rw [(weighted_term_coords p s h (0,1) 0 y).1]
    simp [term,primA]
  have B(y:ℝ):(term (weightedGen p s h) (1,0) 1 y).2=primB p s h y:=by
    rw [(weighted_term_coords p s h (1,0) 0 y).2]
    simp [term,primB]
  rw [(weighted_term_coords p s h (1,0) 1 x).1,(weighted_term_coords p s h (0,1) 1 x).2]
  simp_rw [A,B]
  have PA:Continuous (primA p s):=continuous_iff_continuousAt.mpr
    (fun z=>(primA_jet p s z).continuousAt)
  have PB:Continuous (primB p s h):=continuous_iff_continuousAt.mpr
    (fun z=>(primB_jet p s h z).continuousAt)
  have C1:Continuous (fun y=>fluxA p s y*primB p s h y):=(fluxA_cont p s).mul PB
  have C2:Continuous (fun y=>fluxB p s h y*primA p s y):=(fluxB_cont p s h).mul PA
  rw [←intervalIntegral.integral_add (C1.intervalIntegrable _ _) (C2.intervalIntegrable _ _)]
  have D(y:ℝ):HasDerivAt (fun z=>primA p s z*primB p s h z)
      (fluxA p s y*primB p s h y+fluxB p s h y*primA p s y) y:=by
    convert (primA_jet p s y).mul (primB_jet p s h y) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>D y) ((C1.add C2).intervalIntegrable _ _)]
  simp [primA,primB]

theorem primA_actual(p:Modulus)(s x:ℝ):primA p s x=primitive p s x:=by
  unfold primA primitive
  apply intervalIntegral.integral_congr
  intro y _
  unfold fluxA invSq zeroWave
  rw [←Real.exp_nat_mul,←Real.exp_neg]
  congr 1
  push_cast
  ring

theorem primB_actual(p:Modulus)(s h x:ℝ):
    primB p s h x=h*(∫y in 0..x,zeroWave p s y^2):=by
  simp [primB,fluxB,intervalIntegral.integral_const_mul]

theorem actual_discriminant_lower(p:Modulus){s:ℝ}(S:s^2=1)(h:ℝ)(H:0≤h):
    2+h*(primitive p s (2*π)*(∫x in 0..2*π,zeroWave p s x^2))≤traceRead p s h:=by
  rw [trace_actual,actual_weighted_transfer p S h (1,0),actual_weighted_transfer p S h (0,1)]
  have A:=first_diag_bound p s h H (x:=2*π) (by positivity [pi_pos])
  have B:=second_diag_bound p s h H (x:=2*π) (by positivity [pi_pos])
  have C:=second_term_trace p s h (2*π)
  rw [primA_actual,primB_actual] at C
  calc
    _=2+((term (weightedGen p s h) (1,0) 2 (2*π)).1+
      (term (weightedGen p s h) (0,1) 2 (2*π)).2):=by rw [C];ring
    _≤_:=by linarith

theorem actual_discriminant_positive(p:Modulus){s:ℝ}(S:s^2=1)(h:ℝ)(H:0<h):
    2<traceRead p s h:=
  (show 2<2+h*(primitive p s (2*π)*(∫x in 0..2*π,zeroWave p s x^2)) by
    linarith [mul_pos H (trace_jet_positive p s)]).trans_le (actual_discriminant_lower p S h H.le)

#print axioms second_term_trace
#print axioms actual_discriminant_lower
#print axioms actual_discriminant_positive
end AdS5CFT4.Perturbative.GKP.Lame
