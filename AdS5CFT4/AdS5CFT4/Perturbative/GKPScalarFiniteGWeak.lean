import AdS5CFT4.Perturbative.GKPScalarFiniteGAbsolute
import AdS5CFT4.Perturbative.FluxTubeScalarDispersion

/-! Independent weak-end bridge: the exact finite-g GKP source tends
to the actual one-loop light-ray scalar dispersion already measured
before the BES construction. This includes the mass term −8 log 2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem actual_vacuum_at_zero(t:ℝ):physicalQuotient 0 t=1/2:=by
  rw [physicalQuotient_spec]
  norm_num [Kfull,Kmain,Kd,K0,K1,bessel0_zero,bessel1_zero,integral_id]

theorem actual_GKP_weak_weight(u:ℝ){x:ℝ}(X:0<x):
    2*holeAbsoluteMode 0 u (2*x)=Regge.excess (2*u) x-1/(1+exp x):=by
  unfold holeAbsoluteMode holeWeight Regge.excess
  rw [actual_vacuum_at_zero,zero_mul,bessel0_zero,show 2*x/2=x by ring,
    show -(2*x)/2= -x by ring,show u*(2*x)=(2*u)*x by ring,exp_neg,show exp (2*x)=exp x^2 by rw [show 2*x=x+x by ring,exp_add,pow_two] ]
  have E:1<exp x:=one_lt_exp_iff.mpr X
  have N:exp x≠0:=(exp_pos x).ne'
  field_simp [X.ne',N,show exp x^2-1≠0 by nlinarith [sq_nonneg (exp x-1)],
    show 1+exp x≠0 by positivity]
  <;>ring

theorem actual_GKP_zero_integral(u:ℝ):
    8*(∫t in Ioi (0:ℝ),holeAbsoluteMode 0 u t)=FluxTube.gamma 1 (2*u):=by
  have S: (∫t in Ioi (0:ℝ),holeAbsoluteMode 0 u t)=
      2*(∫x in Ioi (0:ℝ),holeAbsoluteMode 0 u (2*x)):=by
    have T:=integral_comp_mul_left_Ioi' (holeAbsoluteMode 0 u) 0 (show 0<(2:ℝ) by norm_num)
    simpa only [mul_zero,smul_eq_mul] using T.symm
  rw [S,←integral_const_mul,setIntegral_congr_fun measurableSet_Ioi (fun x X=>actual_GKP_weak_weight u X)]
  have B:IntegrableOn (fun x:ℝ=>1/(1+exp x)) (Ioi (0:ℝ)):=by
    apply Integrable.of_integral_ne_zero
    rw [FluxTube.baseline_integral]
    exact (Real.log_pos (by norm_num)).ne'
  rw [integral_sub (Regge.measure_bands (2*u)).1 B,(Regge.measure_bands (2*u)).2,FluxTube.baseline_integral,
    FluxTube.actual_scalar_bands]
  ring

theorem actual_GKP_weak_energy(u:ℝ):
    Tendsto (fun g:ℝ=>(scalarHoleEnergy g u-1)/g^2) (𝓝[≠] (0:ℝ))
      (𝓝 (FluxTube.gamma 1 (2*u))):=by
  rw [←actual_GKP_zero_integral u]
  have T:=(actual_absolute_energy_integral_cont 0 u).const_mul 8
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with g G
  have N:g≠0:=G
  unfold scalarHoleEnergy
  field_simp [N] <;>ring

theorem actual_GKP_weak_momentum(u:ℝ):
    Tendsto (fun g:ℝ=>holeMomentum g u) (𝓝 0) (𝓝 (2*u)):=by
  have T:=(actual_GKP_momentum_coupling_cont u).continuousAt (x:=(0:ℝ)).tendsto
  have E:holeMomentum 0 u=2*u:=by unfold holeMomentum;norm_num
  rwa [E] at T

#print axioms actual_GKP_weak_energy
#print axioms actual_GKP_weak_momentum
end AdS5CFT4.Perturbative.BES.Cusp
