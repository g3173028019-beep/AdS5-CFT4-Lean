import AdS5CFT4.Gauge.ChaosStarBoundary
/-! # The full Dirichlet–response family solves the black-brane master
The globally bounded radial solutions are differentiated, with one-sided
C² horizon data. The force that remains after subtracting the logarithmic
UV source cancels exactly in the original compact ingoing equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def waveD (a b:ℂ) (u:ℝ):=a*(seed' u:ℂ)+2*(u:ℂ)*soln (a•force) b u+(u:ℂ)^2*extn (slope (a•force) b) u
def waveDD (a b:ℂ) (u:ℝ):=a*(seed'' u:ℂ)+2*soln (a•force) b u+4*(u:ℂ)*extn (slope (a•force) b) u+(u:ℂ)^2*accel (a•force) b u
theorem wD (a b:ℂ) {u:ℝ} (p:0<u):HasDerivAt (wave a b) (waveD a b u) u:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  apply (((seed_d p).ofReal_comp.const_mul a).add ((U.pow 2).mul (soln_d (a•force) b u))).congr_deriv
  unfold waveD;simp only [Pi.pow_apply];ring
theorem wDD_within (a b:ℂ) {u:ℝ} (p:u∈Ioc (0:ℝ) 1):
    HasDerivWithinAt (waveD a b) (waveDD a b u) (Ioc (0:ℝ) 1) u:=by
  have U:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  apply (((((seed_dd p.1).ofReal_comp.const_mul a).add ((U.const_mul 2).mul (soln_d (a•force) b u))).hasDerivWithinAt).add ((U.pow 2).hasDerivWithinAt.mul (slope_C2 (a•force) b p))).congr_deriv
  unfold waveDD;simp only [Pi.pow_apply];ring
theorem wDD (a b:ℂ) {u:ℝ} (p:u∈Ioo (0:ℝ) 1):HasDerivAt (waveD a b) (waveDD a b u) u:=
  (wDD_within a b ⟨p.1,p.2.le⟩).hasDerivAt (Ioc_mem_nhds p.1 p.2)
theorem wave_reduced (a b:ℂ) {u:ℝ} (p:u∈Ioc (0:ℝ) 1):eqn u (wave a b u) (waveD a b u) (waveDD a b u)=0:=by
  let x:Seg:=⟨u,p.1.le,p.2⟩
  have h:=radial_eqn (a•force) b x p.1
  have E:=seed_law x
  change 3*(u:ℂ)^2*slope (a•force) b x+(u:ℂ)^3*accel (a•force) b u=(u:ℂ)^2*(a*force x-V u*soln (a•force) b u) at h
  change eqn u (seed u) (seed' u) (seed'' u)=(u:ℂ)^2*force x at E
  have sl:extn (slope (a•force) b) u=slope (a•force) b x:=ext_val _ x
  unfold eqn at E ⊢;unfold wave waveD waveDD;rw [sl];linear_combination a*E-h
theorem original_regular {q:ℂ} (Q:q^2= -3/2) (a b:ℂ) {u:ℝ} (p:u∈Ioc (0:ℝ) 1):
    regular (I/q) q u (wave a b u) (waveD a b u) (waveDD a b u)=0:=by
  have h:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by linarith [p.1])
  rw [sound_reduction (star_parameters Q).1 Q (star_parameters Q).2 h,wave_reduced a b p,mul_zero]
theorem d_cont:Continuous seed':=by
  have m:=Real.continuous_mul_log
  have E:seed'=fun u=>u*(u*Real.log u)/16+u^2/48-(u*Real.log u)/4-u/8+1/2:=by ext u;unfold seed';ring
  rw [E];exact (((((continuous_id.mul m).div_const 16).add ((continuous_id.pow 2).div_const 48)).sub (m.div_const 4)).sub (continuous_id.div_const 8)).add continuous_const
theorem waveD_con (a b:ℂ):Continuous (waveD a b):=by
  have C:Continuous (soln (a•force) b):=continuous_iff_continuousAt.mpr (fun t=>(soln_d _ _ t).continuousAt)
  exact ((continuous_const.mul (Complex.continuous_ofReal.comp d_cont)).add ((continuous_const.mul Complex.continuous_ofReal).mul C)).add ((Complex.continuous_ofReal.pow 2).mul (ext_cont _))
theorem wave_con (a b:ℂ):Continuous (wave a b):=by
  have C:Continuous (soln (a•force) b):=continuous_iff_continuousAt.mpr (fun t=>(soln_d _ _ t).continuousAt)
  exact (continuous_const.mul (Complex.continuous_ofReal.comp smooth_seed)).add ((Complex.continuous_ofReal.pow 2).mul C)
#print axioms original_regular
end AdS5CFT4.Gauge.Chaos.Star
