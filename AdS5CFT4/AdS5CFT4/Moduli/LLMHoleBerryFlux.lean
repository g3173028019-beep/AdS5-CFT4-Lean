import AdS5CFT4.Moduli.LLMCoherentBerry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.RealDeriv
/-! Finite-rank coherent states carry N units of Berry curvature. The
coefficient is computed by differentiating the normalized *polarized*
Gram in the direction of an actual U(1) orbit. Its integral over a disk
and the limit through disks use smoothness/FTC, not endpoint labels alone. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Hole
open Real Filter MeasureTheory Finset Set
open AdS5CFT4.Protected
open scoped ComplexConjugate Topology BigOperators
theorem scaling(N:ℕ)(z u:ℂ):Gaussian.inner (insertion N z) (insertion N (u*z))=
    (N.factorial:ℂ)*∑j∈range (N+1),((basisWeight j (‖z‖^2):ℝ):ℂ)*u^j:=by
  rw [overlap,projector];congr 1;apply sum_congr rfl;intro j _
  have h:=diagonal_moment j z
  unfold basisWeight;rw [←h];unfold orbital;rw [mul_pow];ring
theorem dilation(N:ℕ)(z:ℂ):
    HasDerivAt (fun u:ℂ↦Gaussian.inner (insertion N z) (insertion N (u*z)))
      ((N.factorial:ℂ)*(moment N 1 (‖z‖^2):ℂ)) 1:=by
  simp_rw [scaling];apply HasDerivAt.const_mul
  unfold moment;push_cast
  apply HasDerivAt.fun_sum;intro j _
  convert (hasDerivAt_pow j (1:ℂ)).const_mul (basisWeight j (‖z‖^2):ℂ) using 1 <;>simp [mul_comm]
theorem angular_gram(N:ℕ)(z:ℂ):
    HasDerivAt (fun φ:ℝ↦Gaussian.inner (insertion N z) (insertion N (Complex.exp ((φ:ℂ)*Complex.I)*z))/
      Gaussian.inner (insertion N z) (insertion N z))
      (Complex.I*(angle N (‖z‖^2):ℝ)) 0:=by
  let f:=fun u:ℂ↦Gaussian.inner (insertion N z) (insertion N (u*z))
  let g:=fun φ:ℂ↦Complex.exp (φ*Complex.I)
  have g0:g 0=1:=by simp [g]
  have gd:HasDerivAt g Complex.I 0:=by
    apply ((Complex.hasDerivAt_exp _).comp 0 ((hasDerivAt_id (0:ℂ)).mul_const Complex.I)).congr_deriv
    simp
  have fd:HasDerivAt f ((N.factorial:ℂ)*(moment N 1 (‖z‖^2):ℂ)) (g 0):=by rw [g0];exact dilation N z
  have comp:HasDerivAt (fun u:ℂ↦f (g u)) (((N.factorial:ℂ)*(moment N 1 (‖z‖^2):ℂ))*Complex.I) 0:=fd.comp 0 gd
  have r:HasDerivAt (fun u:ℝ↦f (g u)) (((N.factorial:ℂ)*(moment N 1 (‖z‖^2):ℂ))*Complex.I) 0:=by
    have c:HasDerivAt (fun u:ℂ↦f (g u)) (((N.factorial:ℂ)*(moment N 1 (‖z‖^2):ℂ))*Complex.I) ((0:ℝ):ℂ):=by simpa using comp
    exact c.comp_ofReal
  apply (r.div_const (Gaussian.inner (insertion N z) (insertion N z))).congr_deriv
  rw [norm_gram];unfold angle;push_cast
  have nz:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  field_simp <;> ring

def reversed(N m:ℕ)(u:ℝ):ℝ:=∑j∈range (N+1),(j:ℝ)^m*u^(N-j)/j.factorial
theorem inversion(N m:ℕ){t:ℝ}(nz:t≠0):moment N m t=reversed N m t⁻¹*t^N:=by
  unfold moment reversed basisWeight;rw [sum_mul];apply sum_congr rfl;intro j hj
  have le:j≤N:=Nat.lt_succ_iff.mp (mem_range.mp hj)
  have eq:t^N=t^(N-j)*t^j:=by rw [←pow_add,Nat.sub_add_cancel le]
  rw [eq,inv_pow];field_simp
theorem reversed_zero(N m:ℕ):reversed N m 0=(N:ℝ)^m/N.factorial:=by
  unfold reversed;rw [sum_eq_single_of_mem N (by simp) (by
    intro j hj ne
    have pos:0<N-j:=by have:=mem_range.mp hj;omega
    simp [zero_pow pos.ne'])]
  simp
theorem infinity (N:ℕ):Tendsto (angle N) atTop (𝓝 (N:ℝ)):=by
  have hl(m:ℕ):Tendsto (fun t:ℝ↦reversed N m t⁻¹) atTop (𝓝 ((N:ℝ)^m/N.factorial)):=by
    rw [←reversed_zero N m]
    exact ((show Continuous (reversed N m) by unfold reversed;fun_prop).continuousAt.tendsto).comp tendsto_inv_atTop_zero
  have h:((N:ℝ)^0/N.factorial)≠0:=by positivity
  have e:= (hl 1).div (hl 0) h
  have lim:((N:ℝ)^1/N.factorial)/((N:ℝ)^0/N.factorial)=N:=by field_simp
  rw [lim] at e
  apply e.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  unfold angle;rw [inversion N 0 ht.ne',inversion N 1 ht.ne',mul_div_mul_right _ _ (pow_ne_zero _ ht.ne')];rfl

theorem disk_flux(N:ℕ){T:ℝ}(ht:0≤T):
    (2*π)*(∫t in 0..T,deriv (angle N) t)=2*π*angle N T:=by
  let d:=fun t↦(slope N 1 t*moment N 0 t-moment N 1 t*slope N 0 t)/(moment N 0 t)^2
  have within:∀t∈uIcc 0 T,0≤t:=by rw [uIcc_of_le ht];exact fun t h↦h.1
  have mc(m:ℕ):Continuous (moment N m):=by unfold moment basisWeight;fun_prop
  have sc(m:ℕ):Continuous (slope N m):=by unfold slope;fun_prop
  have dc:ContinuousOn d (uIcc 0 T):=
    ((((sc 1).mul (mc 0)).sub ((mc 1).mul (sc 0))).continuousOn).div ((mc 0).pow 2).continuousOn
      (fun t p↦pow_ne_zero 2 (total_pos N (within t p)).ne')
  have eq:EqOn (deriv (angle N)) d (uIcc 0 T):=fun t p↦(angle_slope N (within t p)).deriv
  rw [intervalIntegral.integral_deriv_eq_sub (fun t p↦(angle_slope N (within t p)).differentiableAt)
    ((dc.congr eq).intervalIntegrable),origin,sub_zero]
theorem total_flux(N:ℕ):Tendsto (fun T:ℝ↦(2*π)*(∫t in 0..T,deriv (angle N) t)) atTop (𝓝 (2*π*N)):=by
  apply ((infinity N).const_mul (2*π)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht;exact (disk_flux N ht).symm
#print axioms angular_gram
#print axioms total_flux
end AdS5CFT4.Moduli.LLM.Hole
