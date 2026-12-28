import AdS5CFT4.Perturbative.StaticMagnonProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! # Exact Noether charges of the stationary π-twisted segment.
Literal same-segment string energy and azimuthal spin give
E=(T/π) k K(k), J=(T/π)(K(k)−Eell(k)), where the two complete
elliptic integrals are actual regular definite integrals. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon.Modulus
open Real Set MeasureTheory
open scoped Topology
variable (p:Modulus)

theorem Z_cont:Continuous p.Z:=continuous_iff_continuousAt.mpr (fun x=>(Pulse.speed_jet p.hs x).continuousAt)
theorem Zi_cont:Continuous (fun x=>1/p.Z x):=continuous_const.div p.Z_cont (fun x=>(p.Z_pos x).ne')
theorem Z_reflect(q:ℝ):p.Z (π-q)=p.Z q:=by simp [Z,Pulse.speed,Pulse.radicand,Real.sin_pi_sub]
theorem halves(f:ℝ→ℝ)(C:Continuous f)(R:∀q,f (π-q)=f q):
    (∫q in 0..π,f q)=2*(∫q in 0..π/2,f q):=by
  have S:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) f π
  simp only [R,sub_zero,show π-π/2=π/2 by ring] at S
  have A:=intervalIntegral.integral_add_adjacent_intervals
    (C.intervalIntegrable (μ:=volume) 0 (π/2)) (C.intervalIntegrable (μ:=volume) (π/2) π)
  linarith

def K:ℝ:=∫q in 0..π/2,1/p.Z q
def Eell:ℝ:=∫q in 0..π/2,p.Z q
def energy(T:ℝ):ℝ:=T/(2*π)*p.length
def spin(T:ℝ):ℝ:=T/(2*π)*(∫s in 0..p.length,p.r s^2/p.k)
/-- Local Noether coefficients from the actual Lorentzian scalar density
(the angular factor r² uses the signed-radius embedding). -/
def density(T s a b c:ℝ):ℝ:=T/(4*π)*(-a^2+p.r s^2*b^2-c^2)
theorem local_energy(T s a b c:ℝ):HasDerivAt (fun x=>p.density T s x b c) (-T*a/(2*π)) a:=by
  have D:=((((hasDerivAt_id a).pow 2).neg.add_const (p.r s^2*b^2-c^2)).const_mul (T/(4*π)))
  convert D using 1 <;> (try funext x) <;>simp [density] <;>field_simp [Real.pi_ne_zero] <;>ring <;>simp
theorem local_spin(T s a b c:ℝ):HasDerivAt (fun x=>p.density T s a x c) (T/(2*π)*p.r s^2*b) b:=by
  have D:=((((hasDerivAt_id b).pow 2).const_mul (p.r s^2)).const_add (-a^2-c^2)).const_mul (T/(4*π))
  convert D using 1 <;> (try funext x) <;>simp [density] <;>field_simp [Real.pi_ne_zero] <;>ring <;>simp

theorem actual_length:p.length=2*p.k*p.K:=by
  have H:=halves (fun q=>1/p.Z q) p.Zi_cont (fun q=>by rw [p.Z_reflect])
  change p.k*(∫q in 0..π,(p.Z q)⁻¹)=_
  simp only [one_div] at H
  rw [H,K]
  simp only [one_div]
  ring

theorem phase_integral(g:ℝ→ℝ)(C:Continuous g):
    (∫s in 0..p.length,g (p.phase s)*(p.z s*(1/p.k)))=∫q in 0..π,g q:=by
  have W:Continuous p.z:=continuous_iff_continuousAt.mpr (fun s=>(p.z_jet s).continuousAt)
  have H:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=p.length)
    (g:=g) (fun s _=>p.phase_jet s) (W.mul continuous_const).continuousOn C
  rw [p.phase_zero,p.phase_end] at H
  exact H

theorem spin_density(s:ℝ):
    p.r s^2/p.k=(1/p.Z (p.phase s)-p.Z (p.phase s))*(p.z s*(1/p.k)):=by
  have H:=p.circle s
  change p.r s^2/p.k=(1/p.z s-p.z s)*(p.z s*(1/p.k))
  have Z:p.z s≠0:=(p.Z_pos (p.phase s)).ne'
  field_simp [p.pos.ne',Z]
  linear_combination H

theorem actual_spin(T:ℝ):p.spin T=T/π*(p.K-p.Eell):=by
  have C:Continuous (fun q=>1/p.Z q-p.Z q):=p.Zi_cont.sub p.Z_cont
  unfold spin
  simp_rw [p.spin_density]
  rw [p.phase_integral _ C,intervalIntegral.integral_sub (p.Zi_cont.intervalIntegrable _ _) (p.Z_cont.intervalIntegrable _ _),
    halves _ p.Zi_cont (fun q=>by rw [p.Z_reflect]),halves _ p.Z_cont p.Z_reflect,K,Eell]
  ring
theorem actual_energy(T:ℝ):p.energy T=T/π*p.k*p.K:=by rw [energy,p.actual_length];ring
theorem actual_excess(T:ℝ):p.energy T-p.spin T=T/π*(p.Eell-(1-p.k)*p.K):=by
  rw [p.actual_energy,p.actual_spin]
  ring

end AdS5CFT4.Perturbative.StaticMagnon.Modulus
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.local_spin
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.actual_excess
