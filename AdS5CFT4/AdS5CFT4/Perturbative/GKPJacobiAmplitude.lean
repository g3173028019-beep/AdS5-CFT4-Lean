import AdS5CFT4.Perturbative.PulsatingOrbit

/-! Actual real Jacobi amplitude at 0<k<1, using the earlier
proved global inverse of the elliptic travel-time integral
at (κ,m)=(1,k). New physical use: exact finite-spin folded
AdS string rather than the old above-barrier S² pulse.
No assumption of the special-function derivative formulas. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Perturbative.Pulse (clock clockRate speed angle period clock_inverse clock_mono angle_jet speed_sq speed_pos rate_cont orbit_acc)

structure Modulus where
  k:ℝ
  pos:0<k
  ltone:k<1

theorem Modulus.ltSq(p:Modulus):p.k^2<(1:ℝ)^2:=by nlinarith [mul_pos (sub_pos.mpr p.ltone) (show 0<1+p.k by linarith [p.pos])]
def am(p:Modulus)(x:ℝ):ℝ:=angle p.ltSq x
def sn(p:Modulus)(x:ℝ):ℝ:=sin (am p x)
def cn(p:Modulus)(x:ℝ):ℝ:=cos (am p x)
def dn(p:Modulus)(x:ℝ):ℝ:=speed 1 p.k (am p x)
def halfPeriod(p:Modulus):ℝ:=clock 1 p.k π
def K(p:Modulus):ℝ:=clock 1 p.k (π/2)

theorem am_inverse(p:Modulus)(x:ℝ):clock 1 p.k (am p x)=x:=clock_inverse p.ltSq _
theorem am_zero(p:Modulus):am p 0=0:=by
  apply (clock_mono p.ltSq).injective
  rw [am_inverse]
  simp [clock]

theorem dn_pos(p:Modulus)(x:ℝ):0<dn p x:=speed_pos p.ltSq _
theorem dn_sq(p:Modulus)(x:ℝ):dn p x^2=1-p.k^2*sn p x^2:=by
  unfold dn sn
  rw [speed_sq p.ltSq,AdS5CFT4.Perturbative.Pulse.radicand,one_pow]
theorem sn_cn_sq(p:Modulus)(x:ℝ):sn p x^2+cn p x^2=1:=sin_sq_add_cos_sq _

theorem am_jet(p:Modulus)(x:ℝ):HasDerivAt (am p) (dn p x) x:=angle_jet p.ltSq x
theorem sn_jet(p:Modulus)(x:ℝ):HasDerivAt (sn p) (cn p x*dn p x) x:=
  (hasDerivAt_sin (am p x)).comp x (am_jet p x)
theorem cn_jet(p:Modulus)(x:ℝ):HasDerivAt (cn p) (-sn p x*dn p x) x:=
  (hasDerivAt_cos (am p x)).comp x (am_jet p x)
theorem dn_jet(p:Modulus)(x:ℝ):HasDerivAt (dn p) (-p.k^2*sn p x*cn p x) x:=orbit_acc p.ltSq x

theorem rate_pi(p:Modulus):Function.Periodic (clockRate 1 p.k) π:=by
  intro q
  simp [clockRate,speed,AdS5CFT4.Perturbative.Pulse.radicand,Real.sin_add_pi]
theorem rate_reflect(p:Modulus)(q:ℝ):clockRate 1 p.k (π-q)=clockRate 1 p.k q:=by
  simp [clockRate,speed,AdS5CFT4.Perturbative.Pulse.radicand,Real.sin_pi_sub]
theorem half_step(p:Modulus)(q:ℝ):clock 1 p.k (q+π)=clock 1 p.k q+halfPeriod p:=by
  simpa [clock,halfPeriod,zero_add] using
    (rate_pi p).intervalIntegral_add_eq_add 0 q (fun a b=>(rate_cont p.ltSq).intervalIntegrable a b)

theorem half_period_pos(p:Modulus):0<halfPeriod p:=by
  unfold halfPeriod clock
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((rate_cont p.ltSq).intervalIntegrable _ _)
  · exact fun x _=>inv_pos.mpr (speed_pos p.ltSq x)
  · exact pi_pos

theorem half_period_eq(p:Modulus):halfPeriod p=2*K p:=by
  have S:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) (clockRate 1 p.k) π
  simp only [rate_reflect,sub_zero,show π-π/2=π/2 by ring] at S
  have J:=intervalIntegral.integral_add_adjacent_intervals
    ((rate_cont p.ltSq).intervalIntegrable (μ:=volume) 0 (π/2))
    ((rate_cont p.ltSq).intervalIntegrable (μ:=volume) (π/2) π)
  unfold halfPeriod K clock
  linarith

theorem am_half_step(p:Modulus)(x:ℝ):am p (x+halfPeriod p)=am p x+π:=by
  apply (clock_mono p.ltSq).injective
  rw [am_inverse,half_step p,am_inverse]
theorem sn_antiperiod(p:Modulus)(x:ℝ):sn p (x+halfPeriod p)= -sn p x:=by
  simp [sn,am_half_step,Real.sin_add_pi]
theorem cn_antiperiod(p:Modulus)(x:ℝ):cn p (x+halfPeriod p)= -cn p x:=by
  simp [cn,am_half_step,Real.cos_add_pi]
theorem dn_period(p:Modulus)(x:ℝ):dn p (x+halfPeriod p)=dn p x:=by
  simp [dn,am_half_step,speed,AdS5CFT4.Perturbative.Pulse.radicand,Real.sin_add_pi]

theorem jacobi_initial(p:Modulus):sn p 0=0 ∧ cn p 0=1 ∧ dn p 0=1:=by
  simp [sn,cn,dn,am_zero,speed,AdS5CFT4.Perturbative.Pulse.radicand]

#print axioms sn_jet
#print axioms cn_jet
#print axioms dn_jet
#print axioms am_half_step
end AdS5CFT4.Perturbative.GKP.Lame
