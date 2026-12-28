import AdS5CFT4.Protected.ScalarSingletonDescendant
import AdS5CFT4.Protected.ScalarKLHeat
import AdS5CFT4.Protected.KonishiN1ClassicalEOM

/-! Physical scalar singleton: the free U(N) trace oscillator is
an actual finite-color unit Gaussian coordinate, and its projected
SU(N) image is zero. Its free field covariance is exactly the
massless four-dimensional scalar Green, whose positive spectral
measure is the delta at μ=0. The abelian center is decoupled
at the original SYM action level (separately checked previously).
This is not an interacting gauge-invariant SU(N) bulk KK scalar. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex
open AdS5CFT4.Perturbative HolomorphicFterm HolomorphicTraceless
open AdS5CFT4.Perturbative.BargmannTransport MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian (inner inner_coeff)
open scoped BigOperators ComplexConjugate
abbrev P(N:ℕ):=HolomorphicFterm.Poly (Fin 3) (Fin N)
abbrev Coord(N:ℕ):=HolomorphicFterm.Coord (Fin 3) (Fin N)
lemma unit_letter{N:ℕ}(q r:Coord N):
    inner (X q:P N) (X r)=if q=r then 1 else 0:=by
  rw [←mul_one (X q:P N),actual_adjoint]
  by_cases H:q=r <;>simp [pderiv_X,Pi.single_apply,H,inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity]
lemma trace_unit_gram(N:ℕ)(a:Fin 3):inner (tr (ι:=Fin N) a) (tr a)=(N:ℂ):=by
  unfold tr
  rw [inner_sum_left]
  simp_rw [inner_sum_right,unit_letter]
  simp
def centerCoord(N:ℕ)(a:Fin 3):P N:=C (((Real.sqrt N)⁻¹:ℝ):ℂ)*tr a
theorem actual_center_norm(N:ℕ)(hN:0<N)(a:Fin 3):inner (centerCoord N a) (centerCoord N a)=1:=by
  unfold centerCoord
  rw [AdS5CFT4.Protected.KonishiN1.scaled_inner,trace_unit_gram]
  have h:0<(N:ℝ):=by exact_mod_cast hN
  have E:((Real.sqrt N:ℝ):ℂ)^2=(N:ℂ):=by exact_mod_cast Real.sq_sqrt h.le
  have A:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  rw [Complex.ofReal_inv,inv_pow,E,inv_mul_cancel₀ A]
theorem actual_center_field(N:ℕ)(a:Fin 3)(z:Coord N→ℂ):
    eval z (centerCoord N a)=((Real.sqrt N:ℝ):ℂ)⁻¹*∑i:Fin N,z (a,i,i):=by
  simp [centerCoord,tr]
theorem no_SU_trace_scalar(N:ℕ)[Nonempty (Fin N)](a:Fin 3):HolomorphicTraceless.P (centerCoord N a)=0:=by
  unfold centerCoord
  rw [map_mul,proj_trace,mul_zero]
theorem true_massless_green(Q:ℝ)(hQ:0<Q):massive Q 0=1/(4*π^2*Q):=by
  unfold massive
  have E(u:ℝ):inverseHeat Q 0 u=u^((1:ℝ)-1)*Real.exp (-((Q/4)*u)):=by
    unfold inverseHeat
    simp [neg_mul]
    congr 1;ring
  simp_rw [E]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:0<(1:ℝ)) (by positivity:0<Q/4)]
  norm_num [Real.Gamma_one]
  ring
def centerCov(N:ℕ)(a:Fin 3)(Q:ℝ):ℂ:=inner (centerCoord N a) (centerCoord N a)*(1/(4*(π:ℂ)^2*(Q:ℂ)))
theorem center_singleton_delta(N:ℕ)(hN:0<N)(a:Fin 3)(Q:ℝ)(hQ:0<Q):
    centerCov N a Q=((∫μ:ℝ,massive Q μ ∂Measure.dirac 0):ℝ):=by
  unfold centerCov
  rw [actual_center_norm N hN a,one_mul,integral_dirac,true_massless_green Q hQ]
  push_cast;rfl
/-- Selected free center boundary condition: the actual separated
scalar wave operator vanishes at Δ=1, not merely a mass-shell
dispersion relation. -/
theorem center_free_wave(x:AdS5CFT4.Protected.HighSpin.Long.R4)(h:0<AdS5CFT4.Protected.HighSpin.Long.qR x):
    AdS5CFT4.Protected.HighSpin.Long.lapActual
      (fun y=>AdS5CFT4.Protected.HighSpin.Long.weight y 1) x=0:=
  AdS5CFT4.Protected.HighSpin.Long.scalar_free_null x h
#print axioms actual_center_norm
#print axioms no_SU_trace_scalar
#print axioms true_massless_green
#print axioms center_singleton_delta
end AdS5CFT4.Protected.ScalarKL
