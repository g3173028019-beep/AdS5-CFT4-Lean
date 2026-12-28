import AdS5CFT4.Protected.ScalarKLRetardedBranchLog
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Independent Gamma/reflection coefficient check. In the
unsubtracted 1<Δ<2 regime the Euclidean power coefficient
is derived from the actual Beta integral. Its noninteger
analytic principal power has the same lower-side imaginary
part as the all-Δ subtracted spectral theorem. For Δ>2 this
is a check of the nonlocal Gamma coefficient, not a claim of
a full complex analytic equality of contact schemes. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open Real Complex Set Filter MeasureTheory
open scoped Topology
def gammaCoeff(d:ℝ):ℝ:=rhoFactor d*(Real.Gamma (d-1)*Real.Gamma (2-d))
def gammaNonlocal(d:ℝ)(P:ℂ):ℂ:=(gammaCoeff d:ℂ)*P^((d-2:ℝ):ℂ)
lemma unsubtracted_euclidean_power(d P:ℝ)(hd:1<d)(hD:d<2)(hP:0<P):
    (∫μ:ℝ,density d μ/(μ+P) ∂posMeasure)=gammaCoeff d*P^(d-2):=by
  have H(μ:ℝ):density d μ/(μ+P)=rhoFactor d*moment 0 d P μ:=by
    unfold density moment
    simp
    ring
  simp_rw [H,integral_const_mul]
  change rhoFactor d*(∫μ:ℝ in Ioi 0,moment 0 d P μ)=_
  rw [moment_beta 0 d P hd (by simpa using hD) hP]
  unfold AdS5CFT4.Protected.Witten.Contact.beta gammaCoeff
  norm_num [show d-1+(2-d)=1 by ring,Real.Gamma_one]
  ring
lemma actual_lower_power(d s:ℝ)(hs:0<s):
    Tendsto (fun e:ℝ=>(retPole s e)^((d-2:ℝ):ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.exp (((Real.log s:ℂ)-Complex.I*(π:ℂ))*((d-2:ℝ):ℂ)))):=by
  have H:=Complex.continuous_exp.continuousAt.tendsto.comp
    ((lower_log_limit s hs).mul_const ((d-2:ℝ):ℂ))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have J:retPole s e≠0:=by
    intro E
    have K:=congrArg Complex.im E
    have h:0<e:=he
    simp [retPole,Complex.mul_im] at K
    linarith
  rw [Complex.cpow_def_of_ne_zero J]
  rfl
theorem gamma_branch_cut(d s:ℝ)(hs:0<s)(hn:Real.sin (π*(d-1))≠0):
    Tendsto (fun e:ℝ=>(gammaNonlocal d (retPole s e)).im) (𝓝[>] 0)
      (𝓝 (π*density d s)):=by
  have H:=(actual_lower_power d s hs).const_mul (gammaCoeff d:ℂ)
  have J:=Complex.continuous_im.continuousAt.tendsto.comp H
  have E:(((gammaCoeff d:ℂ)*Complex.exp (((Real.log s:ℂ)-Complex.I*(π:ℂ))*((d-2:ℝ):ℂ)))).im=
      π*density d s:=by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.exp_im]
    have A:(((Real.log s:ℂ)-Complex.I*(π:ℂ))*((d-2:ℝ):ℂ)).re=Real.log s*(d-2):=by
      simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    have B:(((Real.log s:ℂ)-Complex.I*(π:ℂ))*((d-2:ℝ):ℂ)).im=-(π*(d-2)):=by
      simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
    rw [A,B,←Real.rpow_def_of_pos hs,Real.sin_neg]
    unfold gammaCoeff density
    rw [show π*(d-2)=π*(d-1)-π by ring,Real.sin_sub_pi,neg_neg,
      show 2-d=1-(d-1) by ring,Real.Gamma_mul_Gamma_one_sub]
    field_simp [hn] <;> ring
  rwa [E] at J
#print axioms unsubtracted_euclidean_power
#print axioms gamma_branch_cut
end AdS5CFT4.Protected.ScalarKL
