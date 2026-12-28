import AdS5CFT4.Protected.ChargeThreeMassiveTensorAngular
import AdS5CFT4.Protected.ChargeThreeMassiveTensorMellin
import AdS5CFT4.Protected.MixedTensorNormalizedFour
import AdS5CFT4.Protected.ChargeThreeVectorOPE

/-! Selected physical 3333 massive spin-two pole. The independent
standard AF reduced cubic and tensor kinetic −(∇φ)²/4 are the
same physical inputs already stated for the original mixed tensor
normalization. The selected 33 angular coefficient and actual
Δ6 FP exchange are independently evaluated here. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open Real RoundFive VectorVertex ChiralKK Filter
open Witten.Contact.Four.Unequal
open scoped Topology

lemma selected_AF_tensor:
 SpinTwo.AF_tensor 3 3 0=120 ∧ SpinTwo.AF_tensor 3 3 2=60 ∧ SpinTwo.AF_tensor 3 3 4=0 ∧ SpinTwo.AF_tensor 3 3 6=0:=by
 norm_num [SpinTwo.AF_tensor,sumK,alpha3]

def rawSq6:ℝ:=tensorCubicH2.re^2/((normScalar 3 ep).re*(normScalar 3 em).re*tensorNormH2.re)
theorem measured_rawSq6:rawSq6=2/π^3:=by
 obtain ⟨_,_,E,_,_,_,F,_,_,_⟩:=balancing
 unfold rawSq6
 rw [measured_H2_cubic,normScalar_read _ _ tests.1,normScalar_read _ _ tests.2.1,E,F,measured_H2_norm]
 unfold sphereTwo
 push_cast
 norm_num
 have X:((Real.pi:ℂ)^3).re=Real.pi^3:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
 rw [X]
 field_simp [pi_ne_zero]
 ring

def canonical6(N:ℕ):ℝ:=(2*SpinTwo.AF_tensor 3 3 2)^2*rawSq6/(prefactor N*(scalarKinetic 3)^2*(1/2))
theorem canonical6_read(N:ℕ)(hN:0<N):canonical6 N=8*π^2/(N:ℝ)^2:=by
 unfold canonical6
 rw [selected_AF_tensor.2.1,measured_rawSq6]
 unfold prefactor scalarKinetic
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 norm_num
 field_simp [H,pi_ne_zero]
 ring

/-- The independently explained tensor source/vertex factor is
g²/8, since the original FP kinetic operator has leading −□/2.
This matches the convention of the genuine massive mixed-tensor
diagram rather than assuming a Maxwell-like g² normalization. -/
def unitMassiveTensorAmplitude(N:ℕ)(S z:ℝ):ℝ:=canonical6 N/8*Pair33Vector.external 0*Pair33Tensor.Massive.heavyBare6 S z
theorem normalized_tensor_primary6(N:ℕ)(hN:0<N)(z:ℝ):
 Tendsto (fun S:ℝ=>(4-S)*unitMassiveTensorAmplitude N S z) (𝓝[<]4)
 (𝓝 ((12/5:ℝ)*(5*z^2-10*z+6)/(N:ℝ)^2)):=by
 have H:=(Pair33Tensor.Massive.actual_primary6 z).const_mul (canonical6 N/8*Pair33Vector.external 0)
 have E:canonical6 N/8*Pair33Vector.external 0*(12*π^2/5*(5*z^2-10*z+6))=(12/5:ℝ)*(5*z^2-10*z+6)/(N:ℝ)^2:=by
  rw [canonical6_read N hN,Pair33Vector.external_read]
  have A:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  norm_num
  field_simp [A,pi_ne_zero]
 rw [E] at H
 apply H.congr
 intro S
 unfold unitMassiveTensorAmplitude
 ring

#print axioms measured_rawSq6
#print axioms canonical6_read
#print axioms normalized_tensor_primary6
end AdS5CFT4.Protected.MixedExchange.ThreeHook
