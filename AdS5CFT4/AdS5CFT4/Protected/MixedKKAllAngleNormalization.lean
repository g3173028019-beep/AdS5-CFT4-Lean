import AdS5CFT4.Protected.MixedKKHookSewing
import AdS5CFT4.Protected.MixedKKSpinTwoMetric
import AdS5CFT4.Protected.MixedProcaNormalizedFour
import AdS5CFT4.Protected.MixedTensorNormalizedFour

/-! Relative and absolute full angular sewing for the *crossed*
(2,p)(2,p) massive vector and spin-two exchanges. The entire
original measured inverse metric is used, not the square of a
single selected polarization. External scalar norms here are the
sphere-two normalization constants; polarization factors remain
the actual homogeneous polynomials, not divided by their
Hermitian norm. Reduced-action cubic and kinetic factors are
the independently stated AF inputs used previously. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.AllAngle
open Real RoundFive ChiralKK MeasureTheory
open HookProjection
open scoped ComplexConjugate

def hookTensor(k:ℕ)(u v w z:Six):ℂ:=scalar u v*scalar w z*(scalar z v)^(k+1)*
 (scalar u w*scalar z v-scalar u z*scalar w v-((k:ℂ)+1)*scalar z w/((k:ℂ)+5)*scalar u v)
def hookCoeff(k:ℕ):ℝ:=(((k:ℝ)+2)/((k:ℝ)+5))^2*
 RoundFive.GeneralMoment.harmonicScale (k+2)*(((k:ℝ)+3)*((k+1).factorial:ℝ))/(sphereTwo 2*sphereTwo (k+3))
def hookRaw(k:ℕ)(u v w z:Six):ℂ:=
 angularSource k u v (HookProjection.representer k (bar w) (bar z))/
 ((sphereTwo 2*sphereTwo (k+3):ℝ):ℂ)

lemma hook_raw_read(k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 hookRaw k u v w z=(hookCoeff k:ℂ)*hookTensor k u v w z:=by
 rw [hookRaw,physical_full_sewing k _ _ _ _ hv hz]
 unfold hookCoeff hookTensor reprCoeff
 push_cast;ring

theorem hook_coefficient(k:ℕ):hookCoeff k=48*((k:ℝ)+2)/(π^3*((k:ℝ)+5)):=by
 unfold hookCoeff RoundFive.GeneralMoment.harmonicScale sphereTwo
 rw [show k+2+2=k+3+1 by omega,Nat.factorial_succ (k+3),show k+3=k+2+1 by omega,Nat.factorial_succ (k+2),show k+2=k+1+1 by omega,Nat.factorial_succ (k+1)]
 simp only [pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
 have A:(k.factorial:ℝ)≠0:=by positivity
 have B:0<((k:ℝ)+1):=by positivity
 have C:0<((k:ℝ)+2):=by positivity
 have D:0<((k:ℝ)+3):=by positivity
 have E:0<((k:ℝ)+4):=by positivity
 have F:0<((k:ℝ)+5):=by positivity
 have P:(0:ℝ)<(2:ℝ)^k:=by positivity
 norm_num
 field_simp [pi_ne_zero,A,B.ne',C.ne',D.ne',E.ne',F.ne',P.ne'] <;>ring

lemma hook_ratio(k:ℕ):hookCoeff k=4*VectorVertex.rawStrengthSq (k+1):=by
 rw [hook_coefficient,VectorVertex.measured_square]
 push_cast;ring

def hookCanonical(N k:ℕ)(u v w z:Six):ℂ:=
 let p:ℝ:=(k:ℝ)+3
 ((VectorVertex.AF_light 2 p (p-1)^2/(prefactor N*VectorVertex.scalarKinetic 2*
 VectorVertex.scalarKinetic p*VectorVertex.vectorKinetic (p-1)):ℝ):ℂ)*hookRaw k u v w z

theorem actual_hook_canonical(N k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 hookCanonical N k u v w z=(4*VectorVertex.canonicalSq N (k+1):ℝ)*hookTensor k u v w z:=by
 unfold hookCanonical;dsimp only
 rw [hook_raw_read k _ _ _ _ hv hz,hook_ratio]
 unfold VectorVertex.canonicalSq
 dsimp only
 push_cast
 ring

def hookPhysical(N k:ℕ)(u v w z:Six):ℂ:=
 (Witten.VectorExchange.Mixed.externalFactor (k+1):ℂ)*hookCanonical N k u v w z

theorem actual_hook_physical{N:ℕ}(hN:0<N)(k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 hookPhysical N k u v w z=
 ((2*((k:ℝ)+2)*((k:ℝ)+3)^2/(π^2*(N:ℝ)^2):ℝ):ℂ)*hookTensor k u v w z:=by
 rw [hookPhysical,actual_hook_canonical N k _ _ _ _ hv hz]
 calc _=((4*Witten.VectorExchange.Mixed.physicalFactor N (k+1):ℝ):ℂ)*hookTensor k u v w z:=by
       unfold Witten.VectorExchange.Mixed.physicalFactor;push_cast;ring
      _=_:=by rw [Witten.VectorExchange.Mixed.physical_factor N (k+1) hN];push_cast;ring

def spinTensor(n:ℕ)(u v w z:Six):ℂ:=scalar u v^2*scalar w z^2*scalar v z^n
def spinRaw(n:ℕ)(u v w z:Six):ℂ:=
 (∫s:S,conj (SpinTwo.representer n u v s)*SpinTwo.representer n (VectorVertex.bar6 w) (VectorVertex.bar6 z) s ∂angular)/
 ((sphereTwo 2*sphereTwo (n+2):ℝ):ℂ)
lemma spin_ratio(n:ℕ):sphereTwo (n+2)^2/sphereTwo n/(sphereTwo 2*sphereTwo (n+2))=SpinTwo.strengthSq n:=by
 rw [SpinTwo.angular_ratio]
 unfold sphereTwo
 norm_num [pow_add];push_cast
 have hp:0<(2:ℝ)^n:=by positivity
 field_simp [pi_ne_zero,hp.ne'] <;>ring

theorem actual_spin_raw(n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 spinRaw n u v w z=(SpinTwo.strengthSq n:ℂ)*spinTensor n u v w z:=by
 rw [spinRaw,SpinTwo.physical_sewing n _ _ _ _ hv hz,←spin_ratio]
 unfold spinTensor;push_cast;ring

def spinCanonical(N n:ℕ)(u v w z:Six):ℂ:=
 (((2*SpinTwo.AF_tensor 2 ((n:ℝ)+2) (n:ℝ))^2/
 (prefactor N*VectorVertex.scalarKinetic 2*VectorVertex.scalarKinetic ((n:ℝ)+2)*(1/2)):ℝ):ℂ)*spinRaw n u v w z

theorem actual_spin_canonical(N n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 spinCanonical N n u v w z=(SpinTwo.canonicalSq N n:ℂ)*spinTensor n u v w z:=by
 rw [spinCanonical,actual_spin_raw n _ _ _ _ hv hz,SpinTwo.canonicalSq]
 push_cast;ring

def spinPhysical(N n:ℕ)(u v w z:Six):ℂ:=
 ((Witten.VectorExchange.Mixed.externalFactor n/8:ℝ):ℂ)*spinCanonical N n u v w z
theorem actual_spin_physical{N:ℕ}(hN:0<N)(n:ℕ)(u v w z:Six)(hv:scalar v v=0)(hz:scalar z z=0):
 spinPhysical N n u v w z=
 ((((n:ℝ)+1)/(2*π^2*(N:ℝ)^2)):ℂ)*spinTensor n u v w z:=by
 rw [spinPhysical,actual_spin_canonical N n _ _ _ _ hv hz]
 have H:=Witten.Graviton.MixedTensor.physical_tensor_factor N n hN
 unfold Witten.Graviton.MixedTensor.tensorPhysicalFactor at H
 calc _=((SpinTwo.canonicalSq N n/8*Witten.VectorExchange.Mixed.externalFactor n:ℝ):ℂ)*spinTensor n u v w z:=by push_cast;ring
      _=_:=by rw [H];push_cast;rfl
#print axioms hook_coefficient
#print axioms actual_hook_canonical
#print axioms actual_hook_physical
#print axioms actual_spin_physical
end AdS5CFT4.Protected.MixedExchange.AllAngle
