import AdS5CFT4.Protected.ChargeThreeHookSingleVertex
import AdS5CFT4.Protected.ChargeThreeMassiveVectorMellin
import AdS5CFT4.Protected.ChargeThreeVectorOPE

/-! Selected actual 3333 massive-vector pole normalization.
The input AF cubic coefficient is the same standard 10d reduction
formula previously used for the independently checked mixed 22pp
exchange. The new original 33 angular current and genuine degree-3
vector norm give its own absolute canonical squared coupling.
The k=3 A branch is distinct from the higher C-vector at the same
angular harmonic degree. This is one selected polarization, not the
complete 3333 supergravity amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open Real RoundFive HookProjection Witten.Contact.Four.Unequal
open VectorVertex ChiralKK
open Witten.VectorExchange.Mixed.MellinRead (C0)
open Filter
open scoped Topology

lemma selected_AF:
 AF_light 3 3 1=80 ∧ AF_heavy 3 3 1=0 ∧ AF_light 3 3 3=96 ∧ AF_heavy 3 3 3=0 ∧
 AF_light 3 3 5=0 ∧ AF_heavy 3 3 5=0:=by norm_num [AF_light,AF_heavy,sumK,alpha3]

def rawSq5:ℝ:=(spherePair (hook3 ep em) (angularOne ep em)).re^2/
 ((normScalar 3 ep).re*(normScalar 3 em).re*(spherePair (hook3 ep em) (hook3 ep em)).re)
theorem measured_rawSq5:rawSq5=15/π^3:=by
 obtain ⟨_,_,E,_,_,_,F,_,_,_⟩:=balancing
 unfold rawSq5
 rw [exact_selected_cubic,normScalar_read _ _ tests.1,normScalar_read _ _ tests.2.1,E,F,selected_hook_norm]
 unfold sphereTwo
 push_cast
 norm_num
 have X:((Real.pi:ℂ)^3).re=Real.pi^3:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
 rw [X]
 field_simp [pi_ne_zero]
 ring

def canonical5(N:ℕ):ℝ:=AF_light 3 3 3^2*rawSq5/
 (prefactor N*(scalarKinetic 3)^2*vectorKinetic 3)
theorem canonical5_read(N:ℕ)(hN:0<N):canonical5 N=48*π^2/(N:ℝ)^2:=by
 unfold canonical5
 rw [selected_AF.2.2.1,measured_rawSq5]
 unfold prefactor scalarKinetic vectorKinetic
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 norm_num
 field_simp [pi_ne_zero,H]
 ring

def unitMassiveAmplitude(N:ℕ)(S T:ℝ):ℝ:=canonical5 N*Pair33Vector.external 0*Pair33Vector.Massive.along5 3 S T
theorem normalized_selected_primary(N:ℕ)(hN:0<N)(T:ℝ):
 Tendsto (fun S:ℝ=>(4-S)*unitMassiveAmplitude N S T) (𝓝[<]4)
 (𝓝 (18*(T-4)/(N:ℝ)^2)):=by
 have H:=(Pair33Vector.Massive.actual_primary5 3 T).const_mul (canonical5 N*Pair33Vector.external 0)
 have E:canonical5 N*Pair33Vector.external 0*(3*C0 3/2*(T-3-1))=18*(T-4)/(N:ℝ)^2:=by
  rw [canonical5_read N hN,Pair33Vector.external_read]
  unfold C0
  simp only [show Gamma 3=2 by simpa using Gamma_nat_eq_factorial 2]
  have A:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
  norm_num
  field_simp [pi_ne_zero,A]
  ring
 rw [E] at H
 apply H.congr
 intro S
 unfold unitMassiveAmplitude
 ring

#print axioms measured_rawSq5
#print axioms canonical5_read
#print axioms normalized_selected_primary
end AdS5CFT4.Protected.MixedExchange.ThreeHook
