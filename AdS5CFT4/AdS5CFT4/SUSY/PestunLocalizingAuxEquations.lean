import AdS5CFT4.SUSY.PestunActualSaddle
import AdS5CFT4.SUSY.PestunAuxTransportComplete
/-! Assembled actual stereographic source ε(x),ν_i(x)
obey all three original Pestun Eqs.2.27--2.29 with
the corrected common Spin(5) transport. These are
local frame identities; no global auxiliary-bundle
atlas/functional-integral theorem asserted. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 rootOmega omega omega_pos sqNorm omega_id)
lemma at_weight{r:ℝ}(R:0<r)(x:X4):
 rootOmega r x^2+(rootOmega r x/(2*r))^2*sqNorm (rotateY x)=1:=by
 rw [actual_rotate_norm,div_pow]
 unfold rootOmega
 rw [Real.sq_sqrt (omega_pos r x).le]
 have E:=omega_id R x
 have F:(2*r)^2=4*r^2:=by ring
 rw [F]
 field_simp [R.ne'];nlinarith only [E]
theorem actual_source_spatial_cross{r:ℝ}(R:0<r)(x:X4)(j:Fin 9)(i:Fin 7):
 bil (gam j) (epsWave r x) (nuWave r x i)=0:=by
 rw [actual_source_rotor,nuWave]
 exact actual_transported_cross _ _ _ (at_weight R x) j i
theorem actual_source_spatial_gram{r:ℝ}(R:0<r)(x:X4)(j:Fin 9)(i k:Fin 7):
 bil (gam j) (nuWave r x i) (nuWave r x k)=
 if i=k then bil (gam j) (epsWave r x) (epsWave r x) else 0:=by
 rw [actual_source_rotor,nuWave,nuWave]
 exact actual_transported_aux _ _ _ (at_weight R x) j i k
theorem actual_source_completeness{r:ℝ}(R:0<r)(x:X4):
 Matrix.vecMulVec (epsWave r x) (epsWave r x)+
 ∑i:Fin 7,Matrix.vecMulVec (nuWave r x i) (nuWave r x i)=
 (1/2:ℝ) • ((1:M)+∑j:Fin 9,bil (gam j) (epsWave r x) (epsWave r x) • gam j):=by
 simp_rw [actual_source_rotor,nuWave]
 exact actual_transported_completeness _ _ _ (at_weight R x)
#print axioms actual_source_spatial_cross
#print axioms actual_source_spatial_gram
#print axioms actual_source_completeness
end AdS5CFT4.SUSY.PestunLocal
