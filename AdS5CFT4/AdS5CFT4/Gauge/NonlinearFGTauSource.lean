import AdS5CFT4.Gauge.MarginalFGPaneitz
import AdS5CFT4.Protected.TauSigmaMetric
/-! The two real nonlinear upper-half-plane scalar sources, in
a normal orthonormal chart. Actual target action is the original
IIB −(|da|²+|db|²)/(2b²), b>0; the 5d two-derivative product
truncation with G3=0 is the physical input. At leading FG order
tangential derivative contractions survive, while radial
normalizable scalar jets do not enter the leading equation.
The tension vector contains the physical nonlinear target
Christoffel connection, not a pair of arbitrary Laplacians. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonlinearFG
open Real Matrix Finset
open AdS5CFT4.Gauge.GravitonCubic (I M)
open AdS5CFT4.Gauge.MarginalFG (dot)
open scoped BigOperators
def targetMetric(b:ℝ)(i j:Fin 2):ℝ:=if i=j then 1/b^2 else 0
def targetConn(b:ℝ)(k i j:Fin 2):ℝ:=
  if k=0 then (if i=0∧j=1 ∨ i=1∧j=0 then -1/b else 0)
  else (if i=0∧j=0 then 1/b else if i=1∧j=1 then -1/b else 0)
def targetD(b:ℝ)(i j:Fin 2):ℝ:=if i=j then -2/b^3 else 0
theorem actual_target_jet {b:ℝ}(bp:0<b)(i j:Fin 2):
    HasDerivAt (fun t=>targetMetric t i j) (targetD b i j) b:=by
  by_cases E:i=j
  · simp only [targetMetric,targetD,E,if_true]
    apply ((hasDerivAt_const b (1:ℝ)).div (hasDerivAt_pow 2 b) (pow_ne_zero _ bp.ne')).congr_deriv
    field_simp [bp.ne'];ring
  · simp [targetMetric,targetD,E];exact hasDerivAt_const _ _
def targetPartial(b:ℝ)(i j k:Fin 2):ℝ:=if i=1 then targetD b j k else 0
def gammaTarget(b:ℝ)(k i j:Fin 2):ℝ:=∑l:Fin 2,(if k=l then b^2 else 0)/2*
    (targetPartial b i l j+targetPartial b j i l-targetPartial b l i j)
theorem actual_target_connection {b:ℝ}(bp:0<b)(k i j:Fin 2):
    gammaTarget b k i j=targetConn b k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [gammaTarget,targetConn,targetPartial,targetD,Fin.sum_univ_two] <;>
    field_simp [bp.ne'] <;>ring
def targetGrad(p q:I→ℝ)(i:I)(a:Fin 2):ℝ:=if a=0 then p i else q i
def sourceStress(b:ℝ)(p q:I→ℝ):M:=fun i j=>(p i*p j+q i*q j)/b^2
def actualStress(b:ℝ)(p q:I→ℝ)(i j:I):ℝ:=
    ∑a:Fin 2,∑c:Fin 2,targetMetric b a c*targetGrad p q i a*targetGrad p q j c
theorem actual_measured_stress(b:ℝ)(p q:I→ℝ)(i j:I):
    actualStress b p q i j=sourceStress b p q i j:=by
  simp [actualStress,sourceStress,targetMetric,targetGrad,Fin.sum_univ_two];ring
def tensionA(b dA:ℝ)(p q:I→ℝ):ℝ:=dA-2*dot p q/b
def tensionB(b dB:ℝ)(p q:I→ℝ):ℝ:=dB+(dot p p-dot q q)/b
theorem actual_tension {b:ℝ}(bp:0<b)(p q:I→ℝ)(dA dB:ℝ):
    (dA+∑i:I,∑a:Fin 2,∑c:Fin 2,gammaTarget b 0 a c*targetGrad p q i a*targetGrad p q i c)=tensionA b dA p q∧
    (dB+∑i:I,∑a:Fin 2,∑c:Fin 2,gammaTarget b 1 a c*targetGrad p q i a*targetGrad p q i c)=tensionB b dB p q:=by
  simp_rw [actual_target_connection bp]
  constructor <;>simp [tensionA,tensionB,dot,targetConn,targetGrad,Fin.sum_univ_two,Fin.sum_univ_four] <;>ring
theorem actual_leading_sigma {b a2 b2 dA dB:ℝ}(p q:I→ℝ)
    (E1:-4*a2+tensionA b dA p q=0)(E2:-4*b2+tensionB b dB p q=0):
    a2=tensionA b dA p q/4∧b2=tensionB b dB p q/4:=by constructor <;>linarith
def effectiveRic(Ric:M)(b:ℝ)(p q:I→ℝ):M:=Ric-(1/2:ℝ)•sourceStress b p q
def tensionNorm(b dA dB:ℝ)(p q:I→ℝ):ℝ:=
    ((tensionA b dA p q)^2+(tensionB b dB p q)^2)/b^2
#print axioms actual_target_connection
#print axioms actual_measured_stress
#print axioms actual_tension
end AdS5CFT4.Gauge.NonlinearFG
