import AdS5CFT4.Protected.TauKKCurrentAngular
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! The exact two-dimensional coordinate block of the single SO(2)
fibre metric g dx²+h(dθ+Bdx)². Its inverse acts on the original
complex coordinate gradients, not an independently assigned gauge
charge. The other diagonal directions of the original selected
round compactification do not depend on B. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open Matrix Complex RoundFive PenroseSphere MeasureTheory
open scoped Matrix ComplexConjugate

def metric(g h B:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![g+h*B^2,h*B;h*B,h]
def inverseMetric(g h B:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![g⁻¹,-B/g;-B/g,h⁻¹+B^2/g]
lemma actual_metric_det(g h B:ℝ):(metric g h B).det=g*h:=by
 rw [Matrix.det_fin_two];simp [metric];ring
theorem actual_metric_inverse{g h:ℝ}(hg:g≠0)(hh:h≠0)(B:ℝ):
 metric g h B*inverseMetric g h B=1:=by
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [metric,inverseMetric,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply] <;>
 field_simp [hg,hh] <;>ring

def originalPair(g h B:ℝ)(u v:Fin 2→ℂ):ℂ:=
 ∑ i:Fin 2,∑ j:Fin 2,(inverseMetric g h B i j:ℂ)*conj (u i)*v j

theorem actual_inverse_pair(g h B:ℝ)(d a e b:ℂ):
 originalPair g h B ![d,a] ![e,b]=
 (g⁻¹:ℝ)*conj (d-(B:ℂ)*a)*(e-(B:ℂ)*b)+(h⁻¹:ℝ)*conj a*b:=by
 simp [originalPair,inverseMetric,Fin.sum_univ_two,map_sub,map_mul,Complex.conj_ofReal,
    div_eq_mul_inv,mul_assoc]
 ring

/-- The actual charge from differentiating the original scalar
harmonic's angular dependence appears in the original inverse
metric contraction; the strictly angular part is B-independent. -/
theorem actual_fibre_pair(g h B:ℝ)(k:ℕ)(X:T)(f d v e:ℂ):
 originalPair g h B
  ![d*wave k 0 0 X, f*deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0]
  ![e*wave k 0 0 X, v*deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0]=
 (g⁻¹:ℝ)*conj (horizontal k X B f d)*horizontal k X B v e+
 (h⁻¹:ℝ)*conj (f*deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0)*
 (v*deriv (fun t:ℝ=>wave k 0 0 (rotate t X)) 0):=by
 rw [actual_inverse_pair];unfold horizontal;simp only [mul_assoc]

#print axioms actual_metric_det
#print axioms actual_metric_inverse
#print axioms actual_fibre_pair
end AdS5CFT4.Protected.KK.TauCurrent
