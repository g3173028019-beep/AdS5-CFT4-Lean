import AdS5CFT4.Gauge.KerrHopfJets
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! True EH density and the radial total derivative for the
five-dimensional Hopf reduction. Proper radial static frame;
this is not a claim that every time-dependent higher KK mode
has been truncated consistently. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real Matrix Finset
open scoped Matrix BigOperators
def vielbein(T X Y a:ℝ):Matrix Ix Ix ℝ:=coframe T X Y a
def metric(T X Y a:ℝ):Matrix Ix Ix ℝ:=(vielbein T X Y a).transpose*diagonal sign*vielbein T X Y a
theorem actual_vielbein_det(T X Y a:ℝ):(vielbein T X Y a).det=T*X^2*Y:=by
  have H:(vielbein T X Y a).IsLowerTriangular:=by
    intro i j hij
    change i<j at hij
    fin_cases i <;>fin_cases j <;>norm_num at hij <;>norm_num [vielbein,coframe]
  rw [det_of_isLowerTriangular _ H]
  norm_num [vielbein,coframe,Fin.prod_univ_succ]
  ring
theorem actual_metric_det(T X Y a:ℝ):(metric T X Y a).det= -(T*X^2*Y)^2:=by
  unfold metric
  rw [det_mul,det_mul,det_transpose,actual_vielbein_det,det_diagonal]
  norm_num [sign,Fin.prod_univ_succ]
  ring
theorem volume_density(A U V a:ℝ):
    sqrt (-(metric (exp A) (exp U) (exp V) a).det)=exp (A+2*U+V):=by
  rw [actual_metric_det,neg_neg,sqrt_sq (by positivity)]
  rw [←Real.exp_natCast_mul,←Real.exp_add,←Real.exp_add]
  norm_num
def volume(A U V:ℝ):ℝ:=exp (A+2*U+V)
def dilaton(U V:ℝ):ℝ:=exp (2*U+V)
def boundaryTerm(A U V A1 U1 V1:ℝ→ℝ)(r:ℝ):ℝ:=
  volume (A r) (U r) (V r)*(4*U1 r+2*V1 r)
theorem volume_jet {A U V:ℝ→ℝ}{s A1 U1 V1:ℝ}
    (DA:HasDerivAt A A1 s)(DU:HasDerivAt U U1 s)(DV:HasDerivAt V V1 s):
    HasDerivAt (fun s=>volume (A s) (U s) (V s)) (volume (A s) (U s) (V s)*(A1+2*U1+V1)) s:=
  ((DA.add (DU.const_mul 2)).add DV).exp
theorem work_jet {A U V A1 U1 V1:ℝ→ℝ}{s U2 V2:ℝ}
    (DA:HasDerivAt A (A1 s) s)(DU:HasDerivAt U (U1 s) s)(DV:HasDerivAt V (V1 s) s)
    (DU1:HasDerivAt U1 U2 s)(DV1:HasDerivAt V1 V2 s):
    HasDerivAt (boundaryTerm A U V A1 U1 V1)
      (volume (A s) (U s) (V s)*((A1 s+2*U1 s+V1 s)*(4*U1 s+2*V1 s)+4*U2+2*V2)) s:=by
  apply ((volume_jet DA DU DV).mul ((DU1.const_mul 4).add (DV1.const_mul 2))).congr_deriv
  simp only [Pi.add_apply]
  ring
def reduced(L A U V A1 U1 V1 A2 f:ℝ):ℝ:=
  volume A U V*(-2*A2-2*A1^2+8*exp (-2*U)-2*exp (2*V-4*U)+12/L^2+
    2*U1^2+4*U1*V1+f^2/2)
theorem actual_reduction {L:ℝ}{A U V a A1 U1 V1 b:ℝ→ℝ}{s A2 U2 V2 b1:ℝ}
    (DA:HasDerivAt A (A1 s) s)(DU:HasDerivAt U (U1 s) s)(DV:HasDerivAt V (V1 s) s)(Dg:HasDerivAt a (b s) s)
    (DA1:HasDerivAt A1 A2 s)(DU1:HasDerivAt U1 U2 s)(DV1:HasDerivAt V1 V2 s)(Db:HasDerivAt b b1 s):
    volume (A s) (U s) (V s)*
      (scalar (actualFrame A U V a A1 U1 V1 b s) (actualD A U V a A1 U1 V1 b s A2 U2 V2 b1)+12/L^2)+
      deriv (boundaryTerm A U V A1 U1 V1) s=
        reduced L (A s) (U s) (V s) (A1 s) (U1 s) (V1 s) A2 (exp (V s-A s)*b s):=by
  rw [actual_scalar_radial DA DU DV Dg DA1 DU1 DV1 Db,(work_jet DA DU DV DU1 DV1).deriv]
  unfold reduced
  have E:(exp (V s-2*U s))^2=exp (2*V s-4*U s):=by
    rw [←Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  rw [E]
  ring
theorem kinetic_shape(p χ:ℝ):2*((p-χ)/3)^2+4*((p-χ)/3)*((p+2*χ)/3)=2/3*p^2-2/3*χ^2:=by ring
#print axioms actual_metric_det
#print axioms volume_density
#print axioms actual_reduction
end AdS5CFT4.Gauge.KerrHopf
