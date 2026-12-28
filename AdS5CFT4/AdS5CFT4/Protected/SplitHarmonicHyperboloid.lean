import AdS5CFT4.Protected.SplitHarmonicGreenIdentity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Physical H⁵ radial scalar operator from the actual
hyperboloid in ℝ^{1,5}. An independent unit angular frame
at the S⁴ point is used only to read the metric determinant;
the split harmonic's radial derivative was already proved
from the boundary convolution. -/
noncomputable section
namespace AdS5CFT4.Protected.SplitH
open Real Complex Matrix Finset
open scoped BigOperators Topology
abbrev Vec5:=Fin 5→ℝ
abbrev Vec6:=Fin 6→ℝ
def dot5(x y:Vec5):ℝ:=∑i,x i*y i
def lorDot(x y:Vec6):ℝ:= -x 0*y 0+∑i:Fin 5,x i.succ*y i.succ
def hPoint(u:ℝ)(n:Vec5):Vec6:=Fin.cases (Real.cosh u) (fun i=>Real.sinh u*n i)
def radialVec(u:ℝ)(n:Vec5):Vec6:=Fin.cases (Real.sinh u) (fun i=>Real.cosh u*n i)
def angleVec(u:ℝ)(e:Vec5):Vec6:=Fin.cases 0 (fun i=>Real.sinh u*e i)
lemma hpoint_norm(u:ℝ)(n:Vec5)(hn:dot5 n n=1):
    lorDot (hPoint u n) (hPoint u n)= -1:=by
  unfold lorDot hPoint
  simp only [Fin.cases_zero,Fin.cases_succ]
  have E:∑i:Fin 5,Real.sinh u*n i*(Real.sinh u*n i)=Real.sinh u^2*dot5 n n:=by
    unfold dot5
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E,hn,mul_one]
  linarith [Real.cosh_sq_sub_sinh_sq u]
lemma hpoint_radial_jet(u:ℝ)(n:Vec5)(i:Fin 6):HasDerivAt (fun x=>hPoint x n i) (radialVec u n i) u:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact Real.hasDerivAt_cosh u
  · exact (Real.hasDerivAt_sinh u).mul_const (n j)
def angularArc(n e:Vec5)(t:ℝ):Vec5:=fun i=>Real.cos t*n i+Real.sin t*e i
lemma angular_arc_unit(n e:Vec5)(hn:dot5 n n=1)(he:dot5 e e=1)(h0:dot5 n e=0)(t:ℝ):
    dot5 (angularArc n e t) (angularArc n e t)=1:=by
  have H:dot5 (angularArc n e t) (angularArc n e t)=Real.cos t^2*dot5 n n+
      2*Real.cos t*Real.sin t*dot5 n e+Real.sin t^2*dot5 e e:=by
    unfold angularArc dot5
    simp_rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _;ring
  rw [H,hn,he,h0,mul_one,mul_zero,add_zero]
  linarith [Real.sin_sq_add_cos_sq t]
lemma hpoint_angular_jet(u:ℝ)(n e:Vec5)(i:Fin 6):
    HasDerivAt (fun t:ℝ=>hPoint u (angularArc n e t) i) (angleVec u e i) 0:=by
  refine Fin.cases ?_ (fun j=>?_) i
  · exact hasDerivAt_const 0 _
  · have H:=(((Real.hasDerivAt_cos 0).mul_const (n j)).add ((Real.hasDerivAt_sin 0).mul_const (e j))).const_mul (Real.sinh u)
    simpa [hPoint,angularArc,angleVec] using H
lemma radial_length(u:ℝ)(n:Vec5)(hn:dot5 n n=1):lorDot (radialVec u n) (radialVec u n)=1:=by
  unfold lorDot radialVec
  simp only [Fin.cases_zero,Fin.cases_succ]
  have E:∑i:Fin 5,Real.cosh u*n i*(Real.cosh u*n i)=Real.cosh u^2*dot5 n n:=by
    unfold dot5
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E,hn,mul_one]
  linarith [Real.cosh_sq_sub_sinh_sq u]
lemma radial_angular(u:ℝ)(n e:Vec5)(h0:dot5 n e=0):lorDot (radialVec u n) (angleVec u e)=0:=by
  unfold lorDot radialVec angleVec
  simp only [Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
  have E:∑i:Fin 5,Real.cosh u*n i*(Real.sinh u*e i)=Real.cosh u*Real.sinh u*dot5 n e:=by
    unfold dot5
    rw [Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [E,h0,mul_zero]
lemma angular_angular(u:ℝ)(e f:Vec5):
    lorDot (angleVec u e) (angleVec u f)=Real.sinh u^2*dot5 e f:=by
  unfold lorDot angleVec dot5
  simp only [Fin.cases_zero,Fin.cases_succ,neg_zero,mul_zero,zero_add]
  rw [Finset.mul_sum];apply sum_congr rfl;intro i _;ring
lemma lorDot_symm(x y:Vec6):lorDot x y=lorDot y x:=by
  unfold lorDot;congr 1
  · ring
  · apply sum_congr rfl;intro i _;ring
def geodesicFrame(u:ℝ)(n:Vec5)(e:Fin 4→Vec5):Fin 5→Vec6:=
  Fin.cases (radialVec u n) (fun i=>angleVec u (e i))
def frameMetric(u:ℝ)(n:Vec5)(e:Fin 4→Vec5):Matrix (Fin 5) (Fin 5) ℝ:=
  fun i j=>lorDot (geodesicFrame u n e i) (geodesicFrame u n e j)
theorem actual_geodesic_metric(u:ℝ)(n:Vec5)(e:Fin 4→Vec5)
    (hn:dot5 n n=1)(h0:∀i,dot5 n (e i)=0)(he:∀i j,dot5 (e i) (e j)=if i=j then 1 else 0):
    frameMetric u n e=Matrix.diagonal (Fin.cases 1 (fun _:Fin 4=>Real.sinh u^2)):=by
  ext i j
  refine Fin.cases ?_ (fun a=>?_) i <;> refine Fin.cases ?_ (fun b=>?_) j
  · simp [frameMetric,geodesicFrame,radial_length u n hn]
  · simp [frameMetric,geodesicFrame,radial_angular u n (e b) (h0 b),Matrix.diagonal_apply,Ne.symm (Fin.succ_ne_zero b)]
  · simp [frameMetric,geodesicFrame,lorDot_symm (angleVec u (e a)) (radialVec u n),radial_angular u n (e a) (h0 a)]
  · unfold frameMetric
    simp only [geodesicFrame,Fin.cases_succ,angular_angular,he,Matrix.diagonal_apply,Fin.succ_inj]
    by_cases H:a=b<;>simp [H]
theorem actual_radial_density(u:ℝ)(n:Vec5)(e:Fin 4→Vec5)
    (hn:dot5 n n=1)(h0:∀i,dot5 n (e i)=0)(he:∀i j,dot5 (e i) (e j)=if i=j then 1 else 0):
    Real.sqrt (frameMetric u n e).det=Real.sinh u^4:=by
  rw [actual_geodesic_metric u n e hn h0 he,Matrix.det_diagonal,Fin.prod_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  rw [←pow_mul,show 2*4=4*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
#print axioms hpoint_radial_jet
#print axioms hpoint_angular_jet
#print axioms actual_geodesic_metric
#print axioms actual_radial_density
end AdS5CFT4.Protected.SplitH
