import AdS5CFT4.SUSY.HooftLineSphereChart
/-! Real flat transverse three-space chart x=r n(u,φ), actual
metric and volume, with the fourth direction the line coordinate t.
The Weyl scaling by r⁻² gives the real Euclidean AdS2×S²
line-defect geometry. No independently chosen AdS2 radial measure. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.HooftLine
def position(r u φ:ℝ):Fin 3→ℝ:=fun i=>r*n u φ i
theorem actual_position_r(r u φ:ℝ)(i:Fin 3):
 HasDerivAt (fun x=>position x u φ i) (n u φ i) r:=by
 simpa only [position,id_eq,one_mul] using (hasDerivAt_id r).mul_const (n u φ i)
theorem actual_position_u(r:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ)(i:Fin 3):
 HasDerivAt (fun x=>position r x φ i) (r*nu u φ i) u:=(actual_u_deriv hu hv φ i).const_mul r
theorem actual_position_φ(r u φ:ℝ)(i:Fin 3):
 HasDerivAt (fun x=>position r u x i) (r*np u φ i) φ:=(actual_φ_deriv u φ i).const_mul r
def Dpos(r u φ:ℝ)(i:Fin 3):Fin 3→ℝ:=if i=0 then n u φ else if i=1 then r • nu u φ else r • np u φ
def spatialGram(r u φ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=Matrix.of fun i j=>dot3 (Dpos r u φ i) (Dpos r u φ j)
lemma dot3_left_smul(c:ℝ)(x y:Fin 3→ℝ):dot3 (c • x) y=c*dot3 x y:=by
 simp [dot3,Finset.mul_sum,smul_eq_mul,mul_assoc]
lemma dot3_right_smul(c:ℝ)(x y:Fin 3→ℝ):dot3 x (c • y)=c*dot3 x y:=by
 rw [dot_symm x, dot3_left_smul,dot_symm y x]
theorem actual_spatial_metric(r:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 spatialGram r u φ=Matrix.diagonal ![1,r^2/w u,4*r^2*w u]:=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [spatialGram,Dpos,Matrix.diagonal_apply,dot3_left_smul,dot3_right_smul,
  radius_dot hu hv,radial_u_orth hu hv,radial_φ_orth,tangent_orth,metric_u hu hv,metric_φ hu hv,
  dot_symm (nu u φ) (n u φ),dot_symm (np u φ) (n u φ),dot_symm (np u φ) (nu u φ)] <;>ring
theorem actual_spatial_det(r:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 (spatialGram r u φ).det=4*r^4:=by
 rw [actual_spatial_metric r hu hv,Matrix.det_diagonal]
 simp [Fin.prod_univ_three]
 field_simp [(wpos hu hv).ne'] <;>ring
theorem actual_flat_measure(r:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 sqrt (spatialGram r u φ).det=2*r^2:=by
 rw [actual_spatial_det r hu hv,show (4*r^4:ℝ)=(2*r^2)^2 by ring,Real.sqrt_sq (by positivity)]
def flatMetric(r u φ:ℝ):Matrix (Option (Fin 3)) (Option (Fin 3)) ℝ:=
 Matrix.of fun i j=>match i,j with
 | none,none=>1
 | some a,some b=>spatialGram r u φ a b
 | _,_=>0
def weylCoefficients(r u:ℝ):Option (Fin 3)→ℝ
 | none=>1/r^2
 | some i=>![1/r^2,1/w u,4*w u] i
theorem actual_weyl_metric{r u:ℝ}(hr:r≠0)(hu:0<u)(hv:u<1)(φ:ℝ):
 r⁻¹^2 • flatMetric r u φ=Matrix.diagonal (weylCoefficients r u):=by
 ext i j
 rw [Matrix.smul_apply,smul_eq_mul,flatMetric,Matrix.of_apply,Matrix.diagonal_apply]
 rcases i with (_|i)<;>rcases j with (_|j)
 all_goals try fin_cases i
 all_goals try fin_cases j
 all_goals simp [actual_spatial_metric r hu hv,Matrix.diagonal_apply,weylCoefficients]
 all_goals field_simp [hr,(wpos hu hv).ne'] <;>ring
#print axioms actual_position_u
#print axioms actual_spatial_metric
#print axioms actual_flat_measure
#print axioms actual_weyl_metric
end AdS5CFT4.SUSY.HooftLine
