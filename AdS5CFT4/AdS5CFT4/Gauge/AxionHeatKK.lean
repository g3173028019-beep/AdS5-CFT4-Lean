import AdS5CFT4.Gauge.AxionPlasmaGeometry
import Mathlib.LinearAlgebra.Matrix.Block
/-! Longitudinal thermal perturbations use the AXION direction
as the KK fibre, unlike transverse shear. Exact local metric and
axion gradients therefore yield a genuine Stückelberg mass.
The standard two-derivative EH spacelike KK vector term is the
specified gravitational reduction input; its contractions are
checked explicitly on the physical five-dimensional metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat
open Matrix Real
abbrev I:=Fin 5
def frame(bR bT:ℝ):Matrix I I ℝ:=!![1,0,0,0,0;0,1,0,0,0;bR,bT,1,0,0;0,0,0,1,0;0,0,0,0,1]
def diagM(n z w:ℝ):Matrix I I ℝ:=Matrix.diagonal ![1,-n^2,z^2,w^2,w^2]
def metric(n z w bR bT:ℝ):Matrix I I ℝ:=
  !![1+z^2*bR^2,z^2*bR*bT,z^2*bR,0,0;
      z^2*bT*bR,-n^2+z^2*bT^2,z^2*bT,0,0;
      z^2*bR,z^2*bT,z^2,0,0;
      0,0,0,w^2,0;0,0,0,0,w^2]
def inverse(n z w bR bT:ℝ):Matrix I I ℝ:=
  !![1,0,-bR,0,0;0,-1/n^2,bT/n^2,0,0;
    -bR,bT/n^2,1/z^2+bR^2-bT^2/n^2,0,0;
    0,0,0,1/w^2,0;0,0,0,0,1/w^2]

theorem actual_metric(n z w bR bT:ℝ):
    metric n z w bR bT=(frame bR bT)ᵀ*diagM n z w*frame bR bT:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [metric,frame,diagM,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.diagonal] <;>ring <;>simp
theorem actual_inverse {n z w:ℝ}(N:n≠0)(Z:z≠0)(W:w≠0)(bR bT:ℝ):
    metric n z w bR bT*inverse n z w bR bT=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [metric,inverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>field_simp [N,Z,W] <;>ring
theorem frame_det(bR bT:ℝ):(frame bR bT).det=1:=by
  have L:(frame bR bT).IsLowerTriangular:=by
    intro i j H;change i<j at H;fin_cases i <;>fin_cases j <;>norm_num at H <;>norm_num [frame]
  rw [Matrix.det_of_isLowerTriangular _ L]
  norm_num [Fin.prod_univ_succ,frame]
theorem actual_volume {n z w:ℝ}(N:0<n)(Z:0<z)(W:0<w)(bR bT:ℝ):
    sqrt (-(metric n z w bR bT).det)=n*z*w^2:=by
  rw [actual_metric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,frame_det,one_mul,mul_one]
  have D:(diagM n z w).det= -(n*z*w^2)^2:=by unfold diagM;rw [Matrix.det_diagonal];norm_num [Fin.prod_univ_succ];ring
  rw [D,neg_neg,sqrt_sq (by positivity)]

def axGradient(a p q:ℝ):I→ℝ:=![p,q,a,0,0]
def scalarNorm(n z w bR bT:ℝ)(g:I→ℝ):ℝ:=∑i:I,∑j:I,inverse n z w bR bT i j*g i*g j
theorem actual_axion_norm(n z w bR bT a p q:ℝ):
    scalarNorm n z w bR bT (axGradient a p q)=
      a^2/z^2+(p-a*bR)^2-(q-a*bT)^2/n^2:=by
  norm_num [scalarNorm,inverse,axGradient,Fin.sum_univ_succ];ring

def twoform(e:ℝ):Matrix I I ℝ:=!![0,e,0,0,0;-e,0,0,0,0;0,0,0,0,0;0,0,0,0,0;0,0,0,0,0]
def formNorm(n z w bR bT e:ℝ):ℝ:=
  ∑i:I,∑j:I,∑u:I,∑v:I,twoform e i j*inverse n z w bR bT i u*inverse n z w bR bT j v*twoform e u v
theorem actual_F_norm(n z w bR bT e:ℝ):
    formNorm n z w bR bT e= -2*e^2/n^2:=by
  norm_num [formNorm,twoform,inverse,Fin.sum_univ_succ];ring

def Kpoint(n z w:ℝ):ℝ:=z^3*w^2/n
def Ypoint(n z w φ:ℝ):ℝ:=n*z*w^2*exp (2*φ)
def rawLagrangian(n z w φ bR bT a p q e:ℝ):ℝ:=
  -sqrt (-(metric n z w bR bT).det)*
    (z^2*formNorm n z w bR bT e/4+exp (2*φ)*scalarNorm n z w bR bT (axGradient a p q)/2)
theorem actual_lagrangian {n z w:ℝ}(N:0<n)(Z:0<z)(W:0<w)(φ bR bT a p q e:ℝ):
    rawLagrangian n z w φ bR bT a p q e=
      Kpoint n z w*e^2/2-Ypoint n z w φ*(p-a*bR)^2/2+
       Ypoint n z w φ*(q-a*bT)^2/(2*n^2)-Ypoint n z w φ*a^2/(2*z^2):=by
  unfold rawLagrangian Kpoint Ypoint
  rw [actual_volume N Z W,actual_F_norm,actual_axion_norm]
  field_simp [N.ne',Z.ne'] <;>ring

theorem actual_source_variations {n z w:ℝ}(N:0<n)(Z:0<z)(W:0<w)(φ bR bT a p q e:ℝ):
    HasDerivAt (fun e=>rawLagrangian n z w φ bR bT a p q e) (Kpoint n z w*e) e∧
    HasDerivAt (fun bR=>rawLagrangian n z w φ bR bT a p q e)
      (a*Ypoint n z w φ*(p-a*bR)) bR∧
    HasDerivAt (fun bT=>rawLagrangian n z w φ bR bT a p q e)
      (-(a*Ypoint n z w φ*(q-a*bT))/n^2) bT:=by
  simp_rw [actual_lagrangian N Z W]
  constructor
  · have H:=((hasDerivAt_id e).fun_pow 2).const_mul (Kpoint n z w/2)
    convert ((((H.sub_const (Ypoint n z w φ*(p-a*bR)^2/2)).const_add
        (Ypoint n z w φ*(q-a*bT)^2/(2*n^2))).sub_const (Ypoint n z w φ*a^2/(2*z^2)))) using 1
    · funext x;simp only [id_eq];ring
    · norm_num;ring
  constructor
  · have H:=((((hasDerivAt_id bR).const_mul a).const_sub p).fun_pow 2).const_mul (Ypoint n z w φ/2)
    convert ((((H.const_sub (Kpoint n z w*e^2/2)).add_const
        (Ypoint n z w φ*(q-a*bT)^2/(2*n^2))).sub_const (Ypoint n z w φ*a^2/(2*z^2)))) using 1
    · funext x;simp only [id_eq];ring
    · norm_num;ring
  · have H:=((((hasDerivAt_id bT).const_mul a).const_sub q).fun_pow 2).const_mul (Ypoint n z w φ/(2*n^2))
    convert ((H.const_add (Kpoint n z w*e^2/2-Ypoint n z w φ*(p-a*bR)^2/2)).sub_const
        (Ypoint n z w φ*a^2/(2*z^2))) using 1
    · funext x;simp only [id_eq];ring
    · norm_num;ring

#print axioms actual_metric
#print axioms actual_axion_norm
#print axioms actual_source_variations
end AdS5CFT4.Gauge.AxionHeat
