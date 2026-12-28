import AdS5CFT4.Gauge.AxionPlasmaGeometry
import Mathlib.LinearAlgebra.Matrix.Block
/-! Actual homogeneous shear with transverse Killing fibre x:
ds²=dρ²−n²dt²+z²dZ²+w²(dx+ψ dZ)²+h²dy².
The fibre choice is important: the axion is χ=a Z, so its inverse
metric norm and original scalar action are exactly unaffected by ψ.
The EH Kaluza-vector kinetic term −g_xx F²/4 is the explicit
two-derivative reduction input (Rebhan--Steineder arXiv:1110.6825v3
eqs. 9--11); its metric and field contractions are actual here. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma.Shear
open Matrix Real
abbrev I5:=Fin 5
def frame(ψ:ℝ):Matrix I5 I5 ℝ:=!![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0;0,0,ψ,1,0;0,0,0,0,1]
def diagonal(n z w h:ℝ):Matrix I5 I5 ℝ:=Matrix.diagonal ![1,-n^2,z^2,w^2,h^2]
def metric(n z w h ψ:ℝ):Matrix I5 I5 ℝ:=
  !![1,0,0,0,0;0,-n^2,0,0,0;0,0,z^2+w^2*ψ^2,w^2*ψ,0;
    0,0,w^2*ψ,w^2,0;0,0,0,0,h^2]
def inverse(n z w h ψ:ℝ):Matrix I5 I5 ℝ:=
  !![1,0,0,0,0;0,-1/n^2,0,0,0;0,0,1/z^2,-ψ/z^2,0;
    0,0,-ψ/z^2,1/w^2+ψ^2/z^2,0;0,0,0,0,1/h^2]
theorem actual_pullback(n z w h ψ:ℝ):metric n z w h ψ=(frame ψ)ᵀ*diagonal n z w h*frame ψ:=by
  ext i j
  fin_cases i <;>fin_cases j <;>norm_num [metric,frame,diagonal,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.diagonal] <;>ring
theorem actual_inverse {n z w h:ℝ}(nn:n≠0)(zn:z≠0)(wn:w≠0)(hn:h≠0)(ψ:ℝ):metric n z w h ψ*inverse n z w h ψ=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [metric,inverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>field_simp [nn,zn,wn,hn] <;>ring
theorem frame_det(ψ:ℝ):(frame ψ).det=1:=by
  have L:(frame ψ).IsLowerTriangular:=by
    intro i j H
    fin_cases i <;>fin_cases j <;>norm_num at H <;>norm_num [frame]
  rw [Matrix.det_of_isLowerTriangular (frame ψ) L]
  norm_num [Fin.prod_univ_succ,frame]
theorem actual_volume {n z w h:ℝ}(np:0<n)(zp:0<z)(wp:0<w)(hp:0<h)(ψ:ℝ):
    sqrt (-(metric n z w h ψ).det)=n*z*w*h:=by
  rw [actual_pullback,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,frame_det,one_mul,mul_one]
  have D:(diagonal n z w h).det= -(n*z*w*h)^2:=by
    unfold diagonal;rw [Matrix.det_diagonal];norm_num [Fin.prod_univ_succ];ring
  rw [D,neg_neg,sqrt_sq_eq_abs,abs_of_pos (by positivity)]
def scalarDerivative(d:ℝ)(i:I5):ℝ:=if i=0 then d else 0
def axDerivative(a:ℝ)(i:I5):ℝ:=if i=2 then a else 0
def norm(n z w h ψ:ℝ)(v:I5→ℝ):ℝ:=∑i:I5,∑j:I5,inverse n z w h ψ i j*v i*v j
theorem exact_scalar_decoupling(n z w h ψ d a:ℝ):
    norm n z w h ψ (scalarDerivative d)=d^2 ∧
    norm n z w h ψ (axDerivative a)=a^2/z^2:=by
  constructor <;>norm_num [norm,inverse,scalarDerivative,axDerivative,Fin.sum_univ_succ] <;>ring
def axSpectator(a:ℝ)(i:I5):ℝ:=if i=4 then a else 0
theorem exact_spectator_decoupling(n z w h ψ a:ℝ):
    norm n z w h ψ (axSpectator a)=a^2/h^2:=by
  norm_num [norm,inverse,axSpectator,Fin.sum_univ_succ];ring
def twoform(v p:ℝ):Matrix I5 I5 ℝ:=
  !![0,0,p,0,0;0,0,v,0,0;-p,-v,0,0,0;0,0,0,0,0;0,0,0,0,0]
def kineticNorm(n z w h ψ v p:ℝ):ℝ:=
    ∑i:I5,∑j:I5,∑a:I5,∑b:I5,twoform v p i j*inverse n z w h ψ i a*inverse n z w h ψ j b*twoform v p a b
theorem actual_fibre_kinetic(n z w h ψ v p:ℝ):
    kineticNorm n z w h ψ v p=2*(p^2/z^2-v^2/(n^2*z^2)):=by
  norm_num [kineticNorm,twoform,inverse,Fin.sum_univ_succ]
  ring
def density(n z w h ψ v p:ℝ):ℝ:= -(sqrt (-(metric n z w h ψ).det))*w^2*kineticNorm n z w h ψ v p/4
theorem actual_shear_density {n z w h:ℝ}(np:0<n)(zp:0<z)(wp:0<w)(hp:0<h)(ψ v p:ℝ):
    density n z w h ψ v p= -(n*w^3*h/z)/2*(p^2-v^2/n^2):=by
  unfold density
  rw [actual_volume np zp wp hp,actual_fibre_kinetic]
  field_simp [np.ne',zp.ne'];ring
theorem actual_shear_momentum {n z w h:ℝ}(np:0<n)(zp:0<z)(wp:0<w)(hp:0<h)(ψ v p:ℝ):
    HasDerivAt (fun d=>density n z w h ψ v d) (-(n*w^3*h/z)*p) p:=by
  simp_rw [actual_shear_density np zp wp hp]
  apply ((((hasDerivAt_id' p).pow 2).sub_const (v^2/n^2)).const_mul (-(n*w^3*h/z)/2)).congr_deriv
  ring
#print axioms actual_pullback
#print axioms actual_inverse
#print axioms exact_scalar_decoupling
#print axioms actual_shear_momentum
end AdS5CFT4.Gauge.AxionPlasma.Shear
