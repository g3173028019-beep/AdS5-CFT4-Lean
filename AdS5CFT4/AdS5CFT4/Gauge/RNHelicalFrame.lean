import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic
/-! Original local 5d vector-shear metric and gauge contraction.
Use a three-dimensional orthonormal base (t,r,x) and two flat
fibres. The actual horizontal frame is ∂a−h_y,a∂y−h_z,a∂z;
its real triangular Jacobian has determinant one. Maxwell mixing
is computed from the literal field contraction in this frame.
The curvature kinetic term for the KK field is a separate input
from the original Einstein-action reduction (NOP eq.3.7). -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real Matrix
abbrev Idx:=Fin 5
abbrev V:=Idx→ℝ
abbrev Base:=Fin 3→ℝ
def scale(ε:ℝ)(p:Base):Base:=fun i=>ε*p i
def dotBase(p:Base)(v:V):ℝ:=p 0*v 0+p 1*v 1+p 2*v 2
def lifted(h j:Base)(v:V):V:=![v 0,v 1,v 2,v 3-dotBase h v,v 4-dotBase j v]
def fibreMetric(h j:Base)(v w:V):ℝ:=
  -v 0*w 0+v 1*w 1+v 2*w 2+(v 3+dotBase h v)*(w 3+dotBase h w)+
    (v 4+dotBase j v)*(w 4+dotBase j w)
def flatMetric(v w:V):ℝ:=-v 0*w 0+v 1*w 1+v 2*w 2+v 3*w 3+v 4*w 4
def frameJac(h j:Base):Matrix Idx Idx ℝ:=
  !![1,0,0,0,0;0,1,0,0,0;0,0,1,0,0; -h 0,-h 1,-h 2,1,0; -j 0,-j 1,-j 2,0,1]
theorem actual_frame(h j:Base)(v:V):frameJac h j *ᵥ v=lifted h j v:=by
  ext i
  fin_cases i <;>norm_num [frameJac,Matrix.mulVec,Fin.sum_univ_succ,lifted,dotBase,Matrix.vecHead,Matrix.vecTail] <;>ring
theorem actual_frame_volume(h j:Base):(frameJac h j).det=1:=by
  have H:(frameJac h j).IsLowerTriangular:=by
    intro i k K
    change i<k at K
    fin_cases i <;>fin_cases k <;>norm_num at K <;>norm_num [frameJac]
  rw [Matrix.det_of_isLowerTriangular _ H]
  norm_num [frameJac,Fin.prod_univ_succ]
theorem actual_metric_pullback(h j:Base)(v w:V):
    fibreMetric h j (lifted h j v) (lifted h j w)=flatMetric v w:=by
  simp [fibreMetric,lifted,flatMetric,dotBase] <;>ring
def wedge(v w:V)(i j:Idx):ℝ:=v i*w j-v j*w i
def originalField(E:ℝ)(p q:Base)(v w:V):ℝ:=
  E*wedge v w 0 1+p 0*wedge v w 0 3+p 1*wedge v w 1 3+p 2*wedge v w 2 3+
    q 0*wedge v w 0 4+q 1*wedge v w 1 4+q 2*wedge v w 2 4
def mixing(h j p q:Base)(a b:Fin 3):ℝ:=p a*h b-p b*h a+q a*j b-q b*j a
theorem true_field_pullback(E ε:ℝ)(h j p q:Base)(v w:V):
    originalField E (scale ε p) (scale ε q) (lifted (scale ε h) (scale ε j) v) (lifted (scale ε h) (scale ε j) w)=
      originalField E (scale ε p) (scale ε q) v w-
        ε^2*(mixing h j p q 0 1*wedge v w 0 1+
          mixing h j p q 0 2*wedge v w 0 2+mixing h j p q 1 2*wedge v w 1 2):=by
  simp [originalField,lifted,scale,mixing,wedge,dotBase]
  ring
def basis(i:Idx)(j:Idx):ℝ:=if j=i then 1 else 0
def adaptedField(E ε:ℝ)(h j p q:Base)(i k:Idx):ℝ:=
  originalField E (scale ε p) (scale ε q) (lifted (scale ε h) (scale ε j) (basis i))
    (lifted (scale ε h) (scale ε j) (basis k))
def sig(i:Idx):ℝ:=if i=0 then -1 else 1
def originalKinetic(E ε:ℝ)(h j p q:Base):ℝ:=
  -((∑i:Idx,∑k:Idx,sig i*sig k*(adaptedField E ε h j p q i k)^2)/4)
def quadMix(E:ℝ)(h j p q:Base):ℝ:= -E*mixing h j p q 0 1+
  ((p 0)^2+(q 0)^2-(p 1)^2-(q 1)^2-(p 2)^2-(q 2)^2)/2
def fourthMix(h j p q:Base):ℝ:=((mixing h j p q 0 1)^2+
  (mixing h j p q 0 2)^2-(mixing h j p q 1 2)^2)/2
theorem original_Maxwell_quadratic(E ε:ℝ)(h j p q:Base):
    originalKinetic E ε h j p q=E^2/2+ε^2*quadMix E h j p q+ε^4*fourthMix h j p q:=by
  unfold originalKinetic adaptedField
  simp_rw [true_field_pullback]
  norm_num [Fin.sum_univ_succ,sig,basis,originalField,wedge,scale,quadMix,fourthMix]
  ring
#print axioms actual_frame_volume
#print axioms actual_metric_pullback
#print axioms original_Maxwell_quadratic
end AdS5CFT4.Gauge.RNHelical
