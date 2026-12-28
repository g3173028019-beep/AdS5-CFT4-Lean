import AdS5CFT4.SUSY.HolomorphicGiantGeometry

/-! Explicit regular nontrivial quadratic Mikhailov surface
Z₁Z₂=12/25, rotated by the common physical S5 phase.
At x=(3/5,0,4/5,0,0,0) in the unit S5, the genuine
complex differential dF has nonzero normal response; both
complex tangent directions and intrinsic radial decomposition
are evaluated exactly. This is not the linear spherical giant. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
open SphereSpin
def n0:SV:=![4/5,0,3/5,0,0,0]
def m0:SV:=![-3/5,0,4/5,0,0,0]
def w0:SV:=![0,0,0,0,1,0]
def exampleFrame:Adapted where
 n:=n0
 m:=m0
 w:=w0
 gram i j:=by
  fin_cases i<;>fin_cases j<;>norm_num [fullFrame,Jv,n0,m0,w0,SphereSpin.inner,Fin.sum_univ_succ,Complex.ext_iff,Complex.mul_re,Complex.mul_im]
 reality i j:=by fin_cases i<;>fin_cases j<;>norm_num [fullFrame,Jv,n0,m0,w0,Complex.div_im]
def point:SV:=![3/5,0,4/5,0,0,0]
def Z1(v:SV):ℂ:=v 0+Complex.I*v 1
def Z2(v:SV):ℂ:=v 2+Complex.I*v 3
def surface(v:SV):ℂ:=Z1 v*Z2 v-12/25
def dF(v:SV):ℂ:=Z1 v*Z2 point+Z1 point*Z2 v
theorem point_on:
 SphereSpin.inner point point=1 ∧ surface point=0 ∧ x exampleFrame (24/25) (7/25)=point:=by
 refine ⟨?_,?_,?_⟩
 · norm_num [point,SphereSpin.inner,Fin.sum_univ_succ]
 · norm_num [surface,Z1,Z2,point]
 · ext i;fin_cases i<;>norm_num [x,scalarPos,exampleFrame,n0,m0,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
lemma Z1_add_step(v:SV)(t:ℝ):Z1 (point+t • v)=Z1 point+(t:ℂ)*Z1 v:=by
 simp [Z1,Pi.add_apply,Pi.smul_apply,Complex.real_smul];ring
lemma Z2_add_step(v:SV)(t:ℝ):Z2 (point+t • v)=Z2 point+(t:ℂ)*Z2 v:=by
 simp [Z2,Pi.add_apply,Pi.smul_apply,Complex.real_smul];ring
theorem surface_actual_jet(v:SV):HasDerivAt (fun t:ℝ=>surface (point+t • v)) (dF v) 0:=by
 simp_rw [surface,Z1_add_step,Z2_add_step]
 have h1:HasDerivAt (fun t:ℝ=>Z1 point+(t:ℂ)*Z1 v) (Z1 v) 0:=by
  have H:=((hasDerivAt_id (0:ℝ)).smul_const (Z1 v)).const_add (Z1 point)
  simpa [Complex.real_smul] using H
 have h2:HasDerivAt (fun t:ℝ=>Z2 point+(t:ℂ)*Z2 v) (Z2 v) 0:=by
  have H:=((hasDerivAt_id (0:ℝ)).smul_const (Z2 v)).const_add (Z2 point)
  simpa [Complex.real_smul] using H
 convert (h1.mul h2).sub_const (12/25:ℂ) using 1
 simp [dF]
theorem actual_complex_normal:dF n0=1 ∧ dF (Jv n0)=Complex.I ∧
 dF m0=0 ∧ dF (Jv m0)=0 ∧ dF w0=0 ∧ dF (Jv w0)=0:=by
 norm_num [dF,Z1,Z2,point,n0,m0,w0,Jv]
 ring_nf <;> simp
theorem genuine_regular:0<(7/25:ℝ) ∧ (24/25:ℝ)^2+(7/25:ℝ)^2=1 ∧ dF n0≠0:=by
 rw [actual_complex_normal.1]
 norm_num
#print axioms point_on
#print axioms surface_actual_jet
#print axioms actual_complex_normal
end AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
