import AdS5CFT4.Moduli.D3ShellDBIMatrixVariation
import AdS5CFT4.Moduli.D3ProbeQuartic
/-! Actual local linear source of a flat D3 carrying one
constant magnetic worldvolume field Fhat_12=f, in the
Einstein-frame DBI convention
-T3 sqrt(-det(g_E + exp(-φ/2)*(Fhat+B))).
First vary the whole real metric/form block, not just its
diagonal determinant. The source coefficients of symmetric
metric and antisymmetric NS field are different projections. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Matrix Finset
open scoped Matrix BigOperators

abbrev Mat:=Matrix (Fin 4) (Fin 4) ℝ
def massFactor(f:ℝ):ℝ:=sqrt (1+f^2)

def magneticMat(f:ℝ):Mat:=!![-1,0,0,0;0,1,f,0;0,-f,1,0;0,0,0,1]
def magneticInv(f:ℝ):Mat:=!![-1,0,0,0;0,1/(1+f^2),-f/(1+f^2),0;
    0,f/(1+f^2),1/(1+f^2),0;0,0,0,1]

theorem factor_pos(f:ℝ):0 < massFactor f:=sqrt_pos.mpr (by positivity)
theorem factor_sq(f:ℝ):massFactor f^2=1+f^2:=sq_sqrt (by positivity)

theorem actual_mag_det(f:ℝ):-(magneticMat f).det=1+f^2:=by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [magneticMat,Matrix.det_fin_three]
  ring

theorem actual_mag_inverse(f:ℝ):magneticMat f*magneticInv f=1:=by
  ext i j
  have hp:0<1+f^2:=by positivity
  fin_cases i <;>fin_cases j <;>norm_num [magneticMat,magneticInv,Matrix.mul_apply,Matrix.one_apply,
    Fin.sum_univ_four] <;>field_simp [hp.ne'] <;>ring

def varied(f:ℝ)(h:Mat)(t:ℝ):Mat:=magneticMat f+t • h
def sourceDBI(T f:ℝ)(h:Mat)(t:ℝ):ℝ:= -T*sqrt (-(varied f h t).det)

theorem actual_var_det(f:ℝ)(h:Mat)(t:ℝ):
    -(varied f h t).det=(1+f^2)*(1+t • (magneticInv f*h)).det:=by
  have H:varied f h t=magneticMat f*(1+t • (magneticInv f*h)):=by
    unfold varied
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,actual_mag_inverse,Matrix.one_mul]
  rw [H,Matrix.det_mul,←neg_mul,actual_mag_det]

theorem actual_mag_source_jet(T f:ℝ)(h:Mat):
    HasDerivAt (sourceDBI T f h) (-T*massFactor f/2*(magneticInv f*h).trace) 0:=by
  have D:HasDerivAt (fun t=> -(varied f h t).det) ((1+f^2)*(magneticInv f*h).trace) 0:=by
    rw [show (fun t=> -(varied f h t).det)=(fun t=>(1+f^2)*(1+t • (magneticInv f*h)).det) from
      funext (actual_var_det f h)]
    exact (UniformShell.Israel.one_add_det_jet _).const_mul _
  have e:-(varied f h 0).det=1+f^2:=by rw [actual_var_det];simp
  have nz:-(varied f h 0).det≠0:=by rw [e];positivity
  unfold sourceDBI
  apply ((D.sqrt nz).const_mul (-T)).congr_deriv
  rw [e,←factor_sq f]
  rw [sqrt_sq (factor_pos f).le]
  field_simp [(factor_pos f).ne']
  <;>ring

theorem literal_source_trace(f:ℝ)(h:Mat):
    (magneticInv f*h).trace= -h 0 0+h 3 3+
      (h 1 1+h 2 2+f*(h 1 2-h 2 1))/(1+f^2):=by
  norm_num [magneticInv,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four]
  ring

def stress(T f:ℝ):Fin 4→ℝ:=![T*massFactor f,-T/massFactor f,-T/massFactor f,-T*massFactor f]

theorem actual_stress_source(T f:ℝ)(h:Mat)(hs:∀i j,h i j=h j i):
    HasDerivAt (sourceDBI T f h) ((∑i,stress T f i*h i i)/2) 0:=by
  apply (actual_mag_source_jet T f h).congr_deriv
  rw [literal_source_trace,hs 1 2,sub_self,mul_zero,add_zero,←factor_sq f]
  norm_num [stress,Fin.sum_univ_four]
  field_simp [(factor_pos f).ne']
  <;>ring

def B12:Mat:=!![0,0,0,0;0,0,1,0;0,-1,0,0;0,0,0,0]

def nsSource(T f:ℝ):ℝ:= -T*f/massFactor f

theorem actual_NS_source(T f:ℝ):HasDerivAt (sourceDBI T f B12) (nsSource T f) 0:=by
  apply (actual_mag_source_jet T f B12).congr_deriv
  rw [literal_source_trace,←factor_sq f]
  norm_num [B12,nsSource]
  field_simp [(factor_pos f).ne']
  <;>ring

#print axioms actual_mag_det
#print axioms actual_mag_inverse
#print axioms actual_mag_source_jet
#print axioms actual_stress_source
#print axioms actual_NS_source
end AdS5CFT4.Moduli.MagneticPair
