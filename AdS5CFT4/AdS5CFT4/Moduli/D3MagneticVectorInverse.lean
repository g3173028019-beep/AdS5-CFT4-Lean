import AdS5CFT4.Moduli.D3MagneticPairPhysical
import AdS5CFT4.Moduli.D3BornInfeldGeometry
/-! Arbitrary-direction pure magnetic DBI in the same original
four-dimensional matrix. In particular the off-diagonal inverse
terms matter for comparing nonparallel flux sources. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair.Vector
open Real Matrix
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross D)
open scoped Matrix BigOperators

def vNorm(b:Vec):ℝ:=sqrt (D b)
def vMag(b:Vec):Mat:=D3BornInfeld.matrix 0 b
def vInv(b:Vec):Mat:=
    !![-1,0,0,0;
      0,(1+b 0^2)/D b,(b 0*b 1-b 2)/D b,(b 0*b 2+b 1)/D b;
      0,(b 1*b 0+b 2)/D b,(1+b 1^2)/D b,(b 1*b 2-b 0)/D b;
      0,(b 2*b 0-b 1)/D b,(b 2*b 1+b 0)/D b,(1+b 2^2)/D b]

theorem vNorm_pos(b:Vec):0 < vNorm b:=sqrt_pos.mpr (D3BornInfeld.Dpos b)
theorem vNorm_sq(b:Vec):vNorm b^2=D b:=sq_sqrt (D3BornInfeld.Dpos b).le

theorem actual_vector_det(b:Vec):-(vMag b).det=D b:=by
  unfold vMag
  rw [D3BornInfeld.actual_DBI_det]
  simp [D3BornInfeld.radicand,D3BornInfeld.sq,D3BornInfeld.dot]

theorem actual_vector_inverse(b:Vec):vMag b*vInv b=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [vMag,vInv,D3BornInfeld.matrix,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_four] <;>
    field_simp [(D3BornInfeld.Dpos b).ne'] <;>
    simp [D,D3BornInfeld.sq,dot] <;>ring

def varied(b:Vec)(h:Mat)(t:ℝ):Mat:=vMag b+t • h
def sourceDBI(T:ℝ)(b:Vec)(h:Mat)(t:ℝ):ℝ:= -T*sqrt (-(varied b h t).det)

theorem actual_vector_det_variation(b:Vec)(h:Mat)(t:ℝ):
    -(varied b h t).det=D b*(1+t • (vInv b*h)).det:=by
  have H:varied b h t=vMag b*(1+t • (vInv b*h)):=by
    unfold varied
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,actual_vector_inverse,Matrix.one_mul]
  rw [H,Matrix.det_mul,←neg_mul,actual_vector_det]

theorem actual_vector_source_jet(T:ℝ)(b:Vec)(h:Mat):
    HasDerivAt (sourceDBI T b h) (-T*vNorm b/2*(vInv b*h).trace) 0:=by
  have J:HasDerivAt (fun t=> -(varied b h t).det) (D b*(vInv b*h).trace) 0:=by
    rw [show (fun t=> -(varied b h t).det)=(fun t=>D b*(1+t • (vInv b*h)).det) from
      funext (actual_vector_det_variation b h)]
    exact (UniformShell.Israel.one_add_det_jet _).const_mul _
  have e:-(varied b h 0).det=D b:=by rw [actual_vector_det_variation];simp
  have nz:-(varied b h 0).det≠0:=by rw [e];exact (D3BornInfeld.Dpos b).ne'
  unfold sourceDBI
  apply ((J.sqrt nz).const_mul (-T)).congr_deriv
  rw [e,←vNorm_sq b,sqrt_sq (vNorm_pos b).le]
  field_simp [(vNorm_pos b).ne']
  <;>ring

#print axioms actual_vector_inverse
#print axioms actual_vector_source_jet
end AdS5CFT4.Moduli.MagneticPair.Vector
