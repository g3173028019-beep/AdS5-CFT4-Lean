import AdS5CFT4.Moduli.D3MagneticVectorInverse
/-! Non-aligned magnetic planes: all metric, antisymmetric NS,
Einstein dilaton and oriented RR sources from the original
DBI determinant and Wess–Zumino polynomial. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair.Vector
open Real Matrix Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot D scale)
open scoped Matrix BigOperators

def vStress(T:ℝ)(b:Vec):Mat:=
    !![T*vNorm b,0,0,0;
      0,-T*(1+b 0^2)/vNorm b,-T*b 0*b 1/vNorm b,-T*b 0*b 2/vNorm b;
      0,-T*b 1*b 0/vNorm b,-T*(1+b 1^2)/vNorm b,-T*b 1*b 2/vNorm b;
      0,-T*b 2*b 0/vNorm b,-T*b 2*b 1/vNorm b,-T*(1+b 2^2)/vNorm b]

def pureMagF(b:Vec):Mat:=!![0,0,0,0;0,0,b 2,-b 1;0,-b 2,0,b 0;0,b 1,-b 0,0]

theorem actual_symmetric_stress_source(T:ℝ)(b:Vec)(h:Mat)(hs:∀i j,h i j=h j i):
    HasDerivAt (sourceDBI T b h) ((∑i:Fin 4,∑j:Fin 4,vStress T b i j*h i j)/2) 0:=by
  apply (actual_vector_source_jet T b h).congr_deriv
  norm_num [vInv,vStress,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four]
  rw [hs 2 1,hs 3 1,hs 3 2,←vNorm_sq b]
  field_simp [(vNorm_pos b).ne']
  <;>ring

theorem actual_NS_vector_source(T:ℝ)(b c:Vec):
    HasDerivAt (sourceDBI T b (pureMagF c)) (-T*dot b c/vNorm b) 0:=by
  apply (actual_vector_source_jet T b (pureMagF c)).congr_deriv
  norm_num [vInv,pureMagF,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four,dot]
  rw [←vNorm_sq b]
  field_simp [(vNorm_pos b).ne']
  <;>ring

def vDilatonDBI(T:ℝ)(b:Vec)(φ:ℝ):ℝ:= -T*sqrt (-(vMag (scale (exp (-φ/2)) b)).det)
def vDilatonSource(T:ℝ)(b:Vec):ℝ:=T*D3BornInfeld.sq b/(2*vNorm b)

theorem sq_scale(k:ℝ)(b:Vec):D3BornInfeld.sq (scale k b)=k^2*D3BornInfeld.sq b:=by simp [D3BornInfeld.sq,dot,scale];ring

theorem literal_vector_phi_det(b:Vec)(φ:ℝ):
    -(vMag (scale (exp (-φ/2)) b)).det=1+exp (-φ)*D3BornInfeld.sq b:=by
  rw [actual_vector_det]
  unfold D
  rw [sq_scale,←Real.exp_nat_mul]
  congr 2
  ring

theorem actual_vector_phi_source(T:ℝ)(b:Vec):HasDerivAt (vDilatonDBI T b) (vDilatonSource T b) 0:=by
  have E:HasDerivAt (fun φ:ℝ=>exp (-φ)) (-1) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg).exp
  have F:HasDerivAt (fun φ=> -(vMag (scale (exp (-φ/2)) b)).det) (-D3BornInfeld.sq b) 0:=by
    rw [show (fun φ=> -(vMag (scale (exp (-φ/2)) b)).det)=(fun φ=>1+exp (-φ)*D3BornInfeld.sq b) from
      funext (literal_vector_phi_det b)]
    simpa using (E.mul_const (D3BornInfeld.sq b)).const_add 1
  have H:-(vMag (scale (exp (-(0:ℝ)/2)) b)).det=D b:=by rw [literal_vector_phi_det];simp [D]
  have nz:-(vMag (scale (exp (-(0:ℝ)/2)) b)).det≠0:=by
    rw [H];exact (D3BornInfeld.Dpos b).ne'
  unfold vDilatonDBI
  apply ((F.sqrt nz).const_mul (-T)).congr_deriv
  rw [H]
  unfold vDilatonSource vNorm
  ring

def Celectric(q:Vec):Mat:=!![0,q 0,q 1,q 2;-q 0,0,0,0;-q 1,0,0,0;-q 2,0,0,0]
def vWZ(T:ℝ)(b:Vec)(c4:ℝ)(q:Vec)(c0:ℝ):ℝ:=
    T*(c4+wedgeB (Celectric q) (pureMagF b)+c0/2*wedgeB (pureMagF b) (pureMagF b))
theorem literal_vector_wz(T:ℝ)(b:Vec)(c4:ℝ)(q:Vec)(c0:ℝ):
    vWZ T b c4 q c0=T*(c4+dot q b):=by
  norm_num [vWZ,wedgeB,Celectric,pureMagF,dot]

theorem actual_vector_RR_source(T:ℝ)(b:Vec)(c4:ℝ)(q:Vec)(c0:ℝ):
    HasDerivAt (fun t=>vWZ T b (t*c4) (scale t q) (t*c0)) (T*(c4+dot q b)) 0:=by
  have L(t:ℝ):vWZ T b (t*c4) (scale t q) (t*c0)=t*(T*(c4+dot q b)):=by
    rw [literal_vector_wz]
    simp [scale,dot]
    ring
  simp_rw [L]
  simpa using (hasDerivAt_id' (0:ℝ)).mul_const (T*(c4+dot q b))

#print axioms actual_symmetric_stress_source
#print axioms actual_NS_vector_source
#print axioms actual_vector_phi_source
#print axioms actual_vector_RR_source
end AdS5CFT4.Moduli.MagneticPair.Vector
