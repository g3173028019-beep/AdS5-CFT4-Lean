import AdS5CFT4.Moduli.D3MagneticPairSource
/-! The other actual linear sources of the same one-plane
magnetized D3: explicit Einstein-frame dilaton dependence
and the oriented D3 Wess–Zumino C4+C2∧Fhat+C0 Fhat²/2.
No axion charge for this pure magnetic plane. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair
open Real Matrix

def dilatonDBI(T f φ:ℝ):ℝ:= -T*sqrt (-(magneticMat (exp (-φ/2)*f)).det)
def dilatonSource(T f:ℝ):ℝ:=T*f^2/(2*massFactor f)

theorem literal_dilaton_determinant(f φ:ℝ):
    -(magneticMat (exp (-φ/2)*f)).det=1+exp (-φ)*f^2:=by
  rw [actual_mag_det,mul_pow,←exp_nat_mul]
  congr 2
  ring

theorem actual_dilaton_source(T f:ℝ):HasDerivAt (dilatonDBI T f) (dilatonSource T f) 0:=by
  have E:HasDerivAt (fun φ:ℝ=>exp (-φ)) (-1) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).neg).exp
  have F:HasDerivAt (fun φ=> -(magneticMat (exp (-φ/2)*f)).det) (-f^2) 0:=by
    rw [show (fun φ=> -(magneticMat (exp (-φ/2)*f)).det)=(fun φ=>1+exp (-φ)*f^2) from
      funext (literal_dilaton_determinant f)]
    simpa using (E.mul_const (f^2)).const_add 1
  have H:-(magneticMat (exp (-(0:ℝ)/2)*f)).det=1+f^2:=by rw [literal_dilaton_determinant];simp
  have nz:-(magneticMat (exp (-(0:ℝ)/2)*f)).det≠0:=by rw [H];positivity
  unfold dilatonDBI
  apply ((F.sqrt nz).const_mul (-T)).congr_deriv
  rw [H]
  unfold dilatonSource massFactor
  ring

def magneticF(f:ℝ):Mat:=f • B12

def C03(c:ℝ):Mat:=!![0,0,0,c;0,0,0,0;0,0,0,0;-c,0,0,0]

/-- Literal oriented wedge coefficient of two antisymmetric
two-form matrices in the D3 worldvolume coordinates 0123. -/
def wedgeB(A B:Mat):ℝ:=A 0 1*B 2 3+A 2 3*B 0 1-A 0 2*B 1 3-A 1 3*B 0 2+
    A 0 3*B 1 2+A 1 2*B 0 3

def WZ(T f c4 c2 c0:ℝ):ℝ:=
    T*(c4+wedgeB (C03 c2) (magneticF f)+c0/2*wedgeB (magneticF f) (magneticF f))

theorem literal_wz(T f c4 c2 c0:ℝ):WZ T f c4 c2 c0=T*(c4+c2*f):=by
  simp [WZ,wedgeB,C03,magneticF,B12]

theorem actual_RR_source(T f c4 c2 c0:ℝ):
    HasDerivAt (fun t=>WZ T f (t*c4) (t*c2) (t*c0)) (T*(c4+c2*f)) 0:=by
  simp_rw [literal_wz]
  have H:HasDerivAt (fun t:ℝ=>T*(t*c4+t*c2*f)) (T*(c4+c2*f)) 0:=by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const c4).add
      (((hasDerivAt_id' (0:ℝ)).mul_const c2).mul_const f)).const_mul T)
  exact H

#print axioms actual_dilaton_source
#print axioms literal_wz
#print axioms actual_RR_source
end AdS5CFT4.Moduli.MagneticPair
