import AdS5CFT4.SUSY.SchurKillingBilinear
/-! Real Killing vector from actual constant positive-half Killing
spinor on S5. The resulting field is a literal antisymmetric ambient
linear map, tangent on real S5. This connects the earlier KSE and
Spin(6) module without asserting global interacting superalgebra. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin SpinBilinear
abbrev Real6:=Fin 6→ℝ
def realLift(x:Real6):Vec:=fun i=>(x i:ℂ)
def bivector(i j:Fin 6):Mat6:=(Complex.I/2) • (γ i*γ j-γ j*γ i)
lemma bivector_anti(i j:Fin 6):bivector i j= -bivector j i:=by
 unfold bivector
 module
def sphereCoeffs(u v:V4)(i j:Fin 6):ℝ:=(pair (liftSeed u) (liftSeed v) (bivector i j)).re
lemma sphereCoeffs_skew(u v:V4)(i j:Fin 6):sphereCoeffs u v i j= -sphereCoeffs u v j i:=by
 unfold sphereCoeffs
 rw [bivector_anti i j,pair_neg,Complex.neg_re]
def rotationField(u v:V4)(x:Real6)(j:Fin 6):ℝ:=
 ∑i,x i*sphereCoeffs u v i j
def dotReal(x v:Real6):ℝ:=∑i,x i*v i
lemma realLift_inner(x v:Real6):SphereSpin.inner (realLift x) (realLift v)=(dotReal x v:ℂ):=by
 unfold SphereSpin.inner dotReal realLift
 push_cast
 rfl
lemma rotation_read(u v:V4)(x w:Real6):
 dotReal w (rotationField u v x)=∑i,∑j,x i*w j*sphereCoeffs u v i j:=by
 unfold dotReal rotationField
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj;ring
theorem rotation_skew(u v:V4)(x w:Real6):
 dotReal w (rotationField u v x)= -dotReal x (rotationField u v w):=by
 rw [rotation_read,rotation_read,←Finset.sum_neg_distrib]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i hi
 rw [←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl;intro j hj
 rw [sphereCoeffs_skew u v j i]
 ring
theorem tangent_actual(u v:V4)(x:Real6):dotReal x (rotationField u v x)=0:=by
 have E:=rotation_skew u v x x
 linarith
lemma bivector_read(x w:Real6)(h:dotReal x w=0):
 Complex.I • c (realLift x) (realLift w)=
 ∑i,∑j,((x i*w j:ℝ):ℂ) • bivector i j:=by
 have H:SphereSpin.inner (realLift x) (realLift w)=0:=by rw [realLift_inner,h];simp
 have E:c (realLift w) (realLift x)= -(c (realLift x) (realLift w)):=tangent_anti _ _ H
 have F:(Complex.I/2) • (c (realLift x) (realLift w)-c (realLift w) (realLift x))=
        Complex.I • c (realLift x) (realLift w):=by rw [E];module
 rw [←F]
 unfold c
 rw [slash_mul,slash_mul]
 have S:(∑i,∑j,(realLift w i*realLift x j) • (γ i*γ j))=
        ∑i,∑j,(realLift x i*realLift w j) • (γ j*γ i):=by
  rw [Finset.sum_comm]
  simp [mul_comm]
 rw [S,←Finset.sum_sub_distrib]
 simp_rw [←Finset.sum_sub_distrib,←smul_sub,Finset.smul_sum,smul_smul]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 rw [bivector,smul_smul]
 congr 1
 unfold realLift
 push_cast
 ring
/-- The actual KSE Clifford bilinear restricted to real tangent vector
is the ordinary metric pairing with this ambient linear rotation. -/
theorem physical_sphere_bilinear(u v:V4)(x w:Real6)(h:dotReal x w=0):
 (pair (sphereSeed u (realLift x)) (sphereSeed v (realLift x))
    (Complex.I • c (realLift x) (realLift w))).re=
 dotReal w (rotationField u v x):=by
 rw [rotation_read,bivector_read x w h]
 unfold sphereSeed
 simp_rw [pair_sum,Complex.re_sum]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 rw [pair_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 rfl
/-- Genuine directional derivative of the ambient vector field. -/
theorem field_derivative(u v:V4)(x w:Real6)(j:Fin 6):
 HasDerivAt (fun t:ℝ=>rotationField u v (x+t • w) j) (rotationField u v w j) 0:=by
 unfold rotationField
 have H(i:Fin 6):HasDerivAt (fun t:ℝ=>(x i+t*w i)*sphereCoeffs u v i j)
      (w i*sphereCoeffs u v i j) 0:=
  by simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (w i)).const_add (x i)).mul_const (sphereCoeffs u v i j)
 convert HasDerivAt.sum (u:=Finset.univ) (fun i _=>H i) using 1
 ext t
 simp only [Finset.sum_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
/-- True Killing equation in ambient Euclidean metric: the symmetric
ambient derivative vanishes. Its tangential projection is therefore
the Killing equation of the induced round sphere metric. -/
theorem ambient_killing(u v:V4)(x a b:Real6):
 dotReal b (fun j=>deriv (fun t:ℝ=>rotationField u v (x+t • a) j) 0)+
 dotReal a (fun j=>deriv (fun t:ℝ=>rotationField u v (x+t • b) j) 0)=0:=by
 have D(w:Real6):(fun j=>deriv (fun t:ℝ=>rotationField u v (x+t • w) j) 0)=rotationField u v w:=by
  ext j
  exact (field_derivative u v x w j).deriv
 rw [D,D,rotation_skew u v a b,neg_add_cancel]
#print axioms physical_sphere_bilinear
#print axioms tangent_actual
#print axioms ambient_killing
end AdS5CFT4.SUSY.IIBSpin
