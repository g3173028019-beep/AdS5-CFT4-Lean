import AdS5CFT4.Protected.GauginoWeylTransfer
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
/-! Actual separated four-dimensional Weyl spinor inversion in
the original Euclidean propagator convention. The inversion
switches chiral spin carriers; the numerator adjoint cannot be
replaced by the same scalar distance weight. -/
noncomputable section
namespace AdS5CFT4.Protected.Gaugino.WeylInversion
open AdS5CFT4.Protected.Gaugino Complex Real Matrix Finset
open scoped Matrix ComplexConjugate

abbrev X:=Fin 4→ℝ
def n(x:X):Matrix Bool Bool ℂ:=numer x
def inv(x:X):X:=(radiusSq x)⁻¹ • x
def P(x:X):Matrix Bool Bool ℂ:=propagator x

/-- Literal quaternionic norm in both chiral carriers. -/
lemma spin_left(x:X):n x*(n x)ᴴ=(radiusSq x:ℂ) • (1:Matrix Bool Bool ℂ):=by
 ext a b
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_bool]
 cases a <;>cases b <;>
   simp [n,numer,Complex.star_def,
    radiusSq,Fin.sum_univ_four,Matrix.one_apply] <;>push_cast <;>ring_nf <;>simp [Complex.I_sq] <;>ring
lemma spin_right(x:X):(n x)ᴴ*n x=(radiusSq x:ℂ) • (1:Matrix Bool Bool ℂ):=by
 ext a b
 simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_bool]
 cases a <;>cases b <;>
   simp [n,numer,Complex.star_def,
    radiusSq,Fin.sum_univ_four,Matrix.one_apply] <;>push_cast <;>ring_nf <;>simp [Complex.I_sq] <;>ring

lemma n_sub(x y:X):n (x-y)=n x-n y:=by
 ext a b
 simp only [Matrix.sub_apply]
 cases a <;>cases b <;>simp [n,numer,Pi.sub_apply] <;>ring
lemma n_inv(x:X):n (inv x)=(radiusSq x:ℂ)⁻¹ • n x:=by
 ext a b
 simp only [Matrix.smul_apply,smul_eq_mul]
 cases a <;>cases b <;>simp [n,numer,inv,Pi.smul_apply] <;>ring

lemma spin_product(x y:X):
 n x*(n (x-y))ᴴ*n y=(radiusSq x:ℂ) • n y-(radiusSq y:ℂ) • n x:=by
 rw [n_sub,conjTranspose_sub,mul_sub,sub_mul,spin_left,mul_assoc (n x) _ _,spin_right]
 simp [smul_mul_assoc,mul_smul_comm]

/-- Independent actual Euclidean distance under coordinate inversion. -/
lemma invert_distance(x y:X)(hx:radiusSq x≠0)(hy:radiusSq y≠0):
 radiusSq (inv x-inv y)=radiusSq (x-y)/(radiusSq x*radiusSq y):=by
 have A:=hx;have B:=hy
 unfold inv radiusSq at *
 simp only [Fin.sum_univ_four,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
 field_simp [A,B]
 ring

lemma spin_inverted_chord(x y:X)(hx:radiusSq x≠0)(hy:radiusSq y≠0):
 n (inv x-inv y)= (-((radiusSq x:ℂ)*(radiusSq y:ℂ))⁻¹) •
   (n x*(n (x-y))ᴴ*n y):=by
 rw [n_sub,n_inv,n_inv,spin_product]
 have A:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx
 have B:(radiusSq y:ℂ)≠0:=by exact_mod_cast hy
 ext a b
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
 field_simp [A,B]
 ring

lemma p_read(x:X):P x=(2*(π:ℂ)^2*(radiusSq x:ℂ)^2)⁻¹ • n x:=by
 ext a b
 simp only [Matrix.smul_apply,smul_eq_mul]
 simp [P,n,propagator,div_eq_mul_inv,mul_comm]

/-- Original canonical separated Weyl Green function under actual
inversion of both coordinates. Writing n(x)=|x| U_x shows the
two radial multipliers |x|³ |y|³ for dimension 3/2, together with
the chiral spin maps U_x,U_y. -/
theorem actual_spinor_inversion(x y:X)(hx:radiusSq x≠0)(hy:radiusSq y≠0)(hd:radiusSq (x-y)≠0):
 P (inv x-inv y)= -((radiusSq x:ℂ)*(radiusSq y:ℂ)) • (n x*(P (x-y))ᴴ*n y):=by
 have A:(radiusSq x:ℂ)≠0:=by exact_mod_cast hx
 have B:(radiusSq y:ℂ)≠0:=by exact_mod_cast hy
 have D:(radiusSq (x-y):ℂ)≠0:=by exact_mod_cast hd
 have Q:(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
 rw [p_read,p_read,invert_distance x y hx hy,spin_inverted_chord x y hx hy,conjTranspose_smul]
 simp only [Complex.star_def,map_inv₀,map_mul,map_pow,map_ofNat,Complex.conj_ofReal,
   mul_smul_comm,smul_mul_assoc,smul_smul,Complex.ofReal_div,Complex.ofReal_mul]
 apply congrArg (fun c:ℂ=>c • (n x*(n (x-y))ᴴ*n y))
 field_simp [A,B,D,Q]

#print axioms spin_left
#print axioms invert_distance
#print axioms actual_spinor_inversion
end AdS5CFT4.Protected.Gaugino.WeylInversion
