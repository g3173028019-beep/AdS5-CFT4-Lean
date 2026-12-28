import AdS5CFT4.SUSY.D3WilsonFermionClifford
import AdS5CFT4.SUSY.D3WilsonKappa
import Mathlib.Analysis.SpecialFunctions.Arsinh
/-! The finite electric spinor boost in Faraggi–Pando Zayas
App.B.2 uses sinh(2r)=1/sinh u. Identities below retain the
order of the odd full ten-dimensional gamma on both sides. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
def c(u:ℝ):ℂ:=cosh u
def shU(u:ℝ):ℂ:=sinh u
lemma cs_sq(u:ℝ):c u^2-shU u^2=1:=by unfold c shU;exact_mod_cast cosh_sq_sub_sinh_sq u
lemma c_ne(u:ℝ):c u≠0:=by unfold c;exact_mod_cast (cosh_pos u).ne'
lemma s_ne{u:ℝ}(h:0<u):shU u≠0:=by unfold shU;exact_mod_cast (sinh_pos_iff.mpr h).ne'
def r(u:ℝ):ℝ:=arsinh (1/sinh u)
def α(u:ℝ):ℂ:=D5Wilson.ch (r u)
def β(u:ℝ):ℂ:=D5Wilson.sh (r u)
lemma αβ_sub(u:ℝ):α u^2-β u^2=1:=D5Wilson.ch2_sub_sh2 _
lemma αβ_sum{u:ℝ}(hu:0<u):α u^2+β u^2=c u/shU u:=by
 rw [α,β,D5Wilson.ch2_add_sh2,r,cosh_arsinh]
 unfold c shU
 have S:=sinh_pos_iff.mpr hu
 have C:=cosh_pos u
 have E:√(1+(1/sinh u)^2)=cosh u/sinh u:=by
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity : 0≤cosh u/sinh u)).mpr
  field_simp [S.ne']
  nlinarith [cosh_sq_sub_sinh_sq u]
 rw [E,Complex.ofReal_div]
lemma αβ_mul{u:ℝ}(hu:0<u):2*α u*β u=1/shU u:=by
 rw [α,β,D5Wilson.chsh,r,sinh_arsinh,shU,Complex.ofReal_div,Complex.ofReal_one]

section Ring
variable {R:Type*}[Ring R][Algebra ℂ R]
def T0(a b:ℂ)(D:R):R:=a • 1-b • D
def Tb0(a b:ℂ)(D:R):R:=a • 1+b • D
lemma rotor_product(a b:ℂ)(D:R)(D2:D*D=1)(q:a^2-b^2=1):
 T0 a b D*Tb0 a b D=1 ∧ Tb0 a b D*T0 a b D=1:=by
 constructor <;>simp only [T0,Tb0] <;>simp only [mul_add,mul_sub,add_mul,sub_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
  smul_smul,one_mul,mul_one,D2] <;>
  calc
   _=(a^2-b^2) • (1:R):=by module
   _=_:=by rw [q,one_smul]
lemma rotor_square(a b:ℂ)(D:R)(D2:D*D=1):
 T0 a b D*T0 a b D=(a^2+b^2) • 1-(2*a*b) • D ∧
 Tb0 a b D*Tb0 a b D=(a^2+b^2) • 1+(2*a*b) • D:=by
 constructor <;>simp only [T0,Tb0] <;>simp only [mul_add,mul_sub,add_mul,sub_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
  smul_smul,one_mul,mul_one,D2] <;>module
lemma rotor_even(a b:ℂ)(D X:R)(h:D*X=X*D):
 T0 a b D*X=X*T0 a b D:=by
 unfold T0
 simp [mul_sub,sub_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,h]
lemma rotor_odd(a b:ℂ)(D X:R)(h:D*X= -(X*D)):
 T0 a b D*X=X*Tb0 a b D ∧ Tb0 a b D*X=X*T0 a b D:=by
 constructor <;>simp only [T0,Tb0] <;>simp [mul_add,mul_sub,add_mul,sub_mul,Algebra.smul_mul_assoc,
  Algebra.mul_smul_comm,h,smul_neg,sub_neg_eq_add,sub_eq_add_neg]
end Ring

local instance : Ring M64 := Matrix.instRing
local instance : Algebra ℂ M64 := Matrix.instAlgebra
def T(u:ℝ):M64:=T0 (α u) (β u) B
def Tb(u:ℝ):M64:=Tb0 (α u) (β u) B
lemma T_Tb(u:ℝ):T u*Tb u=1:=(rotor_product (α u) (β u) B B_sq (αβ_sub u)).1
lemma Tb_T(u:ℝ):Tb u*T u=1:=(rotor_product (α u) (β u) B B_sq (αβ_sub u)).2
lemma T_sq{u:ℝ}(hu:0<u):T u*T u=(c u/shU u) • 1-(1/shU u) • B:=by
 unfold T;rw [(rotor_square (α u) (β u) B B_sq).1,αβ_sum hu,αβ_mul hu]
lemma Tb_sq{u:ℝ}(hu:0<u):Tb u*Tb u=(c u/shU u) • 1+(1/shU u) • B:=by
 unfold Tb;rw [(rotor_square (α u) (β u) B B_sq).2,αβ_sum hu,αβ_mul hu]
lemma T_K(u:ℝ):T u*K=K*Tb u ∧ Tb u*K=K*T u:=rotor_odd _ _ _ _ B_K
lemma T_chi(u:ℝ):T u*chi=chi*T u:=rotor_even _ _ _ _ B_chi.symm
lemma T_anti(u:ℝ)(i:Fin 5)(hi:i≠0∧i≠1):T u*G i=G i*Tb u ∧ Tb u*G i=G i*T u:=by
 apply rotor_odd
 simpa [hi.1,hi.2] using B_move i
lemma T_comm(u:ℝ)(i:Fin 5)(hi:i=0∨i=1):T u*G i=G i*T u:=by
 apply rotor_even
 simpa [hi] using B_move i
#print axioms αβ_sum
#print axioms rotor_product
#print axioms T_sq
#print axioms T_K
#print axioms T_anti
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
