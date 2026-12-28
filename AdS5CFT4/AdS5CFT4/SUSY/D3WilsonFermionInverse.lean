import AdS5CFT4.SUSY.D3WilsonFermionBoost
import AdS5CFT4.Localization.D3OpenGeometry
/-! Invert the actual operator-valued DBI matrix, not the scalar
inverse with the chiral label silently suppressed. L² is factored
out of the worldvolume metric and electric flux. -/
noncomputable section
open Matrix BigOperators
open scoped Matrix
namespace AdS5CFT4.SUSY.IIBSpin.WilsonFermion
section Ring
variable {R:Type*}[Ring R][Algebra ℂ R]
def rawM0(c s:ℂ)(D:R):Matrix (Fin 4) (Fin 4) R:=
 !![-c^2 • 1,c • D,0,0;(-c) • D,c^2 • 1,0,0;0,0,s^2 • 1,0;0,0,0,s^2 • 1]
def invM0(c s:ℂ)(D:R):Matrix (Fin 4) (Fin 4) R:=
 !![(-1/s^2) • 1,(1/(c*s^2)) • D,0,0;(-1/(c*s^2)) • D,(1/s^2) • 1,0,0;
  0,0,(1/s^2) • 1,0;0,0,0,(1/s^2) • 1]
theorem raw_inverse0(c s:ℂ)(D:R)(D2:D*D=1)(C:c≠0)(S:s≠0)(H:c^2-s^2=1):
 rawM0 c s D*invM0 c s D=1 ∧ invM0 c s D*rawM0 c s D=1:=by
 constructor <;>apply Matrix.ext <;>intro i j <;>fin_cases i<;>fin_cases j<;>
  simp [rawM0,invM0,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,
   Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul,D2] <;>
  match_scalars <;>field_simp [C,S] <;>ring_nf <;>linear_combination H
end Ring

local instance inverseRing : Ring M64 := Matrix.instRing
local instance inverseAlgebra : Algebra ℂ M64 := Matrix.instAlgebra
def rawM(u:ℝ):Matrix (Fin 4) (Fin 4) M64:=rawM0 (c u) (shU u) twist
def invM(u:ℝ):Matrix (Fin 4) (Fin 4) M64:=invM0 (c u) (shU u) twist
theorem actual_inverse{u:ℝ}(hu:0<u):
 rawM u*invM u=1 ∧ invM u*rawM u=1:=
 raw_inverse0 _ _ _ twist_sq (c_ne u) (s_ne hu) (cs_sq u)
theorem actual_raw(u:ℝ)(i j:Fin 4):rawM u i j=
 (Localization.D3Open.closed (Real.cosh u) (Real.sinh u) i j:ℂ) • (1:M64)+
 (Localization.D3Open.flux (Real.cosh u) i j:ℂ) • twist:=by
 fin_cases i <;>fin_cases j <;>simp [rawM,rawM0,Localization.D3Open.closed,
   Localization.D3Open.flux,c,shU,Complex.ofReal_pow]

def wi(i:Fin 4):Fin 5:=i.castSucc
def pull(u:ℝ)(i:Fin 4):M64:=(if i=0∨i=1 then c u else shU u) • G (wi i)
def coeff(u:ℝ)(i:Fin 4):M64:=∑j:Fin 4,invM u i j*pull u j
theorem coeffs{u:ℝ}(hu:0<u):
 coeff u 0=(-c u/(shU u)^2) • G 0+(1/(shU u)^2) • (twist*G 1) ∧
 coeff u 1=(c u/(shU u)^2) • G 1-(1/(shU u)^2) • (twist*G 0) ∧
 coeff u 2=(1/shU u) • G 2 ∧ coeff u 3=(1/shU u) • G 3:=by
 have C:=c_ne u
 have S:=s_ne hu
 have E:1/(c u*shU u^2)*c u=1/shU u^2:=by field_simp [C,S]
 have E':1/shU u^2*shU u=1/shU u:=by field_simp [S]
 refine ⟨?_,?_,?_,?_⟩ <;>
  simp [coeff,invM,invM0,pull,wi,Fin.sum_univ_succ,smul_mul_assoc,mul_smul_comm,smul_smul,E,E'] <;>
  match_scalars <;>field_simp [C,S] <;>ring
#print axioms actual_inverse
#print axioms actual_raw
#print axioms coeffs
end AdS5CFT4.SUSY.IIBSpin.WilsonFermion
