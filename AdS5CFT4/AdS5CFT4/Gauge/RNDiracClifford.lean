import AdS5CFT4.Gauge.RNDiracGeometry
import AdS5CFT4.SUSY.SchurAdS5Gamma
/-! Lorentzian gamma and actual spin connection of the product throat.
The Schur lane's four-component Euclidean matrices are reused as
generic algebra; one precise Wick direction, Γ_t=iΓ_4, changes
the physical signature. The IR connection is derived from the new
coframe, never the AdS5 all-directions warp. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNDirac
open Matrix AdS5CFT4.SUSY.SchurKK
def gammaScale(i:Ix):ℂ:=if i=4 then Complex.I else 1
def gamma(i:Ix):Mat:=gammaScale i • Γ i
theorem gamma_square(i:Ix):gamma i*gamma i=(eta i:ℂ) • (1:Mat):=by
  unfold gamma
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,AdS5CFT4.SUSY.SchurKK.gamma_square]
  by_cases H:i=4 <;>simp [gammaScale,eta,H,Complex.I_mul_I]
theorem gamma_anti {i j:Ix}(H:i≠j):gamma i*gamma j= -(gamma j*gamma i):=by
  unfold gamma
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,AdS5CFT4.SUSY.SchurKK.gamma_anti H]
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (gammaScale i),smul_neg]
def spinConnection(z:ℝ)(μ:Ix):Mat:=
  (1/4:ℂ) • (∑a:Ix,∑b:Ix,(omega z μ a b:ℂ) • (gamma a*gamma b))
theorem actual_connection(z:ℝ)(μ:Ix):
    spinConnection z μ=if μ=4 then (1/(4*(z:ℂ))) • (gamma 4*gamma 0-gamma 0*gamma 4) else 0:=by
  fin_cases μ <;>simp [spinConnection,omega,Fin.sum_univ_succ,smul_sub,smul_smul] <;>module
theorem actual_t_contract(z:ℝ):
    gamma 4*spinConnection z 4=(-1/(2*(z:ℂ))) • gamma 0:=by
  rw [actual_connection,if_pos rfl,Matrix.mul_smul,mul_sub]
  have T:gamma 4*gamma 4= -(1:Mat):=by rw [gamma_square];norm_num [eta]
  have A:gamma 4*gamma 0= -(gamma 0*gamma 4):=gamma_anti (by decide)
  have E:gamma 4*(gamma 4*gamma 0)= -gamma 0:=by rw [←mul_assoc,T,neg_mul,one_mul]
  have F:gamma 4*(gamma 0*gamma 4)=gamma 0:=by rw [←mul_assoc,A,neg_mul,mul_assoc,T,mul_neg,mul_one,neg_neg]
  rw [E,F]
  module

def originalConnectionTerm(ell b z:ℝ):Mat:=
  ∑μ:Ix,(invViel ell b z μ μ:ℂ) • (gamma μ*spinConnection z μ)
theorem actual_dirac_connection {ell b z:ℝ}(ep:0<ell)(zp:0<z):
    originalConnectionTerm ell b z=(-1/(2*(ell:ℂ))) • gamma 0:=by
  have R(μ:Ix):gamma μ*spinConnection z μ=if μ=4 then (-1/(2*(z:ℂ))) • gamma 0 else 0:=by
    by_cases H:μ=4
    · subst μ;simpa using actual_t_contract z
    · simp [actual_connection,H]
  unfold originalConnectionTerm
  simp_rw [R]
  norm_num [Fin.sum_univ_succ,invViel,scale,smul_smul]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr ep.ne',Complex.ofReal_ne_zero.mpr zp.ne']
#print axioms gamma_square
#print axioms actual_dirac_connection
end AdS5CFT4.Gauge.RNDirac
