import AdS5CFT4.Gauge.ThermalDilatinoFrame
/-! Genuine 5d Lorentzian Dirac operator at ω=k=0; no invented
scalar wave replacement. Check the original spin connection
contraction with the physical signature Clifford matrices.
The dilatino's minimally coupled neutral effective mass equation
from IIB reduction is the specified field-sector input. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalDilatino
open Matrix Complex AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix eta gamma gamma_square gamma_anti)

def spinConnection(L f D:ℝ)(μ:Ix):Mat:=
  (1/4:ℂ) • (∑a:Ix,∑b:Ix,(omega L f D μ a b:ℂ) • (gamma a*gamma b))
def coefficient(L f D:ℝ)(μ:Ix):ℝ:=if μ=4 then -D/2 else Real.sqrt f/L

theorem actual_spin_connection (L f D:ℝ)(μ:Ix):
    spinConnection L f D μ=if μ=0 then 0 else ((coefficient L f D μ:ℂ)/4) • (gamma μ*gamma 0-gamma 0*gamma μ):=by
  fin_cases μ <;>simp [spinConnection,coefficient,omega,Fin.sum_univ_succ,smul_sub,smul_smul] <;>module

theorem gamma_pair_contract {μ:Ix}(hm:μ≠0):
    gamma μ*(gamma μ*gamma 0-gamma 0*gamma μ)=(2*(eta μ:ℂ)) • gamma 0:=by
  have A:=RNDirac.gamma_anti hm
  have S:=RNDirac.gamma_square μ
  have X:gamma μ*(gamma μ*gamma 0)=(eta μ:ℂ) • gamma 0:=by
    rw [←mul_assoc,S,smul_mul_assoc,one_mul]
  have Y:gamma μ*(gamma 0*gamma μ)=-(eta μ:ℂ) • gamma 0:=by
    rw [←mul_assoc,A,neg_mul,mul_assoc,S,mul_smul_comm,mul_one,neg_smul]
  rw [mul_sub,X,Y]
  module

def originalConnection(L f r D:ℝ):Mat:=
  ∑μ:Ix,(inverseViel L f r μ μ:ℂ) • (gamma μ*spinConnection L f D μ)

theorem actual_connection {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(D:ℝ):
    originalConnection L f r D=((D/(4*Real.sqrt f)+3*Real.sqrt f/(2*r):ℝ):ℂ) • gamma 0:=by
  have A(μ:Ix):gamma μ*spinConnection L f D μ=
      if μ=0 then 0 else ((coefficient L f D μ:ℂ)/4*(2*(eta μ:ℂ))) • gamma 0:=by
    by_cases h:μ=0
    · subst μ;simp [actual_spin_connection]
    · rw [actual_spin_connection,if_neg h,if_neg h,Matrix.mul_smul,gamma_pair_contract h,smul_smul]
  unfold originalConnection
  simp_rw [A]
  norm_num [Fin.sum_univ_succ,inverseViel,scale,RNDirac.eta,coefficient,smul_smul]
  push_cast
  have L0:(L:ℂ)≠0:=ofReal_ne_zero.mpr hl.ne'
  have R0:(r:ℂ)≠0:=ofReal_ne_zero.mpr hr.ne'
  have F0:(Real.sqrt f:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hf).ne'
  simp only [←neg_smul,←add_smul]
  congr 1
  field_simp [L0,R0,F0] <;>ring

/-- The original zero-frequency homogeneous covariant radial equation. -/
def rawRadial(L f r D m:ℝ)(ψ d:Spin→ℂ):Spin→ℂ:=
  ((inverseViel L f r 0 0:ℂ) • gamma 0)*ᵥd+
  ((originalConnection L f r D)-(m:ℂ) • (1:Mat))*ᵥψ

theorem actual_radial_operator {L f r:ℝ}(hl:0<L)(hf:0<f)(hr:0<r)(D m:ℝ)(ψ d:Spin→ℂ):
    rawRadial L f r D m ψ d=
      ((Real.sqrt f:ℝ):ℂ) • (gamma 0*ᵥd)+
      ((D/(4*Real.sqrt f)+3*Real.sqrt f/(2*r):ℝ):ℂ) • (gamma 0*ᵥψ)-(m:ℂ) • ψ:=by
  rw [rawRadial,actual_connection hl hf hr]
  simp [inverseViel,scale,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec]
  module
#print axioms actual_spin_connection
#print axioms actual_connection
#print axioms actual_radial_operator
end AdS5CFT4.Gauge.ThermalDilatino
