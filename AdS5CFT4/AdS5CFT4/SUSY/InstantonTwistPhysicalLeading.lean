import AdS5CFT4.SUSY.InstantonTwistModuliCut
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! Read the actual selected semiclassical instanton data in
source arXiv:1609.08164 Eq.4.17–4.30. Physical Grassmann
top-component/measure prefactors, leading Born factors and the
renormalized D66 logarithmic coefficient are external historical
inputs; the actual all-spin projection above is independent.
The selected D644 bare contact coefficient uses the historical
verified four-Gamma contact formula (same (6,4,4) weights). -/
noncomputable section
namespace AdS5CFT4.SUSY.InstantonTwist
open Real

def bare644Coef:ℝ:=π^2/2*(Gamma 5*Gamma 1*Gamma 3*Gamma 3)/(Gamma 6*Gamma 4*Gamma 4)
theorem bare644_read:bare644Coef=π^2/90:=by
 have E3:Gamma 3=2:=by norm_num [show (3:ℝ)=(2:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]
 have E4:Gamma 4=6:=by norm_num [show (4:ℝ)=(3:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]
 have E5:Gamma 5=24:=by norm_num [show (5:ℝ)=(4:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]
 have E6:Gamma 6=120:=by norm_num [show (6:ℝ)=(5:ℕ)+1 by norm_num,Gamma_nat_eq_factorial]
 rw [bare644Coef,E3,E4,E5,E6,Gamma_one]
 ring
def born3(g:ℝ):ℝ:=3*g^6/(4*π^2)^3
def born2Spin2(g:ℝ):ℝ:=3*g^4*((4:ℕ).choose 2:ℝ)*16/(2*(4*π^2)^2)
def threeFixedInstanton(S:ℕ)(g:ℝ):ℝ:=
 (-27/(128*π^10))*g^8*(if S=2 then 6*bare644Coef else 0)
-- The coefficient of ln x² in the D66 source after removing
-- the position-independent counterterm, in source convention.
def twoFixedLog(S T:ℕ)(g:ℝ):ℝ:=
 9/(16*π^10)*g^8*(if S=2∧T=2 then 36*(π^2/20) else 0)
theorem actual_three_absolute(S:ℕ)(g:ℝ):
 threeFixedInstanton S g=if S=2 then -9*g^8/(640*π^8) else 0:=by
 rw [threeFixedInstanton,bare644_read]
 by_cases h:S=2 <;>simp [h] <;>field_simp [Real.pi_ne_zero] <;>ring
theorem actual_two_log_absolute(S T:ℕ)(g:ℝ):
 twoFixedLog S T g=if S=2∧T=2 then 81*g^8/(80*π^8) else 0:=by
 unfold twoFixedLog
 by_cases h:S=2∧T=2 <;>simp [h] <;>field_simp [Real.pi_ne_zero] <;>ring
theorem actual_selected_OPE_ratio(S:ℕ)(g:ℝ)(hg:g≠0):
 threeFixedInstanton S g/born3 g=if S=2 then -3*g^2/(10*π^2) else 0:=by
 rw [actual_three_absolute,born3]
 by_cases h:S=2 <;>simp [h] <;>field_simp [Real.pi_ne_zero,hg] <;>ring
theorem actual_selected_gamma(g:ℝ)(hg:g≠0):
 -twoFixedLog 2 2 g/born2Spin2 g= -(9/5:ℝ)*(g^2/(4*π^2))^2:=by
 rw [actual_two_log_absolute,born2Spin2]
 norm_num [Nat.choose]
 field_simp [Real.pi_ne_zero,hg] <;>ring
theorem higher_spin_no_leading_instanton(S T:ℕ)(h:4≤S)(g:ℝ):
 threeFixedInstanton S g=0∧twoFixedLog S T g=0:=by
 have H:S≠2:=by omega
 simp [actual_three_absolute,actual_two_log_absolute,H]

#print axioms bare644_read
#print axioms actual_three_absolute
#print axioms actual_two_log_absolute
#print axioms actual_selected_OPE_ratio
#print axioms actual_selected_gamma
#print axioms higher_spin_no_leading_instanton
end AdS5CFT4.SUSY.InstantonTwist
