import AdS5CFT4.SUSY.RankHardFermionFlavor
import AdS5CFT4.SUSY.SchurAdS5Connection
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Actual unit Poincare AdS4 radial spin connection for the
gauge-theory inverse-z fermionic mass. Restrict the previously
verified Euclidean Clifford coframe to four directions; the
omitted fifth direction is not part of this conformal geometry.
Original Weyl transformation of the 4d fermion has weight 3/2.
No full interacting defect spinor quantization claimed. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Real Matrix Complex BigOperators
open AdS5CFT4.SUSY.SchurKK (Γ spinConn omega each_contract Spin)
abbrev DMat:=AdS5CFT4.SUSY.SchurKK.Mat
abbrev SV:=Spin→ℂ
def gamma4(i:Fin 4):DMat:=Γ i.castSucc
def connection4(z:ℝ)(μ:Fin 4):DMat:=(1/4:ℂ)•
 ∑a:Fin 4,∑b:Fin 4,(omega z μ.castSucc a.castSucc b.castSucc:ℂ)•
     (gamma4 a*gamma4 b)
theorem true_restricted_connection(z:ℝ)(μ:Fin 4):
 connection4 z μ=spinConn z μ.castSucc:=by
 fin_cases μ <;>
  simp [connection4,gamma4,AdS5CFT4.SUSY.SchurKK.spinConn,omega,
    AdS5CFT4.SUSY.SchurKK.δ,Fin.sum_univ_succ,smul_smul] <;>module
theorem true_dirac4_connection {z:ℝ}(Z:z≠0):
 (∑μ:Fin 4,(z:ℂ) • (gamma4 μ*connection4 z μ))=(-3/2:ℂ)•Γ 0:=by
 have E:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Z
 have H:(z:ℂ)*(-1/(2*(z:ℂ)))= -1/2:=by field_simp [E] <;>ring
 have R(μ:Fin 4):(z:ℂ)•(gamma4 μ*connection4 z μ)=
    if μ=0 then 0 else (-1/2:ℂ)•Γ 0:=by
  rw [true_restricted_connection,gamma4,each_contract]
  by_cases M:μ=0 <;>simp [M,H,smul_smul,Fin.ext_iff] <;>module
 simp_rw [R]
 simp [Fin.sum_univ_four]
 module
def radial4(m z:ℝ)(v dv:SV):SV:=
 (z:ℝ) • (Γ 0*ᵥdv)+(∑μ:Fin 4,(z:ℂ)•(gamma4 μ*connection4 z μ))*ᵥv-m•v
theorem actual_radial4(m z:ℝ)(Z:z≠0)(v dv:SV):
 radial4 m z v dv=(z:ℝ)•(Γ 0*ᵥdv)+(-3/2:ℝ)•(Γ 0*ᵥv)-m•v:=by
 rw [radial4,true_dirac4_connection Z,Matrix.smul_mulVec]
 have J:((-3/2:ℝ):ℂ)= -3/2:=by norm_num
 rw [←J]
 rfl
def spinWave4(d:ℝ)(v:SV)(z:ℝ):SV:=(z^d:ℝ)•v
theorem wave_jet4(d:ℝ)(v:SV){z:ℝ}(Z:0<z):
 HasDerivAt (spinWave4 d v) ((d*z^(d-1):ℝ)•v) z:=
 (Real.hasDerivAt_rpow_const (Or.inl Z.ne')).smul_const v
theorem exact_mass_rate(m d s:ℝ)(v:SV){z:ℝ}(Z:0<z)
 (E:Γ 0*ᵥv=(s:ℝ)•v):
 radial4 m z (spinWave4 d v z) (deriv (spinWave4 d v) z)
    =(z^d*((d-3/2)*s-m):ℝ)•v:=by
 rw [actual_radial4 m z Z.ne',(wave_jet4 d v Z).deriv]
 unfold spinWave4
 rw [Matrix.mulVec_smul,Matrix.mulVec_smul,E]
 have B:z*z^(d-1)=z^d:=by
  calc _=z^(1:ℝ)*z^(d-1):=by rw [Real.rpow_one]
       _=_:=by rw [←Real.rpow_add Z];congr 1;ring
 simp only [smul_smul,←add_smul,←sub_smul]
 congr 1
 calc _=(d*s)*(z*z^(d-1))+(-3/2)*(z^d*s)-m*z^d:=by ring
      _=_:=by rw [B];ring
theorem high_fermion_dim(l:ℝ)(L:0≤l):max (3/2+l) (3/2-l)=3/2+l:=by
 rw [max_eq_left (by linarith)]
theorem low_fermion_dim(l:ℝ)(L:0≤l):
 max (3/2+(-(l+1))) (3/2-(-(l+1)))=l+5/2:=by rw [max_eq_right (by linarith)];ring
#print axioms true_restricted_connection
#print axioms true_dirac4_connection
#print axioms exact_mass_rate
end AdS5CFT4.SUSY.RankHard
