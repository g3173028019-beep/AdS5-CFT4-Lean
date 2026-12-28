import AdS5CFT4.SUSY.HooftLineDisplacementForce
import AdS5CFT4.SUSY.HooftLineDisplacementGaussian
import AdS5CFT4.Localization.DefectFixedRankStrong
/-! Independent straight magnetic Cartan stress/displacement
leading coefficient and selected tracefree minuscule magnetic
charge compared to the independently verified *actual finite
rank* dual-electric circle derivative. No claim of general
non-Abelian quantum duality: use the physical global-form
S-dual minuscule choice and C_D=12 B relation as interpretation
of the exact numerical leading-coefficient comparison.
The residual constant is not computed by the magnetic tree. -/
noncomputable section
open Matrix BigOperators Real Filter
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
theorem actual_force_Gaussian_source(b A r g:ℝ)(hr:0<r)(hg:g≠0)(U V:Fin 3→ℝ)(i:Fin 3):
 fullForce b A r g U V i=cartanForce b g U V i:=by
 rw [actual_full_force b A r g hr hg,cartanForce]
def minB(n:ℕ)(i:Fin (n+1)):ℝ:=(if i=0 then 1 else 0)-1/(n+1:ℕ)
lemma minB_trace(n:ℕ):(∑i:Fin (n+1),minB n i)=0:=by
 unfold minB
 simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
  Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
 push_cast
 have H:(n:ℝ)+1≠0:=by positivity
 field_simp [H];ring
theorem actual_minB_norm(n:ℕ):(∑i:Fin (n+1),minB n i^2)=(n:ℝ)/(n+1:ℕ):=by
 have E:∀i:Fin (n+1),minB n i^2=(if i=0 then (1-1/(n+1:ℕ):ℝ)^2 else (1/(n+1:ℕ):ℝ)^2):=by
  intro i;by_cases h:i=0 <;>simp [minB,h]
 simp_rw [E]
 rw [Fin.sum_univ_succ]
 simp
 push_cast
 have H:(n:ℝ)+1≠0:=by positivity
 field_simp [H];ring
theorem actual_minuscule_CD(n:ℕ)(g t:ℝ)(hg:g≠0)(ht:t≠0)(i j:Fin 3):
 colorDisplacement (minB n) g t i j=
 12*((n:ℝ)/(n+1:ℕ))/(g^2*t^4)*kr3 i j:=by
 rw [actual_color_cov _ g t hg ht,actual_minB_norm]
open AdS5CFT4.Localization.FixedRankDefect
open AdS5CFT4.Localization
def dualLambda(n:ℕ)(a:ℝ):ℝ:=16*π^2*(n+1:ℕ)*a
def magneticLead(n:ℕ)(a:ℝ):ℝ:=12*((n:ℝ)/(n+1:ℕ))*a
theorem actual_dual_residual(n:ℕ):
 Tendsto (fun a:ℝ=>12*circleResponse (circleSU (n+1)) (dualLambda n a)-magneticLead n a)
 atTop (𝓝 (6*(n:ℝ)/π^2)):=by
 have H:0<16*π^2*(n+1:ℕ):=by positivity
 have T:Tendsto (dualLambda n) atTop atTop:=by
  unfold dualLambda
  exact tendsto_id.const_mul_atTop H
 have P:=((actual_fixed_strong n).comp T).const_mul 12
 have E:12*((n:ℝ)/(2*π^2))=6*(n:ℝ)/π^2:=by ring
 rw [E] at P
 apply P.congr'
 filter_upwards with a
 simp only [Function.comp_apply]
 unfold dualLambda magneticLead
 push_cast
 have N:(n:ℝ)+1≠0:=by positivity
 field_simp [N,Real.pi_ne_zero]
#print axioms actual_force_Gaussian_source
#print axioms minB_trace
#print axioms actual_minB_norm
#print axioms actual_minuscule_CD
#print axioms actual_dual_residual
end AdS5CFT4.SUSY.HooftLine
