import AdS5CFT4.Moduli.CoulombSommerfeldRadial
import AdS5CFT4.Moduli.CoulombShearProcaThreshold
import AdS5CFT4.Moduli.CoulombOniumWDictionary
noncomputable section
namespace AdS5CFT4.Moduli.CoulombSommerfeld
open Real Filter Set
open scoped Topology
open CoulombThreshold (threshold)
theorem weak_eta_limit:Tendsto enhancement (𝓝[>] (0:ℝ)) (𝓝 1):=by
 have D:HasDerivAt (fun e:ℝ=>1-exp (-2*π*e)) (2*π) 0:=by
   simpa using ((((hasDerivAt_id (0:ℝ)).const_mul (-2*π)).exp).const_sub 1)
 have A:=D.tendsto_slope_zero_right
 have L:Tendsto (fun e:ℝ=>(1-exp (-2*π*e))/e) (𝓝[>]0) (𝓝 (2*π)):=by
   simpa [div_eq_mul_inv,mul_comm] using A
 have T:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>2*π) (𝓝[>]0) (𝓝 (2*π))).div L (show 2*π≠0 by positivity)
 have H:Tendsto (fun e:ℝ=>2*π/((1-exp (-2*π*e))/e)) (𝓝[>]0) (𝓝 1):=by
   have E:(2*π:ℝ)/(2*π)=1:=div_self (by positivity)
   rw [E] at T
   exact T
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with e ep
 have P:0<e:=ep
 rw [exact_Sommerfeld P]
 have d:1-exp (-2*π*e)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith [mul_pos pi_pos P]))).ne'
 field_simp [P.ne',d] <;>ring
lemma actual_p_factor {μ κ p:ℝ}(mp:0<μ)(kp:0<κ)(pp:0<p):
 p*enhancement (eta μ κ p)=2*π*μ*κ/(1-exp (-(2*π*μ*κ)/p)):=by
 unfold eta
 rw [exact_Sommerfeld (div_pos (mul_pos mp kp) pp)]
 rw [show -2*π*(μ*κ/p)= -(2*π*μ*κ)/p by ring]
 have P:0<2*π*μ*κ/p:=by positivity
 have D:1-exp (-(2*π*μ*κ)/p)≠0:=(sub_pos.mpr (exp_lt_one_iff.mpr (by rw [neg_div];linarith [P]))).ne'
 field_simp [pp.ne',D] <;>ring
theorem physical_p_factor_limit {μ κ:ℝ}(mp:0<μ)(kp:0<κ):
 Tendsto (fun p=>p*enhancement (eta μ κ p)) (𝓝[>] (0:ℝ)) (𝓝 (2*π*μ*κ)):=by
 have C:-(2*π*μ*κ)<0:=neg_lt_zero.mpr (by positivity)
 have A:Tendsto (fun p:ℝ=> -(2*π*μ*κ)/p) (𝓝[>]0) atBot:=by
   simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero:Tendsto (fun p:ℝ=>p⁻¹) (𝓝[>]0) atTop).const_mul_atTop_of_neg C
 have B:=tendsto_exp_atBot.comp A
 have T:Tendsto (fun p:ℝ=>2*π*μ*κ/(1-exp (-(2*π*μ*κ)/p))) (𝓝[>]0) (𝓝 (2*π*μ*κ)):=by
   have T:=(tendsto_const_nhds : Tendsto (fun _:ℝ=>2*π*μ*κ) (𝓝[>]0) (𝓝 (2*π*μ*κ))).div (B.const_sub 1) (by norm_num: (1:ℝ)-0≠0)
   simp only [sub_zero,div_one] at T
   exact T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with p pp
 exact (actual_p_factor mp kp pp).symm
lemma actual_massive_phase {M p:ℝ}(mp:0<M)(pp:0<p):
 threshold M (4*(M^2+p^2))=p/(16*π^2*sqrt (M^2+p^2)):=by
 have P:0<M^2+p^2:=by positivity
 have B:4*M^2<4*(M^2+p^2):=by nlinarith [sq_pos_of_pos pp]
 unfold threshold
 rw [if_pos B,show 1-4*M^2/(4*(M^2+p^2))=p^2/(M^2+p^2) by field_simp [P.ne'] <;>ring,sqrt_div (sq_nonneg p),sqrt_sq pp.le]
 field_simp [pi_ne_zero,(sqrt_pos.mpr P).ne'] <;>ring
/-- Actual rest vector stress source is 8M⁴. Here only its leading NR
local S-wave coefficient is resummed, no matching of full interacting
relativistic spectral function or other partial waves. -/
def localShearDensity(M μ κ p:ℝ):ℝ:=
 CoulombShearProca.meanPoly M 0*threshold M (4*(M^2+p^2))*enhancement (eta μ κ p)
lemma actual_rest_source(M:ℝ):CoulombShearProca.meanPoly M 0=8*M^4:=by unfold CoulombShearProca.meanPoly;ring
lemma actual_NR_read {M μ κ p:ℝ}(mp:0<M)(pp:0<p):
 localShearDensity M μ κ p=8*M^4*(p*enhancement (eta μ κ p))/(16*π^2*sqrt (M^2+p^2)):=by
 unfold localShearDensity
 rw [actual_rest_source,actual_massive_phase mp pp]
 ring
theorem actual_local_threshold {M μ κ:ℝ}(mp:0<M)(up:0<μ)(kp:0<κ):
 Tendsto (localShearDensity M μ κ) (𝓝[>] (0:ℝ)) (𝓝 (M^3*μ*κ/π)):=by
 have C:ContinuousAt (fun p:ℝ=>sqrt (M^2+p^2)) 0:=by fun_prop
 have B:Tendsto (fun p:ℝ=>sqrt (M^2+p^2)) (𝓝[>]0) (𝓝 M):=by
   simpa [sqrt_sq mp.le] using C.continuousWithinAt (s:=Ioi 0) |>.tendsto
 have A:=((physical_p_factor_limit up kp).const_mul (8*M^4)).div (B.const_mul (16*π^2)) (by positivity)
 have E:8*M^4*(2*π*μ*κ)/(16*π^2*M)=M^3*μ*κ/π:=by field_simp [pi_ne_zero,mp.ne'] <;>ring
 rw [E] at A
 apply A.congr'
 filter_upwards [self_mem_nhdsWithin] with p pp
 exact (actual_NR_read mp pp).symm
def physicalDensity {N:ℕ}(g:ℝ)(x:Positions N)(a b:Fin N)(p:ℝ):ℝ:=
 localShearDensity (StaticForce.physicalMass g x a b) (CoulombOnium.reducedMass (StaticForce.physicalMass g x a b)) (CoulombOnium.kappa g) p
theorem actual_W_threshold {N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N){a b:Fin N}(sep:displacement x a b≠0):
 Tendsto (physicalDensity g x a b) (𝓝[>] (0:ℝ))
   (𝓝 (g^2*(StaticForce.physicalMass g x a b)^4/(2*π^2))):=by
 have M:0<StaticForce.physicalMass g x a b:=by
   rw [StaticForce.physical_mass_exact gp]
   exact mul_pos gp (sqrt_pos.mpr (StaticForce.mass_pos sep))
 have U:0<CoulombOnium.reducedMass (StaticForce.physicalMass g x a b):=by unfold CoulombOnium.reducedMass;positivity
 have K:0<CoulombOnium.kappa g:=by unfold CoulombOnium.kappa;positivity
 have L:=actual_local_threshold M U K
 have E:(StaticForce.physicalMass g x a b)^3*CoulombOnium.reducedMass (StaticForce.physicalMass g x a b)*CoulombOnium.kappa g/π=
    g^2*(StaticForce.physicalMass g x a b)^4/(2*π^2):=by unfold CoulombOnium.reducedMass CoulombOnium.kappa;ring
 rw [E] at L
 exact L
#print axioms weak_eta_limit
#print axioms actual_massive_phase
#print axioms actual_local_threshold
#print axioms actual_W_threshold
end AdS5CFT4.Moduli.CoulombSommerfeld
