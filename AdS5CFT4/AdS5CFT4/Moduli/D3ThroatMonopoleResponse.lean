import AdS5CFT4.Moduli.D3ThroatMonopoleMeasure
import AdS5CFT4.Moduli.CoulombThresholdBrane
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
noncomputable section
namespace AdS5CFT4.Moduli.ThroatMonopole
open Real Matrix Filter Set Finset
open scoped Topology BigOperators
def B {K:ℕ}(P:Fin K→D3Transverse)(r:ℝ):Mat K:=1+(r^4)•G P
def responseMat {K:ℕ}(P:Fin K→D3Transverse)(r:ℝ):Mat K:=(r^4)•(B P r)⁻¹
def coefficients {K:ℕ}(P:Fin K→D3Transverse)(r:ℝ)(U:Fin K→ℝ):Fin K→ℝ:=(responseMat P r).mulVec U
lemma B_zero {K:ℕ}(P:Fin K→D3Transverse):B P 0=1:=by simp [B]
lemma B_cont {K:ℕ}(P:Fin K→D3Transverse):Continuous (B P):=by unfold B;fun_prop
lemma inverse_cont {K:ℕ}(P:Fin K→D3Transverse):ContinuousAt (fun r=>(B P r)⁻¹) 0:=by
 have D:(B P 0).det≠0:=by rw [B_zero,det_one];norm_num
 exact (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ D)).comp (B_cont P).continuousAt
lemma eventual_invertible {K:ℕ}(P:Fin K→D3Transverse):∀ᶠ r:ℝ in 𝓝[>]0,(B P r).det≠0:=by
 have T:Tendsto (fun r=>(B P r).det) (𝓝 0) (𝓝 1):=by simpa [B_zero] using (B_cont P).matrix_det.continuousAt (x:=(0:ℝ)) |>.tendsto
 exact (T.eventually (eventually_ne_nhds (one_ne_zero:(1:ℝ)≠0))).filter_mono nhdsWithin_le_nhds
lemma eventual_small {K:ℕ}(P:Fin K→D3Transverse)(sep:Function.Injective P):∀ᶠ r:ℝ in 𝓝[>]0,Small P r:=by
 unfold Small
 apply eventually_all.mpr;intro i
 apply eventually_all.mpr;intro j
 by_cases E:i=j
 · exact Filter.Eventually.of_forall (fun _ h=>False.elim (h E))
 · have dp:0<‖P j-P i‖:=norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>E (sep h).symm))
   have A:∀ᶠ r:ℝ in 𝓝[>]0,r<‖P j-P i‖/2:=(eventually_lt_nhds (half_pos dp)).filter_mono nhdsWithin_le_nhds
   exact A.mono (fun r H _=>by linarith)
lemma mean_matrix {K:ℕ}(P:Fin K→D3Transverse)(c:Fin K→ℝ){r:ℝ}(rp:0<r)(sm:Small P r):
 mean P c r=(r^4)⁻¹•(B P r).mulVec c:=by
 funext i
 rw [actual_mean_response P c rp sm i]
 unfold B
 rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
 simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
 field_simp [rp.ne'] <;>ring
/-- Actual mean constraints restricted to finite monopole superpositions. -/
theorem actual_mean_solution {K:ℕ}(P:Fin K→D3Transverse)(U:Fin K→ℝ){r:ℝ}(rp:0<r)(sm:Small P r)(dn:(B P r).det≠0):
 mean P (coefficients P r U) r=U:=by
 rw [mean_matrix P _ rp sm]
 unfold coefficients responseMat
 rw [Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr dn),Matrix.one_mulVec,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ rp.ne'),one_smul]
theorem actual_mean_unique {K:ℕ}(P:Fin K→D3Transverse)(c U:Fin K→ℝ){r:ℝ}(rp:0<r)(sm:Small P r)(dn:(B P r).det≠0)
 (H:mean P c r=U):c=coefficients P r U:=by
 rw [mean_matrix P c rp sm] at H
 unfold coefficients responseMat
 rw [←H,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dn),Matrix.one_mulVec,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ rp.ne'),one_smul]
theorem eventual_actual_solution {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)(qp:∀i,0<Q i)
 (sep:Function.Injective P)(U:Fin K→ℝ):∀ᶠ r:ℝ in 𝓝[>]0,
 mean P (coefficients P r U) r=U ∧ ∀i,scalarFlux h P Q (coefficients P r U) r i=4*π^3*coefficients P r U i:=by
 filter_upwards [self_mem_nhdsWithin,eventual_small P sep,eventual_invertible P] with r rp sm dn
 exact ⟨actual_mean_solution P U rp sm dn,fun i=>actual_monopole_flux kp h hp P Q _ qp rp sm i⟩
lemma actual_inverse_difference {K:ℕ}(P:Fin K→D3Transverse)(r:ℝ)(dn:(B P r).det≠0):
 (B P r)⁻¹-1= -(r^4)•((B P r)⁻¹*G P):=by
 have H:=Matrix.nonsing_inv_mul (B P r) (isUnit_iff_ne_zero.mpr dn)
 change (B P r)⁻¹*(1+(r^4)•G P)=1 at H
 rw [mul_add,mul_one,Matrix.mul_smul] at H
 calc
  _=((B P r)⁻¹+(r^4)•((B P r)⁻¹*G P))-1-(r^4)•((B P r)⁻¹*G P):=by abel
  _=_:=by rw [H,sub_self,zero_sub,neg_smul]
lemma actual_offdiag_formula {K:ℕ}(P:Fin K→D3Transverse){r:ℝ}(rp:0<r)(dn:(B P r).det≠0){i j:Fin K}(ij:i≠j):
 responseMat P r i j/r^8= -((B P r)⁻¹*G P) i j:=by
 have H:=congrArg (fun A:Mat K=>A i j) (actual_inverse_difference P r dn)
 simp only [Matrix.sub_apply,Matrix.one_apply,if_neg ij,sub_zero,Matrix.smul_apply,smul_eq_mul] at H
 unfold responseMat
 simp only [Matrix.smul_apply,smul_eq_mul]
 rw [H]
 field_simp [rp.ne'] <;>ring
theorem actual_offdiag_limit {K:ℕ}(P:Fin K→D3Transverse){i j:Fin K}(ij:i≠j):
 Tendsto (fun r=>responseMat P r i j/r^8) (𝓝[>]0) (𝓝 (-G P i j)):=by
 have I:ContinuousAt (fun r=>(B P r)⁻¹) 0:=inverse_cont P
 have M:ContinuousAt (fun r=>(B P r)⁻¹*G P) 0:=I.mul continuousAt_const
 have F:ContinuousAt (fun r=>-((B P r)⁻¹*G P) i j) 0:=
   ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp M)).neg
 have A:Tendsto (fun r=>-((B P r)⁻¹*G P) i j) (𝓝[>]0) (𝓝 (-G P i j)):=by
   simpa [B_zero] using F.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>](0:ℝ)≤𝓝 0)
 apply A.congr'
 filter_upwards [eventual_invertible P,self_mem_nhdsWithin] with r dn rp
 exact (actual_offdiag_formula P rp dn ij).symm
theorem actual_mass_scaled_mix {N:ℕ}{α:ℝ}(ap:0<α)(g:ℝ)(x:Positions N)(r:MultiPhoton.RootPair N)
 (d:‖CoulombThreshold.centerD3 α g x r.val.2-CoulombThreshold.centerD3 α g x r.val.1‖≠0):
 -G (CoulombThreshold.centerD3 α g x) r.val.1 r.val.2= -(stringTension α)^4/(CoulombThreshold.rootMass g x r)^4:=by
 unfold G
 rw [if_neg r.property.ne,CoulombThreshold.root_actual_distance ap]
 have H:stringTension α≠0:=inv_ne_zero (stringScale_pos ap).ne'
 field_simp [H,d] <;>ring
#print axioms eventual_actual_solution
#print axioms actual_mean_unique
#print axioms actual_offdiag_limit
#print axioms actual_mass_scaled_mix
end AdS5CFT4.Moduli.ThroatMonopole
