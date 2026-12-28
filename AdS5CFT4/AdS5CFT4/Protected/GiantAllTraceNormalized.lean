import AdS5CFT4.Protected.GiantAllTraceExtremal
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
namespace AdS5CFT4.Protected.GiantAllCut
open Finset Filter MvPolynomial Exterior
open AdS5CFT4.Protected.TraceSplit (P tr)
open scoped Classical ComplexConjugate Topology

def fall(N J q:ℕ):ℂ:=∏r∈range q,((N-J-r:ℕ):ℂ)
lemma norm_factor(N J q:ℕ):fNorm N (J+q)=fall N J q*fNorm N J:=by
 induction q with
 |zero=>simp [fall]
 |succ q ih=>
   rw [show J+(q+1)=J+q+1 by omega,norm_step,ih,show N-(J+q)=N-J-q by omega]; simp only [fall,prod_range_succ]; ring
lemma norm_real(N J:ℕ):conj (fNorm N J)=fNorm N J:=by simp [fNorm]
lemma norm_nezero{N J:ℕ}(h:J≤N):fNorm N J≠0:=by
 unfold fNorm
 exact_mod_cast Nat.mul_ne_zero (Nat.choose_pos h).ne' (Nat.factorial_ne_zero J)
def lightNorm(N p:ℕ):ℂ:=Gaussian.inner (tr N (p+1)) (tr N (p+1))
def amp(N J p:ℕ):ℂ:=Gaussian.inner (tr N (p+1)*column N J) (column N (J+(p+1)))
def unitSq(N J p:ℕ):ℂ:=conj (amp N J p)*amp N J p/(fNorm N J*fNorm N (J+(p+1))*lightNorm N p)
lemma amp_square(N J p:ℕ):conj (amp N J p)*amp N J p=fNorm N (J+(p+1))*fNorm N (J+(p+1)):=by
 unfold amp
 rw [actual_column_trace,map_mul,map_pow,map_neg,map_one,norm_real]
 have S:(-1:ℂ)^p*(-1:ℂ)^p=1:=by rw [←mul_pow];norm_num
 calc _=(((-1:ℂ)^p*(-1:ℂ)^p)*(fNorm N (J+(p+1))*fNorm N (J+(p+1)))):=by ring
      _=_:=by rw [S,one_mul]
theorem actual_unitSq(N J p:ℕ)(h:J+(p+1)≤N):unitSq N J p=fall N J (p+1)/lightNorm N p:=by
 rw [unitSq,amp_square]
 calc _=fNorm N (J+(p+1))/(fNorm N J*lightNorm N p):=by
         rw [show fNorm N J*fNorm N (J+(p+1))*lightNorm N p=fNorm N (J+(p+1))*(fNorm N J*lightNorm N p) by ring,mul_div_mul_left _ _ (norm_nezero h)]
      _=_:=by rw [norm_factor,mul_comm (fall N J (p+1)) (fNorm N J),mul_div_mul_left _ _ (norm_nezero (show J≤N by omega))]
/-- J is a genuinely moving giant charge. Finite-rank exclusion is required eventually. -/
theorem actual_joint_limit(p:ℕ)(J:ℕ→ℕ)(j:ℂ)
 (hR:∀ᶠN:ℕ in atTop,J N+(p+1)≤N)
 (hJ:Tendsto (fun N:ℕ=>(J N:ℂ)/(N:ℂ)) atTop (𝓝 j))
 (hG:Tendsto (fun N:ℕ=>lightNorm N p/(N:ℂ)^(p+1)) atTop (𝓝 ((p+1:ℕ):ℂ))):
 Tendsto (fun N:ℕ=>unitSq N (J N) p) atTop (𝓝 ((1-j)^(p+1)/((p+1:ℕ):ℂ))) := by
 have V(r:ℕ):Tendsto (fun N:ℕ=>(1:ℂ)-(J N:ℂ)/(N:ℂ)-(r:ℂ)*(N:ℂ)⁻¹) atTop (𝓝 (1-j)):=by
   simpa using ((tendsto_const_nhds.sub hJ).sub ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℂ)).const_mul (r:ℂ)))
 have W:=tendsto_finsetProd (range (p+1)) (fun r _=>V r)
 simp only [prod_const,card_range] at W
 have F:Tendsto (fun N:ℕ=>fall N (J N) (p+1)/(N:ℂ)^(p+1)) atTop (𝓝 ((1-j)^(p+1))):=by
   apply W.congr'
   filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with N hN h1
   have hn:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
   calc _=∏r∈range (p+1),((N-J N-r:ℕ):ℂ)/(N:ℂ):=by
          apply prod_congr rfl;intro r hr
          have er:r<p+1:=mem_range.mp hr
          rw [Nat.cast_sub (show r≤N-J N by omega),Nat.cast_sub (show J N≤N by omega)]
          field_simp [hn] <;>ring
        _=_:=by rw [prod_div_distrib,prod_const,card_range];rfl
 have H:=F.div hG (by exact_mod_cast (Nat.succ_ne_zero p))
 apply H.congr'
 filter_upwards [hR,eventually_ge_atTop (1:ℕ)] with N hN h1
 change (fall N (J N) (p+1)/(N:ℂ)^(p+1))/(lightNorm N p/(N:ℂ)^(p+1))=unitSq N (J N) p
 rw [div_div_div_cancel_right₀ (pow_ne_zero _ (show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega))),actual_unitSq N (J N) p hN]
#print axioms actual_unitSq
#print axioms actual_joint_limit
end AdS5CFT4.Protected.GiantAllCut
