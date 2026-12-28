import AdS5CFT4.Moduli.LLMAxisGammaVariance
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Set
open scoped Interval
lemma gamma_succ_ratio(k:ℕ)(s:ℝ):gammaWeight (k+1) s=(s/((k:ℝ)+1))*gammaWeight k s:=by
 unfold gammaWeight
 rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
 field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity] <;>ring
lemma gamma_succ_jet(k:ℕ)(s:ℝ):HasDerivAt (gammaWeight (k+1)) (gammaWeight k s-gammaWeight (k+1) s) s:=by
 have D:=(((hasDerivAt_id s).pow (k+1)).mul ((hasDerivAt_id s).neg.exp)).div_const (((k+1).factorial:ℕ):ℝ)
 apply D.congr_deriv
 unfold gammaWeight
 rw [show k+1-1=k by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
 simp only [Pi.pow_apply,Pi.mul_apply,Pi.neg_apply,id_eq]
 field_simp [show (k.factorial:ℝ)≠0 by positivity,show (k:ℝ)+1≠0 by positivity] <;>ring
lemma gamma_diff_pos(k:ℕ){s:ℝ}(hs:s∈Ioc (0:ℝ) ((k:ℝ)+1)):
 0≤gammaWeight k s-gammaWeight (k+1) s:=by
 rw [gamma_succ_ratio]
 have A:0≤gammaWeight k s:=(gammaWeight_pos k hs.1).le
 have B:s/((k:ℝ)+1)≤1:=(div_le_one₀ (by positivity)).mpr hs.2
 nlinarith [mul_nonneg A (sub_nonneg.mpr B)]
lemma gamma_diff_neg(k:ℕ){s:ℝ}(hs:s∈Ioi ((k:ℝ)+1)):
 gammaWeight k s-gammaWeight (k+1) s≤0:=by
 rw [gamma_succ_ratio]
 have A:0≤gammaWeight k s:=(gammaWeight_pos k ((show 0<(k:ℝ)+1 by positivity).trans hs)).le
 have B:1≤s/((k:ℝ)+1):=(le_div_iff₀ (by positivity)).mpr (by simpa using (show (k:ℝ)+1<s from hs).le)
 nlinarith [mul_nonneg A (sub_nonneg.mpr B)]

def adjacentL1(k:ℕ):ℝ:=∫s in Ioi (0:ℝ),|gammaWeight k s-gammaWeight (k+1) s|
theorem actual_adjacent_L1(k:ℕ):adjacentL1 k=2*gammaWeight (k+1) ((k:ℝ)+1):=by
 let c:ℝ:=(k:ℝ)+1
 let f:ℝ→ℝ:=fun s=>gammaWeight k s-gammaWeight (k+1) s
 have cp:0<c:=by dsimp [c];positivity
 have I:IntegrableOn f (Ioi 0):=(gamma_weight_integrable k).sub (gamma_weight_integrable (k+1))
 have I0:IntegrableOn f (Ioc 0 c):=I.mono_set Ioc_subset_Ioi_self
 have I1:IntegrableOn f (Ioi c):=I.mono_set (Ioi_subset_Ioi cp.le)
 have G(j:ℕ):(∫s in Ioi (0:ℝ),gammaWeight j s)=1:=by simpa [gammaMoment] using gamma_mass j
 have J:(∫s in Ioi (0:ℝ),f s)=0:=by
  unfold f
  rw [integral_sub (gamma_weight_integrable k) (gamma_weight_integrable (k+1)),G,G,sub_self]
 have S:=setIntegral_union (f:=f) Ioc_disjoint_Ioi_same measurableSet_Ioi I0 I1
 rw [Ioc_union_Ioi_eq_Ioi cp.le,J] at S
 have L:(∫s in Ioc 0 c,f s)=gammaWeight (k+1) c:=by
  rw [←intervalIntegral.integral_of_le cp.le]
  have C:Continuous f:=by unfold f gammaWeight;fun_prop
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=c)
   (fun s _=>gamma_succ_jet k s) (C.intervalIntegrable 0 c)
  rw [show gammaWeight (k+1) 0=0 by simp [gammaWeight],sub_zero] at E
  exact E
 have R:(∫s in Ioi c,f s)= -gammaWeight (k+1) c:=by linarith [S,L]
 have A:(∫s in Ioc 0 c,|f s|)=∫s in Ioc 0 c,f s:=by
  apply setIntegral_congr_fun measurableSet_Ioc;intro s hs
  exact abs_of_nonneg (gamma_diff_pos k hs)
 have B:(∫s in Ioi c,|f s|)=∫s in Ioi c,-f s:=by
  apply setIntegral_congr_fun measurableSet_Ioi;intro s hs
  exact abs_of_nonpos (gamma_diff_neg k hs)
 unfold adjacentL1
 change (∫s in Ioi (0:ℝ),|f s|)=2*gammaWeight (k+1) c
 rw [←Ioc_union_Ioi_eq_Ioi cp.le,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi I0.abs I1.abs,A,B,integral_neg,L,R]
 ring
#print axioms gamma_succ_jet
#print axioms actual_adjacent_L1
end AdS5CFT4.Moduli.LLM.Probe
