import AdS5CFT4.Localization.RankJumpShiftedTail
import AdS5CFT4.Localization.RankJumpShiftedMeasure
/-! All actual finite-rank moments of the shifted Nahm weight
on the original undamped real Lebesgue Cartan. The polynomial
Vandermonde is retained, with integrability proved before
removing the positive Gaussian regulator. -/
noncomputable section
open Real Set MeasureTheory Finset MvPolynomial
namespace AdS5CFT4.Localization.RankJumpShifted

def absMoment(k:ℕ)(a:ℝ):ℝ:=|a|^k*exp (-π*|a|)
theorem abs_moment_I(k:ℕ):Integrable (absMoment k):=by
  have T:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(k:ℝ)) (b:=π)
    (by have :=Nat.cast_nonneg (α:=ℝ) k;linarith) (by norm_num) pi_pos
  have H:IntegrableOn (absMoment k) (Ioi (0:ℝ)):=by
    apply T.congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a A
    simp [absMoment,abs_of_nonneg A.out.le]
  have G:IntegrableOn (absMoment k) (Ici (0:ℝ)):=Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi H
  have S:=((Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).2 G
  have E:(absMoment k ∘ fun a:ℝ=> -a)=absMoment k:=by ext a;simp [absMoment]
  rw [E] at S
  have Q:IntegrableOn (absMoment k) (Iic (0:ℝ)):=by convert S using 1;ext a;simp
  rw [←integrableOn_univ,←Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
  exact ⟨Q,H⟩

theorem shifted_power_bound(k:ℕ)(a:ℝ):(1+|a|)^k≤2^k*(1+|a|^k):=by
  by_cases H:|a|≤1
  · have E:=pow_le_pow_left₀ (show 0≤1+|a| by positivity) (show 1+|a|≤2 by linarith) k
    exact E.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)))
  · have E:=pow_le_pow_left₀ (show 0≤1+|a| by positivity) (show 1+|a|≤2*|a| by linarith [le_of_not_ge H]) k
    rw [mul_pow] at E
    exact E.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))

theorem actual_one_moment_I(odd:Bool)(m k:ℕ):Integrable (fun a:ℝ=>a^k*oneWeight odd m a):=by
  have C:0≤tailC m *2^(2*m+1):=by unfold tailC;positivity
  have J:=((abs_moment_I k).add (abs_moment_I (k+(2*m+1)))).const_mul (tailC m *2^(2*m+1))
  apply J.mono' ((measurable_id.pow_const k).mul (one_measurable odd m)).aestronglyMeasurable
  filter_upwards with a
  change ‖a^k*oneWeight odd m a‖ ≤ (tailC m*2^(2*m+1))*(absMoment k a+absMoment (k+(2*m+1)) a)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (one_pos odd m a)]
  have T:oneWeight odd m a≤tailC m*(1+|a|)^(2*m+1)*exp (-π*|a|):=by
    exact weight_exp_tail odd m a
  calc
    _≤|a|^k*(tailC m*(1+|a|)^(2*m+1)*exp (-π*|a|)):=mul_le_mul_of_nonneg_left T (by positivity)
    _≤|a|^k*(tailC m*(2^(2*m+1)*(1+|a|^(2*m+1)))*exp (-π*|a|)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (shifted_power_bound (2*m+1) a) (by unfold tailC;positivity)
    _=_:=by unfold absMoment;rw [pow_add];ring

variable {N:ℕ}

def undamped(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ)(x:cartan N):ℝ:=
  eval x p*matrixWeight odd m 1 x

theorem undamped_I(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ):
    Integrable (undamped odd m p) (Measure.pi (fun _:Fin N=>(volume:Measure ℝ))):=by
  induction p using MvPolynomial.induction_on' with
  | monomial a v=>
    have H:=Integrable.fintype_prod (μ:=fun _:Fin N=>(volume:Measure ℝ))
      (fun i:Fin N=>actual_one_moment_I odd m (a i))
    refine (H.const_mul v).congr (Filter.Eventually.of_forall (fun x=>?_))
    change v*(∏ i:Fin N,x i^(a i)*oneWeight odd m (x i))=_
    rw [prod_mul_distrib]
    unfold undamped matrixWeight
    rw [eval_monomial,a.prod_fintype _ (fun i=>pow_zero (x i))]
    simp only [one_mul]
    ring
  | add p q P Q=>
    refine (P.add Q).congr (Filter.Eventually.of_forall (fun x=>?_))
    simp only [undamped,map_add,Pi.add_apply,add_mul]

theorem actual_undamped_weyl_I(odd:Bool)(m:ℕ)(p:MvPolynomial (Fin N) ℝ):
    Integrable (fun x:cartan N=>weylWeight x*eval x p*matrixWeight odd m 1 x)
      (Measure.pi (fun _:Fin N=>(volume:Measure ℝ))):=by
  exact (undamped_I odd m (MatrixStein.z N*p)).congr (Filter.Eventually.of_forall (fun x=>by
    unfold undamped
    rw [map_mul,MatrixStein.z_eval]))

#print axioms actual_one_moment_I
#print axioms actual_undamped_weyl_I
end AdS5CFT4.Localization.RankJumpShifted
