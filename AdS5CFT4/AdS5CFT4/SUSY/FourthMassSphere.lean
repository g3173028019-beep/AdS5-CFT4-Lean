import AdS5CFT4.SUSY.FourthMassBands
import AdS5CFT4.SUSY.LogFourthCumulant

/-! # Actual connected fourth derivative of the sphere free energy
The source-independent Gaussian constant cancels. The remaining term is
the mean fourth insertion plus three times the connected variance of
the quadratic insertion, rather than merely the averaged log action. -/
open Real Set Filter Finset MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.SphereFourth
open AdS5CFT4.Localization Localization.MassKernel Localization.MassAction Localization.MassHessian
open Localization.MassPairs Localization.MassLinear Localization.MassPerturbation

def W (N:ℕ)(s:ℝ) := iteratedDeriv 4 (fun m↦log (Z N s m)) 0

theorem actual (N:ℕ)(s:ℝ): W N s=Z₄ N s 0/partition N-3*(response N s)^2 := by
  have hm:(0:ℝ)∈Ioo (-1:ℝ) 1:=⟨by norm_num,by norm_num⟩
  have P:Z N s 0≠0:=by rw [Z_zero];exact (partition_pos N).ne'
  have H:=log_fourth_jet (f:=Z N s) (f1:=Z1 N s) (f2:=Z₂ N s) (f3:=Z₃ N s) (f4:=Z₄ N s) (Z1_zero N s) (by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2,(dZ N s hm).continuousAt.eventually_ne P] with y hy n
    exact ⟨dZ N s hy,dZ₁ N s hy,dZ₂ N s hy,dZ₃ N s hy,n⟩)
  simpa only [W,Z_zero,z₂,response] using H

private theorem int_const (N:ℕ)(c:ℝ):Integrable (fun _:cartan N↦c) (weylMeasure N):=by
  have B:=size_exp N 0
  simpa only [zero_mul,exp_zero,mul_one] using B.const_mul c

theorem measured_band (N:ℕ)(s:ℝ):contact N-E₂ s*P N 2≤Z₄ N s 0/partition N ∧
    Z₄ N s 0/partition N≤contact N-E₂ s*P N 2 + E₄ N s*P N 4 := by
  let f:cartan N→ℝ:=fun x↦3*(insert s x)^2+L4 s x 0
  have M:Integrable f (weylMeasure N):=by
    have T:Integrable (F4 (N:=N) s 0) (weylMeasure N):=(major_int N s).mono'
      (meas_F4 _ _ _).aestronglyMeasurable (Eventually.of_forall (fun x↦(moments_bound s x (by constructor <;> norm_num:0∈Icc (-1:ℝ) 1)).2))
    exact T.congr (Eventually.of_forall (fun x↦by simp [F4,F,f]))
  have I:=int_const N (contact N);have J:=(int_pair N 2).const_mul (E₂ s)
  have K:=(int_pair N 4).const_mul (E₄ N s)
  have lo:=integral_mono (I.sub J) M (fun x↦(full_band s x).1)
  have hi:=integral_mono M ((I.sub J).add K) (fun x↦(full_band s x).2)
  have C:(∫_:cartan N,contact N ∂weylMeasure N)=contact N*partition N:=by
    rw [←measure_one N,←integral_const_mul];simp only [mul_one]
  rw [integral_add' (I.sub J) K] at hi
  simp only [Pi.sub_apply,integral_sub I J,integral_const_mul,C] at lo hi
  rw [z₄]
  change contact N-E₂ s*P N 2≤(∫x,f x ∂weylMeasure N)/partition N ∧
    (∫x,f x ∂weylMeasure N)/partition N≤contact N-E₂ s*P N 2+E₄ N s*P N 4
  unfold P
  refine ⟨(le_div_iff₀ (partition_pos N)).mpr ?_,(div_le_iff₀ (partition_pos N)).mpr ?_⟩
  · simpa only [sub_mul,mul_assoc,div_mul_cancel₀ _ (partition_pos N).ne'] using lo
  · simpa only [add_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ (partition_pos N).ne'] using hi

#print axioms actual
#print axioms measured_band
end AdS5CFT4.SUSY.SphereFourth
