import AdS5CFT4.Localization.CommutingGasScaling
/-! # Exact measured radial moments and concentration
Differentiate the actual finite-N integrals by an explicit
Gaussian polynomial dominator. Compare against the independent
scaling formula to obtain the Gamma recurrence, exact finite
rank mean and variance, and mean-square concentration of the
*total* squared radius. This does not assert individual
eigenvalue shell concentration or any limit of the full SYM path
integral.
-/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.CommutingGasMoments
open CommutingOrbitGram CommutingGasMeasure CommutingGasScaling

theorem moment_nonneg{n k:ℕ}(a:ℝ)(x:V n):0≤moment k a x:=by
  unfold moment S;positivity [jac_nonneg x]
theorem moment_antitone{n k:ℕ}(x:V n){a b:ℝ}(H:a≤b):moment k b x≤moment k a x:=by
  unfold moment
  apply mul_le_mul_of_nonneg_left _ (by unfold S;positivity [jac_nonneg x])
  apply Real.exp_le_exp.mpr
  have E:=mul_le_mul_of_nonneg_right H (show 0≤S x by unfold S;positivity)
  linarith
theorem actual_jet(n k:ℕ){a:ℝ}(A:0<a):HasDerivAt (Z n k) (-Z n (k+1) a) a:=by
  have E:(Ioi (a/2))∈𝓝 a:=Ioi_mem_nhds (by linarith)
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=(volume:Measure (V n))) (F:=fun b x ↦moment k b x)
    (F':=fun b x ↦ -moment (k+1) b x) (bound:=moment (n:=n) (k+1) (a/2))
    E (Eventually.of_forall (fun b ↦(moment_cont n k b).aestronglyMeasurable))
    (moment_L1 A) (moment_cont n (k+1) a).aestronglyMeasurable.neg
    (Eventually.of_forall (fun x b B ↦by
      rw [norm_neg,Real.norm_eq_abs,abs_of_nonneg (moment_nonneg b x)]
      exact moment_antitone x (mem_Ioi.mp B).le))
    (moment_L1 (by positivity:0<a/2))
    (Eventually.of_forall (fun x b _ ↦point_derivative b x (n:=n) (k:=k)))
  unfold Z
  simpa only [integral_neg] using H.2

theorem recurrence(n k:ℕ):Z n (k+1) 1=((shape n+k:ℕ):ℝ)*Z n k 1:=by
  have E:Z n k=ᶠ[𝓝 (1:ℝ)](fun b ↦Z n k 1/b^(shape n+k)):=by
    filter_upwards [Ioi_mem_nhds (by norm_num:(0:ℝ)<1)] with b B
    exact scaling n k (mem_Ioi.mp B)
  have D:=((hasDerivAt_const (1:ℝ) (Z n k 1)).div (hasDerivAt_pow (shape n+k) (1:ℝ))
    (by norm_num))
  have H:HasDerivAt (fun b:ℝ ↦Z n k 1/b^(shape n+k)) (-(↑(shape n+k)*Z n k 1)) 1:=by
    apply D.congr_deriv;norm_num;ring
  have J:=E.deriv_eq
  rw [(actual_jet n k (by norm_num)).deriv,H.deriv] at J
  linarith
theorem mean(n:ℕ):Z n 1 1/Z n 0 1=shape n:=by
  rw [show (1:ℕ)=0+1 by rfl,recurrence n 0]
  simp only [Nat.add_zero]
  field_simp [(Z_pos n (a:=1) (by norm_num)).ne']
theorem second(n:ℕ):Z n 2 1/Z n 0 1=(shape n:ℝ)*((shape n:ℝ)+1):=by
  rw [show (2:ℕ)=1+1 by rfl,recurrence n 1]
  rw [show (1:ℕ)=0+1 by rfl,recurrence n 0]
  push_cast
  field_simp [(Z_pos n (a:=1) (by norm_num)).ne'] <;>ring
theorem gamma_moments(n k:ℕ):Z n k 1/Z n 0 1=∏j∈Finset.range k,((shape n:ℝ)+(j:ℝ)):=by
  induction k with
  | zero=>simp [(Z_pos n (a:=1) (by norm_num)).ne']
  | succ k IH=>
    rw [recurrence,Finset.prod_range_succ,←IH]
    push_cast;ring

def measuredVariance(n:ℕ):ℝ:=(∫x:V n,(S x-(shape n:ℝ))^2*moment 0 1 x)/Z n 0 1
theorem measured_variance(n:ℕ):measuredVariance n=shape n:=by
  have I:Integrable (moment (n:=n) 2 1):=moment_L1 (by norm_num)
  have J:Integrable (fun x:V n ↦2*(shape n:ℝ)*moment 1 1 x):=(moment_L1 (by norm_num)).const_mul _
  have K:Integrable (fun x:V n ↦((shape n:ℝ)^2)*moment 0 1 x):=(moment_L1 (by norm_num)).const_mul _
  have E:(fun x:V n ↦(S x-(shape n:ℝ))^2*moment 0 1 x)=
    (fun x:V n ↦moment 2 1 x-2*(shape n:ℝ)*moment 1 1 x+((shape n:ℝ)^2)*moment 0 1 x):=by
    funext x;unfold moment;ring
  have H:Integrable (fun x:V n ↦moment 2 1 x-2*(shape n:ℝ)*moment 1 1 x):=I.sub J
  unfold measuredVariance
  rw [E,integral_add H K,integral_sub I J,integral_const_mul,integral_const_mul]
  change (Z n 2 1-2*(shape n:ℝ)*Z n 1 1+(shape n:ℝ)^2*Z n 0 1)/Z n 0 1=_
  rw [add_div,sub_div,mul_div_assoc,mul_div_assoc,second,mean]
  simp [(Z_pos n (a:=1) (by norm_num)).ne'] <;>ring

#print axioms actual_jet
#print axioms gamma_moments
#print axioms measured_variance
end AdS5CFT4.Localization.CommutingGasMoments
