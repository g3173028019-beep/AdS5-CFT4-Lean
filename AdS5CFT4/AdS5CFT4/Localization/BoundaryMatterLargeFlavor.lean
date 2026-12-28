import AdS5CFT4.Localization.BoundaryMatterLargeFlavorSlope
import AdS5CFT4.Localization.BoundaryMatterWeak
/-! Genuine moving-flavour and moving-coupling normalized hemisphere
moments. At n h/8=u=a²/2 fixed, first differentiate at fixed n using
the true Ward moments, then let n rise. This independently justifies
the leading large-flavour result without differentiating O(1/n). -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryMatter

def flavorJ(a:ℝ)(n k:ℕ):ℝ:=∫x:ℝ,monGauss k x*flavorWeight n a x
def targetPrec(a:ℝ):ℝ:=1+a^2/2
def movingPrec(a:ℝ)(n:ℕ):ℝ:=π^2*n/a^2
def movingS(a:ℝ)(n:ℕ):ℝ:=log (4*π^2/movingPrec a n)

theorem flavorJ_limit(a:ℝ)(k:ℕ):
    Tendsto (fun n:ℕ↦flavorJ a n k) atTop
      (𝓝 (∫x:ℝ,density unitWeight (targetPrec a) x*(X x)^k)):=by
  apply tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop)
    (F:=fun n x↦monGauss k x*flavorWeight n a x) (f:=fun x↦density unitWeight (targetPrec a) x*(X x)^k)
    (monGauss k)
    (.of_forall fun n↦((monGauss_cont k).mul (show Continuous (fun x:ℝ↦flavorWeight n a x) by unfold flavorWeight;fun_prop (disch:=intro;positivity))).aestronglyMeasurable)
    ?_ (monGauss_L1 k) ?_
  · exact .of_forall fun n↦.of_forall fun x↦by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (monGauss_nonneg k x) (flavorWeight_pos n a x).le)]
      exact mul_le_of_le_one_right (monGauss_nonneg k x) (flavorWeight_le n a x)
  · exact .of_forall fun x↦by
      have H:=(flavor_point a x).const_mul (monGauss k x)
      convert H using 1
      unfold density unitWeight monGauss X targetPrec
      simp only [mul_one]
      rw [mul_assoc,mul_comm ((x^2)^k),←mul_assoc,←exp_add]
      congr 2;ring

theorem movingPrec_pos{a:ℝ}(A:0<a){n:ℕ}(N:0<n):0 < movingPrec a n:=by unfold movingPrec;positivity
theorem movingβ{a:ℝ}(A:0<a){n:ℕ}(N:0<n):β (movingS a n)=movingPrec a n:=by
  unfold movingS β
  rw [exp_neg,exp_log (by positivity [movingPrec_pos A N])]
  field_simp [pi_ne_zero,(movingPrec_pos A N).ne']

theorem flavorJ_exact{a:ℝ}(A:0<a){n:ℕ}(N:0<n)(k:ℕ):
    (movingPrec a n)^k*moment (hyperWeight n) (movingPrec a n) k=flavorJ a n k/flavorJ a n 0:=by
  let v:=a/(π*sqrt (n:ℝ))
  have V:0<v:=by
    have H:0<(n:ℝ):=by exact_mod_cast N
    unfold v
    positivity
  have B:(v^2)⁻¹=movingPrec a n:=by
    unfold v movingPrec
    rw [div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg n),inv_div]
  have E(j:ℕ):weakJ (hyperWeight n) v j=((2:ℝ)⁻¹)^n*flavorJ a n j:=by
    unfold weakJ flavorJ
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have H:0<sqrt (n:ℝ):=sqrt_pos.mpr (by exact_mod_cast N)
    change monGauss j x*(2*cosh (π*(v*x)))⁻¹^n=((2:ℝ)⁻¹)^n*(monGauss j x*flavorWeight n a x)
    unfold v flavorWeight
    rw [show π*(a/(π*sqrt (n:ℝ))*x)=a*x/sqrt n by field_simp [pi_ne_zero,H.ne'] <;> ring,mul_inv_rev,mul_pow]
    ring
  rw [←B,weak_ratio_exact V,E,E,mul_div_mul_left _ _ (by positivity)]

theorem large_flavor_moment{a:ℝ}(A:0<a)(k:ℕ):
    Tendsto (fun n:ℕ↦(movingPrec a n)^k*moment (hyperWeight n) (movingPrec a n) k) atTop
      (𝓝 (moment unitWeight (targetPrec a) k)):=by
  have P:0<targetPrec a:=by unfold targetPrec;positivity
  have T:=(flavorJ_limit a k).div (flavorJ_limit a 0) (show (∫x:ℝ,density unitWeight (targetPrec a) x*(X x)^0)≠0 by
    simpa [part] using (part_pos unitWeight P).ne')
  simp only [pow_zero,mul_one] at T
  change Tendsto _ _ (𝓝 ((∫x:ℝ,density unitWeight (targetPrec a) x*(X x)^k)/part unitWeight (targetPrec a))) at T
  rw [←moment_measured] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  simp only [Pi.div_apply]
  exact (flavorJ_exact A N k).symm

theorem unit_scaled{b:ℝ}(B:0<b)(k:ℕ):
    b^k*moment unitWeight b k=moment unitWeight 1 k:=by
  let v:ℝ:=(sqrt b)⁻¹
  have V:0<v:=inv_pos.mpr (sqrt_pos.mpr B)
  have H:(v^2)⁻¹=b:=by unfold v;rw [inv_pow,sq_sqrt B.le,inv_inv]
  have E:=weak_ratio_exact V unitWeight k
  have F:=weak_ratio_exact (v:=(1:ℝ)) one_pos unitWeight k
  simp only [unitWeight,weakJ,mul_one] at E F
  rw [H] at E
  simp at F
  exact E.trans F.symm
theorem large_mean{a:ℝ}(A:0<a):
    Tendsto (fun n:ℕ↦movingPrec a n*mean (hyperWeight n) (movingPrec a n)) atTop
      (𝓝 (1/(2*targetPrec a))):=by
  have H:=large_flavor_moment A 1
  have B:0<targetPrec a:=by unfold targetPrec;positivity
  have E:=unit_scaled B 1
  rw [pow_one,unit_moment1] at E
  have J:moment unitWeight (targetPrec a) 1=1/(2*targetPrec a):=by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [E,show moment unitWeight (targetPrec a) 1*(2*targetPrec a)=2*(targetPrec a*moment unitWeight (targetPrec a) 1) by ring]
  rw [J] at H
  simpa [moment,mean] using H
theorem large_variance{a:ℝ}(A:0<a):
    Tendsto (fun n:ℕ↦(movingPrec a n)^2*variance (hyperWeight n) (movingPrec a n)) atTop
      (𝓝 (1/(2*(targetPrec a)^2))):=by
  have H:=large_flavor_moment A 2
  have B:0<targetPrec a:=by unfold targetPrec;positivity
  have E:=unit_scaled B 2
  rw [unit_moment2] at E
  have J:moment unitWeight (targetPrec a) 2=3/(4*(targetPrec a)^2):=by
    apply (eq_div_iff (by positivity)).mpr
    linarith only [E,show moment unitWeight (targetPrec a) 2*(4*(targetPrec a)^2)=4*((targetPrec a)^2*moment unitWeight (targetPrec a) 2) by ring]
  rw [J] at H
  have T:=H.sub ((large_mean A).pow 2)
  have M:3/(4*targetPrec a^2)-(1/(2*targetPrec a))^2=1/(2*targetPrec a^2):=by field_simp [B.ne'];ring
  rw [M] at T
  apply T.congr'
  filter_upwards with n
  unfold variance moment
  ring
theorem actual_large_hessian{a:ℝ}(A:0<a):
    Tendsto (fun n:ℕ↦iteratedDeriv 2 (F (hyperWeight n)) (movingS a n)) atTop
      (𝓝 ((a^2/2)/(2*(1+a^2/2)^2))):=by
  have H:=(large_mean A).sub (large_variance A)
  have B:0<targetPrec a:=by unfold targetPrec;positivity
  have E:1/(2*targetPrec a)-1/(2*targetPrec a^2)=(a^2/2)/(2*(1+a^2/2)^2):=by
    unfold targetPrec at B ⊢
    field_simp [B.ne'];ring
  rw [E] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n N
  rw [actual_F2,F2,movingβ A N]
#print axioms large_flavor_moment
#print axioms actual_large_hessian
end AdS5CFT4.Localization.BoundaryMatter
