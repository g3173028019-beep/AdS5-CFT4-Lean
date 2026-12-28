import AdS5CFT4.Gauge.CurrentCylinderKillingAbel
/-! Actual period Fourier smearing of the selected transverse
quadratic spectral weight; regulator limit at each mode and
outside the tower. The same true finite test-packet argument
as the charge branch extends these linear mode tests. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
open Real Complex Filter Set MeasureTheory Finset
open AdS5CFT4.Gauge.CurrentCylinder.Abel (char char_norm char_cont term term_norm E actual_term_moment packet)
open scoped Topology Interval BigOperators
def moment(A e:ℝ)(sign k:ℤ):ℂ:=∫ t in (0:ℝ)..1,weightedKernel A e sign t*char (-k) t
lemma actual_weighted_term_moment(A e:ℝ)(n:ℕ)(sign k:ℤ):
    (∫t in (0:ℝ)..1,weightedTerm A e n sign t*char (-k) t)=
    if sign*(E 2 n:ℤ)=k then ((A*w n*Real.exp (-e)^E 2 n:ℝ):ℂ) else 0:=by
  unfold weightedTerm
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul,actual_term_moment]
  by_cases H:sign*(E 2 n:ℤ)=k <;>simp [H]
  push_cast;ring

theorem actual_moment {e:ℝ}(ep:0<e)(A:ℝ)(sign k:ℤ):
    moment A e sign k=∑'n:ℕ,if sign*(E 2 n:ℤ)=k then ((A*w n*Real.exp (-e)^E 2 n:ℝ):ℂ) else 0:=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  let f:=fun (n:ℕ) (t:ℝ)=>weightedTerm A e n sign t*char (-k) t
  have N(n:ℕ)(t:ℝ):‖f n t‖=|A| *w n*Real.exp (-e)^E 2 n:=by
    unfold f weightedTerm
    rw [norm_mul,char_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by unfold w;positivity),term_norm]
    ring
  have I(n:ℕ):Integrable (f n) μ:=by
    have M:Measurable (f n):=by unfold f weightedTerm term char;fun_prop
    apply (integrable_const (|A| *w n*Real.exp (-e)^E 2 n)).mono' M.aestronglyMeasurable
    exact Eventually.of_forall fun t=>(N n t).le
  have B(n:ℕ):(∫t,‖f n t‖ ∂μ)=|A| *w n*Real.exp (-e)^E 2 n:=by simp_rw [N];simp [μ]
  have Sum:Summable (fun n:ℕ=>|A| *w n*Real.exp (-e)^E 2 n):=by
    have H:=((measured_transverse_sum (Real.exp_pos (-e))
      (Real.exp_lt_one_iff.mpr (by linarith : -e<0))).summable).mul_left |A|
    convert H using 1;funext n;unfold w E;ring
  have T:Summable (fun n:ℕ=>∫t,‖f n t‖ ∂μ):=by simpa only [B] using Sum
  have S(t:ℝ):weightedKernel A e sign t*char (-k) t=∑'n,f n t:=
    ((actual_weighted_geometric ep A sign t).mul_right (char (-k) t)).tsum_eq.symm
  unfold moment
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (∫t,weightedKernel A e sign t*char (-k) t ∂μ)=_
  rw [funext S,←integral_tsum_of_summable_integral_norm I T]
  congr 1;funext n
  rw [←intervalIntegral.integral_of_le zero_le_one]
  exact actual_weighted_term_moment A e n sign k

theorem same_label {e:ℝ}(ep:0<e)(A:ℝ)(j:ℕ)(sign:ℤ)(hs:sign≠0):
    moment A e sign (sign*(E 2 j:ℤ))=((A*w j*Real.exp (-e)^E 2 j:ℝ):ℂ):=by
  rw [actual_moment ep,tsum_eq_single j]
  · simp
  · intro n hn
    have Z:sign*(E 2 n:ℤ)≠sign*(E 2 j:ℤ):=by
      intro H;have Q:=mul_left_cancel₀ hs H;unfold E at Q;push_cast at Q;omega
    simp [Z]
theorem opposite_label {e:ℝ}(ep:0<e)(A:ℝ)(j:ℕ)(sign:ℤ)(hs:sign≠0):
    moment A e sign (-sign*(E 2 j:ℤ))=0:=by
  rw [actual_moment ep]
  have H(n:ℕ):sign*(E 2 n:ℤ)≠ -sign*(E 2 j:ℤ):=by
    intro H
    have B:sign*(E 2 n:ℤ)=sign*(-(E 2 j:ℤ)):=by rw [H];ring
    have Q:=mul_left_cancel₀ hs B
    unfold E at Q;push_cast at Q;omega
  simp only [H,ite_false,tsum_zero]

def jump(A e:ℝ)(t:ℝ):ℂ:=weightedKernel A e (-1) t-weightedKernel A e 1 t
def smeared(A e:ℝ)(k:ℤ):ℂ:=∫t in (0:ℝ)..1,jump A e t*char (-k) t
lemma kernel_cont {e:ℝ}(ep:0<e)(A:ℝ)(sign:ℤ):Continuous (weightedKernel A e sign):=by
  have Z:Continuous (AdS5CFT4.Gauge.CurrentCylinder.Abel.z sign e):=continuous_const.mul (char_cont sign)
  apply ((continuous_const.mul (Z.pow 4)).mul (continuous_const.sub (Z.pow 2))).div
    ((continuous_const.sub (Z.pow 2)).pow 3)
  intro t
  apply pow_ne_zero
  intro H
  simp only [Pi.sub_apply,Pi.pow_apply] at H
  have Q:=sub_eq_zero.mp H
  have K:=congrArg norm Q
  rw [norm_one,norm_pow] at K
  nlinarith [z_bound ep sign t,norm_nonneg (AdS5CFT4.Gauge.CurrentCylinder.Abel.z sign e t)]
lemma jump_cont {e:ℝ}(ep:0<e)(A:ℝ):Continuous (jump A e):=(kernel_cont ep A (-1)).sub (kernel_cont ep A 1)
lemma smeared_moment {e:ℝ}(ep:0<e)(A:ℝ)(k:ℤ):
    smeared A e k=moment A e (-1) k-moment A e 1 k:=by
  unfold smeared jump moment
  simp only [sub_mul]
  have F:IntervalIntegrable (fun t=>weightedKernel A e (-1) t*char (-k) t) volume 0 1:=
    (((kernel_cont ep A (-1)).mul (char_cont (-k))).intervalIntegrable ..)
  have G:IntervalIntegrable (fun t=>weightedKernel A e 1 t*char (-k) t) volume 0 1:=
    (((kernel_cont ep A 1).mul (char_cont (-k))).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub F G]
theorem physical_tests {e:ℝ}(ep:0<e)(A:ℝ)(n:ℕ):
    smeared A e (-(E 2 n:ℤ))=((A*w n*Real.exp (-e)^E 2 n:ℝ):ℂ) ∧
    smeared A e (E 2 n:ℤ)= -((A*w n*Real.exp (-e)^E 2 n:ℝ):ℂ):=by
  have a:=same_label ep A n (-1) (by norm_num)
  have b:=same_label ep A n 1 (by norm_num)
  have c:=opposite_label ep A n (-1) (by norm_num)
  have d:=opposite_label ep A n 1 (by norm_num)
  simp only [neg_mul,one_mul,neg_neg] at a b c d
  constructor <;> rw [smeared_moment ep]
  · rw [a,d,sub_zero]
  · rw [c,b,zero_sub]
theorem no_other {e:ℝ}(ep:0<e)(A:ℝ)(k:ℤ)(h:∀n:ℕ,k≠(E 2 n:ℤ)∧k≠-(E 2 n:ℤ)):
    smeared A e k=0:=by
  rw [smeared_moment ep,actual_moment ep,actual_moment ep]
  have H(n:ℕ):-(E 2 n:ℤ)≠k:=(h n).2.symm
  have G(n:ℕ):(E 2 n:ℤ)≠k:=(h n).1.symm
  simp [H,G]

theorem actual_limits(A:ℝ)(n:ℕ):
    Tendsto (fun e=>smeared A e (-(E 2 n:ℤ))) (𝓝[>] (0:ℝ)) (𝓝 ((A*w n:ℝ):ℂ)) ∧
    Tendsto (fun e=>smeared A e (E 2 n:ℤ)) (𝓝[>] (0:ℝ)) (𝓝 (-((A*w n:ℝ):ℂ))):=by
  have C:ContinuousAt (fun e:ℝ=>((A*w n*Real.exp (-e)^E 2 n:ℝ):ℂ)) 0:=by fun_prop
  have H:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [neg_zero,Real.exp_zero,one_pow,mul_one] at H
  refine ⟨H.congr' ?_,H.neg.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (physical_tests (show 0<e from he) A n).1.symm
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact (physical_tests (show 0<e from he) A n).2.symm

#print axioms actual_moment
#print axioms physical_tests
#print axioms no_other
#print axioms actual_limits
end AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
