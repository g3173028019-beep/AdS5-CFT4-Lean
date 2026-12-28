import AdS5CFT4.Localization.DGWThreeGapMeasure
import AdS5CFT4.Localization.MassLaplacianKernel
import AdS5CFT4.Localization.MassPairs
/-! # Actual SU(3) perturbative integrated response, Matsubara decomposition
The measured observable is the exact J insertion of the original
mass/coupling derivative localization route. Every original ordered
colour pair appears, diagonal zero. Absolute Matsubara summation
under the physical Weyl measure follows from the true quadratic
term bound and actual finite moments.
-/
noncomputable section
open Real MeasureTheory Filter Finset
open ProbabilityTheory (gaussianReal)
open scoped NNReal
namespace AdS5CFT4.Localization.DGWThreeGap
open MassKernel MassLaplacianKernel

theorem term_abs(j:ℕ)(x:ℝ):|term j x|≤3*x^2/(p j)^3:=by
  have P:=p_pos j
  have Q:0<p j^2+x^2:=by positivity
  unfold term
  rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤3*p j^3*x^2),
    abs_of_pos (pow_pos Q 4)]
  have B:|p j^2-x^2|≤p j^2+x^2:=abs_le.2 ⟨by nlinarith only [sq_nonneg (p j)],by nlinarith only [sq_nonneg x]⟩
  calc
    _≤3*p j^3*x^2*(p j^2+x^2)/(p j^2+x^2)^4:=by gcongr
    _=3*x^2*(p j^3/(p j^2+x^2)^3):=by field_simp [Q.ne']
    _≤3*x^2*(1/p j^3):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_div_iff₀ (pow_pos Q _) (pow_pos P _)).2
      have h:=pow_le_pow_left₀ (sq_nonneg (p j)) (le_add_of_nonneg_right (sq_nonneg x)) 3
      convert h using 1 <;>ring
    _=_:=by ring

theorem J_abs(x:ℝ):|J x|≤3*x^2*moment 3:=by
  let a:=fun j:ℕ↦3*x^2*(1/p j^3)
  have S:HasSum a (3*x^2*moment 3):=(sum_moment (by decide:1 < 3)).hasSum.mul_left _
  have H:=as_sum x
  have L:=hasSum_le (f:=fun j↦-a j) (g:=fun j↦term j x)
    (fun j↦(abs_le.mp (show |term j x|≤a j by convert term_abs j x using 1;unfold a;ring)).1) S.neg H
  have R:=hasSum_le (f:=fun j↦term j x) (g:=a)
    (fun j↦(abs_le.mp (show |term j x|≤a j by convert term_abs j x using 1;unfold a;ring)).2) H S
  exact abs_le.2 ⟨L,R⟩
theorem J_measurable:Measurable J:=by
  have E:J=fun x:ℝ↦∑'j:ℕ,term j x:=funext fun x↦(as_sum x).tsum_eq.symm
  rw [E]
  apply Measurable.tsum
  intro j
  unfold term
  fun_prop
theorem J_zero:J 0=0:=by rw [←(as_sum 0).tsum_eq];simp [term]

theorem weighted_integrable(f:ℝ→ℝ)(M:Measurable f){C:ℝ}(C0:0 ≤ C)
    (H:∀z,|f z|≤C*z^2)(d:ℕ):
    Integrable (fun z↦z^d*f z) (gaussianReal 0 2):=by
  apply ((power_integrable 2 (d+2)).norm.const_mul C).mono' (by fun_prop)
  filter_upwards with z
  calc
    ‖z^d*f z‖=|z|^d*|f z|:=by simp [norm_mul,Real.norm_eq_abs,abs_pow]
    _≤|z|^d*(C*z^2):=mul_le_mul_of_nonneg_left (H z) (by positivity)
    _=C*‖z^(d+2)‖:=by simp [Real.norm_eq_abs,abs_pow,pow_add,sq_abs];ring

def pairMode(j:ℕ)(s:ℝ):ℝ:=6*pairAverage 0 1 (fun z↦term j (s*z))
def measured(s:ℝ):ℝ:=(∫x:cartan 3,∑i:Fin 3,∑j:Fin 3,J (s*gap i j x) ∂weylMeasure 3)/partition 3

theorem actual_average(s:ℝ):measured s=6*pairAverage 0 1 (fun z↦J (s*z)):=by
  let f:=fun z:ℝ↦J (s*z)
  have F:Measurable f:=J_measurable.comp (by fun_prop)
  have M0:0 ≤ moment 3:=tsum_nonneg (fun j↦by have P:=p_pos j;positivity)
  have D:∀z:ℝ,|f z|≤(3*s^2*moment 3)*z^2:=by
    intro z
    convert J_abs (s*z) using 1 <;> ring
  have W(i j:Fin 3):Integrable (fun x:cartan 3↦f (gap i j x)) (weylMeasure 3):=by
    apply (((MassPairs.int_gap (N:=3) i j 2).const_mul (3*s^2*moment 3))).mono'
      (F.comp (by unfold gap;fun_prop)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact D _)
  have A(i j:Fin 3)(H:i≠j):pairAverage i j f=pairAverage 0 1 f:=by
    rw [radial H f F (weighted_integrable f F (by positivity) D 2)
      (weighted_integrable f F (by positivity) D 4) (weighted_integrable f F (by positivity) D 6),
      radial (by decide: (0:Fin 3)≠1) f F (weighted_integrable f F (by positivity) D 2)
      (weighted_integrable f F (by positivity) D 4) (weighted_integrable f F (by positivity) D 6)]
  have B(i:Fin 3):pairAverage i i f=0:=by unfold pairAverage f gap;simp [J_zero]
  change (∫x:cartan 3,∑i:Fin 3,∑j:Fin 3,f (gap i j x) ∂weylMeasure 3)/partition 3=_
  rw [integral_finsetSum _ (fun i _↦integrable_finsetSum _ (fun j _↦W i j))]
  simp_rw [integral_finsetSum _ (fun j _↦W _ j),sum_div]
  change (∑i:Fin 3,∑j:Fin 3,pairAverage i j f)=6*pairAverage 0 1 f
  have E(i j:Fin 3):pairAverage i j f=if i=j then 0 else pairAverage 0 1 f:=by
    by_cases H:i=j
    · subst j;simp [B]
    · simp [H,A i j H]
  calc
    _=∑i:Fin 3,∑j:Fin 3,if i=j then 0 else pairAverage 0 1 f:=
      sum_congr rfl (fun i _↦sum_congr rfl (fun j _↦E i j))
    _=_:=by simp only [Fin.sum_univ_succ,Fin.sum_univ_zero];norm_num;ring

theorem mode_radial(j:ℕ)(s:ℝ):
    pairMode j s=(∫z:ℝ,(z^6-12*z^4+108*z^2)*term j (s*z) ∂gaussianReal 0 2)/32:=by
  let f:=fun z:ℝ↦term j (s*z)
  have F:Measurable f:=by unfold f term;fun_prop
  have D:∀z:ℝ,|f z|≤(3*s^2/(p j)^3)*z^2:=by
    intro z;convert term_abs j (s*z) using 1 <;>ring
  change 6*pairAverage 0 1 f = (∫z:ℝ,(z^6-12*z^4+108*z^2)*f z ∂gaussianReal 0 2)/32
  rw [radial (by decide) f F (weighted_integrable f F (by have P:=p_pos j;positivity) D 2)
    (weighted_integrable f F (by have P:=p_pos j;positivity) D 4)
    (weighted_integrable f F (by have P:=p_pos j;positivity) D 6)]
  ring
theorem summation(s:ℝ):HasSum (fun j↦pairMode j s) (measured s):=by
  let f(j:ℕ)(x:cartan 3):ℝ:=term j (s*gap 0 1 x)
  let d(x:cartan 3):ℝ:=3*(s*gap 0 1 x)^2
  have I:Integrable d (weylMeasure 3):=by
    simpa only [d,gap,mul_pow,←mul_assoc] using (MassPairs.int_gap (N:=3) 0 1 2).const_mul (3*s^2)
  have it(j:ℕ):Integrable (f j) (weylMeasure 3):=by
    have M:Measurable (term j):=by unfold term;fun_prop
    apply (I.mul_const (1/(p j)^3)).mono' ((M.comp (by unfold gap;fun_prop)).aestronglyMeasurable)
    filter_upwards with x
    change ‖term j (s*gap 0 1 x)‖≤3*(s*gap 0 1 x)^2*(1/p j^3)
    rw [Real.norm_eq_abs]
    convert term_abs j (s*gap 0 1 x) using 1 <;>ring
  have S:Summable (fun j↦∫x,‖f j x‖ ∂weylMeasure 3):=by
    apply ((sum_moment (by decide:1 < 3)).mul_left (∫x,d x ∂weylMeasure 3)).of_nonneg_of_le
      (fun _↦integral_nonneg (fun _↦norm_nonneg _))
    intro j
    rw [←integral_mul_const]
    apply integral_mono (it j).norm (I.mul_const _)
    intro x
    change ‖f j x‖≤d x*(1/(p j)^3)
    rw [Real.norm_eq_abs]
    convert term_abs j (s*gap 0 1 x) using 1
    unfold d
    ring
  have V:HasSum (fun j↦pairMode j s) (6*pairAverage 0 1 (fun z↦J (s*z))):=by
    have H:=(hasSum_integral_of_summable_integral_norm it S).div_const (partition 3) |>.mul_left 6
    have E(x:cartan 3):(∑'j,f j x)=J (s*gap 0 1 x):=(as_sum _).tsum_eq
    simpa only [E,pairMode,pairAverage,f] using H
  rw [actual_average]
  exact V
#print axioms actual_average
#print axioms mode_radial
#print axioms summation
end AdS5CFT4.Localization.DGWThreeGap
