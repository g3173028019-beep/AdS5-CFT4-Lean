import AdS5CFT4.SUSY.RadialSpectralMoments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Genuine finite-radius effective radial energy and
variance for positive spectral weights. The logarithmic
slope is the normalized first spectral moment, its variation
is minus the measured centered second moment. This provides
a rigorous spectral upper bound without taking the OPE
radius to zero or requiring a finite dimensional cutoff. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialSpectralInverse
open Real Set Filter
open scoped Topology Classical

def effectiveEnergy (f:ℝ→ℝ)(t:ℝ):ℝ:=moment f 1 t/moment f 0 t

def centeredCell (f:ℝ→ℝ)(m e t:ℝ):ℝ:=f e*((e-m)^2*exp (-t*e))
def centeredTotal (f:ℝ→ℝ)(m t:ℝ):ℝ:=∑'e,centeredCell f m e t

def effectiveVariance (f:ℝ→ℝ)(t:ℝ):ℝ:=centeredTotal f (effectiveEnergy f t) t/moment f 0 t

lemma moment_pos (f:ℝ→ℝ)(P:∀e,0≤f e)(F:Summable fun e=>‖f e‖)
    (L:∀e<0,f e=0)(b:ℝ)(B:0<f b){t:ℝ}(T:0<t):0<moment f 0 t:=by
  have S:=actual_moment_summable f F L 0 T
  have J:0<momentCell f 0 b t:=by unfold momentCell;simp;positivity
  exact J.trans_le (S.le_tsum b (fun e _=>by unfold momentCell;simp only [pow_zero,one_mul];exact mul_nonneg (P e) (exp_pos _).le))

lemma centered_cell_read (f:ℝ→ℝ)(m e t:ℝ):
    centeredCell f m e t=momentCell f 2 e t-2*m*momentCell f 1 e t+m^2*momentCell f 0 e t:=by
  unfold centeredCell momentCell
  ring

lemma centered_summable (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (m:ℝ){t:ℝ}(T:0<t):Summable (fun e=>centeredCell f m e t):=by
  simp_rw [centered_cell_read]
  exact ((actual_moment_summable f F L 2 T).sub
    ((actual_moment_summable f F L 1 T).mul_left (2*m))).add
    ((actual_moment_summable f F L 0 T).mul_left (m^2))

lemma actual_centered_read (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    (m:ℝ){t:ℝ}(T:0<t):
    centeredTotal f m t=moment f 2 t-2*m*moment f 1 t+m^2*moment f 0 t:=by
  have S0:=actual_moment_summable f F L 0 T
  have S1:=actual_moment_summable f F L 1 T
  have S2:=actual_moment_summable f F L 2 T
  unfold centeredTotal moment
  simp_rw [centered_cell_read]
  rw [(S2.sub (S1.mul_left (2*m))).tsum_add (S0.mul_left (m^2)),
    S2.tsum_sub (S1.mul_left (2*m)),tsum_mul_left,tsum_mul_left]

lemma measured_variance_read (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    {t:ℝ}(T:0<t)(M:0<moment f 0 t):
    effectiveVariance f t=moment f 2 t/moment f 0 t-(effectiveEnergy f t)^2:=by
  unfold effectiveVariance
  rw [actual_centered_read f F L _ T]
  unfold effectiveEnergy
  field_simp [M.ne'];ring

lemma true_variance_nonneg (f:ℝ→ℝ)(P:∀e,0≤f e){t:ℝ}(M:0<moment f 0 t):
    0≤effectiveVariance f t:=by
  unfold effectiveVariance centeredTotal
  exact div_nonneg (tsum_nonneg (fun e=>mul_nonneg (P e) (mul_nonneg (sq_nonneg _) (exp_pos _).le))) M.le

theorem actual_log_energy (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    {t:ℝ}(T:0<t)(M:0<moment f 0 t):
    HasDerivAt (fun t=> -log (laplace f t)) (effectiveEnergy f t) t:=by
  have D:HasDerivAt (laplace f) (-moment f 1 t) t:=by
    convert actual_moment_derivative f F L 0 T using 1
    exact funext (fun x=>(moment_zero f x).symm)
  have DN:laplace f t≠0:=by rw [←moment_zero];exact M.ne'
  have J:= (D.log DN).neg
  convert J using 1
  unfold effectiveEnergy
  rw [←moment_zero f t]
  ring

theorem actual_energy_derivative (f:ℝ→ℝ)(F:Summable fun e=>‖f e‖)(L:∀e<0,f e=0)
    {t:ℝ}(T:0<t)(M:0<moment f 0 t):
    HasDerivAt (effectiveEnergy f) (-effectiveVariance f t) t:=by
  have D0:=actual_moment_derivative f F L 0 T
  have D1:=actual_moment_derivative f F L 1 T
  have J:=D1.div D0 M.ne'
  change HasDerivAt (moment f 1 / moment f 0) (-effectiveVariance f t) t
  convert J using 1
  rw [measured_variance_read f F L T M]
  unfold effectiveEnergy
  norm_num
  field_simp [M.ne'];ring

theorem effective_upper_bound (f:ℝ→ℝ)(P:∀e,0≤f e)(F:Summable fun e=>‖f e‖)
    (L:∀e<0,f e=0)(a:ℝ)(A:∀e<a,f e=0){t:ℝ}(T:0<t)(M:0<moment f 0 t):
    a≤effectiveEnergy f t:=by
  unfold effectiveEnergy
  rw [le_div_iff₀ M]
  have S0:=actual_moment_summable f F L 0 T
  have S1:=actual_moment_summable f F L 1 T
  unfold moment
  rw [←tsum_mul_left]
  refine (S0.mul_left a).tsum_le_tsum ?_ S1
  intro e
  by_cases E:e<a
  · simp [momentCell,A e E]
  · have J:a≤e:=le_of_not_gt E
    unfold momentCell
    simp only [pow_zero,pow_one,one_mul]
    have H:=mul_le_mul_of_nonneg_right J (mul_nonneg (P e) (exp_pos (-t*e)).le)
    convert H using 1 <;>ring

theorem actual_variance_strict (f:ℝ→ℝ)(P:∀e,0≤f e)(F:Summable fun e=>‖f e‖)
    (L:∀e<0,f e=0)(b c:ℝ)(B:0<f b)(C:0<f c)(D:b≠c)
    {t:ℝ}(T:0<t)(M:0<moment f 0 t):0<effectiveVariance f t:=by
  have I:∃e,0<f e ∧ e≠effectiveEnergy f t:=by
    by_cases E:b=effectiveEnergy f t
    · exact ⟨c,C,by intro H;exact D (E.trans H.symm)⟩
    · exact ⟨b,B,E⟩
  obtain ⟨e,E,J⟩:=I
  have K:0<centeredCell f (effectiveEnergy f t) e t:=by
    unfold centeredCell
    exact mul_pos E (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr J)) (exp_pos _))
  have S:=centered_summable f F L (effectiveEnergy f t) T
  unfold effectiveVariance centeredTotal
  exact div_pos (K.trans_le (S.le_tsum e (fun x _=>mul_nonneg (P x) (mul_nonneg (sq_nonneg _) (exp_pos _).le)))) M

#print axioms actual_log_energy
#print axioms actual_energy_derivative
#print axioms effective_upper_bound
#print axioms actual_variance_strict
end AdS5CFT4.SUSY.RadialSpectralInverse
