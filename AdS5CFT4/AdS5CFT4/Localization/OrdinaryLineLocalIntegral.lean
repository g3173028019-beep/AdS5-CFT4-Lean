import AdS5CFT4.Localization.OrdinaryLineLocalKernel
import AdS5CFT4.Localization.OrdinaryLineVertexCutoff
import AdS5CFT4.Localization.CircleLadderCrossSum
/-! The real curved cross-mark vertex with the same distance-parameter
cutoff e≤r=t+u≤L, 0≤t≤r. Unit-determinant linear coordinates.
A globally continuous clipped denominator agrees with the original
throughout this exact physical domain, allowing true L¹ and uniform
bounded remainder rather than assuming cancellation of singular terms. -/
noncomputable section
open Real MeasureTheory Set intervalIntegral
open scoped InnerProductSpace
namespace AdS5CFT4.Localization.LineVertex
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def arcCut(X T:ℝ→E)(ζ e L:ℝ):ℝ:=
  ∫r in e..L,∫t in (0:ℝ)..r,arcKernel X T ζ (-t) (r-t)
def clipped(X T:ℝ→E)(ζ e:ℝ)(p:ℝ×ℝ):ℝ:=
  (ζ^2-⟪T (-p.2),T (p.1-p.2)⟫_ℝ)/
     max (‖X (p.1-p.2)-X (-p.2)‖^2) (e^2/4)
theorem clipped_cont (X T:ℝ→E)(CX:Continuous X)(CT:Continuous T)(ζ:ℝ){e:ℝ}(E0:0<e):
    Continuous (clipped X T ζ e):=by
  have A:Continuous (fun p:ℝ×ℝ↦ζ^2-⟪T (-p.2),T (p.1-p.2)⟫_ℝ):=
    continuous_const.sub ((CT.comp continuous_snd.neg).inner (CT.comp (continuous_fst.sub continuous_snd)))
  have B:Continuous (fun p:ℝ×ℝ↦max (‖X (p.1-p.2)-X (-p.2)‖^2) (e^2/4)):=
    ((((CX.comp (continuous_fst.sub continuous_snd)).sub (CX.comp continuous_snd.neg)).norm.pow 2).max continuous_const)
  exact A.div B (fun p↦(lt_of_lt_of_le (by positivity : 0<e^2/4) (le_max_right _ _)).ne')
theorem clipped_eq(X T:ℝ→E)(D:∀t,HasDerivAt X (T t) t)(C:Continuous T)(U:∀t,‖T t‖=1)
    {M e L r t:ℝ}(M0:0≤M)(Lip:∀u v,‖T u-T v‖≤M* |u-v|)(G:M*L≤1)
    (E0:0<e)(R:e≤r)(B:r≤L)(ζ:ℝ):
    clipped X T ζ e (r,t)=arcKernel X T ζ (-t) (r-t):=by
  have R0:0<r:=lt_of_lt_of_le E0 R
  have A:-t<r-t:=by linarith
  have S:M*((r-t)-(-t))≤1:=by
    rw [show r-t- -t=r by ring]
    exact (mul_le_mul_of_nonneg_left B M0).trans G
  obtain ⟨H,_,_⟩:=chord_bounds X T D C U M0 A Lip S
  have J:e/2≤‖X (r-t)-X (-t)‖:=by linarith
  have K:e^2/4≤‖X (r-t)-X (-t)‖^2:=by
    nlinarith [mul_le_mul J J (by positivity : 0≤e/2) (norm_nonneg _)]
  simp [clipped,arcKernel,max_eq_left K]
theorem measured_cross_remainder(X T:ℝ→E)(D:∀t,HasDerivAt X (T t) t)(C:Continuous T)
    (U:∀t,‖T t‖=1){M e L:ℝ}(M0:0≤M)(Lip:∀u v,‖T u-T v‖≤M* |u-v|)
    (G:M*L≤1)(E0:0<e)(EL:e≤L)(ζ:ℝ):
    |arcCut X T ζ e L-(ζ^2-1)*log (L/e)|≤(4* |ζ^2-1|+2)*M^2*L*(L-e):=by
  let B:ℝ:= (4* |ζ^2-1|+2)*M^2
  let g:=clipped X T ζ e
  have CX:Continuous X:=(show Differentiable ℝ X from fun t↦(D t).differentiableAt).continuous
  have Gc:Continuous g:=clipped_cont X T CX C ζ E0
  have I:IntervalIntegrable (fun r↦∫t in (0:ℝ)..r,g (r,t)) volume e L:=by
    apply (CircleLadder.triangle_integrable g Gc (lt_of_lt_of_le E0 EL).le).mono_set
    rw [uIcc_of_le EL,uIcc_of_le (lt_of_lt_of_le E0 EL).le]
    exact Icc_subset_Icc_left E0.le
  have E:(arcCut X T ζ e L)=∫r in e..L,∫t in (0:ℝ)..r,g (r,t):=by
    unfold arcCut
    apply integral_congr;intro r R;rw [uIcc_of_le EL] at R
    apply integral_congr;intro t _
    exact (clipped_eq X T D C U M0 Lip G E0 R.1 R.2 ζ).symm
  have P:ContinuousOn (fun r:ℝ↦(ζ^2-1)/r) (uIcc e L):=by
    apply continuousOn_const.div continuousOn_id
    intro r R;rw [uIcc_of_le EL] at R
    exact (lt_of_lt_of_le E0 R.1).ne'
  have Q:(∫r in e..L,(ζ^2-1)/r)=(ζ^2-1)*log (L/e):=by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    have J:(∫r in e..L,r⁻¹)=log L-log e:=by
      simpa only [one_div] using inv_integral E0 EL
    rw [J,←div_eq_mul_inv,Real.log_div (lt_of_lt_of_le E0 EL).ne' E0.ne']
  rw [E,←Q,←intervalIntegral.integral_sub I P.intervalIntegrable]
  rw [←Real.norm_eq_abs]
  change _≤B*L*(L-e)
  rw [←abs_of_nonneg (sub_nonneg.mpr EL)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r R
  rw [uIoc_of_le EL] at R
  have R0:0<r:=lt_of_lt_of_le E0 R.1.le
  have H:(∫t in (0:ℝ)..r,g (r,t))-(ζ^2-1)/r=
      ∫t in (0:ℝ)..r,g (r,t)-(ζ^2-1)/r^2:=by
    have Dg:Continuous (fun t:ℝ↦g (r,t)):=Gc.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_sub (Dg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const]
    simp [smul_eq_mul]
    field_simp [R0.ne'] <;>ring
  rw [H]
  calc _ ≤ B*abs (r-0) := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t _
        unfold g
        rw [clipped_eq X T D C U M0 Lip G E0 R.1.le R.2 ζ,Real.norm_eq_abs]
        have A:-t<r-t:=by linarith
        have S:M*((r-t)-(-t))≤1:=by
          rw [show r-t- -t=r by ring]
          exact (mul_le_mul_of_nonneg_left R.2 M0).trans G
        simpa [B,show r-t- -t=r by ring] using local_kernel_bound X T D C U M0 A Lip S ζ
       _≤B*L:=by
        rw [sub_zero,abs_of_pos R0]
        exact mul_le_mul_of_nonneg_left R.2 (by unfold B;positivity)
#print axioms measured_cross_remainder
end AdS5CFT4.Localization.LineVertex
