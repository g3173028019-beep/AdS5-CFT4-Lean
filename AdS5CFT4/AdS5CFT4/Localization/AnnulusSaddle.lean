import AdS5CFT4.Localization.AnnulusGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Literal two half-annulus parametrizations and conserved log-radius
Set s=sin θ_*, u=sinθ/s, with 0<s<1 and 0<u<1.
The actual cyclic y momentum is f(θ*)=sqrt(1−s²)/s². The
change of chart cancels all square-root factors exactly in the
original pullback area, leaving the stated integrable turning
kernel. The endpoint u=1 is not differentiated as a regular
point in this singular chart; the finite extent and gluing
are handled by the dominated-limit module.
-/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.AnnulusSaddle
open AnnulusGeometry
def A(s u:ℝ):ℝ:=1-s^2*u^2
def B(s u:ℝ):ℝ:=(1-u^2)*(1+(1-s^2)*u^2)
def θ(s u:ℝ):ℝ:=arcsin (s*u)
def θvel(s u:ℝ):ℝ:=s/sqrt (A s u)
def yvel(s u:ℝ):ℝ:=s*sqrt (1-s^2)*u^2/(sqrt (A s u)*sqrt (B s u))
def yarc(s u:ℝ):ℝ:=∫t in (0:ℝ)..u,yvel s t
def halfSpan(s:ℝ):ℝ:=yarc s 1
def kappa(s:ℝ):ℝ:=sqrt (1-s^2)/s^2
theorem Apos {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):0 < A s u:=by
  have E:s*u < 1:= (mul_le_of_le_one_right S.1.le U.2).trans_lt S.2
  have P:0≤s*u:=mul_nonneg S.1.le U.1
  unfold A;nlinarith [mul_pos (sub_pos.mpr E) (show 0<1+s*u by positivity)]
theorem Bpos {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ico (0:ℝ) 1):0 < B s u:=by
  have s2:0 < 1-s^2:=sub_pos.mpr (pow_lt_one₀ S.1.le S.2 (by decide))
  have u2:0 < 1-u^2:=sub_pos.mpr (pow_lt_one₀ U.1 U.2 (by decide))
  unfold B;positivity
theorem identity(s u:ℝ):B s u+(1-s^2)*u^4=A s u:=by unfold A B;ring
theorem angles {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    0 < θ s u ∧ θ s u<π/2:=by
  unfold θ;rw [arcsin_pos,arcsin_lt_pi_div_two]
  exact ⟨mul_pos S.1 U.1,(mul_le_of_le_one_right S.1.le U.2.le).trans_lt S.2⟩
theorem theta_D {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (θ s) (θvel s u) u:=by
  have P:0 < s*u:=mul_pos S.1 U.1
  have Q:s*u < 1:=(mul_le_of_le_one_right S.1.le U.2.le).trans_lt S.2
  have D:HasDerivAt (fun u ↦s*u) s u:=(by simpa using (hasDerivAt_id' u).const_mul s)
  apply ((hasDerivAt_arcsin (by linarith : s*u≠ -1) Q.ne).comp u D).congr_deriv
  unfold θvel A;rw [mul_pow];ring
theorem ycont {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ico (0:ℝ) 1):ContinuousAt (yvel s) u:=by
  have P:=Apos S ⟨U.1,U.2.le⟩
  have Q:=Bpos S U
  unfold yvel A B
  fun_prop (disch:=exact mul_ne_zero (sqrt_pos.2 P).ne' (sqrt_pos.2 Q).ne')
theorem y_D {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    HasDerivAt (yarc s) (yvel s u) u:=by
  unfold yarc
  apply intervalIntegral.integral_hasDerivAt_right (a:=0)
  · exact ContinuousOn.intervalIntegrable_of_Icc U.1.le (fun v V ↦(ycont S ⟨V.1,V.2.trans_lt U.2⟩).continuousWithinAt)
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    apply Measurable.stronglyMeasurable;unfold yvel A B;fun_prop
  · exact ycont S ⟨U.1.le,U.2⟩
theorem f_exact {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    f (θ s u)=sqrt (A s u)/(s^2*u^2):=by
  have P:0 < s*u:=mul_pos S.1 U.1
  have Q:s*u < 1:=(mul_le_of_le_one_right S.1.le U.2.le).trans_lt S.2
  unfold f θ A
  rw [cos_arcsin,sin_arcsin (by linarith : -1≤s*u) Q.le,mul_pow]
theorem speed_sq {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    (yvel s u)^2+(θvel s u)^2=s^2/B s u:=by
  have P:=Apos S ⟨U.1.le,U.2.le⟩
  have Q:=Bpos S ⟨U.1.le,U.2⟩
  have D:0≤1-s^2:=by nlinarith [mul_nonneg S.1.le (sub_nonneg.mpr S.2.le)]
  unfold yvel θvel
  rw [div_pow,div_pow,mul_pow (sqrt (A s u)),sq_sqrt P.le,sq_sqrt Q.le,mul_pow,mul_pow,sq_sqrt D]
  field_simp [P.ne',Q.ne']
  unfold A B;ring
theorem speed {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    sqrt ((yvel s u)^2+(θvel s u)^2)=s/sqrt (B s u):=by
  rw [speed_sq S U,sqrt_div (sq_nonneg _),sqrt_sq S.1.le]
theorem first_integral {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1):
    f (θ s u)*yvel s u/sqrt ((yvel s u)^2+(θvel s u)^2)=kappa s:=by
  have P:=sqrt_pos.2 (Apos S ⟨U.1.le,U.2.le⟩)
  have Q:=sqrt_pos.2 (Bpos S ⟨U.1.le,U.2⟩)
  rw [f_exact S U,speed S U]
  unfold yvel kappa
  field_simp [S.1.ne',U.1.ne',P.ne',Q.ne'] <;>ring
def area(s u:ℝ):ℝ:=sqrt (A s u)/(s*u^2*sqrt (B s u))
theorem actual_area {s u:ℝ}(S:s∈Ioo (0:ℝ) 1)(U:u∈Ioo (0:ℝ) 1)(φ:ℝ):
    sqrt (induced (yarc s u) (θ s u) φ (yvel s u) (θvel s u)).det=area s u:=by
  have T:=angles S U
  rw [density T.1 T.2,f_exact S U,speed S U]
  unfold area;field_simp [S.1.ne',U.1.ne',(sqrt_pos.2 (Bpos S ⟨U.1.le,U.2⟩)).ne'] <;>ring
#print axioms y_D
#print axioms theta_D
#print axioms first_integral
#print axioms actual_area
end AdS5CFT4.Localization.AnnulusSaddle
