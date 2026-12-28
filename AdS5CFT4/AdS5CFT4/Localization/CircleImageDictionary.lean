import AdS5CFT4.Localization.CircleImageAverage
import AdS5CFT4.Localization.CircleImageFlux
/-! # Exact D3↔D2↔M2 circle-mean flux dictionary
The true positive periodic profiles have independently determined
unsmeared coefficients from CircleImageFlux. Integrate one cell,
not infinitely many additional charges. The D2 average over the
T-dual circle reproduces the independent D3 radial coefficient;
the M2 average over the eleventh circle reproduces the D2
coefficient with the standard IIA/M Planck-length conversion as
input. This is a classical zero-mode flux AND harmonic profile
check, not a claim that averaging commutes with nonlinear metrics
or proof of quantum non-Abelian IR equivalence.
-/
noncomputable section
open Real MeasureTheory
open scoped Interval
namespace AdS5CFT4.Localization.CircleImageDictionary
open CircleImageFlux CircleImageKernel CircleImageAverage CircleMTheoryRadius

def images(p C r L z:ℝ):ℝ:=C*physical p r L z
theorem literal_average{p r L:ℝ}(P:1≤p)(R:0<r)(L0:0<L)(C:ℝ):
    (∫z in (0:ℝ)..L,images p C r L z)/L=
      C*(r^(1-2*p)/L)*(∫x:ℝ,unit p x):=by
  unfold images
  rw [intervalIntegral.integral_const_mul,mul_div_assoc,physical_average P R L0]
  ring
theorem D2_mean_coefficient{gs α R:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(N:ℕ):
    CD2 (dualString gs α R) α N*(4/3)/(2*Real.pi*dualRadius α R)=CD3 gs α N:=by
  unfold CD2 CD3 dualString dualRadius
  field_simp [G.ne',A.ne',R0.ne',Real.pi_ne_zero]
  nlinarith only [Real.sq_sqrt A.le]
theorem M2_mean_coefficient{gs α R ell:ℝ}(G:0<gs)(A:0<α)(R0:0<R)
    (E:ell^3=dualString gs α R*α*Real.sqrt α)(N:ℕ):
    CM2 ell N*(3*Real.pi/8)/(2*Real.pi*MRadius gs α R)=CD2 (dualString gs α R) α N:=by
  have S:0<dualString gs α R:=by unfold dualString;positivity
  have K:ell^6=(dualString gs α R*α*Real.sqrt α)^2:=by rw [←E];ring
  unfold CM2 CD2 MRadius
  rw [K]
  field_simp [S.ne',(Real.sqrt_pos.mpr A).ne',A.ne',Real.pi_ne_zero]
  <;>ring

theorem D2_circle_mean{gs α R r:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(r0:0<r)(N:ℕ):
    (∫z in (0:ℝ)..(2*Real.pi*dualRadius α R),
      images (5/2) (CD2 (dualString gs α R) α N) r (2*Real.pi*dualRadius α R) z)/
      (2*Real.pi*dualRadius α R)=CD3 gs α N/r^4:=by
  have L0:0<2*Real.pi*dualRadius α R:=by unfold dualRadius;positivity
  rw [literal_average (by norm_num:1≤(5/2:ℝ)) r0 L0,D2_integral]
  rw [show 1-2*(5/2:ℝ)=-(4:ℝ) by norm_num,Real.rpow_neg r0.le]
  norm_cast
  have K:=D2_mean_coefficient G A R0 N
  rw [←K]
  ring

theorem M2_circle_mean{gs α R ell r:ℝ}(G:0<gs)(A:0<α)(R0:0<R)(r0:0<r)
    (E:ell^3=dualString gs α R*α*Real.sqrt α)(N:ℕ):
    (∫z in (0:ℝ)..(2*Real.pi*MRadius gs α R),
      images 3 (CM2 ell N) r (2*Real.pi*MRadius gs α R) z)/
      (2*Real.pi*MRadius gs α R)=CD2 (dualString gs α R) α N/r^5:=by
  have L0:0<2*Real.pi*MRadius gs α R:=by unfold MRadius dualString;positivity
  rw [literal_average (by norm_num:1≤(3:ℝ)) r0 L0,M2_integral]
  rw [show 1-2*(3:ℝ)=-(5:ℝ) by norm_num,Real.rpow_neg r0.le]
  norm_cast
  rw [←M2_mean_coefficient G A R0 E N]
  ring

#print axioms D2_mean_coefficient
#print axioms M2_mean_coefficient
#print axioms D2_circle_mean
#print axioms M2_circle_mean
end AdS5CFT4.Localization.CircleImageDictionary
