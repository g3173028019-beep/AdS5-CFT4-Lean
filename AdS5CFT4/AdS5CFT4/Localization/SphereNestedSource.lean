import AdS5CFT4.Localization.SphereProjectedFlux
import AdS5CFT4.Localization.SphereGaussianColor
/-! # True finite-N leading connected nested DGRT Wilson coefficient
For the leading zero-mode-projected free curvature covariance, the
actual variances of the two nested cap fluxes and their covariance
form a positive definite matrix. Construct a true correlated
Gaussian pair with exactly these moments, replicate it over the
actual D=N²−1 color coordinates, and use the measured quadratic
trace covariance. The independent 4d actual propagator integral
equals the 2d covariance, giving the finite-N two-rung coefficient
(N²−1)/(8N²) times the square of the literal cross contraction.
No higher-loop, nonzero instanton, or full SU(N) path integral claim.
-/
open Real Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.SphereNestedSource
open SphereProjectedFlux SphereWilsonPeriod
def amp(g c:ℝ):ℝ:=g/(2*π)*covariance c c
def crossAmp(g c d:ℝ):ℝ:=g/(2*π)*covariance c d
theorem amp_exact {c:ℝ}(C:c∈Icc (-1:ℝ) 1)(g:ℝ):
    amp g c=g/2*(1-c^2):=by
  rw [amp,covariance_exact C C le_rfl]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring
theorem cross_exact {c d:ℝ}(C:c∈Icc (-1:ℝ) 1)(D:d∈Icc (-1:ℝ) 1)(H:d≤c)(g:ℝ):
    crossAmp g c d=g/2*(1-c)*(1+d):=by
  rw [crossAmp,covariance_exact C D H]
  unfold capArea
  field_simp [pi_ne_zero] <;>ring
theorem positive_variance {g c:ℝ}(G:0<g)(C:c∈Ioo (-1:ℝ) 1):0<amp g c:=by
  rw [amp_exact (Ioo_subset_Icc_self C)]
  apply mul_pos (by positivity)
  nlinarith [mul_pos (sub_pos.mpr C.2) (show 0<1+c by linarith [C.1])]
theorem determinant {g c d:ℝ}(G:0<g)(C:c∈Ioo (-1:ℝ) 1)(D:d∈Ioo (-1:ℝ) 1)(H:d<c):
    0<amp g c*amp g d-(crossAmp g c d)^2:=by
  rw [amp_exact (Ioo_subset_Icc_self C),amp_exact (Ioo_subset_Icc_self D),
    cross_exact (Ioo_subset_Icc_self C) (Ioo_subset_Icc_self D) H.le]
  have E:g/2*(1-c^2)*(g/2*(1-d^2))-(g/2*(1-c)*(1+d))^2=
    g^2/2*(1-c)*(1+d)*(c-d):=by ring
  rw [E]
  exact mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr C.2)) (by linarith [D.1])) (sub_pos.mpr H)
def sourceA(g c:ℝ):ℝ:=sqrt (amp g c)
def sourceB(g c d:ℝ):ℝ:=crossAmp g c d/sourceA g c
def sourceC(g c d:ℝ):ℝ:=sqrt (amp g d-(sourceB g c d)^2)
theorem Cholesky {g c d:ℝ}(G:0<g)(C:c∈Ioo (-1:ℝ) 1)(D:d∈Ioo (-1:ℝ) 1)(H:d<c):
    (sourceA g c)^2=amp g c ∧
    sourceA g c*sourceB g c d=crossAmp g c d ∧
    (sourceB g c d)^2+(sourceC g c d)^2=amp g d:=by
  have P:=positive_variance G C
  have A:0<sourceA g c:=sqrt_pos.2 P
  have B:(sourceA g c)^2=amp g c:=sq_sqrt P.le
  refine ⟨B,?_,?_⟩
  · unfold sourceB;field_simp [A.ne']
  · have E:amp g d-(sourceB g c d)^2>0:=by
      unfold sourceB
      rw [div_pow,B,sub_div' P.ne']
      rw [mul_comm (amp g d)]
      exact div_pos (determinant G C D H) P
    unfold sourceC
    rw [sq_sqrt E.le];ring
def actualConnected(N:ℕ)(g c d:ℝ):ℝ:=
  SphereGaussianColor.traceConnected N (sourceA g c) (sourceB g c d) (sourceC g c d)
theorem leading_color {N:ℕ}(N0:0<N){g c d:ℝ}(G:0<g)(C:c∈Ioo (-1:ℝ) 1)(D:d∈Ioo (-1:ℝ) 1)(H:d<c):
    actualConnected N g c d=((N:ℝ)^2-1)/(8*(N:ℝ)^2)*(crossAmp g c d)^2:=by
  rw [actualConnected,SphereGaussianColor.normalized N0,(Cholesky G C D H).2.1]
theorem literal_bridge {N:ℕ}(N0:0<N){a b g:ℝ}(G:0<g)(A0:a∈Ioo (0:ℝ) π)(B0:b∈Ioo (0:ℝ) π)
    (H:cos b<cos a):
    actualConnected N g (cos a) (cos b)=((N:ℝ)^2-1)/(8*(N:ℝ)^2)*(fourD g a b)^2:=by
  have C:cos a∈Ioo (-1:ℝ) 1:=by
    exact ⟨by linarith [cos_lt_cos_of_nonneg_of_le_pi A0.1.le le_rfl A0.2,cos_pi],
      by simpa using cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) A0.2.le A0.1⟩
  have D:cos b∈Ioo (-1:ℝ) 1:=by
    exact ⟨by linarith [cos_lt_cos_of_nonneg_of_le_pi B0.1.le le_rfl B0.2,cos_pi],
      by simpa using cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) B0.2.le B0.1⟩
  rw [leading_color N0 G C D H,actual_dictionary A0 B0 H]
  unfold crossAmp twoD
  field_simp [pi_ne_zero] <;>ring
#print axioms determinant
#print axioms Cholesky
#print axioms literal_bridge
end AdS5CFT4.Localization.SphereNestedSource
