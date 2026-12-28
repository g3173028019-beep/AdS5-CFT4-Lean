import AdS5CFT4.Protected.QuarticShortPolarization
import AdS5CFT4.Protected.SingleParticleQuadraticGround
import AdS5CFT4.Protected.TracelessFourSPO

/-! Actual short multi-particle versus single-particle charge-four
cubic operator. For the exact finite-rank long SPO, its genuine
trace-Laplacian annihilator removes the closed quadratic piece of
the double part. The single-trace color-loop matrix elements are
retained independently; they are NOT assumed proportional to the
long Gram. Both short external norms use the original Gaussian. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Real MeasureTheory
open AdS5CFT4.Protected.TraceSplit (centerDeriv lap)
open AdS5CFT4.Protected.GiantHHL.Color (adjacent alternating)
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous projected_center_ground projected_lap_ground projected_single_nonzero)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def shortSPOQuartic(F G:P N):ℂ:=singleShortQuartic F G-spoCoefficient N*doubleShortQuartic F G

def doubleShortNorm(N:ℕ):ℝ:=sqrt (Gaussian.inner (double2 N) (double2 N)).re
def spo4ShortNorm(N:ℕ):ℝ:=sqrt (Gaussian.inner (spo4 N) (spo4 N)).re

def unitDoubleShortMatrix(F G:P N):ℂ:=doubleShortQuartic F G/(doubleShortNorm N:ℂ)
def unitSPO4ShortMatrix(F G:P N):ℂ:=shortSPOQuartic F G/(spo4ShortNorm N:ℂ)

lemma doubleShortNorm_actual(hN:2≤N):doubleShortNorm N=sqrt (8*((N:ℝ)^2-1)*((N:ℝ)^2+1)):=by
 unfold doubleShortNorm double2
 rw [su_double_norm (by omega : 0<N)]
 rw [show 8*((N:ℂ)^2-1)*((N:ℂ)^2+1)=((8*((N:ℝ)^2-1)*((N:ℝ)^2+1):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
lemma spo4ShortNorm_actual(hN:4≤N):spo4ShortNorm N=
 sqrt (4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1)):=by
 unfold spo4ShortNorm
 rw [actual_spo_norm (by omega : 0<N)]
 rw [show 4*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)/((N:ℂ)^2+1)=
    ((4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]

lemma quartic_edge_counts{p a b c:ℕ}(h1:a+b=4)(h2:a+c=p)(h3:b+c=p):
 a=2∧b=2∧c=p-2:=by omega

/-- True double-short matrix restricted to the Laplace-ground long
states. For unit long states it is a known finite-rank coefficient;
when the long states are orthogonal the contribution vanishes. -/
theorem doubleShort_ground{p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)
 (h:F.IsHomogeneous p)(hp:0<p)(lf:lap F=0):
 doubleShortQuartic F G=4*(p:ℂ)*(p-1)*Gaussian.inner F G:=by
 rw [actual_doubleShort_quartic F G hf hg h hp,lf]
 simp [Gaussian.inner_coeff]

theorem unit_double_short_ground(hN:2≤N){p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)
 (h:F.IsHomogeneous p)(hp:0<p)(lf:lap F=0):
 unitDoubleShortMatrix F G=4*(p:ℂ)*(p-1)*Gaussian.inner F G/
  (sqrt (8*((N:ℝ)^2-1)*((N:ℝ)^2+1)):ℂ):=by
 rw [unitDoubleShortMatrix,doubleShort_ground F G hf hg h hp lf,doubleShortNorm_actual hN]

theorem spo4_short_ground(hN:4≤N){p:ℕ}(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)
 (h:F.IsHomogeneous p)(hp:0<p)(lf:lap F=0):
 unitSPO4ShortMatrix F G=(4*Gaussian.inner F (adjacent G)+2*Gaussian.inner F (alternating G)-
  4*spoCoefficient N*(p:ℂ)*(p-1)*Gaussian.inner F G)/
  (sqrt (4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1)):ℂ):=by
 rw [unitSPO4ShortMatrix,shortSPOQuartic,actual_singleShort_operator F G hf hg,
  doubleShort_ground F G hf hg h hp lf,spo4ShortNorm_actual hN]
 ring

theorem exact_long_spo_double{p:ℕ}(hN:p≤N)(hp:3≤p):
 doubleShortQuartic (projectedSingle N p) (projectedSingle N p)=
 4*(p:ℂ)*(p-1)*Gaussian.inner (projectedSingle N p) (projectedSingle N p):=
 doubleShort_ground _ _ (projected_center_ground hN (by omega)) (projected_center_ground hN (by omega))
  (projected_homogeneous N p) (by omega) (projected_lap_ground hN hp)

theorem exact_long_spo_mixed(hN:4≤N){p:ℕ}(hNp:p≤N)(hp:3≤p):
 unitSPO4ShortMatrix (projectedSingle N p) (projectedSingle N p)=
 (4*Gaussian.inner (projectedSingle N p) (adjacent (projectedSingle N p))+
  2*Gaussian.inner (projectedSingle N p) (alternating (projectedSingle N p))-
  4*spoCoefficient N*(p:ℂ)*(p-1)*Gaussian.inner (projectedSingle N p) (projectedSingle N p))/
  (sqrt (4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1)):ℂ):=
 spo4_short_ground hN _ _ (projected_center_ground hNp (by omega)) (projected_center_ground hNp (by omega))
  (projected_homogeneous N p) (by omega) (projected_lap_ground hNp hp)

#print axioms unit_double_short_ground
#print axioms spo4_short_ground
#print axioms exact_long_spo_double
#print axioms exact_long_spo_mixed
end AdS5CFT4.Protected.OneBridge
