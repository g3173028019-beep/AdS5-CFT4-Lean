import AdS5CFT4.Localization.DInstantonCoordinates
import AdS5CFT4.Localization.DInstantonFluxJet
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! # A truly angularly localized, ten-dimensional D-instanton field
At unit curvature radius, the Einstein-frame product metric in the
Cartesian (x,y) chart has g_ij=δ_ij/|y|². The dilaton perturbation is
s(a)²s(x)²/|x−a|⁸. Verify the genuine Laplace–Beltrami operator built
out of the metric determinant and coordinate derivatives; the only
excluded loci are the boundary plane and the point source. -/
open Real Filter Matrix Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonLaplacian
open DInstantonCoordinates DInstantonFluxJet
def metric (x:X): Matrix I I ℝ:=Matrix.diagonal (fun _ ↦1/s x)
def inverse (x:X): Matrix I I ℝ:=Matrix.diagonal (fun _ ↦s x)
def volume (x:X):=1/(s x)^5
def derivative (i:I) (u:X→ℝ) (x:X):=deriv (fun t ↦u (line x i t)) 0
def current (u:X→ℝ) (i:I) (x:X):=∑j,volume x*inverse x i j*derivative j u x
def lap (u:X→ℝ) (x:X):=(volume x)⁻¹*∑i,derivative i (current u i) x
def green (a x:X):=(s a)^2*f (s x) (q a x)
theorem metric_inverse {x:X} (S:s x≠0) : metric x*inverse x=1 := by
  rw [metric,inverse,Matrix.diagonal_mul_diagonal];simp [S]
theorem metric_measure {x:X} (S:0<s x) : √(metric x).det=volume x := by
  rw [metric,Matrix.det_diagonal];simp only [Finset.prod_const,Finset.card_univ,count]
  rw [show (1/s x)^10=(1/s x^5)^2 by ring,sqrt_sq (by positivity)];rfl
theorem current_formula {x:X} (S:s x≠0) (u:X→ℝ) (i:I) :
    current u i x=derivative i u x/s x^4 := by
  classical
  unfold current inverse;simp [Matrix.diagonal_apply, mul_ite,ite_mul,volume] <;>field_simp [S] <;>ring
theorem value {a x:X} (S:s x≠0) (Q:q a x≠0) (i:I):
    current (green a) i x=s a^2*flux (s x) (q a x) (ds x i) (dq a x i) := by
  have H:=((first (s_D x i) (q_D a x i) (by simpa using Q)).const_mul ((s a)^2)).deriv
  simp only [line0] at H
  rw [current_formula S];unfold derivative green
  rw [H,mul_div_assoc,first_flux S Q]
theorem divergence_component {a x:X} (S:s x≠0) (Q:q a x≠0) (i:I):
    derivative i (current (green a) i) x=(s a)^2*traceTerm (s x) (q a x) (ds x i) (dq a x i) (w i) := by
  have es:∀ᶠ t in 𝓝 (0:ℝ),s (line x i t)≠0 := (s_D x i).continuousAt.eventually_ne (by simpa using S)
  have eq:∀ᶠ t in 𝓝 (0:ℝ),q a (line x i t)≠0 := (q_D a x i).continuousAt.eventually_ne (by simpa using Q)
  have E:(fun t:ℝ ↦current (green a) i (line x i t))=ᶠ[𝓝 0]
      fun t ↦s a^2*flux (s (line x i t)) (q a (line x i t)) (ds (line x i t) i) (dq a (line x i t) i) := by
    filter_upwards [es,eq] with t hs hq;exact value hs hq i
  have H:=variation (s:=fun t ↦s (line x i t)) (q:=fun t ↦q a (line x i t))
    (a:=fun t ↦ds (line x i t) i) (b:=fun t ↦dq a (line x i t) i)
    (by simpa using s_D x i) (by simpa using q_D a x i) (ds_D x i) (dq_D a x i) (by simpa using S) (by simpa using Q)
  unfold derivative;rw [E.deriv_eq,(H.const_mul ((s a)^2)).deriv];simp only [line0]
theorem regular_field {a x:X} (S:s x≠0) (Q:q a x≠0):lap (green a) x=0 := by
  unfold lap;simp_rw [divergence_component S Q,←Finset.mul_sum]
  have T:(∑i,traceTerm (s x) (q a x) (ds x i) (dq a x i) (w i))=0 := by
    simp only [traceTerm,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,count,weight,transverse,distance,nsmul_eq_mul,Nat.cast_ofNat]
    field_simp [S,Q] <;>ring
  rw [T];ring
#print axioms metric_measure
#print axioms regular_field
end AdS5CFT4.Localization.DInstantonLaplacian

