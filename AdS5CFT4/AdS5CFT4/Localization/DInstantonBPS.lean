import AdS5CFT4.Localization.DInstantonLaplacian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! # The Euclidean axiodilaton of the charge-one IIB saddle
Input: the Euclidean BPS continuation C₀=θ+i(H⁻¹−g_s⁻¹), e^φ=H.
The actual derivatives then imply a vanishing axiodilaton stress tensor
in *every* pair of coordinates and a conserved RR current off the source.
No quantum path integral or independent derivation of supersymmetry is asserted. -/
open Real Matrix Finset
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.DInstantonBPS
open DInstantonCoordinates DInstantonLaplacian DInstantonFluxJet
def field (a:X) (g c:ℝ) (x:X):=g+c*green a x
def phi (a:X) (g c:ℝ) (x:X):=log (field a g c x)
def axion (a:X) (g c:ℝ) (x:X):=(field a g c x)⁻¹-g⁻¹
def stress (a:X) (g c:ℝ) (i j:I) (x:X):=
  derivative i (phi a g c) x*derivative j (phi a g c) x-
  exp (2*phi a g c x)*derivative i (axion a g c) x*derivative j (axion a g c) x
def rr (a:X) (g c:ℝ) (i:I) (x:X) :=
  ∑j,volume x*inverse x i j*exp (2*phi a g c x)*derivative j (axion a g c) x
theorem positive {a x:X} {g c:ℝ} (G:0<g) (C:0≤c):0<field a g c x := by unfold field green f;positivity
theorem affine_D (u:X→ℝ) (g c:ℝ) (i:I) (x:X):
    derivative i (fun y ↦g+c*u y) x=c*derivative i u x := by simp [derivative,deriv_const_mul_field]
theorem affine_current (u:X→ℝ) (g c:ℝ) (i:I) (x:X):
    current (fun y ↦g+c*u y) i x=c*current u i x := by
  simp only [current,affine_D,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
theorem exp_harmonic {a x:X} (S:s x≠0) (Q:q a x≠0) (g c:ℝ):lap (field a g c) x=0 := by
  have E (i:I):current (field a g c) i=fun y ↦0+c*current (green a) i y:=by ext y;rw [zero_add,←affine_current (green a) g c];rfl
  unfold lap;simp_rw [E,affine_D,←Finset.mul_sum]
  rw [mul_left_comm (volume x)⁻¹ c,←lap,regular_field S Q,mul_zero]
private theorem field_d {a x:X} {g c:ℝ} (Q:q a x≠0) (i:I):
    HasDerivAt (fun t ↦field a g c (line x i t)) (derivative i (field a g c) x) 0 := by
  have B:=((first (s_D x i) (q_D a x i) (by simpa using Q)).const_mul ((s a)^2)).const_mul c
  exact (B.const_add g).differentiableAt.hasDerivAt
theorem gradients {a x:X} {g c:ℝ} (G:0<g) (C:0≤c) (Q:q a x≠0) (i:I) :
    derivative i (phi a g c) x=derivative i (field a g c) x/field a g c x ∧
    derivative i (axion a g c) x= -derivative i (field a g c) x/(field a g c x)^2 := by
  have D:=field_d (g:=g) (c:=c) Q i
  have P:field a g c (line x i 0)≠0:=by rw [line0];exact (positive G C).ne'
  constructor
  · simpa only [line0,derivative,phi] using (D.log P).deriv
  · simpa only [line0,derivative,axion,Pi.inv_apply] using (((D.inv P).sub_const (g⁻¹)).deriv)
theorem stress_zero {a x:X} {g c:ℝ} (G:0<g) (C:0≤c) (Q:q a x≠0) (i j:I): stress a g c i j x=0 := by
  have H:=positive (a:=a) (x:=x) G C
  have E:exp (2*phi a g c x)=(field a g c x)^2:=by rw [two_mul,exp_add,phi,exp_log H];ring
  simp only [stress,E,(gradients G C Q _).1,(gradients G C Q _).2]
  field_simp [H.ne'] <;>ring
theorem rr_flux {a x:X} {g c:ℝ} (G:0<g) (C:0≤c) (Q:q a x≠0) (i:I):
    rr a g c i x= -current (field a g c) i x := by
  have H:=positive (a:=a) (x:=x) G C
  have E:exp (2*phi a g c x)=(field a g c x)^2:=by rw [two_mul,exp_add,phi,exp_log H];ring
  simp only [rr,current,E,(gradients G C Q _).2,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl;intro j _;field_simp [H.ne'] <;>ring
#print axioms exp_harmonic
#print axioms stress_zero
#print axioms rr_flux
end AdS5CFT4.Localization.DInstantonBPS

