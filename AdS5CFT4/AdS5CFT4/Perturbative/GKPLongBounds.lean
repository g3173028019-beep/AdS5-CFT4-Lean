import AdS5CFT4.Perturbative.GKPCharges
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Uniform turning-point estimates for the long folded string

A global scalar comparison bounds the difference between the physical
singular elliptic integrand and the explicitly integrable linear model.
It controls the logarithmic coefficient without exchanging a nonuniform
pointwise limit at θ=0. The second charge integral has a uniform scaled
integrand error at most 1/q all the way to either endpoint.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Set MeasureTheory Filter
open scoped Topology Interval

def root (x : ℝ) := Real.sqrt (1+x^2)
theorem root_pos (x : ℝ) : 0<root x:=by unfold root;positivity
theorem root_sq (x : ℝ) : (root x)^2=1+x^2 := Real.sq_sqrt (by positivity)
theorem root_ge (x : ℝ) : x≤root x:=by nlinarith [root_sq x,root_pos x]
theorem root_le {x : ℝ} (h : 0≤x) : root x≤x+1 :=by nlinarith [root_sq x,root_pos x]
theorem root_increment {a b : ℝ} (ha : 0≤a) (hab : a≤b) : root a≤root b ∧ root b-root a≤b-a := by
  constructor
  · nlinarith [root_sq a,root_sq b,root_pos a,root_pos b,mul_nonneg (sub_nonneg.mpr hab) (show 0≤b+a by linarith)]
  · have H:=mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr (root_ge a))
    nlinarith [root_sq a,root_sq b,root_pos a,root_pos b, H]

theorem small_angle (x : ℝ) (hx : x∈Icc 0 (π/2)) : 0≤sin x ∧ sin x≤x ∧ x-sin x≤x*sin x := by
  have d:=Real.mul_le_sin hx.1 hx.2
  have le : (1/2:ℝ)≤2/π:=by apply (le_div_iff₀ Real.pi_pos).2;linarith [Real.pi_lt_four]
  have lower : x/2≤sin x:=le_trans (by nlinarith [mul_le_mul_of_nonneg_right le hx.1]) d
  have h3:=Real.sin_ge_sub_cube hx.1
  refine ⟨by linarith [hx.1],Real.sin_le hx.1,?_⟩
  nlinarith only [h3,mul_nonneg hx.1 (show 0≤sin x-x/2 by linarith),
    mul_nonneg (sq_nonneg x) (show 0≤2-x by linarith [hx.2,Real.pi_lt_four])]

theorem elliptic_error {q : ℝ} (Q : 0<q) (x : ℝ) (H : x∈Icc 0 (π/2)) :
    0≤q/c q x - q/root (q*x) ∧ q/c q x - q/root (q*x)≤1 := by
  obtain ⟨hs,sx,d⟩:=small_angle x H
  let u:=q*sin x
  let v:=q*x
  have a : 0≤u:=mul_nonneg Q.le hs
  have b : u≤v:=mul_le_mul_of_nonneg_left sx Q.le
  have C:=root_increment a b
  change 0≤q/root u-q/root v ∧ q/root u-q/root v≤1
  have den:=mul_pos (root_pos u) (root_pos v)
  have low:=mul_le_mul (root_ge u) (root_ge v) (a.trans b) (root_pos u).le
  have upper:q*(root v-root u)≤root u*root v :=calc
    _ ≤ q*(v-u):=mul_le_mul_of_nonneg_left C.2 Q.le
    _ ≤ u*v :=by dsimp [u,v];nlinarith only [mul_le_mul_of_nonneg_left d (sq_nonneg q)]
    _ ≤ _ :=low
  rw [div_sub_div _ _ (root_pos u).ne' (root_pos v).ne']
  exact ⟨div_nonneg (by nlinarith only [mul_nonneg Q.le (sub_nonneg.mpr C.1)]) den.le,
      (div_le_iff₀ den).2 (by linarith)⟩

theorem radial_integrals {q : ℝ} (Q : 0<q) :
    Real.arsinh (q*(π/2))≤I0 q ∧ I0 q≤Real.arsinh (q*(π/2))+π/2 := by
  have A : Continuous (fun x=>q/c q x):=continuous_const.div (cont_c q) (fun x=>(c_pos q x).ne')
  have B : Continuous (fun x=>q/root (q*x)):=continuous_const.div (g:=fun x=>root (q*x)) (by unfold root;fun_prop) (fun x=>(root_pos _).ne')
  have h (x : ℝ) : HasDerivAt (fun y=>Real.arsinh (q*y)) (q/root (q*x)) x :=by
    convert ((hasDerivAt_id x).const_mul q).arsinh using 1
    · rfl
    · simp [root,div_eq_mul_inv,smul_eq_mul,mul_comm]
  have I :=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x (_ : x∈uIcc 0 (π/2))=>h x) (B.intervalIntegrable 0 (π/2))
  simp only [mul_zero,Real.arsinh_zero,sub_zero] at I
  have off:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun x=>q/c q x-q/root (q*x)) (C:=1)
    (a:=0) (b:=π/2) (by
      intro x hx
      rw [uIoc_of_le (by positivity)] at hx
      obtain ⟨l,h⟩:=elliptic_error Q x ⟨hx.1.le,hx.2⟩
      simpa [Real.norm_eq_abs,abs_of_nonneg l] using h)
  rw [intervalIntegral.integral_sub (A.intervalIntegrable _ _) (B.intervalIntegrable _ _),I,
    sub_zero,abs_of_nonneg (by positivity : 0≤π/2),one_mul,Real.norm_eq_abs] at off
  have lower :=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=π/2) (by positivity) (B.intervalIntegrable _ _) (A.intervalIntegrable _ _)
    (fun x hx=>sub_nonneg.mp (elliptic_error Q x hx).1)
  rw [I] at lower
  exact ⟨lower,by unfold I0 quarter;linarith [(abs_le.mp off).2]⟩

theorem angular_error {q : ℝ} (Q : 0<q) (x : ℝ) (h : x∈Icc 0 (π/2)) :
    0≤sin x-(q*(r q x)^2/c q x)/q^2 ∧ sin x-(q*(r q x)^2/c q x)/q^2≤1/q := by
  have s:0≤sin x:=(small_angle x h).1
  let u:=q*sin x
  have a:0≤u:=mul_nonneg Q.le s
  have R:=root_ge u
  have S:=root_le a
  have E : sin x-(q*(r q x)^2/c q x)/q^2=(u/root u)*(root u-u)/q :=by
    change sin x-q*u^2/root u/q^2=_
    field_simp [Q.ne',(root_pos u).ne'];dsimp [u];ring
  rw [E]
  have h1:0≤u/root u:=div_nonneg a (root_pos u).le
  have h2:u/root u≤1 := (div_le_one (root_pos u)).2 R
  exact ⟨div_nonneg (mul_nonneg h1 (sub_nonneg.mpr R)) Q.le,
    div_le_div_of_nonneg_right (by nlinarith [mul_le_mul h2 (show root u-u≤1 by linarith) (sub_nonneg.mpr R) zero_le_one]) Q.le⟩

theorem spin_integral_bound {q : ℝ} (Q : 0<q) :
    1-π/(2*q)≤I2 q/q^2 ∧ I2 q/q^2≤1 := by
  have A : Continuous (fun x=>q*(r q x)^2/c q x/q^2) :=
    ((continuous_const.mul ((continuous_const.mul Real.continuous_sin).pow 2)).div (cont_c q) (fun x=>(c_pos q x).ne')).div_const _
  have I : (∫ x in 0..π/2,Real.sin x)=1:=by simp [integral_sin]
  have E:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=π/2) (C:=1/q)
    (f:=fun x=>sin x-(q*(r q x)^2/c q x)/q^2) (by
      intro x hx;rw [uIoc_of_le (by positivity)] at hx
      have h:=angular_error Q x ⟨hx.1.le,hx.2⟩
      simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
  have lo:= intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=π/2) (by positivity) (A.intervalIntegrable _ _) (Real.continuous_sin.intervalIntegrable _ _)
    (fun x hx=>sub_nonneg.mp (angular_error Q x hx).1)
  rw [intervalIntegral.integral_sub (Real.continuous_sin.intervalIntegrable _ _) (A.intervalIntegrable _ _),I,
    intervalIntegral.integral_div,sub_zero,abs_of_nonneg (by positivity : 0≤π/2),Real.norm_eq_abs] at E
  rw [I,intervalIntegral.integral_div] at lo
  change _≤(∫ x in 0..π/2,q*(r q x)^2/c q x)/q^2 ∧ _
  refine ⟨?_,lo⟩
  have e:1/q*(π/2)=π/(2*q):=by ring
  linarith [(abs_le.mp E).2]

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.radial_integrals
#print axioms AdS5CFT4.Perturbative.GKP.spin_integral_bound
