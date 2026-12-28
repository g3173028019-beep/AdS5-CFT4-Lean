import AdS5CFT4.Perturbative.BMNGenusOnePhysicalKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Genuine daughter-length integral of the resummed BMN genus-one kernel

The removable source mode sum has the smooth kernel
t(1-t)sin²(k t)+(1-t)sin³(k t)cos(k t)/k
−2k t²(1-t)sin(k t)cos(k t), k=π n.
Construct explicit actual antiderivatives, including both endpoint
terms. This gives 1/12+35/(32π^2n²) without assuming the result (27).
-/
noncomputable section
namespace AdS5CFT4.Perturbative.BMNGenusOne
open Real Set MeasureTheory
open scoped Topology

def kernelK (k t : ℝ) :=
  t*(1-t)*sin (k*t)^2+(1-t)*sin (k*t)^3*cos (k*t)/k-
    2*k*t^2*(1-t)*sin (k*t)*cos (k*t)

def pol (t : ℝ) := 3*t-4*t^2

def polD (t : ℝ) := 3-8*t

def boundaryAnti (k t : ℝ) :=
  -(t^2*(1-t)*sin (k*t)^2)+(1-t)*sin (k*t)^4/(4*k^2)

def polyCosAnti (c t : ℝ) :=
  pol t*sin (c*t)/c+polD t*cos (c*t)/c^2+8*sin (c*t)/c^3

def polySinAnti (k t : ℝ) :=
  (3*t^2/2-4*t^3/3)/2-polyCosAnti (2*k) t/2

def sinFourAnti (k t : ℝ) :=
  (3*t-4*sin (2*k*t)/(2*k)+sin (4*k*t)/(4*k))/8

def primitive (k t : ℝ) :=
  boundaryAnti k t+polySinAnti k t+sinFourAnti k t/(4*k^2)

theorem sinLinearDeriv (k t : ℝ) : HasDerivAt (fun x=>sin (k*x)) (k*cos (k*t)) t := by
  have H:=(Real.hasDerivAt_sin (k*t)).comp t ((hasDerivAt_id t).const_mul k)
  convert H using 1 <;>simp [Function.comp_def] <;>ring

theorem cosLinearDeriv (k t : ℝ) : HasDerivAt (fun x=>cos (k*x)) (-k*sin (k*t)) t := by
  have H:=(Real.hasDerivAt_cos (k*t)).comp t ((hasDerivAt_id t).const_mul k)
  convert H using 1 <;>simp [Function.comp_def] <;>ring

theorem pol_deriv (t : ℝ) : HasDerivAt pol (polD t) t := by
  have X:=hasDerivAt_id t
  have H:=(X.const_mul 3).sub ((X.pow 2).const_mul 4)
  convert H using 1
  · funext x;rfl
  · simp [polD,Pi.pow_apply] <;>ring

theorem polD_deriv (t : ℝ) : HasDerivAt polD (-8) t := by
  have H:=(hasDerivAt_const t (3:ℝ)).sub ((hasDerivAt_id t).const_mul 8)
  convert H using 1
  · funext x;rfl
  · norm_num

theorem boundary_deriv {k : ℝ} (hk : k≠0) (t : ℝ) :
    HasDerivAt (boundaryAnti k)
      (kernelK k t-pol t*sin (k*t)^2-sin (k*t)^4/(4*k^2)) t := by
  have X:=hasDerivAt_id t
  have V:=(hasDerivAt_const t (1:ℝ)).sub X
  have S:=sinLinearDeriv k t
  have H:=(((X.pow 2).mul V).mul (S.pow 2)).neg.add ((V.mul (S.pow 4)).div_const (4*k^2))
  convert H using 1
  · funext x; rfl
  · simp only [boundaryAnti,kernelK,pol,Pi.pow_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,id_eq,Nat.cast_ofNat,
      Nat.reduceSub,pow_one,one_mul,mul_one]
    field_simp [hk] <;>ring

theorem polyCos_deriv {c : ℝ} (hc : c≠0) (t : ℝ) :
    HasDerivAt (polyCosAnti c) (pol t*cos (c*t)) t := by
  have S:=sinLinearDeriv c t
  have C:=cosLinearDeriv c t
  have H:=(((pol_deriv t).mul S).div_const c).add
    (((polD_deriv t).mul C).div_const (c^2)) |>.add ((S.const_mul 8).div_const (c^3))
  convert H using 1
  · funext x;rfl
  · field_simp [hc] <;>ring

theorem cos_double_sin (x : ℝ) : cos (2*x)=1-2*sin x^2 := by
  rw [Real.cos_two_mul']
  linarith [sin_sq_add_cos_sq x]

theorem polySin_deriv {k : ℝ} (hk : k≠0) (t : ℝ) :
    HasDerivAt (polySinAnti k) (pol t*sin (k*t)^2) t := by
  have X:=hasDerivAt_id t
  have H1:=(((X.pow 2).const_mul 3).div_const 2).sub (((X.pow 3).const_mul 4).div_const 3)
  have H:= (H1.div_const 2).sub ((polyCos_deriv (show 2*k≠0 by positivity) t).div_const 2)
  convert H using 1
  · funext x;rfl
  · simp only [pol,Pi.pow_apply,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    rw [show 2*k*t=2*(k*t) by ring,cos_double_sin]
    ring

theorem sin_four_identity (x : ℝ) :
    (3-4*cos (2*x)+cos (4*x))/8=sin x^4 := by
  rw [show cos (4*x)=2*cos (2*x)^2-1 by rw [show 4*x=2*(2*x) by ring,Real.cos_two_mul],
    cos_double_sin]
  ring

theorem sinFour_deriv {k : ℝ} (hk : k≠0) (t : ℝ) :
    HasDerivAt (sinFourAnti k) (sin (k*t)^4) t := by
  have X:=hasDerivAt_id t
  have S2:=sinLinearDeriv (2*k) t
  have S4:=sinLinearDeriv (4*k) t
  have H:=((X.const_mul 3).sub ((S2.const_mul 4).div_const (2*k))).add (S4.div_const (4*k)) |>.div_const 8
  convert H using 1
  · funext x;rfl
  · rw [←sin_four_identity (k*t)]
    rw [show 2*k*t=2*(k*t) by ring,show 4*k*t=4*(k*t) by ring]
    field_simp [hk] <;>ring

theorem primitive_deriv {k : ℝ} (hk : k≠0) (t : ℝ) :
    HasDerivAt (primitive k) (kernelK k t) t := by
  have H:=((boundary_deriv hk t).add (polySin_deriv hk t)).add
    ((sinFour_deriv hk t).div_const (4*k^2))
  convert H using 1
  · funext x;rfl
  · ring

theorem continuous_kernelK (k : ℝ) : Continuous (kernelK k) := by
  unfold kernelK
  fun_prop

theorem primitive_jump (n : ℕ) (hn : 0<n) :
    primitive (π*n) 1-primitive (π*n) 0=1/12+35/(32*π^2*(n:ℝ)^2) := by
  have N : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have S0 : sin (π*(n:ℝ))=0 := by rw [mul_comm];exact sin_nat_mul_pi n
  have S2 : sin (2*(π*(n:ℝ)))=0 := by
    rw [show 2*(π*(n:ℝ))=((2*n:ℕ):ℝ)*π by push_cast;ring]
    exact sin_nat_mul_pi _
  have S4 : sin (4*(π*(n:ℝ)))=0 := by
    rw [show 4*(π*(n:ℝ))=((4*n:ℕ):ℝ)*π by push_cast;ring]
    exact sin_nat_mul_pi _
  have C2 : cos (2*(π*(n:ℝ)))=1 := by
    rw [show 2*(π*(n:ℝ))=(n:ℝ)*(2*π) by ring]
    exact cos_nat_mul_two_pi n
  norm_num [primitive,boundaryAnti,polySinAnti,polyCosAnti,sinFourAnti,pol,polD,S0,S2,S4,C2]
  field_simp [N,Real.pi_ne_zero]
  ring

theorem actual_length_integral (n : ℕ) (hn : 0<n) :
    (∫ t in Ioo (0:ℝ) 1,∑' m:ℤ,physicalMode n m t)=1/12+35/(32*π^2*(n:ℝ)^2) := by
  calc
    _ = ∫ t in Ioo (0:ℝ) 1,smoothKernel n t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact full_mode_density n hn ht.1
    _ = ∫ t in (0:ℝ)..1,kernelK (π*n) t := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
      apply intervalIntegral.integral_congr
      intro t _
      simp [smoothKernel,kernelK,mul_assoc]
    _ = _ := by
      have P : (π*(n:ℝ))≠0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn.ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>primitive_deriv P t)
        ((continuous_kernelK (π*n)).intervalIntegrable _ _),primitive_jump n hn]

theorem actual_length_L1 (n : ℕ) (hn : 0<n) :
    IntegrableOn (fun t:ℝ=>∑' m:ℤ,physicalMode n m t) (Ioo (0:ℝ) 1) := by
  apply Integrable.of_integral_ne_zero
  rw [actual_length_integral n hn]
  have N : (n:ℝ)>0 := by exact_mod_cast hn
  positivity

theorem resummed_resonance_limit (n : ℕ) (hn : 0<n) {t₀ : ℝ} (ht₀ : 0<t₀)
    (H : ∃ k:ℤ,(n:ℝ)*t₀=(k:ℝ)) :
    Filter.Tendsto (fun t=>∑' m:ℤ,physicalMode n m t) (𝓝 t₀) (𝓝 0) := by
  have E := (continuous_smoothKernel n).continuousAt.tendsto (x:=t₀)
  rw [(resonant_mode_zero n t₀ H).2] at E
  apply E.congr'
  filter_upwards [Ioi_mem_nhds ht₀] with t ht
  exact (full_mode_density n hn ht).symm

/-- Literal λ′ g₂²/(4π^2) gauge-theory coefficient in the source
one-loop continuum Hamiltonian normalization; no string contact
term reconstruction is assumed. -/
theorem physical_genus_one (n : ℕ) (hn : 0<n) (lambda' g₂ : ℝ) :
    (lambda'/(4*π^2))*g₂^2*(∫ t in Ioo (0:ℝ) 1,∑' m:ℤ,physicalMode n m t)=
      lambda'*g₂^2/(4*π^2)*(1/12+35/(32*π^2*(n:ℝ)^2)) := by
  rw [actual_length_integral n hn]
  ring

#print axioms actual_length_integral
#print axioms physical_genus_one
#print axioms actual_length_L1
#print axioms resummed_resonance_limit
end AdS5CFT4.Perturbative.BMNGenusOne
