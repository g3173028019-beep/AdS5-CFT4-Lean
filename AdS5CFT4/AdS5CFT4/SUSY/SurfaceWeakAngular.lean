import AdS5CFT4.SUSY.SurfaceWeakCartanHessian
import AdS5CFT4.SUSY.SurfaceNormalMode
/-! Actual Cartan holonomy acts on a finite colour matrix
component by its diagonal difference. In the convention
Dψ=∂ψ−i[α,·], the integer angular Fourier wave has covariant
eigenvalue i(n−αij), and actual second derivative yields
(n−αij)². The holonomy is periodic with an integer relabeling
of Fourier modes, while conjugate Hermitian pair exchanges
i,j and n→−n. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SurfaceWeak
open AdS5CFT4.SUSY.SurfaceNormal (modeCos modeSin cos_jet sin_jet)
def wave(n:ℤ)(ψ:ℝ):ℂ:=(modeCos n ψ:ℂ)+Complex.I*(modeSin n ψ:ℂ)
lemma wave_jet(n:ℤ)(ψ:ℝ):HasDerivAt (wave n) (Complex.I*(n:ℂ)*wave n ψ) ψ:=by
 have C:HasDerivAt (fun t:ℝ=>(modeCos n t:ℂ)) ((-(n:ℝ)*modeSin n ψ:ℝ):ℂ) ψ:=by
  simpa [Function.comp_def,Complex.real_smul] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.scomp ψ (cos_jet n ψ))
 have S:HasDerivAt (fun t:ℝ=>(modeSin n t:ℂ)) (((n:ℝ)*modeCos n ψ:ℝ):ℂ) ψ:=by
  simpa [Function.comp_def,Complex.real_smul] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.scomp ψ (sin_jet n ψ))
 unfold wave
 apply (C.fun_add (S.const_mul Complex.I)).congr_deriv
 push_cast
 linear_combination (-(n:ℂ)*(modeSin n ψ:ℂ))*Complex.I_mul_I

def cov(q:ℝ)(f:ℝ→ℂ)(ψ:ℝ):ℂ:=deriv f ψ-Complex.I*(q:ℂ)*f ψ
theorem cov_wave(n:ℤ)(q ψ:ℝ):cov q (wave n) ψ=Complex.I*((n:ℂ)-(q:ℂ))*wave n ψ:=by
 rw [cov,(wave_jet n ψ).deriv];ring
lemma first_cov_jet(n:ℤ)(q ψ:ℝ):
 HasDerivAt (cov q (wave n))
  (Complex.I*((n:ℂ)-(q:ℂ))*(Complex.I*(n:ℂ)*wave n ψ)) ψ:=by
 have E:(cov q (wave n))=fun t=>Complex.I*((n:ℂ)-(q:ℂ))*wave n t:=funext (cov_wave n q)
 rw [E]
 exact (wave_jet n ψ).const_mul _
theorem actual_cov_second(n:ℤ)(q ψ:ℝ):
 cov q (cov q (wave n)) ψ= -((n:ℂ)-(q:ℂ))^2*wave n ψ:=by
 rw [cov,(first_cov_jet n q ψ).deriv,cov_wave]
 linear_combination (((n:ℂ)-(q:ℂ))^2*wave n ψ)*Complex.I_mul_I

open AdS5CFT4.Gauge
open ScalarHeat
def actualAngular {N:ℕ}(α:Color N)(M:CMat N)(D:CMat N):CMat N:=D-Complex.I • bracket (diagR α) M
theorem actual_component {N:ℕ}(α:Color N)(M D:CMat N)(i j:Fin N):
 actualAngular α M D i j=D i j-Complex.I*(delta α i j:ℂ)*M i j:=by
 rw [actualAngular,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,actual_color_comm];ring
def effectiveSq {N:ℕ}(α b g:Color N)(i j:Fin N)(n:ℤ):ℝ:=
 ((n:ℝ)-delta α i j)^2+gapSq b g i j-1
theorem integer_invariance {N:ℕ}(α b g:Color N)(k:Fin N→ℤ)(i j:Fin N)(n:ℤ):
 effectiveSq (fun i=>α i+(k i:ℝ)) b g i j (n+k i-k j)=effectiveSq α b g i j n:=by
 unfold effectiveSq delta;push_cast;ring
theorem conjugate_invariance {N:ℕ}(α b g:Color N)(i j:Fin N)(n:ℤ):
 effectiveSq α b g j i (-n)=effectiveSq α b g i j n:=by
 unfold effectiveSq gapSq delta;push_cast;ring
theorem BF_lower {N:ℕ}(α b g:Color N)(n:ℤ)(i j:Fin N):
 (-1:ℝ)≤effectiveSq α b g i j n:=by
 unfold effectiveSq gapSq
 nlinarith [sq_nonneg ((n:ℝ)-delta α i j),sq_nonneg (delta b i j),sq_nonneg (delta g i j)]
def dirichlet {N:ℕ}(α b g:Color N)(i j:Fin N)(n:ℤ):ℝ:=1+Real.sqrt (((n:ℝ)-delta α i j)^2+gapSq b g i j)
theorem physical_weight {N:ℕ}(α b g:Color N)(i j:Fin N)(n:ℤ)(d:ℝ)(hd:1≤d):
 d*(d-2)=effectiveSq α b g i j n↔d=dirichlet α b g i j n:=by
 unfold effectiveSq dirichlet
 have A:0≤((n:ℝ)-delta α i j)^2+gapSq b g i j:=by unfold gapSq;positivity
 have S:=Real.sq_sqrt A
 constructor
 · intro e
   have E:(d-1)^2=(Real.sqrt (((n:ℝ)-delta α i j)^2+gapSq b g i j))^2:=by nlinarith
   have W: d-1=Real.sqrt (((n:ℝ)-delta α i j)^2+gapSq b g i j):=(sq_eq_sq₀ (sub_nonneg.mpr hd) (Real.sqrt_nonneg _)).mp E
   linarith
 · intro e;rw [e];nlinarith
theorem strong_selected_match {N:ℕ}(α b g:Color N)(i:Fin N)(n:ℤ):
 effectiveSq α b g i i n=AdS5CFT4.SUSY.SurfaceNormal.massSq n ∧
 dirichlet α b g i i n=AdS5CFT4.SUSY.SurfaceNormal.dimension n:=by
 constructor
 · simp [effectiveSq,gapSq,delta,AdS5CFT4.SUSY.SurfaceNormal.massSq]
 · simp [dirichlet,gapSq,delta,AdS5CFT4.SUSY.SurfaceNormal.dimension,Real.sqrt_sq_eq_abs]
#print axioms actual_cov_second
#print axioms actual_component
#print axioms integer_invariance
#print axioms physical_weight
#print axioms strong_selected_match
end AdS5CFT4.SUSY.SurfaceWeak
