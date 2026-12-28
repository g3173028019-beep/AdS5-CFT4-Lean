import AdS5CFT4.Localization.ResolventFiniteLoop
import AdS5CFT4.Localization.JointHermiteOneMoment
/-! # Exact Wigner-scaled complex loop equation
For the empirical normalized Stieltjes transform of the actual
eigenvalues x_i/√N, the finite-rank identity is z E[m_N]−1=E[m_N²].
This is before any covariance estimate or large-rank limit. -/
open Complex Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.Resolvent

theorem read_mul_const{N:ℕ}(f:cartan N→ℂ)(c:ℂ):
    read (fun x↦c*f x)=c*read f:=by
  unfold read
  simp_rw [show ∀x:cartan N,(weylWeight x:ℂ)*(c*f x)=c*((weylWeight x:ℂ)*f x) by intro;ring,
    integral_const_mul]
  ring

theorem read_add{N:ℕ}(f g:cartan N→ℂ)
    (F:Integrable (fun x↦(weylWeight x:ℂ)*f x) (gaussianCartan N))
    (G:Integrable (fun x↦(weylWeight x:ℂ)*g x) (gaussianCartan N)):
    read (fun x↦f x+g x)=read f+read g:=by
  unfold read
  simp_rw [mul_add]
  rw [integral_add F G,add_div]

theorem read_real{N:ℕ}(f:cartan N→ℝ):read (fun x↦(f x:ℂ))=
    (((∫x:cartan N,f x ∂weylMeasure N)/partition N:ℝ):ℂ):=by
  unfold read
  simp_rw [←Complex.ofReal_mul]
  rw [integral_complex_ofReal,integral_weylMeasure,Complex.ofReal_div]

def scaledTrace{N:ℕ}(z:ℂ)(x:cartan N):ℂ:=
  ∑i:Fin N,R z ((Real.sqrt N)⁻¹*x i)
def empirical{N:ℕ}(z:ℂ)(x:cartan N):ℂ:=scaledTrace z x/(N:ℂ)

theorem scaled_R_relation{N:ℕ}{z:ℂ}(H:0<N)(Z:z.im≠0)(x:ℝ):
    R z ((Real.sqrt N)⁻¹*x)=(Real.sqrt N:ℂ)*R ((Real.sqrt N:ℂ)*z) x:=by
  let s:ℝ:=Real.sqrt N
  have S:0<s:=by dsimp [s];positivity
  have A:(s:ℂ)≠0:=by exact_mod_cast S.ne'
  have B:((s:ℂ)*z).im≠0:=by simp [Complex.mul_im,S.ne',Z]
  unfold R
  change (z-((s⁻¹*x:ℝ):ℂ))⁻¹=(s:ℂ)*((s:ℂ)*z-(x:ℂ))⁻¹
  push_cast
  have C:z-(s:ℂ)⁻¹*x≠0:=by simpa using denom_ne Z (s⁻¹*x)
  field_simp [A,C,denom_ne B x] <;> ring

theorem empirical_relation{N:ℕ}{z:ℂ}(H:0<N)(Z:z.im≠0)(x:cartan N):
    empirical z x=(Real.sqrt N:ℂ)⁻¹*traceR ((Real.sqrt N:ℂ)*z) x:=by
  have S:0<Real.sqrt (N:ℝ):=by positivity
  have A:(Real.sqrt N:ℂ)≠0:=by exact_mod_cast S.ne'
  have B:(N:ℂ)≠0:=by exact_mod_cast H.ne'
  unfold empirical scaledTrace traceR
  simp_rw [scaled_R_relation H Z,←mul_sum]
  have E:(Real.sqrt N:ℂ)^2=(N:ℂ):=by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  rw [←E]
  field_simp [A] <;> ring

theorem scaled_finite_loop{N:ℕ}{z:ℂ}(H:0<N)(Z:z.im≠0):
    z*read (empirical (N:=N) z)-1=read (fun x:cartan N↦(empirical z x)^2):=by
  have S:0<Real.sqrt (N:ℝ):=by positivity
  have A:(Real.sqrt N:ℂ)≠0:=by exact_mod_cast S.ne'
  have B:((Real.sqrt N:ℂ)*z).im≠0:=by simp [Complex.mul_im,S.ne',Z]
  have E:(Real.sqrt N:ℂ)^2=(N:ℂ):=by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have Q:(empirical (N:=N) z)=(fun x↦(Real.sqrt N:ℂ)⁻¹*traceR ((Real.sqrt N:ℂ)*z) x):=
    funext (empirical_relation H Z)
  rw [Q]
  simp_rw [mul_pow,read_mul_const]
  have F:=finite_loop N B
  rw [←F,←E]
  field_simp [A] <;> ring

#print axioms empirical_relation
#print axioms scaled_finite_loop
end AdS5CFT4.Localization.Resolvent
