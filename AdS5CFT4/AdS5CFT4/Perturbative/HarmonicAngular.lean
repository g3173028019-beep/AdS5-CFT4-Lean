import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic
/-! # Reconstructed angular integrals of the one-loop oscillator cut.
The phase-space angular weight is 2 cot θ (the physical massless MHV cut
normalization). Compute the actual regularized one-site counterterm and
integrable off-diagonal sector, not assign their harmonic coefficients. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut
open Real MeasureTheory Set Finset
open scoped Interval BigOperators
set_option backward.isDefEq.respectTransparency false
def B (p q:ℕ):ℝ:=∫ x in (0:ℝ)..1,x^p*(1-x)^q
theorem B_head (p:ℕ):B p 0=1/((p:ℝ)+1):=by simp [B,integral_pow]
theorem B_step (p q:ℕ):B p (q+1)=B p q-B (p+1) q:=by
  unfold B
  have E (a b:ℕ):Continuous (fun x:ℝ=>x^a*(1-x)^b):=by fun_prop
  rw [←intervalIntegral.integral_sub ((E p q).intervalIntegrable 0 1) ((E (p+1) q).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr;intro x _
  dsimp only;rw [pow_succ,pow_succ x];ring
theorem beta_factorial (p q:ℕ):B p q=(p.factorial:ℝ)*q.factorial/(p+q+1).factorial:=by
  induction q generalizing p with
  | zero=>rw [B_head,Nat.add_zero,Nat.factorial_succ];push_cast;field_simp;norm_num
  | succ q H=>
    rw [B_step,H,H];rw [Nat.factorial_succ q,Nat.factorial_succ p,show p+1+q+1=p+q+2 by omega,
      show p+(q+1)+1=p+q+2 by omega,Nat.factorial_succ (p+q+1)]
    push_cast;field_simp;ring
def moved (p q:ℕ):ℝ:=∫θ in (0:ℝ)..π/2,2*Real.sin θ^(2*p+1)*Real.cos θ^(2*q+1)
theorem angular_beta (p q:ℕ):moved p q=B p q:=by
  let f:=fun x:ℝ=>Real.sin x^2
  let df:=fun x:ℝ=>2*Real.sin x*Real.cos x
  let g:=fun x:ℝ=>x^p*(1-x)^q
  have D (x:ℝ):HasDerivAt f (df x) x:=by
    convert (Real.hasDerivAt_sin x).pow 2 using 1 <;>simp [f,df] <;>ring
  have C:Continuous df:=by unfold df;fun_prop
  have G:Continuous g:=by unfold g;fun_prop
  have A:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2) (f:=f) (f':=df) (g:=g) (fun x _=>D x) C.continuousOn G
  have H (x:ℝ):2*sin x^(2*p+1)*cos x^(2*q+1)=(g∘f) x*df x:=by
    rw [pow_succ (sin x),pow_succ (cos x),pow_mul,pow_mul]
    simp only [g,f,df,Function.comp_apply,←Real.cos_sq'];ring
  unfold moved
  calc _=∫x in (0:ℝ)..π/2,(g∘f) x*df x:=intervalIntegral.integral_congr (fun x _=>H x)
       _=_:=by simpa [f,B,g] using A
def harmonic (n:ℕ):ℝ:=∑k∈range n,1/((k:ℝ)+1)
def diagonal (n:ℕ):ℝ:=∫θ in (0:ℝ)..π/2,∑k∈range n,2*sin θ*cos θ^(2*k+1)
theorem diagonal_eval (n:ℕ):diagonal n=harmonic n:=by
  unfold diagonal harmonic
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl;intro k _
    calc _=moved 0 k:=by simp [moved]
         _=B 0 k:=angular_beta 0 k
         _=_:=by rw [beta_factorial];simp only [Nat.factorial_zero,Nat.cast_one,one_mul,zero_add,Nat.factorial_succ];push_cast;field_simp
  · intro k _;exact (show Continuous (fun θ:ℝ=>2*sin θ*cos θ^(2*k+1)) by fun_prop).intervalIntegrable _ _
theorem moved_coefficient (p q:ℕ):moved p q=(p.factorial:ℝ)*q.factorial/(p+q+1).factorial:=by
  rw [angular_beta,beta_factorial]
theorem geom (x:ℝ) (n:ℕ):(1-x)*∑k∈range n,x^k=1-x^n:=by
  induction n with
  | zero=>simp
  | succ n I=>rw [sum_range_succ,mul_add,I,pow_succ];ring
theorem diagonal_physical (n:ℕ) {θ:ℝ} (S:sin θ≠0):
    (∑k∈range n,2*sin θ*cos θ^(2*k+1))=2*(cos θ/sin θ)*(1-cos θ^(2*n)):=by
  have A:sin θ^2=1-cos θ^2:=by nlinarith [Real.sin_sq_add_cos_sq θ]
  have H:=geom (cos θ^2) n
  rw [←A] at H
  simp_rw [pow_succ,pow_mul,show ∀k:ℕ,2*sin θ*((cos θ^2)^k*cos θ)=
    (2*sin θ*cos θ)*(cos θ^2)^k by intro k;ring]
  rw [←Finset.mul_sum]
  calc _=2*(cos θ/sin θ)*(sin θ^2*∑k∈range n,(cos θ^2)^k):=by field_simp [S] <;>ring
       _=_:=by rw [H]
end AdS5CFT4.Perturbative.HarmonicCut
#print axioms AdS5CFT4.Perturbative.HarmonicCut.moved_coefficient
#print axioms AdS5CFT4.Perturbative.HarmonicCut.diagonal_physical
