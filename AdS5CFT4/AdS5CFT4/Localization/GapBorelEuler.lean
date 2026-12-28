import AdS5CFT4.Localization.GapBorelRecursion
import AdS5CFT4.Localization.GapBorelKernel
/-! # Exact radial Euler intertwining of the generated Borel basis
No rank or Jacobi formula enters. The true rational shell recursion
commutes with the dilation derivative in the explicit manner below.
Consequently the hyperbolic radial Casimir raises the Gaussian
moment basis by at most two steps.
-/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.GapBorel

theorem K_deriv(h n m:ℕ){t:ℝ}(T:0 < t):
    HasDerivAt (K h n m) (((n:ℝ)*K h n m t-(m+1:ℝ)*K h (n+1) (m+1) t)/t) t:=by
  induction h generalizing n m with
  | zero=>
    have P:0<1+t:=by positivity
    have A:HasDerivAt (fun x:ℝ↦1+x) 1 t:=by
      convert ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id' t)) using 1
      norm_num
    change HasDerivAt (fun x:ℝ↦x^n/(1+x)^(m+1)) _ t
    apply ((hasDerivAt_pow n t).fun_div (A.pow (m+1)) (pow_ne_zero _ P.ne')).congr_deriv
    simp only [K,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one,Pi.pow_apply]
    by_cases N:n=0
    · subst n
      simp
      field_simp [T.ne',P.ne'] <;>ring
    · have E:t^n=t^(n-1)*t:=by rw [←pow_succ];congr 1;omega
      simp only [pow_succ]
      rw [E]
      field_simp [T.ne',P.ne'] <;>ring
  | succ h ih=>
    let a:ℝ:=h+n+1/2
    let b:ℝ:=m+1
    apply (((ih n m).const_mul a).sub ((ih (n+1) (m+1)).const_mul b)).congr_deriv
    simp only [K]
    unfold a b
    push_cast
    ring

theorem D_E(h:ℕ){t:ℝ}(T:0 < t):
    HasDerivAt (D h) ((D (h+1) t-((h:ℝ)+1/2)*D h t)/t) t:=by
  unfold D
  apply ((K_deriv h 1 3 T).sub (K_deriv h 2 3 T)).congr_deriv
  simp only [K,Nat.cast_ofNat]
  ring

theorem D_euler(h:ℕ){t:ℝ}(T:0 < t):
    t*deriv (D h) t=D (h+1) t-((h:ℝ)+1/2)*D h t:=by
  rw [(D_E h T).deriv]
  field_simp [T.ne']

def Lh(h:ℕ)(t:ℝ):ℝ:=
    D (h+2) t-(2*(h:ℝ)+1)*D (h+1) t+((h:ℝ)^2-1/4)*D h t

theorem Lh_exact(h:ℕ){t:ℝ}(T:0 < t):
    t^2*deriv (deriv (D h)) t+2*t*deriv (D h) t=Lh h t:=by
  let a:ℝ:=(h:ℝ)+1/2
  have P:deriv (D h)=ᶠ[𝓝 t](fun x↦(D (h+1) x-a*D h x)/x):=by
    filter_upwards [lt_mem_nhds T] with x X
    exact (D_E h X).deriv
  have H:=(((D_E (h+1) T).sub ((D_E h T).const_mul a)).fun_div
    (hasDerivAt_id' t) T.ne')
  have Hd:=H.deriv
  simp only [Pi.sub_apply] at Hd
  rw [P.deriv_eq,Hd,(D_E h T).deriv]
  unfold Lh a
  push_cast
  field_simp [T.ne'] <;>ring
#print axioms D_euler
#print axioms Lh_exact
end AdS5CFT4.Localization.GapBorel
