import AdS5CFT4.SUSY.SixImpuritySimpleRoot
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Slope
/-! A real, locally unique, differentiable eigenvalue branch
of the exact TWO-LOOP TRUNCATED finite-color pencil, at every
simple physical one-loop root. Existence uses the genuine real
implicit function theorem; derivative is independently obtained
from the exact polynomial divided difference. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Filter
open scoped Topology

lemma p0_hasDeriv (n x:ℝ):HasDerivAt (p0 n) (prime0 n x) x:=by
  unfold p0 prime0
  have H:=((((hasDerivAt_id x).pow 3).sub (((hasDerivAt_id x).pow 2).const_mul 8)).add
    ((hasDerivAt_id x).const_mul (20-10/n^2))).sub_const (15-10/n^2)
  convert H using 1
  · funext y;simp <;> ring
  · simp <;> ring

def F (n:ℝ)(p:ℝ×ℝ):ℝ:=char n p.1 p.2
lemma smooth_F {n:ℝ}(hn:n≠0):ContDiff ℝ 1 (F n):=by
  have E:F n=fun p:ℝ×ℝ=>p0 n p.2+p.1*p1 n p.2+p.1^2*p2 n p.2+p.1^3*p3 n:=by
    funext p;exact exact_characteristic hn _ _
  rw [E]
  unfold p0 p1 p2 p3
  fun_prop

lemma scale_invertible {a:ℝ}(ha:a≠0):(a • ContinuousLinearMap.id ℝ ℝ).IsInvertible:=by
  let L:=a • ContinuousLinearMap.id ℝ ℝ
  have I:Function.Injective L:=by
    intro x y E
    apply mul_left_cancel₀ ha
    exact E
  have S:Function.Surjective L:=by
    intro y
    refine ⟨y/a,?_⟩
    change a*(y/a)=y
    field_simp [ha]
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr I)
    (LinearMap.range_eq_top.mpr S),rfl⟩

theorem root_exists {n x:ℝ}(hn:n≠0)(E:p0 n x=0)(D:prime0 n x≠0):
    ∃f:ℝ→ℝ,f 0=x∧Tendsto f (𝓝 0) (𝓝 x)∧
      (∀ᶠ t in 𝓝 0,char n t (f t)=0) :=by
  have C:ContDiffAt ℝ 1 (F n) (0,x):=(smooth_F hn).contDiffAt
  let d:=fderiv ℝ (F n) (0,x)
  have A:HasFDerivAt (F n) d (0,x):=(C.differentiableAt one_ne_zero).hasFDerivAt
  have S:=C.hasStrictFDerivAt A one_ne_zero
  let e:=ContinuousLinearMap.inr ℝ ℝ ℝ
  have B:HasFDerivAt (fun q=>F n (e q)) (d.comp e) x:=A.comp x e.hasFDerivAt
  have G:(fun q=>F n (e q))=p0 n:=by
    funext q
    change char n 0 q=p0 n q
    simp [exact_characteristic hn]
  rw [G] at B
  have H:HasFDerivAt (p0 n) (prime0 n x • ContinuousLinearMap.id ℝ ℝ) x:=by
    convert (p0_hasDeriv n x).hasFDerivAt using 1
    ext y
    simp [mul_comm]
  have Q:d.comp e=prime0 n x • ContinuousLinearMap.id ℝ ℝ:=B.unique H
  have inv:(d.comp e).IsInvertible:=by rw [Q];exact scale_invertible D
  let f:=S.implicitFunctionOfProdDomain inv
  have R:=S.eventually_apply_implicitFunctionOfProdDomain inv
  have V:F n (0,x)=0:=by simp [F,exact_characteristic hn,E]
  have f0:f 0=x:=(S.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv).self_of_nhds.mp rfl
  exact ⟨f,f0,S.tendsto_implicitFunctionOfProdDomain inv,by simpa [f,F,exact_characteristic hn,E] using R⟩

lemma root_derivative {n x:ℝ}(hn:n≠0)(E:p0 n x=0)(D:prime0 n x≠0)
    (f:ℝ→ℝ)(f0:f 0=x)(C:Tendsto f (𝓝 0) (𝓝 x))
    (R:∀ᶠ t in 𝓝 0,char n t (f t)=0):
    HasDerivAt f (-p1 n x/prime0 n x) 0:=by
  have Q:Tendsto (fun t=>slope0 n x (f t)) (𝓝 0) (𝓝 (prime0 n x)):=by
    have T:Continuous (slope0 n x):=by unfold slope0;fun_prop
    rw [p0_prime_eq]
    exact T.continuousAt.tendsto.comp C
  have N:Tendsto (fun t=> -(p1 n (f t)+t*p2 n (f t)+t^2*p3 n)) (𝓝 0) (𝓝 (-p1 n x)):=by
    have P:Continuous (p1 n):=by unfold p1;fun_prop
    have V:Continuous (p2 n):=by unfold p2;fun_prop
    have T:=((P.continuousAt.tendsto.comp C).add
      (tendsto_id.mul (V.continuousAt.tendsto.comp C))).add
      ((tendsto_id.pow 2).mul (tendsto_const_nhds (x:=p3 n)))
    simpa using T.neg
  have L:∀ᶠ t in 𝓝 0,slope0 n x (f t)≠0:=Q.eventually_ne D
  have W:Tendsto (fun t=> -(p1 n (f t)+t*p2 n (f t)+t^2*p3 n)/slope0 n x (f t))
      (𝓝 0) (𝓝 (-p1 n x/prime0 n x)):=N.div Q D
  rw [hasDerivAt_iff_tendsto_slope]
  apply (W.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [R.filter_mono nhdsWithin_le_nhds,L.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht htD ht0
  have T:=p0_diff n x (f t)
  rw [E,sub_zero] at T
  rw [exact_characteristic hn,T] at ht
  have H:t≠0:=ht0
  rw [slope_fun_def_field,f0]
  simp only [sub_zero]
  field_simp [H,htD]
  linear_combination -ht

theorem selected_real_branch {n x:ℝ}(h:4≤n)(E:p0 n x=0):
    ∃f:ℝ→ℝ,f 0=x∧HasDerivAt f (-p1 n x/prime0 n x) 0∧
      (∀ᶠ t in 𝓝 0,char n t (f t)=0):=by
  have D:prime0 n x≠0:=(simple_positive_root h E).2
  obtain ⟨f,f0,C,R⟩:=root_exists (by linarith) E D
  exact ⟨f,f0,root_derivative (by linarith) E D f f0 C R,R⟩
#print axioms root_exists
#print axioms root_derivative
#print axioms selected_real_branch
end AdS5CFT4.SUSY.SixImpurity
