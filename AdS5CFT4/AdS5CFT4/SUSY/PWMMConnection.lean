import AdS5CFT4.SUSY.PWMMCoframe
import AdS5CFT4.Gauge.Connection
/-! Actual Hermitian-convention connection A=A_t dt + X_i θ^i
on the round cylinder. The curvature uses finite colour commutators,
the non-coordinate derivative from the genuine right-invariant
coframe, and ordinary time derivatives, not an independent 1d ansatz. -/
noncomputable section
open Quaternion Matrix BigOperators
open scoped Quaternion RealInnerProductSpace
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame AdS5CFT4.Gauge
abbrev CMat(N:ℕ):=Matrix (Fin N) (Fin N) ℂ
abbrev XYZ(N:ℕ):=Fin 3→CMat N
def form {N:ℕ}(R:ℝ)(X:XYZ N)(q v:H):CMat N:=
 ∑k:Fin 3,(θ R k q v:ℂ) • X k
lemma actual_form_invariance {N:ℕ}(R:ℝ)(X:XYZ N)(q v p:H)(hp:‖p‖=1):
 form R X (q*p) (v*p)=form R X q v:=by
 simp [form,actual_right_invariance R _ _ _ _ hp]
theorem form_component {N:ℕ}(R:ℝ)(hr:R≠0)(X:XYZ N)(i:Fin 3){q:H}(hq:‖q‖=1):
 form R X q (E R i q)=X i:=by
 rw [form,Finset.sum_eq_single i]
 · simp [dual R hr i i hq]
 · intro b _ h
   simp [dual R hr b i hq,h]
 · simp
def entryLin {N:ℕ}(R:ℝ)(X:XYZ N)(v:H)(a b:Fin N):H→ₗ[ℝ]ℂ where
 toFun q:=form R X q v a b
 map_add' q p:=by
  simp only [form,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  have F:∀k:Fin 3,θ R k (q+p) v=θ R k q v+θ R k p v:=fun k=>(θLin R k v).map_add q p
  simp only [F,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
 map_smul' t q:=by
  have F:∀k:Fin 3,θ R k (t • q) v=t*θ R k q v:=fun k=>(θLin R k v).map_smul t q
  simp only [form,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,F,Complex.ofReal_mul,mul_assoc]
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul,Finset.mul_sum]
  rfl
lemma form_derivative {N:ℕ}(R:ℝ)(X:XYZ N)(q u v:H)(a b:Fin N):
 fderiv ℝ (fun p=>form R X p v a b) q u=form R X u v a b:=by
 exact congrArg (fun f:H→L[ℝ]ℂ=>f u) (entryLin R X v a b).toContinuousLinearMap.hasFDerivAt.fderiv
def actualSpatialF {N:ℕ}(R:ℝ)(X:XYZ N)(q:H)(i j:Fin 3):CMat N:=
 (Matrix.of fun a b=>fderiv ℝ (fun p=>form R X p (E R j q) a b) q (E R i q)-
   fderiv ℝ (fun p=>form R X p (E R i q) a b) q (E R j q))+
 (-Complex.I) • bracket (form R X q (E R i q)) (form R X q (E R j q))
def spatialF {N:ℕ}(R:ℝ)(X:XYZ N)(i j:Fin 3):CMat N:=
 (∑k:Fin 3,(((2/R)*eps i j k:ℝ):ℂ) • X k)+(-Complex.I) • bracket (X i) (X j)
theorem actual_spatial_curvature {N:ℕ}(R:ℝ)(hr:R≠0)(X:XYZ N){q:H}(hq:‖q‖=1)(i j:Fin 3):
 actualSpatialF R X q i j=spatialF R X i j:=by
 unfold actualSpatialF spatialF
 rw [form_component R hr X i hq,form_component R hr X j hq]
 congr 1
 ext a b
 simp only [Matrix.of_apply]
 rw [form_derivative R X q (E R i q) (E R j q) a b,form_derivative R X q (E R j q) (E R i q) a b]
 simp only [form,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,←Finset.sum_sub_distrib,←sub_mul,←Complex.ofReal_sub]
 apply Finset.sum_congr rfl
 intro k _
 have D:=actual_dθ R hr k i j hq
 rw [θ_qderiv,θ_qderiv,actual_exterior R hr k i j hq] at D
 rw [D]
def covV {N:ℕ}(A V P:CMat N):CMat N:=V+(-Complex.I) • bracket A P
/-- Time-spatial curvature coefficient; ∂i A_t=0 exactly,
and the time derivative of the evaluated form is the actual X velocity. -/
theorem actual_time_derivative {N:ℕ}(R:ℝ)(hr:R≠0)(X:ℝ→XYZ N)(t:ℝ)(V:XYZ N)
 (a b:Fin N)(i:Fin 3){q:H}(hq:‖q‖=1)
 (D:HasDerivAt (fun t=>X t i a b) (V i a b) t):
 HasDerivAt (fun t=>form R (X t) q (E R i q) a b) (V i a b) t:=by
 simpa only [form_component R hr _ i hq] using D
theorem actual_electric {N:ℕ}(R:ℝ)(hr:R≠0)(A:CMat N)(X:XYZ N)(i:Fin 3)
 {q:H}(hq:‖q‖=1)(V:CMat N):
 V+(-Complex.I) • bracket A (form R X q (E R i q))=covV A V (X i):=by
 rw [form_component R hr X i hq];rfl
lemma spatialF_self {N:ℕ}(R:ℝ)(X:XYZ N)(i:Fin 3):spatialF R X i i=0:=by
 fin_cases i <;>simp [spatialF,eps,Fin.sum_univ_three,bracket]
lemma spatialF_skew {N:ℕ}(R:ℝ)(X:XYZ N)(i j:Fin 3):
 spatialF R X i j= -spatialF R X j i:=by
 fin_cases i <;>fin_cases j <;>simp [spatialF,eps,Fin.sum_univ_three,bracket,smul_sub,sub_eq_add_neg] <;>module
#print axioms actual_form_invariance
#print axioms actual_spatial_curvature
#print axioms actual_time_derivative
#print axioms actual_electric
end AdS5CFT4.SUSY.PWMM
