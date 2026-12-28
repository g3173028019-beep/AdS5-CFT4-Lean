import AdS5CFT4.Gauge.RindlerBulkChord
/-! Branch-correct small radial root for the actual AdS invariant.
Using separate principal logs of Z−1 and Z+1 avoids a false principal
square root of their product across the full thermal strip. For
Euclidean separated points the root is exactly e^{−geodesic distance}. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Real Complex Set
def productRoot(z:ℂ):ℂ:=Complex.exp ((Complex.log (z-1)+Complex.log (z+1))/2)
def smallRoot(z:ℂ):ℂ:=z-productRoot z
theorem product_root_square {z:ℂ}(A:z-1≠0)(B:z+1≠0):productRoot z^2=z^2-1:=by
  unfold productRoot
  rw [pow_two,←Complex.exp_add,show (Complex.log (z-1)+Complex.log (z+1))/2+
      (Complex.log (z-1)+Complex.log (z+1))/2=Complex.log (z-1)+Complex.log (z+1) by ring,
      Complex.exp_add,Complex.exp_log A,Complex.exp_log B]
  ring
theorem small_root_quadratic {z:ℂ}(A:z-1≠0)(B:z+1≠0):
    smallRoot z^2-2*z*smallRoot z+1=0:=by
  unfold smallRoot
  linear_combination product_root_square A B
theorem small_root_den_ne {z:ℂ}(A:z-1≠0)(B:z+1≠0):1-smallRoot z^2≠0:=by
  intro H
  have Q:=small_root_quadratic A B
  have R:(smallRoot z-1)*(smallRoot z+1)=0:=by linear_combination -H
  rcases mul_eq_zero.mp R with C|C
  · have D:=sub_eq_zero.mp C
    rw [D] at Q
    apply A
    linear_combination -Q/2
  · have D:smallRoot z= -1:=eq_neg_of_add_eq_zero_left C
    rw [D] at Q
    apply B
    linear_combination Q/2
theorem real_root {χ:ℝ}(hp:0<χ):smallRoot (Real.cosh χ:ℂ)=(Real.exp (-χ):ℂ):=by
  have A:0<Real.cosh χ-1:=sub_pos.mpr (Real.one_lt_cosh.mpr hp.ne')
  have B:0<Real.cosh χ+1:=by positivity
  let q:=Real.exp ((Real.log (Real.cosh χ-1)+Real.log (Real.cosh χ+1))/2)
  have Q:productRoot (Real.cosh χ:ℂ)=(q:ℂ):=by
    unfold q productRoot
    rw [show (Real.cosh χ:ℂ)-1=((Real.cosh χ-1:ℝ):ℂ) by push_cast;ring,
      show (Real.cosh χ:ℂ)+1=((Real.cosh χ+1:ℝ):ℂ) by push_cast;ring,
      ←Complex.ofReal_log A.le,←Complex.ofReal_log B.le]
    push_cast
    rfl
  have H:=product_root_square (z:=(Real.cosh χ:ℂ))
    (by exact_mod_cast A.ne') (by exact_mod_cast B.ne')
  rw [Q] at H
  have E:q^2=(Real.cosh χ)^2-1:=by exact_mod_cast H
  have qp:0<q:=Real.exp_pos _
  have sp:0<Real.sinh χ:=Real.sinh_pos_iff.mpr hp
  have D:q=Real.sinh χ:=by
    apply sq_eq_sq₀ qp.le sp.le |>.mp
    linarith [Real.cosh_sq_sub_sinh_sq χ]
  unfold smallRoot
  rw [Q,D,←Complex.ofReal_sub,Real.cosh_sub_sinh]
theorem root_holomorphic {L r R h:ℝ}(lp:0<L)(rp:L<r)(Rp:L<R)(H:1≤h){z:ℂ}(Z:z∈strip):
    DifferentiableAt ℂ (fun w=>smallRoot (bulkZ L r R h w)) z:=by
  have A:=bulk_slit lp rp Rp H Z
  have B:DifferentiableAt ℂ (bulkZ L r R h) z:=by
    unfold bulkZ
    exact (differentiableAt_const _).sub (Complex.differentiableAt_cosh.const_mul _)
  have C:DifferentiableAt ℂ (fun w=>Complex.log (bulkZ L r R h w-1)) z:=by
    change DifferentiableAt ℂ (Complex.log ∘ fun w=>bulkZ L r R h w-1) z
    exact (Complex.differentiableAt_log A.1).comp z (B.sub_const (1:ℂ))
  have D:DifferentiableAt ℂ (fun w=>Complex.log (bulkZ L r R h w+1)) z:=by
    change DifferentiableAt ℂ (Complex.log ∘ fun w=>bulkZ L r R h w+1) z
    exact (Complex.differentiableAt_log A.2).comp z (B.add_const (1:ℂ))
  unfold smallRoot productRoot
  exact B.sub (((C.add D).div_const _).cexp)
#print axioms small_root_den_ne
#print axioms real_root
#print axioms root_holomorphic
end AdS5CFT4.Gauge.Rindler
