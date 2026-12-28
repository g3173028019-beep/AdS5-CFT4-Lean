import AdS5CFT4.SUSY.SchurSugawara
/-! Identify the independently computed mode normalization with the
literal prior 2d symplectic Wick current, then use actual 4d adjoint rank.
The special rank-two agreement is a statement of central charges and
current weight, not a proof of Sugawara stress equality in cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
open AdS5CFT4.Gauge.Anomaly
def gen:I→G:=![G.E,G.F,G.H]
theorem form_actual(a b:I):levelPair (gen a) (gen b)= -B a b/2:=by
 fin_cases a <;>fin_cases b <;>norm_num [gen,levelPair,B]
theorem fstr_actual(a b:I)(q:Fin 2→ℝ):
 comm (gen a) (gen b) q=∑c:I,fstr a b c*bil (m (gen c)) q:=by
 fin_cases a <;>fin_cases b <;>norm_num [gen,comm,fstr,Fin.sum_univ_three]
theorem actual_first_mode {D:ℕ}(a b:I)(q:Fin D→Fin 2→ℝ):
 singleWick (gen a) (gen b) q=∑c:I,fstr a b c*curr (gen c) q:=by
 rw [(affine_su2 (gen a) (gen b) q).1]
 simp_rw [fstr_actual,curr,mul_sum];rw [Finset.sum_comm]
theorem actual_central_mode {N:ℕ}(H:0<N)(a b:I):
 doubleWick (D:=adjointDim N) (gen a) (gen b)=levelN N*B a b:=by
 rw [double_color,actual_double,form_actual]
 have D:(adjointDim N:ℝ)+1=(N:ℝ)^2:=by exact_mod_cast actual_adjoint_rank N H
 unfold levelN;linear_combination -(B a b/2)*D
theorem true_sug_colour {N:ℕ}(H:2≤N):
 sugCentral (levelN N)=3*((N:ℝ)^2-1)/((N:ℝ)^2-5):=by
 have K:=noncritical H
 rw [physical_sug _ K]
 have Q:(N:ℝ)^2-5≠0:=by intro E;apply K;unfold levelN;linarith
 apply (div_eq_div_iff K Q).2
 unfold levelN;ring
theorem rank_two_only {N:ℕ}(H:2≤N):
 sugCentral (levelN N)=virasoroCentral (adjointDim N) ↔ N=2:=by
 have Q:=finite_colour N (by omega)
 rw [Q.1,unique_match H]
#print axioms actual_first_mode
#print axioms actual_central_mode
#print axioms rank_two_only
end AdS5CFT4.SUSY.Schur
