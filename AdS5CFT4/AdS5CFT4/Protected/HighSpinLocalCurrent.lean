import AdS5CFT4.Protected.HighSpinLocalProducts
import AdS5CFT4.Protected.HighSpinCoefficients

/-! All-spin actual conserved free scalar currents in four dimensions,
written with independent null-polarization bookkeeping. The original
bilocal differential generating polynomial uses literal local
smooth fields and the all-spin coefficients c_{s,k}=(-1)^k choose(s,k)^2.
The exact Thomas divergence is proved on actual arbitrary free
massless scalar solutions, not just on shell plane waves. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset
open scoped BigOperators
def current(s:ℕ)(z:D→ℂ)(f g:F):F:=∑k∈range (s+1),coef s k • product z k (s-k) f g
def currentFirst(s:ℕ)(z:D→ℂ)(f g:F)(a:D):F:=∑k∈range (s+1),coef s k • pfirst z k (s-k) f g a
def currentSecond(s:ℕ)(z:D→ℂ)(f g:F)(a:D):F:=∑k∈range (s+1),coef s k • psecond z k (s-k) f g a
lemma current_polar_jet(s:ℕ)(z:D→ℂ)(f g:F)(a:D)(x:Point):
    HasDerivAt (fun t:ℝ=>evaluate x (current s (pstep z a t) f g)) (evaluate x (currentFirst s z f g a)) 0:=by
  unfold current currentFirst
  simp_rw [map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum (fun k hk=>(product_jet_deriv z k (s-k) f g a x).const_mul _)
lemma current_first_real_jet(s:ℕ)(z:D→ℂ)(f g:F)(a:D)(x:Point):
    HasDerivAt (fun t:ℝ=>evaluate x (currentFirst s (pstep z a t) f g a)) (evaluate x (currentSecond s z f g a)) 0:=by
  unfold currentFirst currentSecond
  simp_rw [map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum (fun k hk=>(first_jet_deriv z k (s-k) f g a x).const_mul _)
def thomasDivergence(s:ℕ)(z:D→ℂ)(f g:F):F:=
    (s:ℂ) • (∑a:D,d a (currentFirst s z f g a))-
       (1/2:ℂ) • along z (∑a:D,currentSecond s z f g a)
lemma thomas_sum(s:ℕ)(z:D→ℂ)(f g:F):
    thomasDivergence s z f g=∑k∈range (s+1),coef s k • thomasProduct z k (s-k) f g:=by
  unfold thomasDivergence currentFirst currentSecond
  simp_rw [map_sum,map_smul]
  rw [sum_comm (s:=univ) (t:=range (s+1)),sum_comm (s:=univ) (t:=range (s+1))]
  simp_rw [←smul_sum]
  rw [smul_sum,smul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro k hk
  have H:k+(s-k)=s:=Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
  unfold thomasProduct
  rw [H]
  simp only [map_sum]
  module
/-- Actual local on-shell conservation of the homogeneous generating
polynomial under the four-dimensional Thomas operator. The symmetric
traceless tensor is represented by its null-polarization restriction;
the trace-quotient invariance is checked separately. -/
theorem conserved_allspin(s:ℕ)(z:D→ℂ)(f g:F)(hf:wave f=0)(hg:wave g=0):
    thomasDivergence s z f g=0:=by
  rw [thomas_sum];simp_rw [thomas_product_actual z _ _ f g hf hg]
  exact cancellation s (fun k l=>cross z k l f g)
/-- Coordinate realization: each pfirst is the actual polarization
derivative and its actual spacetime derivative is `directional`.
The scalar evaluation of the checked local Thomas divergence vanishes. -/
theorem actual_local_Ward(s:ℕ)(z:D→ℂ)(f g:F)(hf:wave f=0)(hg:wave g=0)(x:Point):
    (s:ℂ)*(∑a:D,directional a (currentFirst s z f g a).val x)-
          (1/2:ℂ)*(∑a:D,z a*directional a (∑b:D,currentSecond s z f g b).val x)=0:=by
  have H:=congrArg (evaluate x) (conserved_allspin s z f g hf hg)
  unfold thomasDivergence at H
  rw [map_sub,map_smul,map_smul,along_apply] at H
  simp only [map_sum,map_smul,smul_eq_mul,eval_apply,actual_d,map_zero] at H
  have E(a:D):directional a (∑b:D,currentSecond s z f g b).val x=∑b:D,directional a (currentSecond s z f g b).val x:=by
    change evaluate x (d a (∑b:D,currentSecond s z f g b))=∑b:D,evaluate x (d a (currentSecond s z f g b))
    rw [map_sum,map_sum]
  simp_rw [E];exact H
#print axioms current_polar_jet
#print axioms conserved_allspin
#print axioms actual_local_Ward
end AdS5CFT4.Protected.HighSpin
