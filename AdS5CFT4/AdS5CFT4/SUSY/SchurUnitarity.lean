import AdS5CFT4.SUSY.SchurSugawaraDictionary
/-! Protected weight-two Gram subtraction from actual affine mode
commutators, using T-current weight one. The 4d uplift positivity of
the stress-orthogonal Schur flavor singlet, in the absence of additional
higher-spin-current contributions, is an explicit physical hypothesis,
not a consequence of non-unitary 2d affine norm positivity. Compare
Beem et al., arXiv:1612.02363 §2, Table 3. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
/-- L₂ J^a_{−1}J^b_{−1}|0> = k B^{ab}|0>:
the first commutator gives J₁, the other term kills the vacuum.
The invariant contraction yields the mixed stress/quadratic norm. -/
def mixedVac(k:ℝ):ℝ:=∑a:I,∑b:I,Bi a b*(k*B a b)
theorem actual_mixed_vac(k:ℝ):mixedVac k=3*k:=by
 unfold mixedVac
 norm_num [Bi,B,Fin.sum_univ_three] <;>ring
def stressVac(k:ℝ):ℝ:=(6*k)/2
def orthogonalInner(k:ℝ):ℝ:=mixedVac k-stressVac k
def orthogonalNorm(k:ℝ):ℝ:=sugNorm k-2*mixedVac k+stressVac k
theorem actual_orthogonal(k:ℝ):
 orthogonalInner k=0 ∧ orthogonalNorm k=3*k*(2*k+3):=by
 unfold orthogonalInner orthogonalNorm stressVac
 rw [actual_mixed_vac,actual_quadratic_norm];constructor<;>ring
theorem physical_norm(c:ℝ):orthogonalNorm (-2*c)=6*c*(4*c-3):=by
 rw [(actual_orthogonal (-2*c)).2];ring
theorem normalized_coefficient {c:ℝ}(C:0<c):
 orthogonalNorm (-2*c)/(9*c^2)=8/3-2/c:=by
 rw [physical_norm];field_simp [C.ne'];ring
theorem positivity_bound {c:ℝ}(C:0<c):
 0≤orthogonalNorm (-2*c) ↔ 3/4≤c:=by
 rw [physical_norm]
 constructor
 · intro H
   have Q:0≤4*c-3:=nonneg_of_mul_nonneg_right H (by positivity)
   linarith
 · intro H;exact mul_nonneg (by positivity) (by linarith)
theorem null_threshold {c:ℝ}(C:0<c):orthogonalNorm (-2*c)=0 ↔ c=3/4:=by
 rw [physical_norm,mul_eq_zero]
 have Q:6*c≠0:=by positivity
 simp only [Q,false_or]
 constructor <;>intro H <;>linarith
theorem finite_rank_null {N:ℕ}(H:2≤N):
 orthogonalNorm (levelN N)=0 ↔ N=2:=by
 have C:0<((N:ℝ)^2-1)/4:=by
   have Q:(2:ℝ)≤N:=by exact_mod_cast H
   nlinarith
 have E:levelN N= -2*(((N:ℝ)^2-1)/4):=by unfold levelN;ring
 rw [E,null_threshold C]
 constructor
 · intro V
   by_contra n
   have Q:3≤N:=by omega
   have W:(3:ℝ)≤N:=by exact_mod_cast Q
   nlinarith
 · intro n;subst N;norm_num
#print axioms actual_orthogonal
#print axioms normalized_coefficient
#print axioms positivity_bound
#print axioms finite_rank_null
end AdS5CFT4.SUSY.Schur
