import AdS5CFT4.SUSY.SchurBRSTGhostPairs
/-! The single-contraction cubic-ghost residue after actual odd sorting.
The three-ghost exterior coefficient is killed by cyclic Jacobi.
Here c denotes the undifferentiated BRST ghost, independently of the
small-algebra ∂c used in the protected supercurrent module. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset
def c0 {D:ℕ}(a:Fin D):GAlg D:=ExteriorAlgebra.ι ℝ (0,Pi.single a 1)
lemma c0_anticomm {D:ℕ}(a b:Fin D):c0 a*c0 b= -(c0 b*c0 a):=by
 unfold c0;exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
def triple {D:ℕ}(i j k:Fin D):GAlg D:=c0 i*c0 j*c0 k
lemma triple_cyclic {D:ℕ}(i j k:Fin D):triple i j k=triple j k i:=by
 unfold triple
 calc _=-(c0 j*c0 i)*c0 k:=by rw [c0_anticomm i j]
      _= -(c0 j*(c0 i*c0 k)):=by noncomm_ring
      _=_:=by rw [c0_anticomm i k];noncomm_ring
lemma sum_cyclic {D:ℕ}{M:Type*}[AddCommMonoid M](g:Fin D→Fin D→Fin D→M):
 (∑i,∑j,∑k,g j k i)=(∑i,∑j,∑k,g i j k):=by
 rw [sum_comm];apply sum_congr rfl;intro j _
 rw [sum_comm]
def jj {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(i j k l:Fin D):ℝ:=
 ∑a,F i j a*F a k l
def cubicSimple {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):GAlg D:=
 ∑i,∑j,∑k,jj F i j k l • (triple i j k*b l)
lemma cycle1 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):
 (∑i,∑j,∑k,jj F j k i l • (triple i j k*b l))=cubicSimple F l:=by
 calc _=(∑i,∑j,∑k,jj F j k i l • (triple j k i*b l)):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro k _
        rw [triple_cyclic i j k]
      _=_:=sum_cyclic (fun i j k=>jj F i j k l • (triple i j k*b l))
lemma cycle2 {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D):
 (∑i,∑j,∑k,jj F k i j l • (triple i j k*b l))=cubicSimple F l:=by
 calc _=(∑i,∑j,∑k,jj F k i j l • (triple k i j*b l)):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro j _
        apply sum_congr rfl;intro k _
        rw [triple_cyclic k i j]
      _=_:=by
        unfold cubicSimple
        exact (sum_cyclic (fun i j k=>jj F k i j l • (triple k i j*b l))).symm
theorem cubic_simple_zero {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(l:Fin D)
 (J:∀i j k,jj F i j k l+jj F j k i l+jj F k i j l=0):
 cubicSimple F l=0:=by
  have H:(∑i,∑j,∑k,((jj F i j k l+jj F j k i l+jj F k i j l) • (triple i j k*b l)))=0:=by simp [J]
  simp_rw [add_smul,Finset.sum_add_distrib] at H
  rw [cycle1,cycle2] at H
  change cubicSimple F l+cubicSimple F l+cubicSimple F l=0 at H
  have Q:(3:ℝ) • cubicSimple F l=0:=by
    calc _=cubicSimple F l+cubicSimple F l+cubicSimple F l:=by module
         _=0:=H
  exact (smul_eq_zero.mp Q).resolve_left (by norm_num)
theorem actual_su2_jacobi(i j k l:I):
 jj fstr i j k l+jj fstr j k i l+jj fstr k i j l=0:=by
 fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>norm_num [jj,fstr,Fin.sum_univ_three]
theorem su2_cubic_simple(l:I):cubicSimple fstr l=0:=cubic_simple_zero fstr l (fun i j k=>actual_su2_jacobi i j k l)
/-- The four single-pair Wick signs include moving the remaining b
past the two ghosts in the first two terms (two swaps, +). -/
def singleSign(p q:ℕ):ℝ:=(-1:ℝ)^(q-p-1)
theorem actual_single_signs:
 singleSign 0 5=1 ∧ singleSign 1 5= -1 ∧
 singleSign 2 3=1 ∧ singleSign 2 4= -1:=by norm_num [singleSign]
/-- The matter–matter simple current term is opposite to the sum of
the two current/cubic-ghost cross contractions; retain their actual
current-valued exterior coefficient, without treating ghosts as scalars. -/
def matterSimple {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(J:Fin D→GAlg D):GAlg D:=
 ∑a,∑b,∑c,F a b c • (c0 a*c0 b*J c)
def matterCross {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(J:Fin D→GAlg D):GAlg D:=
 ∑a,∑b,∑c,(-F a b c/2) • (c0 a*c0 b*J c)
theorem actual_cross_cancel {D:ℕ}(F:Fin D→Fin D→Fin D→ℝ)(J:Fin D→GAlg D):
 matterSimple F J+matterCross F J+matterCross F J=0:=by
  unfold matterSimple matterCross
  simp_rw [←Finset.sum_add_distrib]
  apply sum_eq_zero;intro a _
  apply sum_eq_zero;intro b _
  apply sum_eq_zero;intro c _
  module
#print axioms triple_cyclic
#print axioms cubic_simple_zero
#print axioms su2_cubic_simple
#print axioms actual_cross_cancel
end AdS5CFT4.SUSY.Schur
