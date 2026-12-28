import AdS5CFT4.Perturbative.QSCPhysicalQTransport
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Complex.Basic

/-! Actual rank-one characteristic polynomial of the physical
leading Q_{a|i} finite-difference exponent matrix. In particular
its evaluation at the four S^5 exponents is valid even though
the unperturbed diagonal matrix is singular there. The special
value is derived from the true determinant lemma and continuity
across the finite excluded spectrum, not a guessed A_a A^a law. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators Set
set_option backward.isDefEq.respectTransparency false

def diagRank(m a b:Vec4)(z:ℂ):Mat4:=diagonal (fun i=>z-m i)+vecMulVec a b

def diagRankValue(m a b:Vec4)(z:ℂ):ℂ:=
  (∏ i:Fin 4, (z-m i))+∑ i:Fin 4,a i*b i*(∏ j∈Finset.univ.erase i, (z-m j))

theorem diagRank_regular(m a b:Vec4)(z:ℂ)(Z:∀i,z≠m i):
    det (diagRank m a b z)=diagRankValue m a b z:=by
  let d:Vec4:=fun i=>z-m i
  have D:∀i,d i≠0:=fun i=>sub_ne_zero.mpr (Z i)
  have A:diagonal d*ᵥ (fun i=>a i/d i)=a:=by
    funext i
    rw [mulVec_diagonal]
    field_simp [D i]
  have E:diagRank m a b z=diagonal d*U (fun i=>a i/d i) b:=by
    unfold diagRank U
    rw [mul_add,mul_one,mul_vecMulVec,A]
  rw [E,det_mul,det_diagonal,U_det,dotProduct,mul_add,mul_one,Finset.mul_sum]
  unfold diagRankValue
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (∏ j:Fin 4,d j)*(b i*(a i/d i))=a i*b i*(∏ j∈Finset.univ.erase i,d j)
  rw [←Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)]
  field_simp [D i]

theorem diagRank_continuous(m a b:Vec4):Continuous (fun z=>det (diagRank m a b z)):=by
  apply Continuous.matrix_det
  unfold diagRank
  apply Continuous.add _ continuous_const
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases H:i=j
  · subst j
    simp only [diagonal_apply_eq]
    fun_prop
  · simp only [diagonal_apply_ne _ H]
    exact continuous_const

theorem diagRankValue_continuous(m a b:Vec4):Continuous (diagRankValue m a b):=by
  unfold diagRankValue
  fun_prop

theorem diagRank_det(m a b:Vec4)(z:ℂ):det (diagRank m a b z)=diagRankValue m a b z:=by
  let D:Set ℂ:=⋂ i:Fin 4,{m i}ᶜ
  have dense:Dense D:=dense_iInter_of_isOpen (fun i=>isOpen_compl_singleton) (fun i=>dense_compl_singleton (m i))
  have H:EqOn (fun v=>det (diagRank m a b v)) (diagRankValue m a b) D:=by
    intro x X
    apply diagRank_regular
    intro i
    have E:=mem_iInter.mp X i
    simpa using E
  apply H.closure (diagRank_continuous m a b) (diagRankValue_continuous m a b)
  rw [dense.closure_eq]
  exact mem_univ z

theorem diagRank_at_exponent(m a b:Vec4)(i:Fin 4):
    det (diagRank m a b (m i))=a i*b i*(∏j∈Finset.univ.erase i, (m i-m j)):=by
  rw [diagRank_det]
  unfold diagRankValue
  have P:(∏ j:Fin 4, (m i-m j))=0:=Finset.prod_eq_zero (f:=fun j:Fin 4=>m i-m j) (Finset.mem_univ i) (sub_self _)
  rw [P,zero_add]
  apply Finset.sum_eq_single i
  · intro j _ J
    rw [Finset.prod_eq_zero (f:=fun j:Fin 4=>m i-m j) (Finset.mem_erase.mpr ⟨Ne.symm J,Finset.mem_univ i⟩) (sub_self _),mul_zero]
  · simp

def exponentMatrix(m A R:Vec4):Mat4:=diagonal m+vecMulVec (fun i=>I*A i) R

theorem char_at_actual_exponent(m A R:Vec4)(i:Fin 4):
    (exponentMatrix m A R).charpoly.eval (m i)=
      (-I*A i)*R i*(∏j∈Finset.univ.erase i, (m i-m j)):=by
  rw [eval_charpoly]
  have E:Matrix.scalar (Fin 4) (m i)-exponentMatrix m A R=diagRank m (fun j=> -I*A j) R (m i):=by
    ext j k
    by_cases H:j=k
    · subst k
      simp [exponentMatrix,diagRank,Matrix.scalar,vecMulVec]
      ring
    · simp [exponentMatrix,diagRank,Matrix.scalar,vecMulVec,diagonal_apply_ne _ H]
  rw [E,diagRank_at_exponent]

theorem real_source_residue(m h A R:Vec4)(C:Mat4)(D:det C≠0)(M:Function.Injective m)
    (E:exponentMatrix m A R*C=C*diagonal h)(i:Fin 4):
    A i*R i=I*(∏j:Fin 4, (m i-h j))/(∏j∈Finset.univ.erase i, (m i-m j)):=by
  have J:=charpoly_eq_of_mul_eq_mul D E
  have B:=char_at_actual_exponent m A R i
  rw [J,charpoly_diagonal] at B
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at B
  have N:(∏j∈Finset.univ.erase i, (m i-m j))≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro j J
    exact sub_ne_zero.mpr (fun E=>(Finset.mem_erase.mp J).1 (M E).symm)
  apply (eq_div_iff N).2
  calc
    A i*R i*(∏j∈Finset.univ.erase i,(m i-m j))=
      I*((-I*A i)*R i*(∏j∈Finset.univ.erase i,(m i-m j))):=by
        ring_nf
        simp [I_sq]
    _=_:=by rw [←B]

#print axioms diagRank_det
#print axioms real_source_residue
end AdS5CFT4.Perturbative.QSC.MixedQ
