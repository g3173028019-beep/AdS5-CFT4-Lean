import AdS5CFT4.SUSY.SU2TraceSpectrumSource
import AdS5CFT4.Perturbative.HolomorphicTracelessProjection

/-! Match the original two-flavor matrix derivative vertex
to the independently measured positive holomorphic F-term
Bargmann Hamiltonian at the literal coordinates, including
the derivative-index transpose and the physical minus sign.
No claim of orthogonality merely from real eigenvalues. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2TraceSpectrum
open AdS5CFT4.Perturbative Finset Matrix MvPolynomial
open scoped BigOperators

def boolPair : HolomorphicFterm.Pair Bool:=⟨(false,true),by decide⟩

lemma boolPair_unique (p:HolomorphicFterm.Pair Bool):p=boolPair:=by
  rcases p with ⟨⟨a,b⟩,H⟩
  change a<b at H
  cases a <;> cases b
  · exact False.elim ((by decide : ¬false<false) H)
  · rfl
  · exact False.elim ((by decide : ¬true<false) H)
  · exact False.elim ((by decide : ¬true<true) H)

lemma low_bool {ι:Type*}[Fintype ι][DecidableEq ι](p:Pol ι ℂ)(i j:ι):
    HolomorphicFterm.low (boolPair,i,j) p= -derivativeComm p j i:=by
  unfold HolomorphicFterm.low derivativeComm part boolPair
  rw [←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  simp only [neg_sub]

theorem actual_bool_H {ι:Type*}[Fintype ι][DecidableEq ι](p:Pol ι ℂ):
    HolomorphicFterm.H p=oneLoop p:=by
  unfold HolomorphicFterm.H
  rw [Fintype.sum_prod_type,Finset.sum_eq_single boolPair]
  · simp only [HolomorphicFterm.actual_gen,Fintype.sum_prod_type,low_bool,
      oneLoop,Matrix.trace,Matrix.diag,Matrix.mul_apply,←Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    change comm (letter false) (letter true) i j * (-derivativeComm p j i)=_
    ring
  · intro a _ H
    exact (H (boolPair_unique a)).elim
  · simp

theorem actual_bool_projection {ι:Type*}[Fintype ι][DecidableEq ι][Nonempty ι](p:Pol ι ℂ):
    oneLoop (HolomorphicTraceless.P p)=HolomorphicTraceless.P (oneLoop p):=by
  rw [←actual_bool_H,←actual_bool_H]
  have L(e:HolomorphicFterm.Gen Bool ι)(p:Pol ι ℂ):
      HolomorphicFterm.low e (HolomorphicTraceless.P p)=HolomorphicTraceless.P (HolomorphicFterm.low e p):=by
    let a:=HolomorphicFterm.low e (HolomorphicTraceless.P p)-HolomorphicTraceless.P (HolomorphicFterm.low e p)
    have I(r:Pol ι ℂ):
        AdS5CFT4.Protected.Gaussian.inner r (HolomorphicFterm.low e (HolomorphicTraceless.P p))=
        AdS5CFT4.Protected.Gaussian.inner r (HolomorphicTraceless.P (HolomorphicFterm.low e p)):=by
      rw [←HolomorphicFterm.actual_adjoint_pair,←HolomorphicTraceless.self_adjoint,map_mul,
        HolomorphicTraceless.proj_gen,HolomorphicFterm.actual_adjoint_pair,
        HolomorphicTraceless.self_adjoint]
    have Z:AdS5CFT4.Protected.Gaussian.inner a a=0:=by
      change AdS5CFT4.Protected.Gaussian.inner a
        (HolomorphicFterm.low e (HolomorphicTraceless.P p)-HolomorphicTraceless.P (HolomorphicFterm.low e p))=0
      rw [BargmannTransport.inner_sub_right,I,sub_self]
    exact sub_eq_zero.mp ((AdS5CFT4.Protected.Gaussian.inner_self_zero_iff a).mp Z)
  simp only [HolomorphicFterm.H,map_sum,map_mul,HolomorphicTraceless.proj_gen,L]

#print axioms actual_bool_H
#print axioms actual_bool_projection
end AdS5CFT4.SUSY.SU2TraceSpectrum
