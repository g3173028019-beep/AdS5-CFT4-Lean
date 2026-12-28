import AdS5CFT4.SUSY.SU2HolomorphicPauliContraction

noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open AdS5CFT4.Perturbative MvPolynomial Finset Matrix
open scoped BigOperators
variable {F:Type*}[Fintype F][LinearOrder F]
theorem actual_single_pair_H(a b:F)(p:V F):
    (∑i:Fin 2,∑j:Fin 2,creationColor a b i j*derivativeColor a b i j p)=2*pairForm a b p:=by
  let x:ColorPair→V F:=fun r=>X (a,r.1)*X (b,r.2)
  let y:ColorPair→V F:=fun s=>pderiv (b,s.2) (pderiv (a,s.1) p)
  have J:=finite_pair_contract (I:=MatrixPair) x y creatorTensor removerTensor
  have L(i j:Fin 2): (∑r:ColorPair,x r*C (creatorTensor r (i,j)))=creationColor a b i j:=by
    unfold x creatorTensor creationColor
    rw [Fintype.sum_prod_type]
  have R(i j:Fin 2): (∑s:ColorPair,C (removerTensor s (i,j))*y s)=derivativeColor a b i j p:=by
    unfold y removerTensor derivativeColor
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type] at J
  simp_rw [L,R] at J
  simp_rw [actual_color_contract] at J
  simp_rw [tensor_pair_sum] at J
  rw [J,Fintype.sum_prod_type]
  calc
    _=∑r:Fin 3,∑s:Fin 3,(2*(X (a,r)*X (b,s)*pderiv (a,r) (pderiv (b,s) p))-
      2*(X (a,r)*X (b,s)*pderiv (b,r) (pderiv (a,s) p))):=by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      change 2*(X (a,r)*X (b,s))*((pderiv (b,s)) ((pderiv (a,r)) p)-
        (pderiv (b,r)) ((pderiv (a,s)) p))=_
      rw [pderiv_comm (b,s) (a,r)]
      ring
    _=_:=by
      unfold pairForm normalTwo
      simp only [Finset.sum_sub_distrib,mul_sub,Finset.mul_sum]

theorem actual_unordered_color_H(p:V F):
    pauliRead (HolomorphicFterm.H (pauliEmbed p))=
      2*∑e:HolomorphicFterm.Pair F,pairForm e.val.1 e.val.2 p:=by
  unfold HolomorphicFterm.H
  simp only [map_sum,map_mul,Fintype.sum_prod_type]
  apply Eq.trans (b:=∑e:HolomorphicFterm.Pair F,2*pairForm e.val.1 e.val.2 p)
  · apply sum_congr rfl
    intro e _
    rcases e with ⟨⟨a,b⟩,H⟩
    simp_rw [read_original_gen a b H,read_original_low a b H]
    exact actual_single_pair_H a b p
  · rw [Finset.mul_sum]

#print axioms actual_color_contract
#print axioms actual_single_pair_H
#print axioms actual_unordered_color_H
end AdS5CFT4.SUSY.SU2Holomorphic
