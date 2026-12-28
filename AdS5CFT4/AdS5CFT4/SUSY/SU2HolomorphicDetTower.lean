import AdS5CFT4.SUSY.SU2HolomorphicFlavorAlgebra

/-! A genuine nonprotected three-flavor highest-weight
tower: the determinant of the three Pauli color vectors
has one unit of each holomorphic flavor charge, and its
arbitrary positive powers carry the corresponding
determinant representation. The actual flavor generators
act by matrix differentiation, not characters alone. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Finset Matrix
open scoped BigOperators
abbrev Three:=V (Fin 3)

def determinantState:Three:=
  X ((0:Fin 3),(0:Fin 3))*X (1,1)*X (2,2)+
  X (0,1)*X (1,2)*X (2,0)+X (0,2)*X (1,0)*X (2,1)-
  X (0,2)*X (1,1)*X (2,0)-X (0,1)*X (1,0)*X (2,2)-X (0,0)*X (1,2)*X (2,1)

lemma determinant_nonzero:determinantState≠0:=by
  intro H
  have A:=congrArg (MvPolynomial.eval (R:=ℂ) (fun t:Fin 3×Fin 3=>if t.1=t.2 then 1 else 0)) H
  norm_num [determinantState] at A

theorem actual_det_flavor(a b:Fin 3):
    flavorE a b determinantState=if a=b then determinantState else 0:=by
  fin_cases a <;>fin_cases b <;>
    simp [flavorE,determinantState,Fin.sum_univ_three,MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X,Pi.single_apply] <;>ring

lemma flavorE_mul {F:Type*}[Fintype F][DecidableEq F](a b:F)(p q:V F):
    flavorE a b (p*q)=flavorE a b p*q+p*flavorE a b q:=by
  have E (i:Fin 3):X (a,i)*(pderiv (b,i) p*q+p*pderiv (b,i) q)=
      (X (a,i)*pderiv (b,i) p)*q+p*(X (a,i)*pderiv (b,i) q):=by ring
  simp only [flavorE,pderiv_mul,E,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]

lemma flavorE_pow {F:Type*}[Fintype F][DecidableEq F](a b:F)(p:V F)(m:ℕ):
    flavorE a b (p^m)=(m:V F)*p^(m-1)*flavorE a b p:=by
  unfold flavorE
  simp only [MvPolynomial.pderiv_pow,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem actual_det_tower_flavor(a b:Fin 3)(m:ℕ):
    flavorE a b (determinantState^m)=if a=b then (m:Three)*determinantState^m else 0:=by
  rw [flavorE_pow,actual_det_flavor]
  by_cases H:a=b
  · rw [if_pos H,if_pos H]
    cases m with
    | zero=>simp
    | succ m=>simp [pow_succ,mul_assoc]
  · simp [H]

lemma det_tower_occupation(m:ℕ):occupation (determinantState^m)=3*(m:Three)*determinantState^m:=by
  unfold occupation
  simp_rw [actual_det_tower_flavor]
  norm_num [Fin.sum_univ_three]
  ring

lemma flavorE_nat_scale {F:Type*}[Fintype F][DecidableEq F](a b:F)(n:ℕ)(p:V F):
    flavorE a b ((n:V F)*p)=(n:V F)*flavorE a b p:=by
  unfold flavorE
  simp only [MvPolynomial.pderiv_mul,Derivation.map_natCast,zero_mul,zero_add,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma det_tower_casimir(m:ℕ):
    flavorCasimir (determinantState^m)=3*(m:Three)^2*determinantState^m:=by
  unfold flavorCasimir
  simp_rw [actual_det_tower_flavor]
  have E(a b:Fin 3):flavorE a b (if b=a then (m:Three)*determinantState^m else 0)=
      if a=b then (m:Three)^2*determinantState^m else 0:=by
    by_cases H:a=b
    · subst b
      simp [flavorE_nat_scale,actual_det_tower_flavor,pow_two,mul_assoc]
    · simp [H,Ne.symm H,flavorE]
  simp_rw [E]
  simp [Fin.sum_univ_three]
  ring

theorem actual_det_tower_H(m:ℕ):
    orderedPairH (determinantState^m)=6*(m:Three)*((m:Three)+1)*determinantState^m:=by
  rw [actual_flavor_casimir,det_tower_occupation]
  have N:occupation (3*(m:Three)*determinantState^m)=
      3*(m:Three)*occupation (determinantState^m):=by
    unfold occupation
    rw [show 3*(m:Three)*determinantState^m=((3*m:ℕ):Three)*determinantState^m by push_cast;ring]
    simp_rw [flavorE_nat_scale]
    rw [←Finset.mul_sum]
    push_cast
    ring
  rw [N,det_tower_occupation,det_tower_casimir]
  norm_num
  ring

theorem actual_det_tower_nonzero(m:ℕ):determinantState^m≠0:=pow_ne_zero _ determinant_nonzero

#print axioms actual_det_tower_flavor
#print axioms actual_det_tower_H
end AdS5CFT4.SUSY.SU2Holomorphic
