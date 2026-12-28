import AdS5CFT4.Protected.StressScalarShape
/-! # Conservation of the separated spin-two three-point function
No appeal to the conformal block Casimir: the divergence is a sum of four
actual directional derivatives of the nonspherically symmetric tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.StressScalar
open Real
def part (u a b:E4) (i j:I):=
    diff u a b*D u a b j-5*(D u a b i*S u a b i)*D u a b j-
    (D u a b i)^2*S u a b j+
    MaxwellSource.eta i j*(D u a b i*diff u a b+S u a b i*size u a b)
lemma partial_div (coef:ℝ) {u a b:E4} (ha:u≠a) (hb:u≠b) (i j:I):
    deriv (fun t=>tensor coef (u+step i t) a b i j) 0=coef*W u a b*part u a b i j:=by
  have dt:=((Wd i ha hb).const_mul coef).mul (((Dd i i ha hb).mul (Dd i j ha hb)).sub
    (((sized i ha hb).const_mul (MaxwellSource.eta i j)).div_const 4))
  unfold tensor
  change deriv _ _=_
  rw [show deriv (fun t=>coef*W (u+step i t) a b*(D (u+step i t) a b i*D (u+step i t) a b j-MaxwellSource.eta i j*size (u+step i t) a b/4)) 0=_ from dt.deriv]
  simp only [Pi.sub_apply,Pi.mul_apply,step0,add_zero,MaxwellSource.eta,if_true,one_mul];unfold part MaxwellSource.eta;ring
theorem divergence_free (coef:ℝ) {u a b:E4} (ha:u≠a) (hb:u≠b) (j:I):
    (∑ i:I,deriv (fun t=>tensor coef (u+step i t) a b i j) 0)=0:=by
  simp_rw [partial_div coef ha hb,←Finset.mul_sum]
  have K (i:I): MaxwellSource.eta i j*(D u a b i*diff u a b+S u a b i*size u a b)=
      if i=j then D u a b i*diff u a b+S u a b i*size u a b else 0:=by by_cases e:i=j <;> simp [MaxwellSource.eta,e]
  simp only [part,K,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,
    dot_DS ha hb,norm_D ha hb,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring
end AdS5CFT4.Protected.Witten.StressScalar
#print axioms AdS5CFT4.Protected.Witten.StressScalar.divergence_free
