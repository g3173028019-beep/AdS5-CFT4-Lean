import AdS5CFT4.Perturbative.MirrorPoleLocalPart
/-! Exact vanishing of the sum of all finite simple-pole coefficients
for a rational function falling at least quadratically: compare the
denominator-minus-one coefficient of the true polynomial identity.
This is algebraic and needs no contour at infinity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Polynomial Finset Complex
set_option backward.isDefEq.respectTransparency false

theorem atom_high_coeff(s:Finset ℂ)(n:ℂ→ℕ){p:ℂ}(P:p∈s)(j:Fin (n p))(c:ℂ):
    (C c*lin p^j.val*poleDen (s.erase p) n).coeff ((poleDen s n).natDegree-1)=
      if n p-j.val=1 then c else 0:=by
  let m:=lin p^j.val*poleDen (s.erase p) n
  have M:m.Monic:=((lin_monic p).pow _).mul (poleDen_monic _ _)
  have D:m.natDegree=j.val+∑q∈s.erase p,n q:=by
    unfold m
    rw [natDegree_mul ((lin_monic p).pow _).ne_zero (poleDen_monic _ _).ne_zero,
      (lin_monic p).natDegree_pow,poleDen_degree]
    simp [lin]
  have S:(poleDen s n).natDegree=n p+∑q∈s.erase p,n q:=by
    rw [poleDen_degree,Finset.add_sum_erase s n P]
  rw [mul_assoc]
  change (C c*m).coeff _=_
  rw [coeff_C_mul]
  by_cases H:n p-j.val=1
  · rw [if_pos H,show (poleDen s n).natDegree-1=m.natDegree by rw [D,S];omega,
      M.coeff_natDegree,mul_one]
  · rw [if_neg H,coeff_eq_zero_of_natDegree_lt (show m.natDegree<(poleDen s n).natDegree-1 by rw [D,S];omega),mul_zero]

theorem all_first_coeff_zero(s:Finset ℂ)(n:ℂ→ℕ)(f:Polynomial ℂ)
    (c:(p:ℂ)→Fin (n p)→ℂ)
    (F:f=∑p∈s,∑j:Fin (n p),C (c p j)*lin p^j.val*poleDen (s.erase p) n)
    (D:f.natDegree<(poleDen s n).natDegree-1):
    ∑p∈s,firstCoefficient n c p=0:=by
  have E:=congrArg (fun a:Polynomial ℂ=>a.coeff ((poleDen s n).natDegree-1)) F
  change f.coeff ((poleDen s n).natDegree-1)=_ at E
  rw [coeff_eq_zero_of_natDegree_lt D] at E
  simp only [finsetSum_coeff] at E
  calc
    _=∑p∈s,∑j:Fin (n p),(C (c p j)*lin p^j.val*poleDen (s.erase p) n).coeff
      ((poleDen s n).natDegree-1):=by
        apply sum_congr rfl
        intro p P
        apply sum_congr rfl
        intro j _
        rw [atom_high_coeff s n P]
    _=0:=E.symm

theorem first_period_sum (s:Finset ℂ)(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ)(p:ℂ):
    (∑j:Fin (n p),period p.im (n p-j.val-1) (c p j))=
      firstCoefficient n c p*((if 0<p.im then Real.pi else -Real.pi:ℝ):ℂ)*I:=by
  unfold firstCoefficient
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  unfold period
  have E:n p-j.val-1=0 ↔ n p-j.val=1:=by have :=j.isLt;omega
  by_cases H:n p-j.val=1
  · rw [if_pos (E.mpr H),if_pos H]
  · have V:n p-j.val-1≠0:=fun A=>H (E.mp A)
    rw [if_neg V,if_neg H,zero_mul,zero_mul]

theorem signed_period_upper (s:Finset ℂ)(n:ℂ→ℕ)(c:(p:ℂ)→Fin (n p)→ℂ)
    (A:∑p∈s,firstCoefficient n c p=0):
    (∑p∈s,∑j:Fin (n p),period p.im (n p-j.val-1) (c p j))=
      2*(Real.pi:ℂ)*I*∑p∈s.filter (fun p=>0<p.im),firstCoefficient n c p:=by
  have F(p:ℂ):firstCoefficient n c p*((if 0<p.im then Real.pi else -Real.pi:ℝ):ℂ)*I=
      (if 0<p.im then 2*(Real.pi:ℂ)*I*firstCoefficient n c p else 0)-
        (Real.pi:ℂ)*I*firstCoefficient n c p:=by
    split_ifs <;>push_cast <;>ring
  simp_rw [first_period_sum s n c,F]
  rw [sum_sub_distrib,←mul_sum,A,mul_zero,sub_zero,←sum_filter,mul_sum]
end AdS5CFT4.Perturbative.MirrorPolePeriod
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.all_first_coeff_zero
#print axioms AdS5CFT4.Perturbative.MirrorPolePeriod.signed_period_upper
