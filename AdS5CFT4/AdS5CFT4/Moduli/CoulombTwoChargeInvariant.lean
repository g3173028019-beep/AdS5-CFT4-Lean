import AdS5CFT4.Moduli.CoulombTwoChargeMatrix
/-! Exact area invariant of the two physical six-vectors. Its
vanishing is precisely linear dependence, including a vanishing
electric or magnetic vector, not a coincidence of coordinate phases. -/
noncomputable section
namespace AdS5CFT4.Moduli.TwoCharge
open StaticForce Finset
open scoped BigOperators

theorem area_squared(d e:RealSix):D d e=
    (∑ i:Fin 6,∑ j:Fin 6,(d i*e j-e i*d j)^2)/2:=by
  unfold D dot massSq
  simp only [sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul]
  ring_nf
  have E:(∑ i:Fin 6,∑ j:Fin 6,d i*e j*e i*d j*2)=2*(∑ i:Fin 6,d i*e i)^2:=by
    rw [pow_two,mul_sum]
    simp only [sum_mul,mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  rw [E];ring

theorem D_nonneg(d e:RealSix):0≤D d e:=by
  rw [area_squared]
  exact div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>sq_nonneg _))) (by norm_num)

theorem D_zero_iff_minors(d e:RealSix):D d e=0↔∀i j,d i*e j=e i*d j:=by
  rw [area_squared]
  constructor
  · intro H
    have S:(∑ i:Fin 6,∑ j:Fin 6,(d i*e j-e i*d j)^2)=0:=by linarith
    have R:= (sum_eq_zero_iff_of_nonneg
      (fun i (_:i∈univ)=>sum_nonneg (fun j (_:j∈univ)=>sq_nonneg (d i*e j-e i*d j)))).mp S
    intro i j
    have K: (d i*e j-e i*d j)^2=0:=
      (sum_eq_zero_iff_of_nonneg (fun q (_:q∈univ)=>sq_nonneg (d i*e q-e i*d q))).mp
        (R i (mem_univ i)) j (mem_univ j)
    nlinarith
  · intro H
    simp_rw [H,sub_self,zero_pow (by norm_num:2≠0),sum_const_zero,zero_div]

theorem D_zero_linear_dependence(d e:RealSix):
    D d e=0 ↔ d=0 ∨ ∃ c:ℝ,e=fun i=>c*d i:=by
  rw [D_zero_iff_minors]
  constructor
  · intro H
    by_cases n:d=0
    · exact Or.inl n
    · right
      obtain ⟨i,hi⟩:∃i,d i≠0:=by
        by_contra! E
        exact n (funext E)
      refine ⟨e i/d i,funext fun j=>?_⟩
      field_simp [hi]
      nlinarith only [H i j]
  · rintro (rfl|⟨c,rfl⟩)
    · simp
    · intro i j;ring

#print axioms area_squared
#print axioms D_nonneg
#print axioms D_zero_linear_dependence
end AdS5CFT4.Moduli.TwoCharge
