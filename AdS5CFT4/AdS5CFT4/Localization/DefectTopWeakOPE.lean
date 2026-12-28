import AdS5CFT4.Localization.DefectTopWeakCheb
import AdS5CFT4.Localization.DefectTopBasis
/-! Actual weak moving-operator limit, including every fixed charge.
Chebyshev-II products are finite multiplicity-one sums from the
three-term recurrence; actual angular orthogonality projects them
to the protected three-point selection rule. -/
open Real Polynomial Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

theorem weak_product_aux(p:ℕ):∀q:ℕ,p≤q→
    weakPoly p*weakPoly q=∑k∈range (p+1),weakPoly (p+q-2*k):=by
  induction p using Nat.twoStepInduction with
  | zero =>
    intro q _;simp
  | one =>
    intro q Q
    rw [weakPoly_one,weakPoly_step q Q]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.mul_zero,Nat.sub_zero,Nat.mul_one]
    rw [show 1+q=q+1 by omega,show q+1-2=q-1 by omega]
  | more p A B =>
    intro q Q
    rw [weakPoly_rec,sub_mul,mul_assoc,B q (by omega),A q (by omega),mul_sum]
    have E:(∑k∈range (p+1+1),X*weakPoly (p+1+q-2*k))=
      ∑k∈range (p+2),(weakPoly (p+2+q-2*k)+weakPoly (p+q-2*k)):=by
      apply sum_congr rfl
      intro k K
      have H:k<p+2:=mem_range.mp K
      rw [weakPoly_step _ (by omega)]
      rw [show p+1+q-2*k+1=p+2+q-2*k by omega,show p+1+q-2*k-1=p+q-2*k by omega]
    rw [E,sum_add_distrib]
    have J:(∑k∈range (p+2),weakPoly (p+q-2*k))=
        (∑k∈range (p+1),weakPoly (p+q-2*k))+weakPoly (p+q-2*(p+1)):=by rw [sum_range_succ]
    have S:(∑k∈range (p+2+1),weakPoly (p+2+q-2*k))=
        (∑k∈range (p+2),weakPoly (p+2+q-2*k))+weakPoly (p+2+q-2*(p+2)):=sum_range_succ _ _
    rw [J,show p+q-2*(p+1)=p+2+q-2*(p+2) by omega,S]
    ring

theorem weak_product(p q:ℕ):weakPoly p*weakPoly q=
    ∑k∈range (min p q+1),weakPoly (p+q-2*k):=by
  rcases le_total p q with H|H
  · rw [min_eq_left H];exact weak_product_aux p q H
  · rw [min_eq_right H,mul_comm,add_comm p q];exact weak_product_aux q p H

theorem weak_spec:BasisSpec semicircleE weakPoly:=by
  constructor
  · intro n;exact (weakPoly_coeffs n).1
  · intro n;exact (weakPoly_coeffs n).2
  · intro m n H
    rw [weak_orthogonal,if_neg H]

theorem weak_primary(n:ℕ):primary semicircleE n=weakPoly n:=
  primary_basis semicircleE (fun _ P↦semicircle_positive P) weakPoly weak_spec n

theorem weak_norm(n:ℕ):norm semicircleE n=1:=by
  unfold norm
  rw [weak_primary,pow_two,weak_orthogonal,if_pos rfl]

def selection(p q r:ℕ):ℝ:=by
  classical
  exact if ∃k:ℕ,k ≤ min p q ∧ r=p+q-2*k then 1 else 0

theorem weak_three_exact(p q r:ℕ):three semicircleE p q r=selection p q r:=by
  unfold three
  rw [weak_primary,weak_primary,weak_primary,weak_norm,weak_norm,weak_norm,weak_product,sum_mul,map_sum]
  simp only [one_mul,sqrt_one,div_one,weak_orthogonal]
  unfold selection
  split_ifs with H
  · obtain ⟨k,K,E⟩:=H
    rw [sum_eq_single k]
    · rw [if_pos E.symm]
    · intro j J N
      have Q : j ≤ min p q:=Nat.lt_succ_iff.mp (mem_range.mp J)
      rw [if_neg (by omega)]
    · intro J
      exact False.elim (J (mem_range.mpr (by omega)))
  · apply sum_eq_zero
    intro k K
    rw [if_neg (fun E↦H ⟨k,Nat.lt_succ_iff.mp (mem_range.mp K),E.symm⟩)]

theorem actual_weak_three(p q r:ℕ):
    Tendsto (fun L:ℝ↦three (E L 2) p q r) (𝓝[>] 0) (𝓝 (selection p q r)):=by
  rw [←weak_three_exact]
  exact three_limit (fun L↦E L 2) semicircleE (fun _ P↦semicircle_positive P) weak_functional p q r

theorem actual_weak_norm(n:ℕ):
    Tendsto (fun L:ℝ↦norm (E L 2) n) (𝓝[>] 0) (𝓝 1):=by
  rw [←weak_norm n]
  exact norm_limit (fun L↦E L 2) semicircleE (fun _ P↦semicircle_positive P) weak_functional n

#print axioms weak_three_exact
#print axioms actual_weak_three
end AdS5CFT4.Localization.DefectTopFunctional
