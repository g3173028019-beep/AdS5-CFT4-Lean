import AdS5CFT4.SUSY.RadialPrimaryTriangularInverse
/-! A stronger descendant triangular inverse for the actual integer
level filtration. A lower bound on primary energies alone suffices;
one need not order the spectrum or assume locally finite energy
support. Induction uses successive real energy strips of unit width
and the genuinely summed descendant rows, applying the head-unit
normalization at each selected dimension and spin. -/
noncomputable section
namespace AdS5CFT4.SUSY.CollinearVisible
open Real Set Filter RadialPrimary
open scoped Topology Classical

theorem actual_primary_inverse_bounded_below(R:ℝ)(D:DescCoefficients)(H:headUnit D)(P Q:PrimaryKey→ℝ)
    (PL:∀e≤0,∀j,P (e,j)=0)(QL:∀e≤0,∀j,Q (e,j)=0)
    (PS:∀e j,Summable (fun n:ℕ=>descRow R D P e j n))
    (QS:∀e j,Summable (fun n:ℕ=>descRow R D Q e j n))
    (E:∀e j,spinTotal R D P e j=spinTotal R D Q e j):P=Q:=by
  have I(n:ℕ):∀e<(n:ℝ),∀j,P (e,j)=Q (e,j):=by
    induction n with
    | zero=>
      intro e he j
      simp only [Nat.cast_zero] at he
      rw [PL e he.le,QL e he.le]
    | succ n ih=>
      intro e he j
      have J(k:ℕ):descRow R D P e j (k+1)=descRow R D Q e j (k+1):=by
        unfold descRow
        apply tsum_congr
        intro p
        by_cases B:p.1+((k+1:ℕ):ℝ)=e
        · have K:p.1<(n:ℝ):=by
            push_cast at B he
            linarith [Nat.cast_nonneg (α:=ℝ) k]
          have F:=ih p.1 K p.2
          change P p=Q p at F
          rw [F]
        · unfold descFactor
          rw [if_neg B,mul_zero,mul_zero]
      have F:=E e j
      unfold spinTotal at F
      rw [(PS e j).tsum_eq_zero_add,(QS e j).tsum_eq_zero_add,
        actual_primary_head R D H P,actual_primary_head R D H Q,tsum_congr J] at F
      exact add_right_cancel F
  funext p
  obtain ⟨n,N⟩:=exists_nat_gt p.1
  exact I n p.1 N p.2

#print axioms actual_primary_inverse_bounded_below
end AdS5CFT4.SUSY.CollinearVisible
