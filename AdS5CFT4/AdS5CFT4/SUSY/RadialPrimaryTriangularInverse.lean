import AdS5CFT4.SUSY.RadialSpectralLaplaceInverse
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Normalized descendant coefficients of a fixed conformal
block depend on its primary dimension/spin and external
dimensions, not on the microscopic realization. Given these
universal coefficients as INPUT, primary spectral weights
are uniquely recovered recursively from energy+spin weights.
This does not split multiplicities at identical primary key. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialPrimary
open Set Finset Filter RadialSpectralInverse
open scoped Classical

abbrev PrimaryKey:=ℝ×ℕ
abbrev DescCoefficients:=PrimaryKey→ℕ→ℕ→ℝ

def headUnit(D:DescCoefficients):Prop:=∀p j,D p 0 j=if p.2=j then 1 else 0

/-- The known reference-radius factor is independent of a
primary's unknown aggregate OPE weight. -/
def descFactor(R:ℝ)(D:DescCoefficients)(e:ℝ)(j n:ℕ)(p:PrimaryKey):ℝ:=
  if p.1+(n:ℝ)=e then R^n*D p n j else 0

def descRow(R:ℝ)(D:DescCoefficients)(P:PrimaryKey→ℝ)(e:ℝ)(j n:ℕ):ℝ:=
  ∑'p,P p*descFactor R D e j n p

def spinTotal(R:ℝ)(D:DescCoefficients)(P:PrimaryKey→ℝ)(e:ℝ)(j:ℕ):ℝ:=
  ∑'n:ℕ,descRow R D P e j n

theorem actual_primary_head(R:ℝ)(D:DescCoefficients)(H:headUnit D)(P:PrimaryKey→ℝ)
    (e:ℝ)(j:ℕ):descRow R D P e j 0=P (e,j):=by
  unfold descRow
  unfold headUnit at H
  rw [tsum_eq_single (e,j)]
  · simp [descFactor,H]
  · intro p N
    have M:p.1≠e∨p.2≠j:=by
      by_contra! Z
      exact N (Prod.ext Z.1 Z.2)
    rcases M with M|M <;>simp [descFactor,H,M]

/-- If two candidate primary measures first differ at energy
a, there cannot be a difference from any strictly positive
descendant level evaluated at that same shifted energy. -/
lemma lower_rows_agree(R:ℝ)(D:DescCoefficients)(P Q:PrimaryKey→ℝ)
    (a:ℝ)(L:∀e<a,∀j,P (e,j)=Q (e,j))(j n:ℕ):
    descRow R D P a j (n+1)=descRow R D Q a j (n+1):=by
  unfold descRow
  apply tsum_congr
  intro p
  by_cases H:p.1+((n+1:ℕ):ℝ)=a
  · have A:p.1<a:=by
      have W:0<((n+1:ℕ):ℝ):=by positivity
      linarith
    have E:=L p.1 A p.2
    change P p=Q p at E
    rw [E]
  · unfold descFactor
    rw [if_neg H,mul_zero,mul_zero]

theorem actual_triangular_inverse(R:ℝ)(D:DescCoefficients)(H:headUnit D)(P Q:PrimaryKey→ℝ)
    (finite:∀b:ℝ,{e:ℝ|e≤b ∧ ∃j,P (e,j)≠Q (e,j)}.Finite)
    (PS:∀e j,Summable (fun n:ℕ=>descRow R D P e j n))
    (QS:∀e j,Summable (fun n:ℕ=>descRow R D Q e j n))
    (E:∀e j,spinTotal R D P e j=spinTotal R D Q e j):P=Q:=by
  by_contra N
  let difference(e:ℝ):ℝ:=if ∃j,P (e,j)≠Q (e,j) then 1 else 0
  have HN:∃e,difference e≠0:=by
    by_contra! Z
    apply N
    funext p
    by_contra U
    have V:=Z p.1
    simpa [difference,show ∃j,P (p.1,j)≠Q (p.1,j) from ⟨p.2,U⟩] using V
  have FF(b:ℝ):{e:ℝ|e≤b ∧ difference e≠0}.Finite:=by
    apply (finite b).subset
    intro e he
    refine ⟨he.1,?_⟩
    simpa [difference] using he.2
  obtain ⟨a,A,L⟩:=least_support difference FF HN
  have J:∃j,P (a,j)≠Q (a,j):=by simpa [difference] using A
  obtain ⟨j,JN⟩:=J
  have K:∀e<a,∀k,P (e,k)=Q (e,k):=by
    intro e he k
    by_contra Z
    have T:=L e he
    simp [difference,show ∃j,P (e,j)≠Q (e,j) from ⟨k,Z⟩] at T
  have S:=E a j
  unfold spinTotal at S
  rw [(PS a j).tsum_eq_zero_add,(QS a j).tsum_eq_zero_add,
    actual_primary_head R D H P,actual_primary_head R D H Q] at S
  have T:(∑'n:ℕ,descRow R D P a j (n+1))=∑'n:ℕ,descRow R D Q a j (n+1):=
    tsum_congr (lower_rows_agree R D P Q a K j)
  rw [T] at S
  exact JN (add_right_cancel S)

#print axioms actual_primary_head
#print axioms actual_triangular_inverse
end AdS5CFT4.SUSY.RadialPrimary
