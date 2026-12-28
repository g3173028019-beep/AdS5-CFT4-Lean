import AdS5CFT4.SUSY.RadialDuhamelSmearedPairs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
/-! Literal three-matrix cyclic trace absolute bound at any finite cutoff.
Two real Cauchy--Schwarz applications yield the product of actual
Hilbert--Schmidt norms of the three source matrices. This estimates
the signed/complex three-point Lehmann series without a positivity
assumption on the cyclic amplitude. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalTriple
open BigOperators Finset Real
variable {I:Type*}[DecidableEq I]

def cyclicReal(a b c:I→I→ℝ)(p:I×I×I):ℝ:=
  a p.1 p.2.1*b p.2.1 p.2.2*c p.2.2 p.1

def hsSq(s:Finset I)(a:I→I→ℝ):ℝ:=∑p∈s ×ˢ s,a p.1 p.2^2

def row(s:Finset I)(a:I→I→ℝ)(i:I):ℝ:=∑j∈s,a i j^2
def col(s:Finset I)(a:I→I→ℝ)(k:I):ℝ:=∑j∈s,a j k^2

lemma row_nonneg(s:Finset I)(a:I→I→ℝ)(i:I):0≤row s a i:=by unfold row;exact Finset.sum_nonneg fun _ _=>sq_nonneg _
lemma col_nonneg(s:Finset I)(a:I→I→ℝ)(k:I):0≤col s a k:=by unfold col;exact Finset.sum_nonneg fun _ _=>sq_nonneg _
lemma hs_nonneg(s:Finset I)(a:I→I→ℝ):0≤hsSq s a:=by unfold hsSq;exact Finset.sum_nonneg fun _ _=>sq_nonneg _

lemma row_sum(s:Finset I)(a:I→I→ℝ):∑i∈s,row s a i=hsSq s a:=by
  unfold row hsSq
  rw [Finset.sum_product]

lemma col_sum(s:Finset I)(a:I→I→ℝ):∑i∈s,col s a i=hsSq s a:=by
  unfold col hsSq
  rw [Finset.sum_product,Finset.sum_comm]

lemma actual_cycle_reorder(s:Finset I)(a b c:I→I→ℝ):
    ∑p∈s ×ˢ (s ×ˢ s),cyclicReal a b c p=
      ∑p∈s ×ˢ s,c p.2 p.1*(∑j∈s,a p.1 j*b j p.2):=by
  simp_rw [Finset.sum_product,cyclicReal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actual_cycle_HS_bound(s:Finset I)(a b c:I→I→ℝ)
    (ha:∀i j,0≤a i j)(hb:∀i j,0≤b i j)(hc:∀i j,0≤c i j):
    (∑p∈s ×ˢ (s ×ˢ s),cyclicReal a b c p)≤
      Real.sqrt (hsSq s a)*Real.sqrt (hsSq s b)*Real.sqrt (hsSq s c):=by
  rw [actual_cycle_reorder]
  let y:=fun p:I×I=>Real.sqrt (row s a p.1)*Real.sqrt (col s b p.2)
  have E:∑p∈s ×ˢ s,y p^2=hsSq s a*hsSq s b:=by
    unfold y
    simp_rw [mul_pow,Real.sq_sqrt (row_nonneg s a _),Real.sq_sqrt (col_nonneg s b _)]
    rw [Finset.sum_product]
    simp_rw [←Finset.mul_sum]
    rw [←Finset.sum_mul,row_sum,col_sum]
  have C:∑p∈s ×ˢ s,c p.2 p.1^2=hsSq s c:=by
    unfold hsSq
    rw [Finset.sum_product,Finset.sum_product,Finset.sum_comm]
  calc
    _≤∑p∈s ×ˢ s,c p.2 p.1*y p:=by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt s (fun j=>a p.1 j) (fun j=>b j p.2)) (hc _ _)
    _≤Real.sqrt (∑p∈s ×ˢ s,c p.2 p.1^2)*Real.sqrt (∑p∈s ×ˢ s,y p^2):=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _=_:=by rw [C,E,Real.sqrt_mul (hs_nonneg s a)];ring

#print axioms actual_cycle_HS_bound
end AdS5CFT4.SUSY.ThermalTriple
