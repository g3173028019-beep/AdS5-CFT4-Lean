import AdS5CFT4.SUSY.SchurAdS3CurrentThree
/-! All distinct-point mixed source coefficients of the classical
boundary CS flatness recursion. At each order a source label is removed
and its complement response is evaluated at that point. This is a
finite recursion for *connected tree-level* Ward coefficients, not a
solution of the interacting continuous-source distributional PDE.
The source coordinate j=-A_bar and conjugate readout are as in the
actual two-point and two-source calculation. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Finset Real
def wardResponse {ι:Type*}[DecidableEq ι]{n:ℕ}(w:ι→ℂ)(T:ι→Col n)(S:Finset ι)(z:ℂ):Col n:=
 if h:S.card≤1 then ∑i∈S,firstSource (w i) z (T i)
 else ∑i∈S.attach,(-potential (w i.1) z) • cm
     (wardResponse w T (S.erase i.1) (w i.1)) (T i.1)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem i.property
def connected {ι:Type*}[DecidableEq ι]{n:ℕ}(k:ℂ)(w:ι→ℂ)(T:ι→Col n)(S:Finset ι)(H:Col n)(z:ℂ):ℂ:=
 (π:ℂ)^S.card*readNegativeSource k H (wardResponse w T S z)
lemma response_singleton {ι:Type*}[DecidableEq ι]{n:ℕ}(w:ι→ℂ)(T:ι→Col n)(i:ι)(z:ℂ):
 wardResponse w T {i} z=firstSource (w i) z (T i):=by
 rw [wardResponse];simp
theorem connected_two {ι:Type*}[DecidableEq ι]{n:ℕ}(k:ℂ)(w:ι→ℂ)(T:ι→Col n)(i:ι)(H:Col n)(z:ℂ):
 connected k w T {i} H z=k*affineMetric H (T i)*(z-w i)⁻¹^2:=by
 unfold connected readNegativeSource affineMetric
 rw [response_singleton];simp only [card_singleton,pow_one]
 unfold firstSource response;rw [pair_scale_r]
 field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring
lemma pair_sum {ι:Type*}{n:ℕ}(S:Finset ι)(H:Col n)(F:ι→Col n):
 pair H (∑i∈S,F i)=∑i∈S,pair H (F i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp [pair]
 | insert i S hi ih=>simp [hi,pair_r,ih]
lemma pair_bracket {n:ℕ}(H X T:Col n):pair H (cm X T)= -pair (cm H T) X:=by
 rw [comm_swap T X]
 have D:=metric_cyclic H T X
 unfold affineMetric at D
 simpa [pair] using D
theorem connected_ward {ι:Type*}[DecidableEq ι]{n:ℕ}(k:ℂ)(w:ι→ℂ)(T:ι→Col n)
    (S:Finset ι)(H:Col n)(z:ℂ)(h:1<S.card):
 connected k w T S H z=
 ∑i∈S.attach,(z-w i.1)⁻¹*connected k w T (S.erase i.1) (cm H (T i.1)) (w i.1):=by
 unfold connected readNegativeSource
 rw [wardResponse,dif_neg (Nat.not_le.mpr h),pair_sum]
 rw [mul_sum,mul_sum]
 apply sum_congr rfl;intro i _
 rw [pair_scale_r,pair_bracket]
 unfold potential
 have C:(S.erase i.1).card+1=S.card:=by rw [Finset.card_erase_of_mem i.property];omega
 rw [←C,pow_succ]
 field_simp [show (π:ℂ)≠0 by exact_mod_cast Real.pi_ne_zero] <;>ring
theorem separation_closes {ι:Type*}[DecidableEq ι](w:ι→ℂ)(h:Function.Injective w)
 (S:Finset ι)(i:ι)(j:ι)(J:j∈S.erase i):w i≠w j:=by
 have Q: j≠i:=(Finset.mem_erase.mp J).1
 intro E;exact Q (h E).symm
#print axioms connected_two
#print axioms connected_ward
#print axioms separation_closes
end AdS5CFT4.SUSY.SchurBulk
