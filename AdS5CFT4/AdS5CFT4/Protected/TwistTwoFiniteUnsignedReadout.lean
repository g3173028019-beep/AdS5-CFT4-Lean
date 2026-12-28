import AdS5CFT4.Protected.TwistTwoFiniteWeights
/-! Convert the unsigned finite spin sum by actual summation by
parts to the elementary T,L moments. This isolates the genuine
harmonic identity from the physical coefficient normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset

def unsignedTerm(m j:ℕ):ℝ:=tWeight m j*(2*lWeight m j/(j:ℝ)+1/(j:ℝ)^2)
def unsignedSum(m:ℕ):ℝ:=∑i∈range m,unsignedTerm m (i+1)

lemma finite_abel(f g:ℕ→ℝ)(m:ℕ):
 (∑j∈range (m+1),(f j-f (j+1))*g j)=
 f 0*g 0-f (m+1)*g m+∑i∈range m,f (i+1)*(g (i+1)-g i):=by
 induction m with
 | zero=>simp;ring
 | succ m ih=>rw [sum_range_succ,ih,sum_range_succ];ring

lemma finiteAtom_parts(m j:ℕ):
 finiteAtom m j=(tWeight m j-tWeight m (j+1))*harmonic2 j+
 2*(tWeight m j*lWeight m j-tWeight m (j+1)*lWeight m (j+1))*harmonic1 j:=by
 unfold finiteAtom wDiff wSlope
 ring

theorem unsigned_as_T(m:ℕ):
 (∑j∈range (m+1),finiteAtom m j)=unsignedSum m:=by
 simp_rw [finiteAtom_parts,sum_add_distrib,mul_assoc,←mul_sum]
 rw [finite_abel (tWeight m) harmonic2]
 rw [finite_abel (fun j=>tWeight m j*lWeight m j) harmonic1]
 rw [show harmonic1 0=0 by simp [harmonic1],show harmonic2 0=0 by simp [harmonic2],t_above m (m+1) (by omega)]
 simp only [mul_zero,zero_mul,sub_zero,zero_add,unsignedSum]
 rw [mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i _
 rw [harmonic2_next,harmonic1_next]
 unfold unsignedTerm
 push_cast
 ring

#print axioms unsigned_as_T
end AdS5CFT4.Protected.HighSpin.FiniteOPE
