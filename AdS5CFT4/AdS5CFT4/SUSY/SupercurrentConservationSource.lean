import AdS5CFT4.SUSY.MWCubicFierz
/-! The actual finite-colour gaugino source in the Yang-Mills
equation, in positive Majorana-Weyl components. The quadratic
source is not replaced by a scalar source or commuting spinor:
each matrix entry is a product of two exterior generators.
The supercurrent source term vanishes by the previous *actual*
16^4-component Fierz identity and cyclic triple colour trace. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin MWFierz MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def gauginoYMSource(ψ:S16→OddColor N V)(i:I10):Mat N V:=
 ∑a:S16,∑b:S16,read i a b • (oddEmbed (ψ a)*oddEmbed (ψ b))
def currentSource(ψ:S16→OddColor N V)(u:S16):Grass ℂ V:=
 ∑i:I10,∑c:S16,(sig10 i*read i u c) •
   Matrix.trace (gauginoYMSource ψ i*oddEmbed (ψ c))

theorem current_source_fierz(ψ:S16→OddColor N V)(u:S16):
 currentSource ψ u=weight ψ u:=by
 unfold currentSource gauginoYMSource
 simp only [Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
   Finset.smul_sum,smul_smul]
 unfold weight contract tr3
 simp only [Finset.sum_smul]
 conv_lhs => rw [Finset.sum_comm];enter [2,c];rw [Finset.sum_comm]
 conv_lhs => rw [Finset.sum_comm];enter [2,a,2,c];rw [Finset.sum_comm]
 conv_lhs => enter [2,a];rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro c _
 apply Finset.sum_congr rfl;intro i _
 rw [show sig10 i*read i u c*read i a b=sig10 i*read i a b*read i u c by ring]
theorem actual_current_source_zero(ψ:S16→OddColor N V)(u:S16):
 currentSource ψ u=0:=by rw [current_source_fierz,weight_zero]
#print axioms current_source_fierz
#print axioms actual_current_source_zero
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
