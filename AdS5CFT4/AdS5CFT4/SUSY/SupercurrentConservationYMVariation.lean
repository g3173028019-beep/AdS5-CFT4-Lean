import AdS5CFT4.SUSY.SupercurrentConservationSource
/-! Identify the genuine quadratic gaugino source from the
original normalized classical Dirac/Yukawa action's even
colour connection variation. The source used in the Fierz
conservation calculation is not a freely chosen cancellation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin MWFierz MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}
lemma source_left_trace(B:EvenColor N ℂ)(X Y:OddColor N V):
 oddTrace (R:=ℂ) X (leftOdd B Y)=
 -(Matrix.trace (evenEmbed B*(oddEmbed Y*oddEmbed X)):Grass ℂ V):=by
 rw [oddTrace_swap]
 unfold oddTrace
 rw [leftOdd_true,mul_assoc]
lemma source_right_trace(B:EvenColor N ℂ)(X Y:OddColor N V):
 oddTrace (R:=ℂ) X (rightOdd Y B)=
 Matrix.trace (evenEmbed B*(oddEmbed X*oddEmbed Y)):=by
 unfold oddTrace
 rw [rightOdd_true,←mul_assoc,←even_trace_cycle]
lemma source_bracket_trace(B:EvenColor N ℂ)(X Y:OddColor N V):
 oddTrace (R:=ℂ) X (oddComm B Y)=
 -(Matrix.trace (evenEmbed B*(oddEmbed Y*oddEmbed X))+
   Matrix.trace (evenEmbed B*(oddEmbed X*oddEmbed Y))):=by
 unfold oddTrace oddComm
 rw [oddEmbed_sub,mul_sub,Matrix.trace_sub]
 change oddTrace X (leftOdd B Y)-oddTrace X (rightOdd Y B)=_
 rw [source_left_trace,source_right_trace];abel

def sourceGaugeVariation(ψ:S16→OddColor N V)(i:I10)(B:EvenColor N ℂ):Grass ℂ V:=
 (-1/2:ℂ) • ∑a:S16,∑b:S16,read i a b • oddTrace (R:=ℂ) (ψ a) (oddComm B (ψ b))
theorem actual_YM_source_variation(ψ:S16→OddColor N V)(i:I10)(B:EvenColor N ℂ):
 sourceGaugeVariation ψ i B=Matrix.trace (evenEmbed B*gauginoYMSource ψ i):=by
 unfold sourceGaugeVariation
 simp only [source_bracket_trace,smul_neg,smul_add,Finset.sum_neg_distrib,Finset.sum_add_distrib]
 have H:(∑a:S16,∑b:S16,read i a b • Matrix.trace (evenEmbed B*(oddEmbed (ψ b)*oddEmbed (ψ a))))=
  ∑a:S16,∑b:S16,read i a b • Matrix.trace (evenEmbed B*(oddEmbed (ψ a)*oddEmbed (ψ b))) :=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  rw [read_symm i b a]
 rw [H]
 unfold gauginoYMSource
 simp only [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul]
 module
#print axioms source_bracket_trace
#print axioms actual_YM_source_variation
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
