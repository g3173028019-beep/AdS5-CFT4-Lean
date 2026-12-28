import AdS5CFT4.SUSY.MWCubicFierz

/-! The actual gauge-connection contribution to the cubic gaugino
variation of the classical kinetic density. All four odd factors
(one SUSY parameter and three gaugini) belong to the same literal
Grassmann algebra. The lower index on δA_i gives the Lorentz
metric weight, matching ClassicalSYM.deltaGauge. A common
conventional phase or the action's prefactor is immaterial since
the entire normalized term vanishes identically. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWCubic
open ClassicalSYM IIBSpin MWFierz
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

def gaugeChange(ε:S16→V)(ψ:S16→OddColor N V)(i:I10):Mat N V:=
 ∑u:S16,∑v:S16,(sig10 i*read i u v) • leftE (ε u) (oddEmbed (ψ v))
def cubicDensity(ε:S16→V)(ψ:S16→OddColor N V):E (V:=V):=
 ∑i:I10,∑a:S16,∑b:S16,read i a b • baseVertex (ψ a) (ψ b) (gaugeChange ε ψ i)

theorem actual_expand(ε:S16→V)(ψ:S16→OddColor N V):
 cubicDensity ε ψ=
 ∑u:S16,∑a:S16,∑b:S16,∑v:S16,
 contract a b u v • baseVertex (ψ a) (ψ b) (leftE (ε u) (oddEmbed (ψ v))):=by
 unfold cubicDensity
 change (∑i:I10,∑a:S16,∑b:S16,read i a b • vertexMap (ψ a) (ψ b) (gaugeChange ε ψ i))=_
 simp only [gaugeChange,map_sum,map_smul,Finset.smul_sum,smul_smul]
 conv_lhs=>
  rw [Finset.sum_comm]
  enter [2,a]
  rw [Finset.sum_comm]
  enter [2,b]
  rw [Finset.sum_comm]
  enter [2,u]
  rw [Finset.sum_comm]
 conv_lhs=>enter [2,a];rw [Finset.sum_comm]
 conv_lhs=>rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro u _
 apply Finset.sum_congr rfl;intro a _
 apply Finset.sum_congr rfl;intro b _
 apply Finset.sum_congr rfl;intro v _
 rw [←Finset.sum_smul]
 unfold contract
 apply congrArg (fun r:ℂ=>r • baseVertex (ψ a) (ψ b) (leftE (ε u) (oddEmbed (ψ v))))
 apply Finset.sum_congr rfl;intro i _
 ring
lemma inner_zero(e:V)(ψ:S16→OddColor N V)(u:S16):
 (∑a:S16,∑b:S16,∑v:S16,contract a b u v •
  baseVertex (ψ a) (ψ b) (leftE e (oddEmbed (ψ v))))=0:=by
 calc
  _=∑a:S16,∑b:S16,∑v:S16, -(iota e*(contract a b u v •
     (tr3 (ψ a) (ψ v) (ψ b)+tr3 (ψ a) (ψ b) (ψ v)))):=by
   apply Finset.sum_congr rfl;intro a _
   apply Finset.sum_congr rfl;intro b _
   apply Finset.sum_congr rfl;intro v _
   rw [actual_color_vertex,smul_neg,mul_smul_comm]
  _= -(iota e*(reverseWeight ψ u+weight ψ u)):=by
   simp only [reverseWeight,weight,Finset.sum_neg_distrib,mul_add,Finset.mul_sum,smul_add,Finset.sum_add_distrib]
  _=0:=by rw [reverse_zero,weight_zero,add_zero,mul_zero,neg_zero]
theorem actual_cubic_cancels(ε:S16→V)(ψ:S16→OddColor N V):cubicDensity ε ψ=0:=by
 rw [actual_expand]
 simp only [inner_zero,Finset.sum_const_zero]

#print axioms actual_expand
#print axioms actual_cubic_cancels
end AdS5CFT4.SUSY.MWCubic
