import AdS5CFT4.SUSY.SupercurrentConservationYMVariation
import AdS5CFT4.SUSY.ClassicalSYMReduction
/-! The gaugino RHS entering the selected scalar Euler
nonconservation is the actual Grassmann-bilinear MW Yukawa
variation (Lorentzian conventions of ClassicalSYM), not a
commuting replacement. Its jet is checked by an exact affine
variation in a real/complex even parameter, and its covariant
part has the true adjoint bracket. This is the source insertion;
the full interacting graded coefficient chart and Wick rotation
are not assumed constructed by this local result. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.HigherSpinScalar
open IIBSpin ClassicalSYM MWFierz MWCubic Supercurrent AdS5CFT4.Gauge
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}
def sourceJet(ψ d:S16→OddColor N V)(i:I10):Mat N V:=
 ∑a:S16,∑b:S16,read i a b • (oddEmbed (d a)*oddEmbed (ψ b)+oddEmbed (ψ a)*oddEmbed (d b))
theorem actual_source_linearization(ψ d:S16→OddColor N V)(i:I10)(t:ℂ):
 gauginoYMSource (fun a=>ψ a+t • d a) i=
 gauginoYMSource ψ i+t • sourceJet ψ d i+(t^2) • gauginoYMSource d i:=by
 unfold sourceJet gauginoYMSource
 simp only [Finset.smul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 simp only [oddEmbed_add,oddEmbed_smul,add_mul,mul_add,Matrix.mul_smul,
  Matrix.smul_mul,smul_add,smul_smul]
 module
theorem actual_source_connection(ψ:S16→OddColor N V)(B:EvenColor N ℂ)(i:I10):
 sourceJet ψ (fun a=>oddComm B (ψ a)) i=
 evenEmbed B*gauginoYMSource ψ i-gauginoYMSource ψ i*evenEmbed B:=by
 unfold sourceJet gauginoYMSource
 simp only [oddComm_true,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_sub_distrib,←smul_sub]
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 congr 1
 noncomm_ring
def scalarIndex(i:ScalarLabel):I10:=labelEquiv.symm (.inr i)
def projectedSource(ψ:S16→OddColor N V)(u:ScalarLabel→ℂ):Mat N V:=
 ∑i:ScalarLabel,u i • gauginoYMSource ψ (scalarIndex i)
def projectedJet(ψ d:S16→OddColor N V)(u:ScalarLabel→ℂ):Mat N V:=
 ∑i:ScalarLabel,u i • sourceJet ψ d (scalarIndex i)
theorem actual_projected_variation(ψ:S16→OddColor N V)(u:ScalarLabel→ℂ)(B:EvenColor N ℂ):
 Matrix.trace (evenEmbed B*projectedSource ψ u)=
 ∑i:ScalarLabel,u i • sourceGaugeVariation ψ (scalarIndex i) B:=by
 unfold projectedSource
 simp [Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,actual_YM_source_variation]
theorem actual_projected_covariance(ψ:S16→OddColor N V)(u:ScalarLabel→ℂ)(B:EvenColor N ℂ):
 projectedJet ψ (fun a=>oddComm B (ψ a)) u=
 evenEmbed B*projectedSource ψ u-projectedSource ψ u*evenEmbed B:=by
 unfold projectedJet projectedSource
 simp only [actual_source_connection,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_sub_distrib,←smul_sub]
/-- Linear RHS contribution to the explicitly improved current
divergence with the actual MW Yukawa normalization. The two
numerical coefficients 18 and -6 arise from the bosonic
tracefree current identity, and no higher-loop contraction is
postulated. The genuine odd jet may be supplied by an actual
covariant gaugino derivative. -/
def fermionForce24(ψ d:S16→OddColor N V)(u:ScalarLabel→ℂ)(X Xν:EvenColor N ℂ):Grass ℂ V:=
 (18:ℂ) • Matrix.trace (projectedSource ψ u*evenEmbed Xν)-
 (6:ℂ) • Matrix.trace (evenEmbed X*projectedJet ψ d u)
theorem actual_force_source_trace(ψ d:S16→OddColor N V)(u:ScalarLabel→ℂ)(X Xν:EvenColor N ℂ):
 fermionForce24 ψ d u X Xν=
 (18:ℂ) • (∑i:ScalarLabel,u i • sourceGaugeVariation ψ (scalarIndex i) Xν)-
 (6:ℂ) • Matrix.trace (evenEmbed X*projectedJet ψ d u):=by
 unfold fermionForce24
 rw [←even_trace_cycle Xν,actual_projected_variation]
#print axioms actual_source_linearization
#print axioms actual_source_connection
#print axioms actual_projected_variation
#print axioms actual_projected_covariance
#print axioms actual_force_source_trace
end AdS5CFT4.SUSY.HigherSpinScalar
