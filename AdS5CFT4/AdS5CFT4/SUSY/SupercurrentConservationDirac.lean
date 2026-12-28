import AdS5CFT4.SUSY.SupercurrentConservationCurvature
/-! Full canonical current on-shell divergence at a genuine
covariant jet. This is a conditional local conservation
identity in the exterior algebra coefficient carrier, with
the original Bianchi, Dirac and Yang-Mills source equations
explicitly required; actual field existence is separate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
open IIBSpin MWBianchi MWFierz MWCubic
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}

abbrev ExtSpinJet(N:ℕ)(V:Type*)[AddCommGroup V][Module ℂ V]:=I10→S32→Mat N V
def matDirac(d:ExtSpinJet N V)(s:S32):Mat N V:=∑i:I10,∑t:S32,g10 i s t • d i t
def spinorDivergence(F:I10→I10→Mat N V)(d:ExtSpinJet N V)(u:S16):Grass ℂ V:=
 (1/2:ℂ) • ∑j:I10,∑k:I10,∑i:I10,∑t:S32,
 (chargeC*(g10 j*g10 k*g10 i)) (.inl u) t • Matrix.trace (F j k*d i t)

theorem spinor_divergence_dirac(F:I10→I10→Mat N V)(d:ExtSpinJet N V)(u:S16):
 spinorDivergence F d u=(1/2:ℂ) • ∑j:I10,∑k:I10,∑s:S32,
 (chargeC*g10 j*g10 k) (.inl u) s • Matrix.trace (F j k*matDirac d s):=by
 unfold spinorDivergence matDirac
 apply congrArg (fun a:Grass ℂ V=>(1/2:ℂ) • a)
 simp only [←mul_assoc]
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro k _
 have E(i:I10)(t:S32): (chargeC*g10 j*g10 k*g10 i) (.inl u) t=
   ∑s:S32,(chargeC*g10 j*g10 k) (.inl u) s*g10 i s t:=Matrix.mul_apply
 simp only [E,Finset.sum_smul,Finset.mul_sum,Matrix.mul_smul,Matrix.trace_sum,
   Matrix.trace_smul,Finset.smul_sum,smul_smul]
 -- The s-index is the actual intermediate spinor contraction; exchange
 -- only the finite sums over i,t,s, not the Grassmann variables.
 conv_lhs=>enter [2,i];rw [Finset.sum_comm]
 rw [Finset.sum_comm]

theorem spinor_divergence_zero(F:I10→I10→Mat N V)(d:ExtSpinJet N V)(u:S16)
 (dirac:∀s,matDirac d s=0):spinorDivergence F d u=0:=by
 rw [spinor_divergence_dirac]
 simp [dirac]
def canonicalDivJet(T:Jet (Mat N V))(F:I10→I10→Mat N V)
 (ψ:S16→OddColor N V)(d:ExtSpinJet N V)(u:S16):Grass ℂ V:=
 curvatureDivergence T ψ u+spinorDivergence F d u

theorem actual_supercurrent_conservation(T:Jet (Mat N V))(F:I10→I10→Mat N V)
 (ψ:S16→OddColor N V)(d:ExtSpinJet N V)(u:S16)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0)
 (ym:∀k:I10,∑i:I10,sig10 i • T i i k=sig10 k • gauginoYMSource ψ k)
 (dirac:∀s,matDirac d s=0):canonicalDivJet T F ψ d u=0:=by
 unfold canonicalDivJet
 rw [actual_curvature_divergence_zero T ψ u sk diag cyc ym,spinor_divergence_zero F d u dirac,add_zero]
#print axioms spinor_divergence_dirac
#print axioms actual_supercurrent_conservation
end AdS5CFT4.SUSY.ClassicalSYM.Supercurrent
