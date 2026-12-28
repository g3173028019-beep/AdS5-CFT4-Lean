import AdS5CFT4.SUSY.MWBianchiGamma
import AdS5CFT4.SUSY.ClassicalSYMReduction
import AdS5CFT4.Gauge.StressConservation

/-! Attach the Bianchi Clifford contraction to the original
finite-color four-dimensional SYM connection and six scalar
chart, with the prior true coupled_bianchi and the actual label
bijection. An arbitrary coefficient-ring evaluation preserves
the curvature jets; then the true gaugino variation's Dirac
derivative is exactly the bosonic covariant divergence term on
that evaluated color component. No new classical field equation
is postulated. Fermionic source terms are not asserted absent
in the full interacting operator equation. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWBianchi
open IIBSpin ClassicalSYM
open AdS5CFT4.Gauge

def colorJet{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)
 (eval:R→+*ℂ)(a b:Fin N):Jet ℂ:=
 fun i j k=>eval (coupled p C (labelEquiv i) (tensor p C (labelEquiv j) (labelEquiv k)) a b)
lemma colorJet_skew{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)(a b:Fin N)(i j k:I10):
 colorJet p C eval a b i k j= -colorJet p C eval a b i j k:=by
 unfold colorJet
 rw [tensor_skew p C (labelEquiv j) (labelEquiv k),coupled_neg,Matrix.neg_apply,map_neg]
lemma colorJet_diag{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)(a b:Fin N)(i j:I10):
 colorJet p C eval a b i j j=0:=by
 unfold colorJet
 have H:tensor p C (labelEquiv j) (labelEquiv j)=0:=by simp [tensor,bracket]
 rw [H,show coupled p C (labelEquiv i) 0=0 from (coupledAdd p C (labelEquiv i)).map_zero]
 simp
lemma colorJet_cyclic{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)(a b:Fin N)(i j k:I10):
 colorJet p C eval a b i j k+colorJet p C eval a b j k i+colorJet p C eval a b k i j=0:=by
 have H:=congrArg (fun M:Colour N R=>eval (M a b)) (coupled_bianchi p C (labelEquiv i) (labelEquiv j) (labelEquiv k))
 simpa [colorJet,Matrix.add_apply,map_add,map_zero] using H
theorem actual_color_Bianchi{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)(a b:Fin N):
 raw (colorJet p C eval a b)=(2:ℂ) • divergence (colorJet p C eval a b):=
 actual_bianchi_contract _ (colorJet_skew p C eval a b) (colorJet_diag p C eval a b) (colorJet_cyclic p C eval a b)

def deltaJet(ε:V32)(T:Jet ℂ)(i:I10):V32:=deltaGaugino ε (T i)
lemma deltaJet_vec(ε:V32)(T:Jet ℂ)(i:I10):
 deltaJet ε T i=∑j:I10,∑k:I10,((1/2:ℂ)*T i j k) • ((g10 j*g10 k)*ᵥ ε):=by
 funext s
 simp only [deltaJet,deltaGaugino,smul_eq_mul,Finset.sum_apply,Pi.smul_apply]
 apply Finset.sum_congr rfl;intro j _
 apply Finset.sum_congr rfl;intro k _
 ring
theorem deltaDirac(ε:V32)(T:Jet ℂ):
 (∑i:I10,g10 i*ᵥ deltaJet ε T i)=(1/2:ℂ) • (raw T*ᵥ ε):=by
 simp only [deltaJet_vec,Matrix.mulVec_sum,Matrix.mulVec_smul,Matrix.mulVec_mulVec,←mul_assoc]
 unfold raw
 simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.smul_sum,smul_smul]

theorem actual_derivative_bridge{R:Type*}[CommRing R]{N:ℕ}(p:Chart R)(C:Bosons N R)(eval:R→+*ℂ)(a b:Fin N)(ε:V32):
 (∑i:I10,g10 i*ᵥ deltaJet ε (colorJet p C eval a b) i)=divergence (colorJet p C eval a b)*ᵥ ε:=by
 rw [deltaDirac,actual_color_Bianchi,Matrix.smul_mulVec,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]
#print axioms actual_color_Bianchi
#print axioms actual_derivative_bridge
end AdS5CFT4.SUSY.MWBianchi
