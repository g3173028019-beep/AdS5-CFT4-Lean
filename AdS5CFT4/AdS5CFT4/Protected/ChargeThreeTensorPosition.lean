import AdS5CFT4.Protected.ChargeThreeGravitonVertex
import AdS5CFT4.Protected.ChargeThreeVectorMellin

/-! Physical separated position integral of the actual 33 graviton
exchange, including its independently derived conformal piece. Each
weighted contact term obeys the real absolute-convergence bound. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector (low1 low2)

def shape1(n:ℕ)(w:Weights)(U V:ℝ):ℝ:=(firstTerms n).shapes w U V
def shape2(n:ℕ)(w:Weights)(U V:ℝ):ℝ:=(secondTerms n).shapes w U V+noMark n*amplitudeScale w*profile w U V

theorem actual_position(n:ℕ){a b c e:E4}(h:separated a b c e):
 Integrable (density33 n a b c e) (halfSpace 4) ∧
 (∫X,density33 n a b c e X ∂halfSpace 4)=externalScale (raised (low2 n) .ab) (orderedSix h)*
 (shape1 n (low1 n) (orderedSix h).crossU (orderedSix h).crossV+shape2 n (low2 n) (orderedSix h).crossU (orderedSix h).crossV):=by
 let S:=orderedSix h
 have hP:3≤Pair33Vector.p n:=by unfold Pair33Vector.p Witten.Graviton.MixedTensor.pval;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
 have H1:Integrable (density (low1 n) a b c e) (halfSpace 4):=Pair22.lowered_L1 (show 2≤Pair33Vector.p n by linarith) h
 have H2:Integrable (density (low2 n) a b c e) (halfSpace 4):=Pair33Four.lowered_L1 hP h
 have L1:=(firstTerms n).position_sum (low1 n) h H1
 have L2:=(secondTerms n).position_sum (low2 n) h H2
 have LC:=actual_unequal_profile (low2 n) h H2
 have I1:=L1.1.const_mul (dist a b^4)⁻¹
 have I2:Integrable (fun X:Point 4=>(dist a b^2)⁻¹*((secondTerms n).bulks (low2 n) a b c e X+noMark n*density (low2 n) a b c e X)) (halfSpace 4):=(L2.1.add (H2.const_mul (noMark n))).const_mul (dist a b^2)⁻¹
 have EQ:∀ᵐ X:Point 4 ∂halfSpace 4,density33 n a b c e X=(dist a b^4)⁻¹*(firstTerms n).bulks (low1 n) a b c e X+(dist a b^2)⁻¹*((secondTerms n).bulks (low2 n) a b c e X+noMark n*density (low2 n) a b c e X):=Derivative.positive_height.mono (fun _ hz=>actual_density n h.1 hz)
 refine ⟨(I1.add I2).congr (EQ.mono fun _ H=>H.symm),?_⟩
 rw [integral_congr_ae EQ,integral_add I1 I2,integral_const_mul,integral_const_mul,L1.2,integral_add L2.1 (H2.const_mul (noMark n)),integral_const_mul,L2.2,show (∫X,density (low2 n) a b c e X ∂halfSpace 4)=Dfun (low2 n) a b c e from rfl,LC]
 have Eq:raised (low1 n) .ab=low2 n:=by unfold low1 low2 Pair22.wN Pair22.lowered Pair33Four.lowered Pair33Vector.p raised;norm_num [Edge.incA,Edge.incB,Edge.incC,Edge.incE]
 have H:externalScale (low1 n) S/S.ab=externalScale (low2 n) S:=by rw [Mixed.external_lowered,Eq]
 have K:externalScale (low2 n) S/S.ab=externalScale (raised (low2 n) .ab) S:=Mixed.external_lowered (low2 n) S
 have D:S.ab=dist a b^2:=rfl
 have H':externalScale (low1 n) S/(dist a b^4)=externalScale (raised (low2 n) .ab) S:=by rw [show dist a b^4=(dist a b^2)^2 by ring,←D,pow_two,←div_div,H,K]
 have K':externalScale (low2 n) S/(dist a b^2)=externalScale (raised (low2 n) .ab) S:=by rw [←D,K]
 change _=externalScale (raised (low2 n) .ab) S*(shape1 n (low1 n) S.crossU S.crossV+shape2 n (low2 n) S.crossU S.crossV)
 unfold shape1 shape2
 rw [show (dist a b^4)⁻¹*(externalScale (low1 n) S*(firstTerms n).shapes (low1 n) S.crossU S.crossV)=
  (externalScale (low1 n) S/(dist a b^4))*((firstTerms n).shapes (low1 n) S.crossU S.crossV) by ring,H',
 show (dist a b^2)⁻¹*(externalScale (low2 n) S*(secondTerms n).shapes (low2 n) S.crossU S.crossV+noMark n*(amplitudeScale (low2 n)*externalScale (low2 n) S*profile (low2 n) S.crossU S.crossV))=
  (externalScale (low2 n) S/(dist a b^2))*((secondTerms n).shapes (low2 n) S.crossU S.crossV+noMark n*amplitudeScale (low2 n)*profile (low2 n) S.crossU S.crossV) by ring,K']
 ring

#print axioms actual_position
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
