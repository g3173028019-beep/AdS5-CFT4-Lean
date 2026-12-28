import AdS5CFT4.Protected.ChargeThreeMassiveTensorVertex
import AdS5CFT4.Protected.ChargeThreeTensorPosition

/-! Actual separated 3333 massive spin-two second vertex.
Five marked ordinary D functions, each proved absolutely integrable.
The original position integral retains the true FP mass trace shift,
not a massless plus extrapolated residue. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive
open Real MeasureTheory Set Filter Mellin Finset
open Pair33Vector (low2)

theorem actual_massive_position{a b c e:E4}(h:separated a b c e):
 Integrable (density6 a b c e) (halfSpace 4) ∧
 (∫X,density6 a b c e X ∂halfSpace 4)=externalScale (raised (low2 0) .ab) (orderedSix h)*
 massiveTerms.shapes (low2 0) (orderedSix h).crossU (orderedSix h).crossV:=by
 let S:=orderedSix h
 have H2:Integrable (density (low2 0) a b c e) (halfSpace 4):=Pair33Four.lowered_L1 (by norm_num [Pair33Vector.p,Witten.Graviton.MixedTensor.pval]) h
 have L2:=massiveTerms.position_sum (low2 0) h H2
 have EQ:∀ᵐ X:Point 4 ∂halfSpace 4,density6 a b c e X=(dist a b^2)⁻¹*massiveTerms.bulks (low2 0) a b c e X:=Derivative.positive_height.mono (fun _ hz=>actual_massive_density h.1 hz)
 refine ⟨(L2.1.const_mul _).congr (EQ.mono fun _ H=>H.symm),?_⟩
 rw [integral_congr_ae EQ,integral_const_mul,L2.2]
 have K:externalScale (low2 0) S/S.ab=externalScale (raised (low2 0) .ab) S:=Mixed.external_lowered (low2 0) S
 have D:S.ab=dist a b^2:=rfl
 have K':externalScale (low2 0) S/(dist a b^2)=externalScale (raised (low2 0) .ab) S:=by rw [←D,K]
 rw [show (dist a b^2)⁻¹*(externalScale (low2 0) S*massiveTerms.shapes (low2 0) S.crossU S.crossV)=
 (externalScale (low2 0) S/(dist a b^2))*massiveTerms.shapes (low2 0) S.crossU S.crossV by ring,K']

#print axioms actual_massive_position
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor.Massive
