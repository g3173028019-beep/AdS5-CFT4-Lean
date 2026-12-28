import AdS5CFT4.Protected.BFWeightedBulk33
import AdS5CFT4.Protected.ChargeThreeFourMellin

/-! Actual (33)(pp) exchange of the BF scalar Δ=2. Independent weighted
Green evaluation yields both D11pp and D22pp contributions, with
all original external positions and absolute convergence retained. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.MixedExchange (green kraw_tmp)
open AdS5CFT4.Protected.Witten.MixedExchange.Balanced (source)
open AdS5CFT4.Protected.Witten.MixedExchange.BFWeighted (actual_green33 reduced33)

def lower1(p:ℝ)(hp:3≤p):Weights:=Pair22.lowered p (by linarith)
def lower2(p:ℝ)(hp:3≤p):Weights:=Pair33Four.lowered p hp

lemma raise_once(p:ℝ)(hp:3≤p):raised (lower1 p hp) .ab=lower2 p hp:=by
 unfold lower1 lower2 Pair22.lowered Pair33Four.lowered raised
 norm_num [Edge.incA,Edge.incB,Edge.incC,Edge.incE]

def outerDensity(p:ℝ)(a b c e:E4)(P:Point 4):ℝ:=Pair33Four.outerPair p c e P*
 (∫Q:Point 4,green 0 P.1 Q.1 P.2 Q.2*source 3 3 a b Q ∂halfSpace 4)
def diagram(p:ℝ)(a b c e:E4):ℝ:=∫P,outerDensity p a b c e P ∂halfSpace 4

theorem actual_two_vertex{p:ℝ}(hp:3≤p){a b c e:E4}(h:separated a b c e):
 Integrable (outerDensity p a b c e) (halfSpace 4) ∧
 diagram p a b c e=(16*dist a b^4)⁻¹*Dfun (lower1 p hp) a b c e+(16*dist a b^2)⁻¹*Dfun (lower2 p hp) a b c e:=by
 let k1:ℝ:=(16*dist a b^4)⁻¹
 let k2:ℝ:=(16*dist a b^2)⁻¹
 have I1:Integrable (fun P:Point 4=>k1*density (lower1 p hp) a b c e P) (halfSpace 4):=(Pair22.lowered_L1 (show 2≤p by linarith) h).const_mul _
 have I2:Integrable (fun P:Point 4=>k2*density (lower2 p hp) a b c e P) (halfSpace 4):=(Pair33Four.lowered_L1 hp h).const_mul _
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,k1*density (lower1 p hp) a b c e P+k2*density (lower2 p hp) a b c e P=outerDensity p a b c e P:=by
  filter_upwards [Four.Derivative.positive_height] with P hz
  unfold outerDensity
  rw [(actual_green33 hz P.2 h.1).2]
  unfold reduced33 Pair33Four.outerPair density lower1 lower2 Pair22.lowered Pair33Four.lowered k1 k2
  simp only [kraw_tmp _ hz]
  ring
 refine ⟨(I1.add I2).congr E,?_⟩
 unfold diagram Dfun
 rw [←integral_const_mul,←integral_const_mul,←integral_add I1 I2]
 exact integral_congr_ae (E.mono fun _ eq=>eq.symm)

theorem original_profile{p:ℝ}(hp:3≤p){a b c e:E4}(h:separated a b c e):
 let w1:=lower1 p hp;let w2:=lower2 p hp;let s:=orderedSix h
 diagram p a b c e=externalScale (raised w2 .ab) s*
 (amplitudeScale w1/16*profile w1 s.crossU s.crossV+amplitudeScale w2/16*profile w2 s.crossU s.crossV):=by
 dsimp only
 let w1:=lower1 p hp;let w2:=lower2 p hp;let s:=orderedSix h
 have I1:Integrable (density (lower1 p hp) a b c e) (halfSpace 4):=Pair22.lowered_L1 (show 2≤p by linarith) h
 have I2:Integrable (density (lower2 p hp) a b c e) (halfSpace 4):=Pair33Four.lowered_L1 hp h
 rw [(actual_two_vertex hp h).2,actual_unequal_profile (lower1 p hp) h I1,actual_unequal_profile (lower2 p hp) h I2,show dist a b^4=(dist a b^2)^2 by ring]
 have E1:externalScale w1 s/s.ab=externalScale w2 s:=by rw [Mixed.external_lowered,raise_once]
 have E2:externalScale w2 s/s.ab=externalScale (raised w2 .ab) s:=Mixed.external_lowered w2 s
 have H:externalScale w1 s/s.ab^2=externalScale (raised w2 .ab) s:=by rw [pow_two,←div_div,E1,E2]
 change (16*s.ab^2)⁻¹*(amplitudeScale w1*externalScale w1 s*profile w1 s.crossU s.crossV)+(16*s.ab)⁻¹*(amplitudeScale w2*externalScale w2 s*profile w2 s.crossU s.crossV)=_
 rw [show (16*s.ab^2)⁻¹*(amplitudeScale w1*externalScale w1 s*profile w1 s.crossU s.crossV)=
   (externalScale w1 s/s.ab^2)*(amplitudeScale w1/16*profile w1 s.crossU s.crossV) by ring,H,
   show (16*s.ab)⁻¹*(amplitudeScale w2*externalScale w2 s*profile w2 s.crossU s.crossV)=
   (externalScale w2 s/s.ab)*(amplitudeScale w2/16*profile w2 s.crossU s.crossV) by ring,E2]
 ring

#print axioms actual_two_vertex
#print axioms original_profile
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
