import AdS5CFT4.Protected.BalancedScalarExchangeBulk
import AdS5CFT4.Protected.MixedBFEqualPairChannel

/-! Actual (33)(pp) scalar exchange of the degree-four chiral mode.
The inner Green is the true Δ=4 propagator and exact balanced response.
The outer four physical positions are separate. We prove absolute L1
before converting to unequal D functions. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.MixedExchange (green charge kraw_tmp)
open AdS5CFT4.Protected.Witten.MixedExchange.Balanced

def lowered(p:ℝ)(hp:3≤p):Weights:=⟨2,2,p,p,by norm_num,by norm_num,by linarith,by linarith,by linarith⟩
lemma lowered_D{p:ℝ}(hp:3≤p):(lowered p hp).D=p+2:=by unfold lowered Weights.D;dsimp;ring

def triple(p:ℝ)(hp:3≤p):Data 4:=⟨2,p-2,2,by norm_num,by linarith,by norm_num,by norm_num;linarith⟩

lemma twice_max(k l:ℝ)(hk:0<k)(hl:0<l):k^2*l^2≤k^4+l^4:=by
 nlinarith [sq_nonneg (k^2-l^2),sq_nonneg (k^2),sq_nonneg (l^2)]

lemma lowered_L1{p:ℝ}(hp:3≤p){a b c e:E4}(h:separated a b c e):Integrable (density (lowered p hp) a b c e) (halfSpace 4):=by
 let d:=triple p hp
 have H:Integrable (fun P=>fullDensity d a c e P+fullDensity d b c e P) (halfSpace 4):=
   (full_integrable d h.2.1 h.2.2.2.2.2 h.2.2.1).add (full_integrable d h.2.2.2.1 h.2.2.2.2.2 h.2.2.2.2.1)
 apply H.mono' (by unfold density Kraw;fun_prop)
 filter_upwards [Four.Derivative.positive_height] with P hz
 rw [Real.norm_of_nonneg (density_pos (lowered p hp) a b c e hz).le]
 let A:=P.1/(dist P.2 a^2+P.1^2);let B:=P.1/(dist P.2 b^2+P.1^2)
 have I:=twice_max A B (by unfold A;positivity) (by unfold B;positivity)
 have C:0≤P.1^(-(5:ℝ))*Kraw p P.1 P.2 c*Kraw p P.1 P.2 e:=by unfold Kraw;positivity
 have J:=mul_le_mul_of_nonneg_left I C
 unfold density lowered fullDensity d triple
 norm_num only [Data.a,Data.b,Data.c,show (2:ℝ)+2=4 by norm_num,show 2+(p-2)=p by ring,show p-2+2=p by ring,Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num]
 unfold A B at J;unfold Kraw at J ⊢
 rw [Real.rpow_two,Real.rpow_two,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_natCast]
 nlinarith only [J]

def outerPair(p:ℝ)(c e:E4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Kraw p P.1 P.2 c*Kraw p P.1 P.2 e
def outerDensity(p:ℝ)(a b c e:E4)(P:Point 4):ℝ:=outerPair p c e P*
 (∫Q:Point 4,green 2 P.1 Q.1 P.2 Q.2*source 3 3 a b Q ∂halfSpace 4)
def diagram(p:ℝ)(a b c e:E4):ℝ:=∫P,outerDensity p a b c e P ∂halfSpace 4

theorem actual_two_vertex{p:ℝ}(hp:3≤p){a b c e:E4}(h:separated a b c e):
 Integrable (outerDensity p a b c e) (halfSpace 4) ∧
 diagram p a b c e=(16*dist a b^2)⁻¹*Dfun (lowered p hp) a b c e:=by
 let k:ℝ:=(16*dist a b^2)⁻¹
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,k*density (lowered p hp) a b c e P=outerDensity p a b c e P:=by
  filter_upwards [Four.Derivative.positive_height] with P hz
  unfold outerDensity
  rw [(actual_green 2 (by norm_num:1<(3:ℝ)) (by norm_num:1<(3:ℝ)) (by norm_num [charge]) hz P.2 h.1).2]
  unfold AdS5CFT4.Protected.Witten.MixedExchange.Balanced.reduced outerPair density lowered k
  norm_num only [show (3:ℝ)-1=2 by norm_num,show (4:ℝ)*2*2=16 by norm_num]
  rw [kraw_tmp _ hz,kraw_tmp _ hz];ring
 refine ⟨((lowered_L1 hp h).const_mul k).congr E,?_⟩
 unfold diagram Dfun;rw [←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)

theorem original_profile{p:ℝ}(hp:3≤p){a b c e:E4}(h:separated a b c e):
 let w:=lowered p hp;let s:=orderedSix h
 diagram p a b c e=externalScale (raised w .ab) s*(amplitudeScale w/16*profile w s.crossU s.crossV):=by
 dsimp only
 let w:=lowered p hp;let s:=orderedSix h
 rw [(actual_two_vertex hp h).2,actual_unequal_profile _ h (lowered_L1 hp h),←Mixed.external_lowered]
 change (16*s.ab)⁻¹*(amplitudeScale w*externalScale w s*profile w s.crossU s.crossV)=_
 ring

#print axioms lowered_L1
#print axioms actual_two_vertex
#print axioms original_profile
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
