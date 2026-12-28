import AdS5CFT4.Protected.UnequalMixedPosition

/-! Independently construct the different (22)(pp) exchange channel.
The line exchanged in this channel is the genuine unit Green at the
BF mass, *not* the p-th line of the crossed mixed exchange. Reduction
of its K2(a) K2(b) source gives D_{11pp}/(4|a−b|²). The other vertex
is the original unequally charged pair Kp(c)Kp(e); all integrals
have absolute convergence for separated external points. This is a
selected scalar contribution before any SU(4) angular contraction. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.MixedExchange (green sourcePair actual_bulk_green_convolution charge shifted_max kraw_tmp)

def lowered(p:ℝ)(hp:2≤p):Weights:=⟨1,1,p,p,by norm_num,by norm_num,by linarith,by linarith,by linarith⟩
lemma lowered_D{p:ℝ}(hp:2≤p):(lowered p hp).D=p+1:=by unfold lowered Weights.D;dsimp;ring
def triple(p:ℝ)(hp:2≤p):Data 4:=⟨1,p-1,1,by norm_num,by linarith,by norm_num,by norm_num;linarith⟩
-- Here fullDensity triple has weights (2,p,p) in order a,c,e.
theorem lowered_L1{p:ℝ}(hp:2≤p){a b c e:E4}(h:separated a b c e):Integrable (density (lowered p hp) a b c e) (halfSpace 4):=by
 let d:=triple p hp
 -- The first two legs have total weight 2. Merge onto either a or b,
 -- leaving the same strictly convergent cubic diagram.
 have H:Integrable (fun P=>fullDensity d a c e P+fullDensity d b c e P) (halfSpace 4):=
   (full_integrable d h.2.1 h.2.2.2.2.2 h.2.2.1).add (full_integrable d h.2.2.2.1 h.2.2.2.2.2 h.2.2.2.2.1)
 apply H.mono' (by unfold density Kraw;fun_prop)
 filter_upwards [Four.Derivative.positive_height] with P hz
 rw [Real.norm_of_nonneg (density_pos (lowered p hp) a b c e hz).le]
 let A:=P.1/(dist P.2 a^2+P.1^2);let B:=P.1/(dist P.2 b^2+P.1^2)
 have I:=shifted_max 2 A B (by norm_num) (by unfold A;positivity) (by unfold B;positivity)
 have C:0≤P.1^(-(5:ℝ))*Kraw p P.1 P.2 c*Kraw p P.1 P.2 e:=by unfold Kraw;positivity
 have J:=mul_le_mul_of_nonneg_left I C
 unfold density lowered fullDensity d triple
 norm_num only [Data.a,Data.b,Data.c,one_add_one_eq_two,show 1+(p-1)=p by ring,show p-1+1=p by ring,Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num]
 unfold A B at J;unfold Kraw at J ⊢
 nlinarith only [J]

def otherPair(p:ℝ)(c e:E4)(P:Point 4):ℝ:=P.1^(-(5:ℝ))*Kraw p P.1 P.2 c*Kraw p P.1 P.2 e
def outerDensity(p:ℝ)(a b c e:E4)(P:Point 4):ℝ:=otherPair p c e P*
 (∫Q:Point 4,green 0 P.1 Q.1 P.2 Q.2*sourcePair 0 a b Q ∂halfSpace 4)
def diagram(p:ℝ)(a b c e:E4):ℝ:=∫P,outerDensity p a b c e P ∂halfSpace 4
theorem actual_two_vertex{p:ℝ}(hp:2≤p){a b c e:E4}(h:separated a b c e):
 Integrable (outerDensity p a b c e) (halfSpace 4) ∧
 diagram p a b c e=(4*dist a b^2)⁻¹*Dfun (lowered p hp) a b c e:=by
 let k:ℝ:=(4*dist a b^2)⁻¹
 have E:∀ᵐ P:Point 4 ∂halfSpace 4,k*density (lowered p hp) a b c e P=outerDensity p a b c e P:=by
  filter_upwards [Four.Derivative.positive_height] with P hz
  unfold outerDensity
  rw [(actual_bulk_green_convolution 0 hz P.2 h.1).2]
  unfold AdS5CFT4.Protected.MixedExchange.Bulk.reduced otherPair density lowered k charge
  norm_num only [Nat.zero_add,Nat.cast_ofNat,zero_add,add_zero,show (2:ℝ)-1=1 by norm_num,one_mul]
  rw [kraw_tmp _ hz,kraw_tmp _ hz];ring
 refine ⟨((lowered_L1 hp h).const_mul k).congr E,?_⟩
 unfold diagram Dfun;rw [←integral_const_mul];exact integral_congr_ae (E.mono fun _ eq=>eq.symm)
theorem original_profile{p:ℝ}(hp:2≤p){a b c e:E4}(h:separated a b c e):
 let w:=lowered p hp;let s:=orderedSix h
 diagram p a b c e=externalScale (raised w .ab) s*(amplitudeScale w/4*profile w s.crossU s.crossV):=by
 dsimp only
 let w:=lowered p hp;let s:=orderedSix h
 rw [(actual_two_vertex hp h).2,actual_unequal_profile _ h (lowered_L1 hp h),←Mixed.external_lowered]
 change (4*s.ab)⁻¹*(amplitudeScale w*externalScale w s*profile w s.crossU s.crossV)=_
 ring
#print axioms lowered_L1
#print axioms actual_two_vertex
#print axioms original_profile
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
