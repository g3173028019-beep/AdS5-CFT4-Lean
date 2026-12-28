import AdS5CFT4.Protected.ChargeThreeFourExchange
import AdS5CFT4.Protected.MixedBFEqualPairMellin

/-! Genuine balanced 33→4 real Mellin transform and its physical pole.
The original two-vertex integral reduces to D22pp/16x12²; its real
transform is absolutely convergent on the open positive slot strip.
This is only the selected scalar topology, before original couplings. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

def actualProfile(w:Weights)(U V:ℝ):ℝ:=amplitudeScale w/16*profile w U V

theorem absolute_transform(b:RealStrip):
 Integrable (Mixed.weighted b (actualProfile b.w)) pairs ∧
 (∫uv,Mixed.weighted b (actualProfile b.w) uv ∂pairs)=
 gammaSix (rise b .ab)*(mellinConstant b.w/(16*delta b .ab)):=by
 have E(uv:Pair):Mixed.weighted b (actualProfile b.w) uv=amplitudeScale b.w/16*Mixed.weighted b (profile b.w) uv:=by unfold Mixed.weighted actualProfile;ring
 constructor
 · exact ((Mixed.weighted_profile_L1 b).const_mul _).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_const_mul,actual_gamma_raised]
   change amplitudeScale b.w/16*transform b=_
   rw [show amplitudeScale b.w/16*transform b=(amplitudeScale b.w*transform b)/16 by ring,actual_unequal_mellin_coefficient]
   field_simp [(delta_pos b .ab).ne']

structure Strip where
 p:ℝ
 hp:3≤p
 S:ℝ
 T:ℝ
 U:ℝ
 hs:S<4
 ht:T<p+3
 hu:U<p+3
 sum:S+T+U=6+2*p

def base(q:Strip):RealStrip where
 w:=lowered q.p q.hp
 s:=(q.p+3-q.T)/2
 t:=(q.p+3-q.U)/2
 hs:=by linarith [q.ht]
 ht:=by linarith [q.hu]
 hk:=by dsimp [lowered];linarith [q.sum,q.hp,q.hs]
 hh:=by rw [lowered_D];dsimp [lowered];linarith [q.sum,q.hs]
 hj:=by rw [lowered_D];dsimp [lowered];linarith [q.hu]
 hl:=by rw [lowered_D];dsimp [lowered];linarith [q.ht]

theorem physical_slots(q:Strip):
 delta (base q) .ab=(4-q.S)/2 ∧ delta (base q) .ac=(q.p+3-q.T)/2 ∧
 delta (base q) .ae=(q.p+3-q.U)/2 ∧ delta (base q) .bc=(q.p+3-q.U)/2 ∧
 delta (base q) .be=(q.p+3-q.T)/2 ∧ delta (base q) .ce=(2*q.p-q.S)/2:=by
 unfold delta base RealStrip.h RealStrip.j RealStrip.k RealStrip.l
 simp only [lowered_D];unfold lowered;dsimp
 exact ⟨by linarith [q.sum],by ring,trivial,by ring,trivial,by linarith [q.sum]⟩

lemma actual_coeff{p:ℝ}(hp:3≤p):mellinConstant (lowered p hp)=π^2/(2*Gamma p):=by
 unfold mellinConstant Weights.gammaNorm
 rw [lowered_D];unfold lowered;dsimp
 rw [show p+2-2=p by ring,show Gamma 2=1 by simpa using Gamma_nat_eq_factorial 1]
 have F:=Gamma_pos_of_pos (show 0<p by linarith)
 field_simp [F.ne'] <;>ring

def bareAmplitude(p S:ℝ):ℝ:=π^2/(16*Gamma p*(4-S))

theorem actual_physical_transform(q:Strip):
 Integrable (Mixed.weighted (base q) (actualProfile (lowered q.p q.hp))) pairs ∧
 (∫uv,Mixed.weighted (base q) (actualProfile (lowered q.p q.hp)) uv ∂pairs)=
 gammaSix (rise (base q) .ab)*bareAmplitude q.p q.S:=by
 have H:=absolute_transform (base q)
 exact ⟨H.1,by
  change (∫uv,Mixed.weighted (base q) (actualProfile (base q).w) uv ∂pairs)=_
  rw [H.2,(physical_slots q).1]
  change _*(mellinConstant (lowered q.p q.hp)/(16*((4-q.S)/2)))=_
  rw [actual_coeff];unfold bareAmplitude;field_simp [show 4-q.S≠0 by linarith [q.hs],(Gamma_pos_of_pos (show 0<q.p by linarith [q.hp])).ne'] <;>ring⟩

theorem true_residue{p:ℝ}(hp:3≤p):Tendsto (fun S:ℝ=>(4-S)*bareAmplitude p S) (𝓝[<] 4) (𝓝 (π^2/(16*Gamma p))) :=by
 apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<4 at hS;unfold bareAmplitude
 field_simp [(Gamma_pos_of_pos (show 0<p by linarith [hp])).ne',show 4-S≠0 by linarith]

#print axioms actual_physical_transform
#print axioms true_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
