import AdS5CFT4.Protected.MixedExchangeMellinBeta

/-! Genuine positive double Mellin transform of the mixed exchange
shape over the strict real strip s>1,t>0,s+t<2 and p≥2. The six
original external-weight Gamma factors are exposed, leaving the
simple scalar-channel pole. No inverse contour/all-channel amplitude
or full finite-N interacting CFT is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four Mellin
open scoped Topology

theorem actual_gamma_product(b:MixedStrip):mCM b*rCM b=
 Gamma (b.s-1)*Gamma b.s*Gamma b.t^2*Gamma b.k*Gamma b.l/Gamma (b.p+1):=by
 unfold mCM rCM mC MixedStrip.strip Strip.k beta
 dsimp
 have A:b.t+(2*((b.p+1)/2)-b.t)=b.p+1:=by ring
 have B:b.s-1+((b.p+1)/2-(b.s-1)-b.t+(b.p+1)/2)=b.p+1-b.t:=by ring
 have C:(b.p+1)/2-(b.s-1)-b.t+(b.p+1)/2=b.k+2:=by unfold MixedStrip.k;ring
 have D:b.s+b.t+b.l=2:=by unfold MixedStrip.l;ring
 rw [A,B,C,D,show 2*((b.p+1)/2)-b.t=b.p+1-b.t by ring,add_comm b.t b.s]
 have Hp:0<b.p+1-b.t:=by linarith [b.hp,b.hs,b.ht,b.hst]
 have H1:0<b.k+2:=by linarith [b.hk]
 have H2:0<b.s+b.t:=by linarith [b.hs,b.ht]
 field_simp [(Gamma_pos_of_pos Hp).ne',(Gamma_pos_of_pos H1).ne',(Gamma_pos_of_pos H2).ne',
   show Gamma (2:ℝ)≠0 by simp,(Gamma_pos_of_pos (show 0<b.p+1 by linarith [b.hp])).ne'] <;>ring

theorem actual_weights_L1(b:MixedStrip):Integrable (Function.uncurry (weightsM b)) (triples.prod pairs):=by
 have E:(fun a=>∫uv,weightsM b a uv ∂pairs)=ᵐ[triples] fun a=>mCM b*residualM b a.2.2 a.1 a.2.1:=cone_ae.mono (fun _ h=>actual_pair_Mellin b h)
 apply positive_fubini
 · unfold Function.uncurry weightsM shapeMixed Mellin.Q;fun_prop
 · filter_upwards [cone_ae] with a ha
   filter_upwards [uvM_positive] with uv huv
   obtain ⟨hU,hV⟩:=huv
   have h1:0<a.1:=ha.1;have h2:0<a.2.1:=ha.2.1;have h3:0<a.2.2:=ha.2.2;unfold weightsM shapeMixed Mellin.Q;positivity
 · filter_upwards [E,cone_ae] with a E' ha
   have h1:0<a.1:=ha.1;have h2:0<a.2.1:=ha.2.1;have h3:0<a.2.2:=ha.2.2
   rw [E'];apply mul_pos (mCM_pos b);unfold residualM Mellin.P;positivity
 · rw [integral_congr_ae E,integral_const_mul,actual_triple_Mellin];exact mul_pos (mCM_pos b) (rCM_pos b)

def mixedTransform(b:MixedStrip):ℝ:=∫uv:Pair,uv.1^(b.s-1)*uv.2^(b.t-1)*mixedProfile b.p uv.1 uv.2 ∂pairs

theorem actual_mixed_transform(b:MixedStrip):mixedTransform b=
 Gamma (b.s-1)*Gamma b.s*Gamma b.t^2*Gamma b.k*Gamma b.l/Gamma (b.p+1):=by
 have R(uv:Pair):uv.1^(b.s-1)*uv.2^(b.t-1)*mixedProfile b.p uv.1 uv.2=∫a,weightsM b a uv ∂triples:=by
  unfold mixedProfile weightsM
  calc _=(uv.1^(b.s-1)*uv.2^(b.t-1)/uv.1)*(∫a,shapeMixed b.p uv.1 uv.2 a ∂triples):=by ring
       _=∫a,(uv.1^(b.s-1)*uv.2^(b.t-1)/uv.1)*shapeMixed b.p uv.1 uv.2 a ∂triples:=by rw [integral_const_mul]
       _=_:=by apply integral_congr_ae;filter_upwards with a;ring
 unfold mixedTransform;simp_rw [R]
 rw [←integral_integral_swap (actual_weights_L1 b),integral_congr_ae (cone_ae.mono (fun _ h=>actual_pair_Mellin b h)),
   integral_const_mul,actual_triple_Mellin,actual_gamma_product]

def externalGamma(b:MixedStrip):ℝ:=Gamma b.s^2*Gamma b.t^2*Gamma b.k*Gamma b.l
def barePole(p s:ℝ):ℝ:=π^2/(8*(p-1)*Gamma p*(s-1))

theorem actual_selected_mellin_pole(b:MixedStrip):
 π^2*b.p/(8*(b.p-1))*mixedTransform b=barePole b.p b.s*externalGamma b:=by
 rw [actual_mixed_transform,Gamma_add_one (show b.p≠0 by linarith [b.hp])]
 have h:0<b.s-1:=by linarith [b.hs]
 have E:=Gamma_add_one h.ne'
 rw [sub_add_cancel] at E
 unfold barePole externalGamma
 rw [E]
 field_simp [h.ne',show b.p≠0 by linarith [b.hp],show b.p-1≠0 by linarith [b.hp],(Gamma_pos_of_pos (show 0<b.p by linarith [b.hp])).ne'] <;>ring

theorem actual_pole_residue{p:ℝ}(hp:2≤p):Tendsto (fun s:ℝ=>(s-1)*barePole p s) (𝓝[>] 1) (𝓝 (π^2/(8*(p-1)*Gamma p))) :=by
 apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with s hs
 have h:1<s:=hs
 unfold barePole;field_simp [show s-1≠0 by linarith,show p-1≠0 by linarith,(Gamma_pos_of_pos (show 0<p by linarith)).ne'] <;>ring
#print axioms actual_weights_L1
#print axioms actual_mixed_transform
#print axioms actual_selected_mellin_pole
#print axioms actual_pole_residue
end AdS5CFT4.Protected.Witten.MixedExchange
