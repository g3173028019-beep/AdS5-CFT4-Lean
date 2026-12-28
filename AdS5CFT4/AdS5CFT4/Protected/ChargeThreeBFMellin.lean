import AdS5CFT4.Protected.ChargeThreeBFExchange

/-! Both genuine BF33 contact reductions give a common physical real
Mellin measure. Their differently shifted ab Gamma factors are retained
before summing; the second rational pole is not claimed to be inside
the original open strip. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open scoped Topology

def firstProfile(w:Weights)(U V:ℝ):ℝ:=amplitudeScale w/16*profile w U V

theorem absolute_first(b:RealStrip):
 Integrable (Mixed.weighted b (firstProfile b.w)) pairs ∧
 (∫uv,Mixed.weighted b (firstProfile b.w) uv ∂pairs)=gammaSix (rise (rise b .ab) .ab)*
 (mellinConstant b.w/(16*delta b .ab*(delta b .ab+1))):=by
 have E(uv:Pair):Mixed.weighted b (firstProfile b.w) uv=amplitudeScale b.w/16*Mixed.weighted b (profile b.w) uv:=by unfold Mixed.weighted firstProfile;ring
 constructor
 · exact ((Mixed.weighted_profile_L1 b).const_mul _).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E];rw [integral_const_mul,actual_double_gamma]
   change amplitudeScale b.w/16*transform b=_
   rw [show amplitudeScale b.w/16*transform b=(amplitudeScale b.w*transform b)/16 by ring,actual_unequal_mellin_coefficient]
   have H:0<delta b .ab:=delta_pos b .ab
   field_simp [H.ne',show delta b .ab+1≠0 by linarith]
   norm_num [Edge.mark]

structure Strip where
 p:ℝ
 hp:3≤p
 S:ℝ
 T:ℝ
 U:ℝ
 hs:S<2
 ht:T<p+3
 hu:U<p+3
 sum:S+T+U=6+2*p

def fourStrip(q:Strip):Pair33Four.Strip:=⟨q.p,q.hp,q.S,q.T,q.U,by linarith [q.hs],q.ht,q.hu,q.sum⟩

def base1(q:Strip):RealStrip where
 w:=lower1 q.p q.hp
 s:=(q.p+3-q.T)/2
 t:=(q.p+3-q.U)/2
 hs:=by linarith [q.ht]
 ht:=by linarith [q.hu]
 hk:=by dsimp [lower1,Pair22.lowered];linarith [q.sum,q.hp,q.hs]
 hh:=by rw [show (lower1 q.p q.hp).D=q.p+1 from Pair22.lowered_D _];dsimp [lower1,Pair22.lowered];linarith [q.sum,q.hs]
 hj:=by rw [show (lower1 q.p q.hp).D=q.p+1 from Pair22.lowered_D _];dsimp [lower1,Pair22.lowered];linarith [q.hu]
 hl:=by rw [show (lower1 q.p q.hp).D=q.p+1 from Pair22.lowered_D _];dsimp [lower1,Pair22.lowered];linarith [q.ht]

lemma strip_congr(a b:RealStrip)(W:a.w=b.w)(S:a.s=b.s)(T:a.t=b.t):a=b:=by cases a;cases b;simp_all
lemma base_rise(q:Strip):rise (base1 q) .ab=Pair33Four.base (fourStrip q):=by
 apply strip_congr
 · exact raise_once q.p q.hp
 · simp [rise,riseS,base1,Pair33Four.base,fourStrip,Edge.mark]
 · simp [rise,riseT,base1,Pair33Four.base,fourStrip,Edge.mark]

lemma first_slot(q:Strip):delta (base1 q) .ab=(2-q.S)/2:=by
 unfold delta base1 RealStrip.h
 rw [show (lower1 q.p q.hp).D=q.p+1 from Pair22.lowered_D _]
 dsimp [lower1,Pair22.lowered];linarith [q.sum]

def bareFirst(p S:ℝ):ℝ:=π^2/(8*(p-1)*Gamma p*(2-S)*(4-S))
def bareTotal(p S:ℝ):ℝ:=bareFirst p S+Pair33Four.bareAmplitude p S

def totalProfile(q:Strip)(U V:ℝ):ℝ:=firstProfile (lower1 q.p q.hp) U V+Pair33Four.actualProfile (lower2 q.p q.hp) U V

theorem actual_first_transform(q:Strip):
 Integrable (Mixed.weighted (base1 q) (firstProfile (lower1 q.p q.hp))) pairs ∧
 (∫uv,Mixed.weighted (base1 q) (firstProfile (lower1 q.p q.hp)) uv ∂pairs)=
 gammaSix (rise (Pair33Four.base (fourStrip q)) .ab)*bareFirst q.p q.S:=by
 have H:=absolute_first (base1 q)
 exact ⟨H.1,by
  change (∫uv,Mixed.weighted (base1 q) (firstProfile (base1 q).w) uv ∂pairs)=_
  rw [H.2,base_rise,first_slot]
  change _*(mellinConstant (lower1 q.p q.hp)/(16*((2-q.S)/2)*((2-q.S)/2+1)))=_
  rw [show mellinConstant (lower1 q.p q.hp)=π^2/(2*(q.p-1)*Gamma q.p) from Pair22.actual_coeff _]
  unfold bareFirst
  rw [show (2-q.S)/2+1=(4-q.S)/2 by ring]
  field_simp [show q.p-1≠0 by linarith [q.hp],show 2-q.S≠0 by linarith [q.hs],show 4-q.S≠0 by linarith [q.hs],(Gamma_pos_of_pos (show 0<q.p by linarith [q.hp])).ne'] <;>ring⟩

theorem actual_total_transform(q:Strip):
 Integrable (Mixed.weighted (base1 q) (totalProfile q)) pairs ∧
 (∫uv,Mixed.weighted (base1 q) (totalProfile q) uv ∂pairs)=
 gammaSix (rise (Pair33Four.base (fourStrip q)) .ab)*bareTotal q.p q.S:=by
 have H:=actual_first_transform q
 have J:=Pair33Four.actual_physical_transform (fourStrip q)
 have E(uv:Pair):Mixed.weighted (base1 q) (totalProfile q) uv=
  Mixed.weighted (base1 q) (firstProfile (lower1 q.p q.hp)) uv+
  Mixed.weighted (Pair33Four.base (fourStrip q)) (Pair33Four.actualProfile (lower2 q.p q.hp)) uv:=by
  unfold Mixed.weighted totalProfile lower2 base1 Pair33Four.base fourStrip;dsimp only;ring
 have J1:Integrable (Mixed.weighted (Pair33Four.base (fourStrip q)) (Pair33Four.actualProfile (lower2 q.p q.hp))) pairs:=J.1
 have J2:(∫uv,Mixed.weighted (Pair33Four.base (fourStrip q)) (Pair33Four.actualProfile (lower2 q.p q.hp)) uv ∂pairs)=gammaSix (rise (Pair33Four.base (fourStrip q)) .ab)*Pair33Four.bareAmplitude q.p q.S:=J.2
 refine ⟨(H.1.add J1).congr (Eventually.of_forall fun uv=>(E uv).symm),?_⟩
 simp_rw [E]
 rw [integral_add H.1 J1,H.2,J2]
 unfold bareTotal fourStrip;ring

/-- The actual primary BF pole (within the original real strip as a
left limit). The S=4 descendant pole of the rational expression is
not a second convergence claim for this combined strip. -/
theorem true_primary_residue{p:ℝ}(hp:3≤p):Tendsto (fun S:ℝ=>(2-S)*bareTotal p S) (𝓝[<] 2)
 (𝓝 (π^2/(16*(p-1)*Gamma p))) :=by
 let f:=fun S:ℝ=>π^2/(8*(p-1)*Gamma p*(4-S))+(2-S)*π^2/(16*Gamma p*(4-S))
 have P:0<p-1:=by linarith
 have G:0<Gamma p:=Gamma_pos_of_pos (by linarith)
 have C:ContinuousAt f 2:=by unfold f;fun_prop (disch:=first | positivity | norm_num | linarith [hp])
 have H:Tendsto f (𝓝[<] (2:ℝ)) (𝓝 (f 2)):=C.tendsto.mono_left nhdsWithin_le_nhds
 have E:∀ᶠ S:ℝ in 𝓝[<] 2,(2-S)*bareTotal p S=f S:=by
  filter_upwards [self_mem_nhdsWithin] with S hS
  change S<2 at hS;unfold bareTotal bareFirst Pair33Four.bareAmplitude f
  field_simp [show p-1≠0 by linarith,show 2-S≠0 by linarith,show 4-S≠0 by linarith,(Gamma_pos_of_pos (show 0<p by linarith)).ne'] <;>ring
 have R:=H.congr' (E.mono fun _ h=>h.symm)
 have V:f 2=π^2/(16*(p-1)*Gamma p):=by unfold f;norm_num <;>ring
 rw [V] at R;exact R

#print axioms actual_first_transform
#print axioms actual_total_transform
#print axioms true_primary_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF
