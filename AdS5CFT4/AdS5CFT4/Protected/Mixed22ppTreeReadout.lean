import AdS5CFT4.Protected.Mixed22ppBareBridge
import AdS5CFT4.Protected.Mixed22ppAngularBridge

/-! Final selected 22pp tree readout: the entire rational Mellin
answer from the reduced IIB action agrees with the independent
superconformal Ward shift representation. Each channel's actual
real integral is separately normalized and absolutely integrable
on its own strict strip. The algebraic sum is compared away from
the physical poles, with no nonexistent common strip, no
unproved complex inverse Mellin contour, and no claim about
finite-N interacting or all-λ nonperturbative CFT. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.SourceBridge
open Real MeasureTheory Filter
open AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Mandelstam
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22 (spinExternal)
open AdS5CFT4.Protected.Witten.MixedExchange (charge)
open RelativeAction

lemma p_charge(q:Mandelstam):(charge q.n:ℝ)=q.p:=by unfold charge Mandelstam.p;push_cast;rfl

-- Each of these functions is a positive or signed *actual* coefficient
-- of the corresponding separately solved Witten graph.
def sc0(A:ℝ)(q:Mandelstam)(sig tau:ℝ):ℝ:=S222 A*S2pp A q.p*spinExternal q.n*((sig+tau-1/3)/2)
def sv0(A:ℝ)(q:Mandelstam)(sig tau:ℝ):ℝ:=V22 A*Vpp A q.p*spinExternal q.n*(2*(sig-tau))
def st0(A:ℝ)(q:Mandelstam):ℝ:=(T A)^2/2*spinExternal q.n
def tc0(A:ℝ)(q:Mandelstam)(sig tau:ℝ):ℝ:=(S2pp A q.p)^2*spinExternal q.n*
 ((sig+(q.p-1)*sig*tau-(q.p-1)/(q.p+1)*sig^2)/q.p)
def tv0(A:ℝ)(q:Mandelstam)(sig tau:ℝ):ℝ:=(V2p A q.p)^2*spinExternal q.n*
 (q.p/(q.p-1)*(sig-sig*tau-(q.p-2)/(q.p+2)*sig^2))
def tt0(A:ℝ)(q:Mandelstam)(sig:ℝ):ℝ:=(T A)^2/2*spinExternal q.n*sig^2

def combine3(F G H:ℝ→ℝ→ℝ)(r s t:ℝ)(U V:ℝ):ℝ:=r*F U V+s*G U V+t*H U V
lemma measured_combine3(b0:RealStrip)(F G H:ℝ→ℝ→ℝ)(r s t:ℝ)
 (hF:Integrable (Mixed.weighted b0 F) pairs)(hG:Integrable (Mixed.weighted b0 G) pairs)
 (hH:Integrable (Mixed.weighted b0 H) pairs):
 Integrable (Mixed.weighted b0 (combine3 F G H r s t)) pairs ∧
 (∫uv,Mixed.weighted b0 (combine3 F G H r s t) uv ∂pairs)=
 r*(∫uv,Mixed.weighted b0 F uv ∂pairs)+s*(∫uv,Mixed.weighted b0 G uv ∂pairs)+t*(∫uv,Mixed.weighted b0 H uv ∂pairs):=by
 have E(uv:Pair):Mixed.weighted b0 (combine3 F G H r s t) uv=
  r*Mixed.weighted b0 F uv+s*Mixed.weighted b0 G uv+t*Mixed.weighted b0 H uv:=by unfold Mixed.weighted combine3;ring
 have U:=hF.const_mul r;have V:=hG.const_mul s;have W:=hH.const_mul t
 constructor
 · exact ((U.add V).add W).congr (Eventually.of_forall fun uv=>(E uv).symm)
 · simp_rw [E]
   have J:=integral_add (U.add V) W
   have K:=integral_add U V
   simp only [Pi.add_apply,integral_const_mul] at J K
   rw [J,K]

def sChannelProfile(A:ℝ)(q:Mandelstam)(h:q.sDomain)(sig tau:ℝ):ℝ→ℝ→ℝ:=
 combine3 (Pair22.actualProfile (Pair22.lowered (q.pair22 h).p (q.pair22 h).hp))
 ((Pair22.vectorTerms q.n).shapes (Pair22.base (q.pair22 h)).w)
 ((Pair22.tensorTerms q.n).shapes (Pair22.base (q.pair22 h)).w)
 (sc0 A q sig tau) (sv0 A q sig tau) (st0 A q)

theorem direct_real_transform(A:ℝ)(q:Mandelstam)(h:q.sDomain)(sig tau:ℝ):
 Integrable (Mixed.weighted (Pair22.base (q.pair22 h)) (sChannelProfile A q h sig tau)) pairs ∧
 (∫uv,Mixed.weighted (Pair22.base (q.pair22 h)) (sChannelProfile A q h sig tau) uv ∂pairs)=
 gammaSix (rise (Pair22.base (q.pair22 h)) .ab)*
 (sScalar A q.n (a q) sig tau+sVector A q.n (a q) (c q) (d q) sig tau+sTensor A q.n (a q) (c q) (d q)):=by
 have F:=Pair22.actual_physical_transform (q.pair22 h)
 have hp':(q.pair22 h).p=Witten.Graviton.MixedTensor.pval q.n:=rfl
 have G:=Pair22.actual_vector_transform q.n (q.pair22 h) hp'
 have H:=Pair22.actual_tensor_transform q.n (q.pair22 h) hp'
 have E:=measured_combine3 (Pair22.base (q.pair22 h)) _ _ _ (sc0 A q sig tau) (sv0 A q sig tau) (st0 A q) F.1 G.1 H.1
 refine ⟨E.1,?_⟩
 unfold sChannelProfile
 -- Base weight is definitionally the actual lowered weight.
 change _=_
 rw [E.2,F.2,G.2,H.2]
 change sc0 A q sig tau*(gammaSix (rise (Pair22.base (q.pair22 h)) .ab)*Pair22.bareAmplitude q.p q.S)+_+_=_
 rw [s_scalar_actual q h,s_vector_actual q h,s_tensor_actual q h]
 unfold sc0 sv0 st0 sScalar sVector sTensor
 rw [p_charge q];ring

def crossedChannelProfile(A:ℝ)(q:Mandelstam)(sig tau:ℝ):ℝ→ℝ→ℝ:=
 combine3 (Mixed.scalarProfile q.n) (Mixed.vectorProfile q.n) (Mixed.tensorProfile q.n)
 (tc0 A q sig tau) (tv0 A q sig tau) (tt0 A q sig)

theorem crossed_t_real_transform(A:ℝ)(q:Mandelstam)(h:q.tDomain)(sig tau:ℝ):
 Integrable (Mixed.weighted (Mixed.baseStrip (q.pair2pT h)) (crossedChannelProfile A q sig tau)) pairs ∧
 (∫uv,Mixed.weighted (Mixed.baseStrip (q.pair2pT h)) (crossedChannelProfile A q sig tau) uv ∂pairs)=
 Mixed.fullGamma (q.pair2pT h)*
 (tScalar A q.n (c q) sig tau+tVector A q.n (a q) (c q) (d q) sig tau+tTensor A q.n (a q) (b q) (c q) (d q) sig):=by
 have F:=Mixed.actual_scalar_transform (q.pair2pT h)
 have G:=Mixed.actual_vector_transform (q.pair2pT h)
 have H:=Mixed.actual_tensor_transform (q.pair2pT h)
 have E:=measured_combine3 (Mixed.baseStrip (q.pair2pT h)) _ _ _ (tc0 A q sig tau) (tv0 A q sig tau) (tt0 A q sig) F.1 G.1 H.1
 refine ⟨E.1,?_⟩
 unfold crossedChannelProfile
 change (∫ uv,Mixed.weighted (Mixed.baseStrip (q.pair2pT h)) (combine3 (Mixed.scalarProfile (q.pair2pT h).n) (Mixed.vectorProfile (q.pair2pT h).n) (Mixed.tensorProfile (q.pair2pT h).n) (tc0 A q sig tau) (tv0 A q sig tau) (tt0 A q sig)) uv ∂pairs)=_
 rw [E.2,F.2,G.2,H.2,t_scalar_actual q h,t_vector_actual q h,t_tensor_actual q h]
 unfold tc0 tv0 tt0 tScalar tVector tTensor
 rw [p_charge q];ring

theorem crossed_u_real_transform(A:ℝ)(q:Mandelstam)(h:q.uDomain)(sig tau:ℝ):
 Integrable (Mixed.weighted (Mixed.baseStrip (q.pair2pU h)) (crossedChannelProfile A q tau sig)) pairs ∧
 (∫uv,Mixed.weighted (Mixed.baseStrip (q.pair2pU h)) (crossedChannelProfile A q tau sig) uv ∂pairs)=
 Mixed.fullGamma (q.pair2pU h)*
 (tScalar A q.n (d q) tau sig+tVector A q.n (a q) (d q) (c q) tau sig+tTensor A q.n (a q) (b q) (d q) (c q) tau):=
 crossed_t_real_transform A (swapTU q) (swap_domain q h) tau sig

def physicalFull(N:ℕ)(q:Mandelstam)(sig tau:ℝ):ℝ:=
 fullSource (A N) q.n (a q) (b q) (c q) (d q) sig tau

/-- The complete rational tree answer with actual D3 prefactor.
This is a direct relative/absolute coefficient agreement between
the source-reduced IIB tree action and the independent Ward
difference operator applied to the conventional reduced seed. -/
theorem complete_tree_RZ{N:ℕ}(hN:0<N)(q:Mandelstam)(hs:q.S≠2)(ht:q.T≠q.p)(hu:q.U≠q.p)(sig tau:ℝ):
 physicalFull N q sig tau=
 2*q.p*(q.p-1)/(Gamma q.p*(N:ℝ)^2)*
 AdS5CFT4.SUSY.MixedWardMellin.reduced (a q) (b q) (c q) (d q) tau sig:=by
 have ⟨hsum,hB⟩:=slot_sum q
 have ha:a q≠1:=by intro E;unfold a at E;apply hs;linarith
 have hc:c q≠1:=by intro E;unfold c at E;apply ht;linarith
 have hd:d q≠1:=by intro E;unfold d at E;apply hu;linarith
 have hb:b q=a q+(charge q.n:ℝ)-2:=by rw [p_charge q];exact hB
 have hD:d q=2-a q-c q:=by linarith
 unfold physicalFull
 rw [physical_full_RZ (Apos hN) q.n _ _ _ _ _ _ hb hD ha hc hd]
 unfold A
 rw [absolute_scale N q.n hN,p_charge q]
 ring
#print axioms direct_real_transform
#print axioms crossed_t_real_transform
#print axioms crossed_u_real_transform
#print axioms complete_tree_RZ
end AdS5CFT4.Protected.MixedQuartic.SourceBridge
