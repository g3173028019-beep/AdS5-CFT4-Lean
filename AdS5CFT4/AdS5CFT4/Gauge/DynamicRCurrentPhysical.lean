import AdS5CFT4.Gauge.DynamicRCurrentPole
import AdS5CFT4.Gauge.DynamicRCurrentBoundary
/-! Absolute physical time/charge normalization of the genuine
mixed-boundary pole. The actual finite-part response is obtained
from the already verified original 5d Maxwell current with the
UV log counterterm. This is a weak-gauged boundary deformation,
not a pole of the ungauged SU(N) SYM current. -/
noncomputable section
namespace AdS5CFT4.Gauge.DynamicRCurrent
open Complex Real Filter Set
open AdS5CFT4.Gauge.RNVector.Hot
open AdS5CFT4.Moduli Charge
open scoped Topology

def sig0(L H G:ℝ):ℝ:=H*L/(16*Real.pi*G)
def coupling(L G:ℝ):ℝ:=L^3/(16*Real.pi*G)

theorem neutral_temperature {L H:ℝ}(hl:0<L)(hH:0<H):0<Tcharged L H 0:=by
  unfold Tcharged
  simp
  positivity
theorem neutral_geometry {L H:ℝ}(hl:0<L)(hH:0<H)(ht:0<Tcharged L H 0):
    geometry L H 0 hl hH ht=neutral:=by
  unfold geometry neutral
  simp

theorem freq_inverse {L H:ℝ}(hl:0<L)(hH:0<H)(l:ℂ):
    freq L H l*(L:ℂ)^2/(H:ℂ)=l:=by
  unfold freq
  field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hH.ne'] <;>ring

theorem normalized_sigma {L H G:ℝ}(hl:0<L)(hH:0<H)(hG:0<G){l:ℂ}
    (hl0:l≠0)(hs:source neutral l≠0):
    retardedSigma neutral L H G (freq L H l)=(sig0 L H G:ℝ)*cond l:=by
  unfold retardedSigma
  rw [freq_inverse hl hH l]
  unfold response finiteK normJ freq sig0 cond
  rw [zero_beta]
  push_cast
  field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hH.ne',ofReal_ne_zero.mpr hG.ne',
    hl0,hs,ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

theorem normalized_D3 {L H G:ℝ}(hl:0<L)(hH:0<H)(hG:0<G)(N:ℕ)
    (flux:Real.pi*L^3/(8*G)=(N:ℝ)^2/4):
    sig0 L H G=(N:ℝ)^2*(H/(Real.pi*L^2))/(8*Real.pi) ∧
    coupling L G=(N:ℝ)^2/(8*Real.pi^2):=by
  have E:(N:ℝ)^2=Real.pi*L^3/(2*G):=by
    field_simp [hG.ne'] at flux ⊢
    linarith
  rw [E]
  unfold sig0 coupling
  constructor <;>field_simp [hl.ne',hG.ne',Real.pi_ne_zero] <;>ring

private theorem re_neg_mul {x:ℝ}{z:ℂ}(hx:0<x)(hz:0<z.re):
    ((-(x:ℂ))*z).re<0:=by
  rw [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hz
private theorem re_pos_mul {x:ℝ}{z:ℂ}(hx:0<x)(hz:z.re<0):
    ((x:ℂ)*z).re<0:=by
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_neg_of_pos_of_neg hx hz

set_option maxHeartbeats 500000 in
/-- Actual physical pole near zero gauge coupling. Nonzero negative
real part and nonzero original UV source for all sufficiently
small positive e_b² follow from the true complex implicit branch;
there is no asserted all-coupling dispersion or global spectrum. -/
theorem physical_relaxation {L H G:ℝ}(hl:0<L)(hH:0<H)(hG:0<G):
    ∃ l:ℂ→ℂ, l 0=0 ∧
      HasDerivAt (fun u:ℂ=>freq L H (l ((coupling L G:ℝ)*u))) (-(sig0 L H G:ℝ)) 0 ∧
      (∀ᶠ u:ℝ in 𝓝[>] (0:ℝ),
        let freqDim:=l (coupling L G*u:ℝ)
        let s:=freq L H freqDim
        s≠0 ∧ s.re<0 ∧ good neutral freqDim ∧ source neutral freqDim≠0 ∧
        (∀x j,boundaryEq u s 1 (retardedSigma neutral L H G s*eAmplitude s 1) x j=0) ∧
        Tendsto (fun r=>subtractedJ neutral L H G 0 freqDim r/(potential neutral H freqDim r/(L:ℂ)))
          atTop (𝓝 (response neutral L H G freqDim))):=by
  obtain ⟨l,l0,dl,near,_⟩:=relaxation_branch
  have k:0<coupling L G:=by unfold coupling;positivity
  have t:0<H/L^2:=by positivity
  have D:HasDerivAt (fun u:ℂ=>(coupling L G:ℝ)*u) (coupling L G:ℝ) 0:=by
    simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (coupling L G:ℂ))
  have LL:HasDerivAt (fun u:ℂ=>l ((coupling L G:ℝ)*u)) (-(coupling L G:ℝ)) 0:=by
    apply (dl.comp_of_eq 0 D (by simp)).congr_deriv
    ring
  have DD:HasDerivAt (fun u:ℂ=>freq L H (l ((coupling L G:ℝ)*u))) (-(sig0 L H G:ℝ)) 0:=by
    unfold freq
    apply ((LL.const_mul (H:ℂ)).div_const ((L:ℂ)^2)).congr_deriv
    unfold sig0 coupling
    push_cast
    field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hG.ne',ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  have V:Tendsto (fun u:ℝ=>((coupling L G*u:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have K:Tendsto (fun u:ℝ=>coupling L G*u) (𝓝 0) (𝓝 (coupling L G*0)):=
      continuous_const.mul continuous_id |>.continuousAt.tendsto
    rw [mul_zero] at K
    exact continuous_ofReal.continuousAt.tendsto.comp (K.mono_left nhdsWithin_le_nhds)
  have T:Tendsto l (𝓝 0) (𝓝 0):=by simpa [l0] using dl.continuousAt.tendsto
  have N:Tendsto (fun u:ℝ=>l (coupling L G*u:ℝ)) (𝓝[>] 0) (𝓝 0):=T.comp V
  have C0:ContinuousAt cond 0:=cond_smooth.continuousAt
  have cp:∀ᶠ z:ℂ in 𝓝 0,0<(cond z).re:=by
    have U:=continuous_re.continuousAt.tendsto.comp C0.tendsto
    rw [center_cond,one_re] at U
    exact U.eventually (Ioi_mem_nhds zero_lt_one)
  have ht:=neutral_temperature hl hH
  have uv:=actual_boundary_response (G:=G) hl hH ht
  dsimp only at uv
  rw [neutral_geometry hl hH ht] at uv
  refine ⟨l,l0,DD,?_⟩
  filter_upwards [V.eventually near,N.eventually cp,N.eventually uv,self_mem_nhdsWithin] with u hn cp' U (up:0<u)
  dsimp only
  let freqDim:=l (coupling L G*u:ℝ)
  let s:=freq L H freqDim
  have eq:freqDim+((coupling L G*u:ℝ):ℂ)*cond freqDim=0:=hn.2.2
  have eq2:freqDim= -((coupling L G*u:ℝ):ℂ)*cond freqDim:=by linear_combination eq
  have lr:freqDim.re<0:=by
    rw [eq2]
    have H:0<coupling L G*u:=mul_pos k up
    exact re_neg_mul H cp'
  have ln:freqDim≠0:=by intro H;rw [H,zero_re] at lr;linarith
  have sn:s≠0:=by unfold s freq;exact div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hH.ne') ln) (pow_ne_zero _ (ofReal_ne_zero.mpr hl.ne'))
  have sr:s.re<0:=by
    have E:s=((H/L^2:ℝ):ℂ)*freqDim:=by unfold s freq;push_cast;ring
    rw [E]
    exact re_pos_mul t lr
  have S:=normalized_sigma hl hH hG ln hn.2.1
  have mix:s+(u:ℝ)*retardedSigma neutral L H G s=0:=by
    rw [show s=freq L H freqDim from rfl,S]
    have J:freq L H freqDim+(u:ℝ)*((sig0 L H G:ℝ)*cond freqDim)=
        (H/L^2:ℝ)*(freqDim+((coupling L G*u:ℝ):ℂ)*cond freqDim):=by
      unfold freq sig0 coupling
      push_cast
      field_simp [ofReal_ne_zero.mpr hl.ne',ofReal_ne_zero.mpr hG.ne',ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
    rw [J,eq,mul_zero]
  exact ⟨sn,sr,hn.1,hn.2.1,(actual_mixed_iff s 1 _ u sn one_ne_zero).mpr mix,U⟩

#print axioms normalized_sigma
#print axioms normalized_D3
#print axioms physical_relaxation
end AdS5CFT4.Gauge.DynamicRCurrent
