import AdS5CFT4.Perturbative.KonishiSOvCornerContinuity
import AdS5CFT4.Perturbative.KonishiSOvResonantRemainder

/-! Conditional physical first-resonance bottom determinant. The
non-corner moment array is supplied by the actual regularized QSC
prescription at this resonance; its uniform geometric tail and
each entry's regular limit are explicit physical hypotheses.
The corner is the genuine lowest Q-moment previously derived. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiSOv
open Real Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def physicalFirstBottom(Q T:ℝ→ShiftedQ)(p:ℕ)(g:ℝ)(A:ℝ→InfiniteMatrix)(ε:ℝ):ℂ:=
  physicalBottomLimit (fun i j=>if i=0 ∧ j=0 then rawMoment (Q ε) (T ε) g p 0 0 else A ε i j)

theorem actual_first_bottom_residue(Q T:ℝ→ShiftedQ)(p:ℕ){g:ℝ}(G:0<g)(U V:ℝ→ℂ)(U0 V0:ℂ)
    (HU:Tendsto U (𝓝[<] 0) (𝓝 U0))(HV:Tendsto V (𝓝[<] 0) (𝓝 V0))
    {C:ℝ}(C0:0≤C)
    (D:∀ᶠ ε:ℝ in 𝓝[<] 0,
      (∀a,Integrable (firstResidual Q T p g U V ε a)) ∧
      Summable (fun a:ℕ=>∫u:ℝ,‖firstResidual Q T p g U V ε a u‖) ∧
      residualMass Q T p g U V ε≤C)
    (A:ℝ→InfiniteMatrix)(H:InfiniteMatrix){r B:ℝ}(R:0≤r)(R1:r<1)(B0:0≤B)
    (Z:∀ε:ℝ,A ε 0 0=0)
    (P:∀i j,Tendsto (fun ε=>A ε i j) (𝓝[<] 0) (𝓝 (H i j)))
    (W:∀ᶠ ε:ℝ in 𝓝[<] 0,∀i j,‖A ε i j‖≤B*r^(i+j)):
    Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*physicalFirstBottom Q T p g A ε) (𝓝[<] 0)
      (𝓝 ((-2*Complex.I*(g:ℂ)^(2*p+2)*V0)*physicalBottomLimit (tailMatrix H))):=by
  have L:=actual_corner_residue _ H _ _ R R1 B0 P W
    (actual_lowest_first_residue Q T p G U V U0 V0 HU HV C0 D)
  apply L.congr
  intro ε
  unfold physicalFirstBottom
  have J:cornerShift (A ε) (rawMoment (Q ε) (T ε) g p 0 0)=
      (fun i j=>if i=0 ∧ j=0 then rawMoment (Q ε) (T ε) g p 0 0 else A ε i j):=by
    funext i j
    by_cases X:i=0 ∧ j=0
    · rcases X with ⟨rfl,rfl⟩;simp [cornerShift,Z ε]
    · simp [cornerShift,X]
  rw [J]

/-- Actual Γ cancellation factor with the first resonance approached
from below. The normalized bottom in the source is bottomNorm·B_p. -/
def firstNormFactor(p g ε:ℝ):ℝ:=
  tension g*ep*Gamma (p-1)*Gamma (p+1)*resonanceDim p ε*((resonanceDim p ε)^2-4)/
    (2*sqrt ((resonanceDim p ε)^2-1)*Gamma (1-ε)*plusG p (resonanceDim p ε))

theorem first_norm_factor(p g ε:ℝ)(P:1<p)(G:0<g)(E:ε<0)(E1:-1/2<ε):
    bottomNorm p (resonanceDim p ε) g=(-2*ε)*firstNormFactor p g ε:=by
  have H:0< -ε:=by linarith
  have D:3<resonanceDim p ε:=by unfold resonanceDim;linarith
  have S:0<(resonanceDim p ε)^2-1:=by nlinarith
  have J:0<p+1+resonanceDim p ε/2:=by linarith
  have T:Gamma (1-ε)= -ε*Gamma (-ε):=by
    rw [show 1-ε= -ε+1 by ring,Gamma_add_one H.ne']
  unfold bottomNorm firstNormFactor minusG plusG
  rw [show p+1-resonanceDim p ε/2= -ε by unfold resonanceDim;ring,T]
  field_simp [(Gamma_pos_of_pos H).ne',(Gamma_pos_of_pos J).ne',
    (sqrt_pos.mpr S).ne',H.ne',E.ne] <;>ring

theorem firstNormFactor_cont(p g:ℝ)(P:1<p):ContinuousAt (firstNormFactor p g) 0:=by
  have D:Continuous (resonanceDim p):=by unfold resonanceDim;fun_prop
  have A:ContinuousAt (fun ε:ℝ=>Gamma (1-ε)) 0:=by
    have E:ContinuousAt Gamma (1-(0:ℝ)):=(hasDerivAt_Gamma_of_pos (by norm_num)).continuousAt
    exact E.comp (f:=fun ε:ℝ=>1-ε) (by fun_prop)
  have J:0<p+1+resonanceDim p 0/2:=by unfold resonanceDim;linarith
  have B:ContinuousAt (fun ε:ℝ=>plusG p (resonanceDim p ε)) 0:=by
    unfold plusG
    exact (hasDerivAt_Gamma_of_pos J).continuousAt.comp (f:=fun ε:ℝ=>p+1+resonanceDim p ε/2) (by unfold resonanceDim;fun_prop)
  have C:Continuous (fun ε:ℝ=>sqrt ((resonanceDim p ε)^2-1)):=by unfold resonanceDim;fun_prop
  have E:Continuous (fun ε:ℝ=>tension g*ep*Gamma (p-1)*Gamma (p+1)*resonanceDim p ε*((resonanceDim p ε)^2-4)):=by unfold resonanceDim;fun_prop
  have S:0<(resonanceDim p 0)^2-1:=by unfold resonanceDim;nlinarith
  unfold firstNormFactor
  apply E.continuousAt.div (((C.continuousAt.const_mul (2:ℝ)).mul A).mul B)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ)≠0) (sqrt_pos.mpr S).ne')
    (Gamma_pos_of_pos (by norm_num:0<1-(0:ℝ))).ne') (Gamma_pos_of_pos J).ne'

theorem actual_normalized_first_bottom(p g:ℝ)(P:1<p)(G:0<g)(F:ℝ→ℂ)(R:ℂ)
    (L:Tendsto (fun ε:ℝ=>((-2*ε:ℝ):ℂ)*F ε) (𝓝[<] 0) (𝓝 R)):
    Tendsto (fun ε:ℝ=>bottomNorm p (resonanceDim p ε) g*(F ε).re) (𝓝[<] 0)
      (𝓝 (firstNormFactor p g 0*R.re)):=by
  have U:Tendsto (fun ε:ℝ=>(-2*ε)*(F ε).re) (𝓝[<] 0) (𝓝 R.re):=by
    simpa only [Function.comp_def,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      (Complex.continuous_re.continuousAt.tendsto.comp L)
  have V:=((firstNormFactor_cont p g P).tendsto.mono_left nhdsWithin_le_nhds).mul U
  apply V.congr'
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (show -1/2<(0:ℝ) by norm_num)),self_mem_nhdsWithin] with ε E1 E
  change firstNormFactor p g ε*((-2*ε)*(F ε).re)=_
  rw [first_norm_factor p g ε P G E E1]
  ring

#print axioms actual_first_bottom_residue
#print axioms actual_normalized_first_bottom
end AdS5CFT4.Perturbative.KonishiSOv
