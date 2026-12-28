import AdS5CFT4.Localization.WilsonOpenRational
import AdS5CFT4.Perturbative.BETHEFiniteGRapidityJet
/-! Soft real physical momentum at fixed finite coupling: actual
amplitude/p→g and first rational reflection phase is cubic.
This is a different order of limits from g→0 or g→∞ at fixed p. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep
local notation "posZero" => 𝓝[>] (0:ℝ)

lemma amplitude_zero(g:ℝ):amplitude g 0=0:=by simp [amplitude,ρ]
lemma amp_zero_jet(g:ℝ):HasDerivAt (amplitude g) g 0:=by
  have A:=((Perturbative.BetheFiniteG.halfSin_jet 0).const_mul (4*g))
  have B:HasDerivAt (fun p=>1+energy g p) 0 0:=by simpa using (Perturbative.BetheFiniteG.energy_jet g 0).const_add 1
  have C:=A.div B (by simp [energy])
  have D:(fun p=>4*g*Real.sin (p/2)/(1+energy g p))=amplitude g:=by funext p;unfold amplitude ρ;ring
  change HasDerivAt (fun p=>4*g*Real.sin (p/2)/(1+energy g p)) _ 0 at C
  rw [D] at C
  convert C using 1
  simp [energy]
  ring
lemma amplitude_soft(g:ℝ):Tendsto (fun p=>amplitude g p/p) posZero (𝓝 g):=by
  simpa only [zero_add,amplitude_zero,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm] using (amp_zero_jet g).tendsto_slope_zero_right
lemma amplitude_lim(g:ℝ):Tendsto (amplitude g) posZero (𝓝 0):=by
  have H:ContinuousAt (amplitude g) 0:=(amp_zero_jet g).continuousAt
  simpa only [amplitude_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
lemma sin_soft:Tendsto (fun p:ℝ=>Real.sin p/p) posZero (𝓝 1):=by
  simpa [div_eq_mul_inv,mul_comm] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right

lemma arctan_dslope_zero:dslope Real.arctan 0 0=1:=by rw [dslope_same,(Real.hasDerivAt_arctan 0).deriv];norm_num
lemma arctan_dslope_cont:ContinuousAt (dslope Real.arctan 0) 0:=continuousAt_dslope_same.mpr (Real.hasDerivAt_arctan 0).differentiableAt
lemma arctan_exact(t:ℝ):Real.arctan t=t*dslope Real.arctan 0 t:=by
  by_cases T:t=0
  · simp [T]
  · rw [dslope_of_ne _ T,slope,smul_eq_mul,vsub_eq_sub,sub_zero,Real.arctan_zero,sub_zero]
    field_simp

lemma Q_components(g p:ℝ):(Q g p).re=1+(amplitude g p)^2*Real.cos p ∧
    (Q g p).im= -(amplitude g p)^2*Real.sin p:=by
  have A:Q g p=1+(amplitude g p:ℂ)^2*phase (-p):=by
    unfold Q
    change 1+((amplitude g p:ℂ)*phase (-(p/2)))^2=_
    rw [mul_pow,phase_nat_power,show ((2:ℕ):ℝ)*(-(p/2))= -p by norm_num;ring]
  rw [A,Perturbative.BetheFiniteG.phase_components_real,Real.cos_neg,Real.sin_neg]
  rw [←Complex.ofReal_pow]
  constructor <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im] <;> ring

def ratArg(g p:ℝ):ℝ:=(Q g p).im/(Q g p).re
lemma ratArg_soft(g:ℝ):Tendsto (fun p=>ratArg g p/p^3) posZero (𝓝 (-g^2)):=by
  have A:=((amplitude_soft g).pow 2).mul sin_soft
  have B: Tendsto (fun p=>1+(amplitude g p)^2*Real.cos p) posZero (𝓝 1):=by
    have C: Tendsto Real.cos posZero (𝓝 (Real.cos 0)):=Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have D:=(((amplitude_lim g).pow 2).mul C).const_add 1
    norm_num at D
    exact D
  have H:=A.neg.div B one_ne_zero
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  unfold ratArg
  rw [(Q_components g p).1,(Q_components g p).2]
  have K:0<(Q g p).re:=(ratGap_pos g).trans_le (Q_re g p)
  have U:1+amplitude g p^2*Real.cos p≠0:=by rw [←(Q_components g p).1];exact K.ne'
  have P0:0<p:=P
  change -((amplitude g p/p)^2*(Real.sin p/p))/(1+amplitude g p^2*Real.cos p)=_
  field_simp [U,ne_of_gt P0]
  

lemma ratArg_limit(g:ℝ):Tendsto (ratArg g) posZero (𝓝 0):=by
  have D:Tendsto (fun p:ℝ=>p) posZero (𝓝 0):=nhdsWithin_le_nhds
  have H:=(ratArg_soft g).mul (D.pow 3)
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  exact div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt P))

theorem actual_rat_soft(g:ℝ):Tendsto (fun p=>rat g p/p^3) posZero (𝓝 (4*g^2)):=by
  have A:=arctan_dslope_cont.tendsto.comp (ratArg_limit g)
  rw [arctan_dslope_zero] at A
  have H:=((ratArg_soft g).mul A).const_mul (-4)
  have E:(-4:ℝ)*(-g^2*1)=4*g^2:=by ring
  rw [E] at H
  apply H.congr
  intro p
  unfold rat
  change -4*(ratArg g p/p^3*dslope Real.arctan 0 (ratArg g p))= -4*Real.arctan (ratArg g p)/p^3
  rw [arctan_exact]
  ring

#print axioms amplitude_soft
#print axioms actual_rat_soft
end AdS5CFT4.Localization.WilsonOpen
