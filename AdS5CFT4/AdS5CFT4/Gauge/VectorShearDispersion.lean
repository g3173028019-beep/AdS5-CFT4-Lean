import AdS5CFT4.Gauge.VectorSourcePole
import AdS5CFT4.Gauge.VectorShearSecondMoment

/-! # Second dispersion coefficient of the true source-to-momentum pole

In λ=s/(πT), p=(k/(πT))² the coefficient of p² is −(1−log 2)/32.
This higher-gradient shear coefficient is *not* by itself the sound
relaxation time. No fit to tabulated quasinormal frequencies is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.VectorSource
open Real Set Filter VectorShear
open scoped Topology

def leadingSlope (l p : ℝ) := coulomb l p (Ktwo (1:S))
private theorem lzero : leadingSlope 0 0=Ktwo (1:S) := by
  unfold leadingSlope coulomb
  have z : LOp 0 0=0 := by unfold LOp;rw [zero_smul ℝ Uop,zero_smul ℝ Vop,zero_add]
  rw [z,sub_zero,Ring.inverse_one];rfl

theorem second_dispersion : Tendsto (fun p : ℝ=>(star p+p/4)/p^2) (𝓝[≠] 0) (𝓝 (-(1-log 2)/32)) := by
  let K:=fun p : ℝ=>leadingSlope (star p) p
  have sp : Tendsto (fun p : ℝ=>(star p,p)) (𝓝 0) (𝓝 ((0,0):Pars)) := star_tends.prodMk_nhds tendsto_id
  have hc : ContinuousAt (fun z : Pars=> leadingSlope z.1 z.2) (0,0) :=
    (coulomb_at (0,0) good_zero).clm_apply continuousAt_const
  have C : Tendsto K (𝓝[≠] 0) (𝓝 (Ktwo (1:S))) := by
    simpa only [Function.comp_def,lzero] using (hc.tendsto.comp sp).mono_left nhdsWithin_le_nhds
  have m := mass.continuous.continuousAt.tendsto.comp C
  have t := mass.continuous.continuousAt.tendsto.comp (T.continuous.continuousAt.tendsto.comp C)
  have l := ((m.div_const 4).sub t).div (tendsto_const_nhds (x:=(1:ℝ)) |>.add
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul m)) (by simp)
  have lim : Tendsto (fun p : ℝ=>(mass (K p)/4-mass (T (K p)))/(1+p*mass (K p))) (𝓝[≠] 0)
      (𝓝 (-(1-log 2)/32)) := by
    simpa only [Function.comp_def,Pi.div_def,id_eq,zero_mul,add_zero,div_one,shear_second_moment] using l
  apply lim.congr'
  have g := sp.eventually (good_near (0,0) good_zero)
  have small : ∀ᶠ p : ℝ in 𝓝 0,|p|<1/64 := continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds g,nhdsWithin_le_nhds small] with p hp hi hs
  change p≠0 at hp;change inverseGood (star p) p at hi
  have es : star p=rate p hs := dif_pos hs
  have eu := (eigen_match hs (es ▸ hi)).1
  have wrel : branch p hs=p•K p := by rw [←eu,←es];unfold ut;simp only [map_smul];rfl
  have gk := denom_lo (branch_good p hs)
  have dz : denom (branch p hs)=1+p*mass (K p) := by
    change 1+mass (branch p hs)=_;rw [wrel,map_smul]; rfl
  have n : 1+p*mass (K p)≠0 := by rw [dz] at gk;linarith
  have nu : num (branch p hs)=1/4+p*mass (T (K p)) := by
    change mass (Q (branch p hs))=_
    rw [show Q (branch p hs)=(1:S)+T (branch p hs) by change Q (branch p hs)=1+(Q (branch p hs)-1);abel,wrel,map_add,map_smul,map_smul]
    change M 3 (1:S)+p*mass (T (K p))=_;rw [M_one]
  rw [es,rate,eig,nu,dz]
  apply (div_eq_div_iff n (pow_ne_zero _ hp)).2
  rw [add_mul,mul_assoc (-p),div_mul_cancel₀ _ n];ring

theorem physical_k4 {L H : ℝ} (hL : 0<L) (hH : 0<H) :
    Tendsto (fun k : ℝ=>(H/L^2*star (momentum2 L H k)+diffusion L H*k^2)/k^4)
    (𝓝[≠] 0) (𝓝 (-(1-log 2)/(32*(π*AdS5CFT4.Moduli.Black.hawkingT L H)^3))) := by
  have cp : Continuous (momentum2 L H) := by unfold momentum2;fun_prop
  have mp : Tendsto (momentum2 L H) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa [momentum2] using cp.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk;change k≠0 at hk; change _≠0
      unfold momentum2;exact pow_ne_zero _ (div_ne_zero (mul_ne_zero hk (pow_ne_zero _ hL.ne')) hH.ne')
  have t := (second_dispersion.comp mp).const_mul (L^6/H^3)
  have eq : (L^6/H^3)*(-(1-log 2)/32) = -(1-log 2)/(32*(π*AdS5CFT4.Moduli.Black.hawkingT L H)^3) := by
    unfold AdS5CFT4.Moduli.Black.hawkingT; field_simp [hL.ne',hH.ne',Real.pi_ne_zero]
  rw [eq] at t;apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk;change k≠0 at hk
  change (L^6/H^3)*((star (momentum2 L H k)+momentum2 L H k/4)/(momentum2 L H k)^2)= _
  unfold momentum2 diffusion;field_simp [hk,hL.ne',hH.ne']

#print axioms second_dispersion
#print axioms physical_k4
end AdS5CFT4.Gauge.VectorSource
