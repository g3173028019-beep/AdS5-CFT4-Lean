import AdS5CFT4.Gauge.STULongNeutralCheck
import AdS5CFT4.Gauge.STULongFuchsReconstruct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Genuine neutral horizon-to-inverse-radius read, including
the weighted derivative components which individually need
not be bounded. The actual blackening factor cancels their
coordinate pole, and the common ingoing phase tends to zero. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Set Filter AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
open scoped Topology
def nHX(t:ℝ):ℝ:=1/t-1
def nPhase(t:ℝ):ℂ:=frobPhase (horNu (0:Charge) 1 2) (nHX t)
theorem neutral_hor_nu:horNu (0:Charge) 1 2=(1/2:ℂ):=by
  norm_num [horNu,pPoly,Moduli.STU.P,Moduli.STU.B,horizonA,neutral_horizon_mass,qSum,qPair]
theorem neutral_phase_value{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):nPhase t=(sqrt (nHX t):ℂ):=by
  have xp:0<nHX t:=by unfold nHX;rw [sub_pos];exact (lt_one_div (by norm_num) ht.1).mpr (by simpa using ht.2)
  rw [nPhase,neutral_hor_nu,frobPhase,Real.sqrt_eq_rpow,Real.rpow_def_of_pos xp,Complex.ofReal_exp]
  push_cast
  congr 1;ring
theorem neutral_hx_cont:ContinuousAt nHX 1:=by unfold nHX;fun_prop (disch:=norm_num)
theorem neutral_hx_zero:nHX 1=0:=by norm_num [nHX]
theorem neutral_phase_limit:Tendsto nPhase (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:=Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp neutral_hx_cont)
  have L:=C.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto
  have H:Tendsto (fun t:ℝ=>(sqrt (nHX t):ℂ)) (𝓝[<] 1) (𝓝 0):=by simpa [neutral_hx_zero,Function.comp_def] using L
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with t T
  exact (neutral_phase_value T).symm
def nHAmplitude(y:ℝ→State15)(t:ℝ)(i:Fin 15):ℂ:=(t:ℂ)^(-uvHatWeight i)*y (nHX t) i
theorem neutral_amplitude_limit{y:ℝ→State15}(Y:AnalyticAt ℝ y 0)(i:Fin 15):
    Tendsto (fun t=>nHAmplitude y t i) (𝓝[<] (1:ℝ)) (𝓝 (y 0 i)):=by
  have T:ContinuousAt (fun t:ℝ=>(t:ℂ)) 1:=Complex.continuous_ofReal.continuousAt
  have E:ContinuousAt (fun z:ℂ=>z^(-uvHatWeight i)) ((1:ℝ):ℂ):=
    continuousAt_zpow₀ _ _ (Or.inl (by norm_num))
  have C:ContinuousAt (fun t:ℝ=>(t:ℂ)^(-uvHatWeight i)) 1:=E.comp T
  have D:ContinuousAt (fun t:ℝ=>y (nHX t) i) 1:=by
    have E:ContinuousAt (fun t=>y t i) 0:=(continuousAt_pi.mp Y.continuousAt) i
    rw [←neutral_hx_zero] at E
    exact E.comp neutral_hx_cont
  have U:=(C.mul D).continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto
  change Tendsto (fun t:ℝ=>(t:ℂ)^(-uvHatWeight i)*y (nHX t) i) _ _ at U
  simpa [nHAmplitude,neutral_hx_zero] using U
theorem neutral_matched_read{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ))):
    ∀ᶠ t in 𝓝[<] (1:ℝ),∀i:Fin 15,
      uvPhysicalState u t i=nPhase t*(nHX t:ℂ)^(weight i)*nHAmplitude y t i:=by
  have C:∀ᶠ t in 𝓝 (1:ℝ),nHX t<δ:=neutral_hx_cont.eventually_lt continuousAt_const (by rw [neutral_hx_zero];exact dp)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1),C.filter_mono nhdsWithin_le_nhds] with t ht T i
  have H:1<1/t:=(lt_one_div (by norm_num) ht.1).mpr (by simpa using ht.2)
  have E:1/t∈Ioo (1:ℝ) (1+δ):=⟨H,by unfold nHX at T;linarith⟩
  unfold uvPhysicalState
  rw [M E,uvHatFromStatic,frobState,nPhase,nHAmplitude,nHX]
  ring
theorem neutral_x_limit:Tendsto (fun t:ℝ=>(nHX t:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:=Complex.continuous_ofReal.continuousAt.comp neutral_hx_cont
  simpa [Function.comp_def,neutral_hx_zero] using C.continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto
theorem neutral_weight_zero_read{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:Fin 15)(W:weight i=0):
    Tendsto (fun t=>uvPhysicalState u t i/nPhase t) (𝓝[<] (1:ℝ)) (𝓝 (y 0 i)):=by
  apply (neutral_amplitude_limit Y i).congr'
  filter_upwards [neutral_matched_read dp M] with t E
  have N:nPhase t≠0:=frob_phase_ne _ _
  rw [E i,W,zpow_zero,mul_one,mul_comm,mul_div_cancel_right₀ _ N]
theorem neutral_weight_one_read{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:Fin 15)(W:weight i=1):
    Tendsto (fun t=>uvPhysicalState u t i/nPhase t) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:=neutral_x_limit.mul (neutral_amplitude_limit Y i)
  rw [zero_mul] at C
  apply C.congr'
  filter_upwards [neutral_matched_read dp M] with t E
  have N:nPhase t≠0:=frob_phase_ne _ _
  rw [E i,W,zpow_one,mul_assoc,mul_comm (nPhase t),mul_div_cancel_right₀ _ N]
theorem neutral_weight_nonneg_limit{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:Fin 15)(W:weight i=0∨weight i=1):
    Tendsto (fun t=>uvPhysicalState u t i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have L:∃c:ℂ,Tendsto (fun t=>uvPhysicalState u t i/nPhase t) (𝓝[<] (1:ℝ)) (𝓝 c):=by
    rcases W with W|W
    · exact ⟨_,neutral_weight_zero_read dp Y M i W⟩
    · exact ⟨_,neutral_weight_one_read dp Y M i W⟩
  obtain ⟨c,C⟩:=L
  have E:=C.mul neutral_phase_limit
  rw [mul_zero] at E
  apply E.congr
  intro t
  exact div_mul_cancel₀ _ (frob_phase_ne _ _)
def nRatio(t:ℂ):ℂ:=t*(1+t+t^2+t^3)
theorem neutral_black_x_ratio{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    nBlack (t:ℂ)/(nHX t:ℂ)=nRatio (t:ℂ):=by
  have tn:(t:ℂ)≠0:=ofReal_ne_zero.mpr ht.1.ne'
  have H:(1:ℝ)<1/t:=(lt_one_div (by norm_num) ht.1).mpr (by simpa using ht.2)
  have X:(1/(t:ℂ)-1)≠0:=by exact_mod_cast (sub_pos.mpr H).ne'
  unfold nBlack nHX nRatio
  push_cast
  have F:(1-(t:ℂ))≠0:=by exact_mod_cast (sub_pos.mpr ht.2).ne'
  field_simp [tn,X,F]
  ring
theorem neutral_weight_minus_flux{u y:ℝ→State15}{δ:ℝ}(dp:0<δ)(Y:AnalyticAt ℝ y 0)
    (M:EqOn u (frobState (0:Charge) 1 2 y) (Ioo 1 (1+δ)))(i:Fin 15)(W:weight i=(-1)):
    Tendsto (fun t:ℝ=>nBlack (t:ℂ)*uvPhysicalState u t i) (𝓝[<] (1:ℝ)) (𝓝 0):=by
  have C:ContinuousAt (fun t:ℝ=>nRatio (t:ℂ)) 1:=by unfold nRatio;fun_prop
  have T:Tendsto (fun t:ℝ=>nRatio (t:ℂ)) (𝓝[<] 1) (𝓝 (nRatio 1)):=by simpa using C.continuousWithinAt.tendsto
  have L:=(neutral_phase_limit.mul T).mul (neutral_amplitude_limit Y i)
  simp only [zero_mul] at L
  apply L.congr'
  filter_upwards [neutral_matched_read dp M,Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with t E ht
  rw [E i,W,zpow_neg_one,←neutral_black_x_ratio ht]
  ring
#print axioms neutral_weight_zero_read
#print axioms neutral_weight_minus_flux
end AdS5CFT4.Gauge.STULongDual
