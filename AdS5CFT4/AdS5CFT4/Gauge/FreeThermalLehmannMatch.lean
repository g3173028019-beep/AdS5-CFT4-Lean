import AdS5CFT4.Gauge.FreeThermalMatsubaraIntegral
import AdS5CFT4.Gauge.FreeThermalPeakMatch
/-! Actual positive-frequency free thermal pair time transform with
independent vacuum normalization. Species upward amplitudes are the
Gibbs squared creation weights; detailed balance fixes the downward
piece. Vacuum spectral subtraction is performed per-frequency before
integrating over the continuum. The diagonal Matsubara n=0 variance,
not an inferred relaxation line shape, supplies the separate static
term used in the same-temperature comparison. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Complex Filter Set MeasureTheory Moduli.Black.Gas
open scoped Topology
def upwardDensity (d T Ω:ℝ):ℝ:=
  let z:=gibbs T (Ω/2)
  d/π*((6*vacuumSpectral scalarCT Ω+vacuumSpectral vectorCT Ω)*modeUpB z+
       4*vacuumSpectral weylCT Ω*modeUpF z)
theorem upward_net {T Ω:ℝ} (t:0<T) (o:0<Ω) (d:ℝ):
    upwardDensity d T Ω*(1-Real.exp (-T⁻¹*Ω))=thermalPairs d T Ω/π:=by
  let z:=gibbs T (Ω/2)
  have ⟨p,q⟩:=gibbs_mem t (show 0<Ω/2 by positivity)
  have e:z^2=Real.exp (-T⁻¹*Ω):=by
    unfold z gibbs;rw [pow_two,←Real.exp_add];congr 1;ring
  have B:modeUpB z*(1-z^2)=pairB z:=by
    rw [mul_sub,mul_one,mul_comm (modeUpB z),←(mode_balance_B p q).1,(mode_balance_B p q).2]
    exact (boson_pair_weight p q).symm
  have F:modeUpF z*(1-z^2)=pairF z:=by
    rw [mul_sub,mul_one,mul_comm (modeUpF z),←(mode_balance_F p).1,(mode_balance_F p).2]
    exact (fermion_pair_weight p).symm
  unfold upwardDensity thermalPairs;dsimp only []
  rw [←e]
  change d/π*((6*vacuumSpectral scalarCT Ω+vacuumSpectral vectorCT Ω)*modeUpB z+4*vacuumSpectral weylCT Ω*modeUpF z)*(1-z^2)=_
  calc _=d/π*((6*vacuumSpectral scalarCT Ω+vacuumSpectral vectorCT Ω)*(modeUpB z*(1-z^2))+4*vacuumSpectral weylCT Ω*(modeUpF z*(1-z^2))):=by ring
    _=_:=by rw [B,F];ring
def subtractedMode (d T Ω:ℝ) (n:ℤ):ℝ:=
  (∫t in (0:ℝ)..T⁻¹,matsPhase T⁻¹ n t*pairTime T⁻¹ Ω (upwardDensity d T Ω) t).re-
    2/π*vacuumPairs d Ω*Ω/(Ω^2+(matsFreq T⁻¹ n)^2)
theorem subtracted_lehmann {T Ω:ℝ} (h:0<T) (p:0<Ω) (d:ℝ) (n:ℤ):
    subtractedMode d T Ω n=2/π*(continuumExcess d T Ω/Ω*matsWeight (matsFreq T⁻¹ n) Ω):=by
  unfold subtractedMode
  rw [pair_matsubara (inv_pos.mpr h) p,Complex.ofReal_re,upward_net h p]
  unfold continuumExcess matsWeight
  field_simp [pi_ne_zero,p.ne',show Ω^2+(matsFreq T⁻¹ n)^2≠0 by positivity] <;>ring
theorem integrated_lehmann {T:ℝ} (h:0<T) (d:ℝ) (n:ℤ):
    (∫Ω in Ioi (0:ℝ),subtractedMode d T Ω n)=pairSusceptibility d T (matsFreq T⁻¹ n):=by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun Ω p=>subtracted_lehmann h p d n),integral_const_mul]
  rfl
def actualMatsubara (d T:ℝ) (n:ℤ):ℝ:=
  (∫Ω in Ioi (0:ℝ),subtractedMode d T Ω n)+(if n=0 then ballisticSusceptibility d T else 0)
theorem actual_matsu_eq {T:ℝ} (h:0<T) (d:ℝ) (n:ℤ):
    actualMatsubara d T n=freeConnected d T (matsFreq T⁻¹ n):=by
  unfold actualMatsubara freeConnected
  rw [integrated_lehmann h]
  by_cases z:n=0
  · subst n;simp [matsFreq]
  · have p:matsFreq T⁻¹ n≠0:=by unfold matsFreq;positivity
    rw [if_neg z,if_neg p]
theorem actual_integer_gap {T:ℝ} (h:0<T) (d:ℝ):
    Tendsto (fun n:ℕ=>actualMatsubara d T 0-actualMatsubara d T n) atTop (𝓝 (3*freeEnergyDensity d T/10)):=by
  have k:0<2*π*T:=by positivity
  have A:Tendsto (fun n:ℕ=>matsFreq T⁻¹ n) atTop atTop:=by
    have E:=((tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop).const_mul_atTop k)
    apply E.congr;intro n;unfold matsFreq;push_cast;rw [div_inv_eq_mul];ring
  apply ((free_static_high_gap h d).comp A).congr
  intro n;rw [actual_matsu_eq h,actual_matsu_eq h];simp [matsFreq]
theorem same_temperature_matsubara {L H G T:ℝ} (l:0<L) (g:0<G) (t:0<T) (N:ℕ)
    (temp:T=Moduli.Black.hawkingT L H) (newton:π*L^3/(8*G)=(N:ℝ)^2/4):
    Tendsto (fun n:ℕ=>actualMatsubara ((N:ℝ)^2) T 0-actualMatsubara ((N:ℝ)^2) T n)
      atTop (𝓝 ((2/5:ℝ)*Moduli.Black.energy L H G)):=by
  have A:=actual_integer_gap t ((N:ℝ)^2)
  rw [free_density t] at A
  rw [tree_energy_at_same_T l g N temp newton]
  convert A using 2 <;>ring
#print axioms integrated_lehmann
#print axioms same_temperature_matsubara
end AdS5CFT4.Gauge.FreeThermal

