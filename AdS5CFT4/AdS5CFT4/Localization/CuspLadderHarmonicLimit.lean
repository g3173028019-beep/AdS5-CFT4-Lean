import AdS5CFT4.Localization.CuspLadderHarmonicGaussian
import AdS5CFT4.Localization.CuspLadderHarmonicForm
import AdS5CFT4.Perturbative.CuspLadderVariationalLimit
/-! Exact two-term strong effective-coupling asymptotic of the
original scalar-ladder ground for every fixed regular real
angle. The global calibrated bound is O(1) in energy, sufficient
for the actual O(1) physical exponent, without exchanging
an uncontrolled asymptotic expansion and a spectral infimum. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.LadderHarmonic
open Perturbative.CuspLadder

theorem actual_energy_harmonic_bound{κ φ:ℝ}(K:0<κ)(P:-1<Real.cos φ):
    Real.sqrt κ*Real.sqrt (curv φ)-err φ≤groundEnergy κ φ+κ*peak φ ∧
    groundEnergy κ φ+κ*peak φ≤Real.sqrt κ*Real.sqrt (curv φ):=
  ⟨actual_harmonic_lower K P,actual_harmonic_upper K P⟩

theorem actual_energy_harmonic_limit{φ:ℝ}(P:-1<Real.cos φ):
    Tendsto (fun κ:ℝ=>(groundEnergy κ φ+κ*peak φ)/Real.sqrt κ) atTop (𝓝 (Real.sqrt (curv φ))):=by
  have A:Tendsto Real.sqrt atTop atTop:=Real.tendsto_sqrt_atTop
  have B:Tendsto (fun κ:ℝ=>err φ/Real.sqrt κ) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp A).const_mul (err φ)
  have H:Tendsto (fun κ:ℝ=>Real.sqrt (curv φ)-err φ/Real.sqrt κ) atTop (𝓝 (Real.sqrt (curv φ))):=by
    simpa only [sub_zero] using B.const_sub (Real.sqrt (curv φ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with κ K
    have C:=actual_harmonic_lower K P
    have D:0<Real.sqrt κ:=Real.sqrt_pos.mpr K
    apply (le_div_iff₀ D).mpr
    field_simp [D.ne']
    nlinarith only [C]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with κ K
    exact (div_le_iff₀ (Real.sqrt_pos.mpr K)).mpr (by nlinarith only [actual_harmonic_upper K P])

theorem actual_omega_subleading{φ:ℝ}(P:-1<Real.cos φ):
    Tendsto (fun κ:ℝ=>variationalOmega κ φ-2*Real.sqrt κ*Real.sqrt (peak φ)) atTop
      (𝓝 (-1/Real.sqrt (width φ))):=by
  have U:0<Real.sqrt (peak φ):=Real.sqrt_pos.mpr (peak_pos P)
  have D:0<Real.sqrt (width φ):=Real.sqrt_pos.mpr (width_pos P)
  have A:= (actual_energy_harmonic_limit P).const_mul (-2)
  have B:=Real.continuous_sqrt.continuousAt.tendsto.comp ((true_rayleigh_strong P).neg)
  simp only [neg_neg] at B
  have C:=B.add_const (Real.sqrt (peak φ))
  have H:=A.div C (by linarith)
  have E: -2*Real.sqrt (curv φ)/(Real.sqrt (peak φ)+Real.sqrt (peak φ))= -1/Real.sqrt (width φ):=by
    unfold curv
    rw [Real.sqrt_div (peak_pos P).le]
    field_simp [U.ne',D.ne']
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [ground_negative_event P,eventually_gt_atTop (0:ℝ)] with κ N K
  have R:0<Real.sqrt κ:=Real.sqrt_pos.mpr K
  have S:0<Real.sqrt (-(groundEnergy κ φ)):=Real.sqrt_pos.mpr (neg_pos.mpr N)
  have W:Real.sqrt (-(groundEnergy κ φ/κ))=Real.sqrt (-(groundEnergy κ φ))/Real.sqrt κ:=by rw [←neg_div,Real.sqrt_div (neg_nonneg.mpr N.le)]
  change -2*((groundEnergy κ φ+κ*peak φ)/Real.sqrt κ)/(Real.sqrt (-(groundEnergy κ φ/κ))+Real.sqrt (peak φ))=_
  rw [W]
  unfold variationalOmega
  have T:Real.sqrt (-(groundEnergy κ φ))+Real.sqrt κ*Real.sqrt (peak φ)≠0:=by positivity
  have V:Real.sqrt (-(groundEnergy κ φ))/Real.sqrt κ+Real.sqrt (peak φ)≠0:=by positivity
  field_simp [R.ne',T,V]
  nlinarith only [Real.sq_sqrt (neg_nonneg.mpr N.le),Real.sq_sqrt K.le,Real.sq_sqrt (peak_pos P).le]

theorem actual_omega_two_terms{φ:ℝ}(P:-1<Real.cos φ):
    Tendsto (fun κ:ℝ=>variationalOmega κ φ-(Real.sqrt κ-1)/Real.sqrt (2*(1+Real.cos φ))) atTop
      (𝓝 0):=by
  have H:=(actual_omega_subleading P).add_const (1/Real.sqrt (width φ))
  rw [show (-1:ℝ)/Real.sqrt (width φ)+1/Real.sqrt (width φ)=0 by ring] at H
  apply H.congr
  intro κ
  have E:2*Real.sqrt (peak φ)=1/Real.sqrt (width φ):=peak_readout P
  rw [show 2*Real.sqrt κ*Real.sqrt (peak φ)=Real.sqrt κ*(2*Real.sqrt (peak φ)) by ring,E]
  unfold width
  ring

#print axioms actual_energy_harmonic_bound
#print axioms actual_energy_harmonic_limit
#print axioms actual_omega_two_terms
end AdS5CFT4.Localization.LadderHarmonic
