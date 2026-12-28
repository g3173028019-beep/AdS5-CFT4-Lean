import AdS5CFT4.Moduli.D5BaryonLocalizedCalibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Moduli.D5BaryonLocalizedEnergy
open AdS5CFT4.SUSY.BaryonBPS
noncomputable section
def cut(C a b:ℝ):ℝ:=∫ θ in a..b,energy (radius C θ) (slope C θ) θ
theorem actual_cut{C a b:ℝ}(Cp:0<C)(ap:0<a)(ab:a≤b)(bp:b<π):
 cut C a b=radius C b*B b-radius C a*B a:=by
 have dc:ContinuousOn (fun θ=>energy (radius C θ) (slope C θ) θ) (Icc a b):=by
   intro θ ht
   have hp:=ap.trans_le ht.1
   have hπ:=ht.2.trans_lt bp
   have R:ContinuousAt (radius C) θ:=(radius_jet C hp hπ).continuousAt
   have sC:ContinuousAt (slope C) θ:=by
     unfold AdS5CFT4.SUSY.BaryonBPS.slope
     exact R.mul ((((continuousAt_const.mul (continuous_sin.continuousAt.pow 2)).div
       (continuousAt_const.mul (eta_jet θ).continuousAt) (mul_ne_zero (by norm_num) (eta_pos hp).ne')).sub
       (continuous_cos.continuousAt.div continuous_sin.continuousAt (sinp hp hπ).ne')))
   have dC:ContinuousAt delta θ:=continuous_sin.continuousAt.pow 4
   have EC:ContinuousAt displacement θ:=(gauss_jet θ).continuousAt
   exact ((((R.pow 2).add (sC.pow 2)).mul ((dC.pow 2).add (EC.pow 2))).sqrt).continuousWithinAt
 unfold cut
 apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (dc.intervalIntegrable_of_Icc ab)
 intro θ hθ
 rw [uIcc_of_le ab] at hθ
 have hp:=ap.trans_le hθ.1
 have hπ:=hθ.2.trans_lt bp
 rw [actual_selected_density Cp hp hπ]
 exact ((radius_jet C hp hπ).mul (B_jet θ)).congr_deriv (by ring)

theorem north_boundary(C:ℝ):Tendsto (fun θ=>radius C θ*B θ) (𝓝[>]0) (𝓝 0):=by
 have D:=((B_jet 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 rw [B_zero] at D
 simpa only [mul_zero] using (north_radius C).mul D

theorem south_subtracted(C:ℝ):Tendsto (fun θ=>radius C θ*(B θ-3*π/2)) (𝓝[<]π) (𝓝 0):=by
 have D:HasDerivAt B 0 π:=by rw [←A_pi];exact B_jet π
 have P:=D.tendsto_slope.mono_left (nhdsLT_le_nhdsNE π)
 have Q:HasDerivAt sin (-1) π:=by simpa using hasDerivAt_sin π
 have R:=Q.tendsto_slope.mono_left (nhdsLT_le_nhdsNE π)
 have H:=((P.div R (by norm_num)).mul (south_Y C))
 simp only [zero_div,zero_mul] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds (Ioi_mem_nhds pi_pos))] with θ (ht:θ<π) (hp:0<θ)
 have s:sin θ≠0:=(sinp hp ht).ne'
 change _root_.slope B π θ/_root_.slope sin π θ*Y C θ=radius C θ*(B θ-3*π/2)
 rw [slope_def_field B π θ,slope_def_field sin π θ,B_pi,sin_pi,sub_zero]
 unfold radius
 field_simp [s,show θ-π≠0 by linarith] <;>ring

/-- Exact D5 S4 angular measure and F5 quantized radius, with a=α′. -/
theorem physical_tadpole_energy{g a L N:ℝ}(gp:0<g)(ap:0<a)(Flux:L^4=4*π*g*N*a^2):
 (1/((2*π)^5*g*a^3))*(8*π^2/3)*L^4*(3*π/2)=N/(2*π*a):=by
 rw [Flux];field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring
#print axioms actual_cut
#print axioms north_boundary
#print axioms south_subtracted
#print axioms physical_tadpole_energy
end
end AdS5CFT4.Moduli.D5BaryonLocalizedEnergy
