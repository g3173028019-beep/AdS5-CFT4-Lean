import AdS5CFT4.Moduli.D3ShellMassObservable
import AdS5CFT4.Moduli.D3ShellShearMoment
import AdS5CFT4.Moduli.CoulombShearScalarThreshold
/-! Actual massive scalar shear spectral weight in the independent
uniform-shell centre benchmark. The physical W mass and real angular
threshold are the same as in the earlier neutral scalar pair. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open Real Set Filter MeasureTheory Metric CoulombShear
open AdS5CFT4.Moduli.Multi.Shell AdS5CFT4.Moduli.Multi.Shell.Mass
open scoped ENNReal Interval Topology InnerProductSpace

def shearSquare(a q:ℝ):ℝ:=
 a^4/(60*π^2)*(sqrt (1-q/a^2))^5

theorem actual_shear_square {a:ℝ}(ap:0<a)(m:ℝ):
 stressThreshold m (4*a^2)=shearSquare a (m^2):=by
 have E:4*m^2/(4*a^2)=m^2/a^2:=by field_simp [ap.ne']
 by_cases H:4*m^2<4*a^2
 · rw [actual_stress_above H,shearSquare,E]
   ring
 · rw [stress_below (le_of_not_gt H),shearSquare]
   have N:1-m^2/a^2≤0:=by rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos ap)];linarith
   rw [sqrt_eq_zero_of_nonpos N]
   simp

def measuredShear(v a:ℝ)(u:FiveSphere):ℝ:=
 (∫ω:FiveSphere,stressThreshold (wMass v u ω) (4*a^2) ∂sphereMeasure)/π^3

theorem measured_shear_mass {v a:ℝ}(vp:0<v)(ap:0<a)(u:FiveSphere):
 measuredShear v a u=(8/(3*π))*∫m in (0:ℝ)..2*v,massJac v m*shearSquare a (m^2):=by
 unfold measuredShear
 simp_rw [actual_shear_square ap]
 exact actual_shell_observable_mass vp (shearSquare a) (by unfold shearSquare;fun_prop)
  (fun s=>by unfold shearSquare;positivity) u

theorem scaled_shear_observable {v a:ℝ}(vp:0<v)(ap:0<a)(av:a≤2*v)(u:FiveSphere):
 measuredShear v a u=(8/(3*π))*(a^9/(60*π^2*v^5))*
  ∫t in (0:ℝ)..1,shellShearKernel v a t:=by
 rw [measured_shear_mass vp ap u]
 have C:Continuous (fun m=>massJac v m*shearSquare a (m^2)):=by unfold massJac shearSquare;fun_prop
 have E:(∫m in (0:ℝ)..(2*v),massJac v m*shearSquare a (m^2))=
   ∫m in (0:ℝ)..a,massJac v m*shearSquare a (m^2):=by
  have Z:(∫m in a..(2*v),massJac v m*shearSquare a (m^2))=0:=by
   rw [←show (∫ _ in a..(2*v),(0:ℝ))=0 by simp]
   apply intervalIntegral.integral_congr
   intro m hm
   rw [uIcc_of_le av] at hm
   have G:1-m^2/a^2≤0:=by
    rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos ap)]
    nlinarith [hm.1,ap]
   dsimp only [shearSquare]
   rw [sqrt_eq_zero_of_nonpos G]
   simp
  rw [←intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable ..) (C.intervalIntegrable ..),Z,add_zero]
 rw [E]
 have H:=intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
   (fun m:ℝ=>massJac v m*shearSquare a (m^2)) ap.ne'
 simp only [mul_zero,mul_one,smul_eq_mul] at H
 have K:(∫t in (0:ℝ)..1,massJac v (a*t)*shearSquare a ((a*t)^2))=
  (a^8/(60*π^2*v^5))*∫t in (0:ℝ)..1,shellShearKernel v a t:=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have Q:(a*t)^2/a^2=t^2:=by field_simp [ap.ne']
  dsimp only [shearSquare]
  rw [Q]
  unfold massJac shellShearKernel shearBetaWeight
  field_simp [vp.ne',pi_ne_zero] <;>ring
 rw [K] at H
 have coeff: (∫m in (0:ℝ)..a,massJac v m*shearSquare a (m^2))=
   (a^9/(60*π^2*v^5))*∫t in (0:ℝ)..1,shellShearKernel v a t:=by
  have Q:=congrArg (fun z:ℝ=>a*z) H
  rw [←mul_assoc a a⁻¹,mul_inv_cancel₀ ap.ne',one_mul] at Q
  rw [←Q]
  ring
 rw [coeff]
 ring

theorem actual_low_shear_spectrum{v:ℝ}(vp:0<v)(u:FiveSphere):
 Tendsto (fun a=>measuredShear v a u/(2*a)^9) (𝓝[>]0)
  (𝓝 (1/(1966080*π^2*v^5))) :=by
 have J:Tendsto (fun a=>(8/(3*π))/(30720*π^2*v^5)*
   (∫t in (0:ℝ)..1,shellShearKernel v a t)) (𝓝[>]0)
  (𝓝 ((8/(3*π))/(30720*π^2*v^5)*(3*π/512))):=
  (shell_shear_limit vp).const_mul _
 have E:(8/(3*π))/(30720*π^2*v^5)*(3*π/512)=1/(1966080*π^2*v^5):=by
  field_simp [vp.ne',pi_ne_zero];ring
 rw [E] at J
 apply J.congr'
 filter_upwards [Ioo_mem_nhdsGT (show 0<2*v by positivity)] with a ha
 rw [scaled_shear_observable vp ha.1 ha.2.le u]
 field_simp [ha.1.ne',vp.ne',pi_ne_zero] <;>ring

#print axioms actual_shear_square
#print axioms measured_shear_mass
#print axioms actual_low_shear_spectrum
end AdS5CFT4.Moduli.ShellNeutral
