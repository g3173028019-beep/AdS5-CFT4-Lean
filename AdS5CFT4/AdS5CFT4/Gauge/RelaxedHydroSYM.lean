import AdS5CFT4.Gauge.RelaxedHydroCharacteristic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Physical planar Einstein-SYM coefficients independently derived by
Gauge.BulkSoundRelaxation (sound-pole τπ) and Gauge.HotShear/FluidGravity
(Kubo diffusion D). Here their values are explicit readout premises so
the transient EFT check does not rebuild the bulk radial closure. -/
noncomputable section
namespace AdS5CFT4.Gauge.RelaxedHydro.Plane
open Real
theorem strong_SYM_front_speeds {T w η τ:ℝ}(hT:0<T)(hw:0<w)
    (diffusion:η/w=1/(4*π*T))(relaxation:τ=(2-log 2)/(2*π*T)):
    0<η ∧ 0<τ ∧ shearSpeedSq w η τ=1/(2*(2-log 2)) ∧
    0<shearSpeedSq w η τ ∧ soundSpeedSq w η τ=1/3+2/(3*(2-log 2)) ∧
    soundSpeedSq w η τ<1 :=by
  have B:log 2<1:=by
    have H:=Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num)
    linarith [H]
  have K:0<2-log 2:=by linarith
  have hτ:0<τ:=by rw [relaxation];positivity
  have D:0<η/w:=by rw [diffusion];positivity
  have hη:0<η:=((div_pos_iff.mp D).resolve_right (fun h=>hw.not_gt h.2)).1
  have C:shearSpeedSq w η τ=1/(2*(2-log 2)):=by
    unfold shearSpeedSq
    rw [←div_div, diffusion, relaxation]
    field_simp [Real.pi_ne_zero,hT.ne',K.ne']
    ring
  refine ⟨hη,hτ,C,?_,?_,?_⟩
  · rw [C];positivity
  · unfold soundSpeedSq;rw [C];field_simp [K.ne'];ring
  · unfold soundSpeedSq;rw [C]
    have H:1/(2*(2-log 2))<1/2:=by
      apply (div_lt_iff₀ (show 0<2*(2-log 2) by positivity)).2
      linarith
    linarith

theorem actual_strong_SYM_subluminal {T w η τ:ℝ}(hT:0<T)(hw:0<w)
    (D:η/w=1/(4*π*T))(R:τ=(2-log 2)/(2*π*T))
    (a:Plane ℝ)(ha:a≠zero ℝ)(c:ℝ)(mode:principal w η τ c a): |c|<1 :=by
  obtain ⟨hη,hτ,C,hS,E,hC⟩:=strong_SYM_front_speeds hT hw D R
  have H:=characteristic_necessity hw hτ a ha c mode
  have sub:shearSpeedSq w η τ<soundSpeedSq w η τ:=by
    unfold soundSpeedSq;linarith
  have Q:c^2<1:=by
    rcases H with hz|hs|hr
    · simp [hz]
    · rw [hs];exact sub.trans hC
    · exact hr ▸ hC
  rw [abs_lt]
  constructor <;>nlinarith
#print axioms strong_SYM_front_speeds
#print axioms actual_strong_SYM_subluminal
end AdS5CFT4.Gauge.RelaxedHydro.Plane
