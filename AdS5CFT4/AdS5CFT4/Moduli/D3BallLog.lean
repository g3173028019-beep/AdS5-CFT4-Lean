import AdS5CFT4.Moduli.D3BallMinimum

/-! At fixed continuum boundary radius R, put t=ε/R. The hemisphere's
edge at cutoff ε is b=R√(1−t²), *not* R. The exact regulated variational
value determines the UV logarithm, without assuming an area expansion. -/
noncomputable section
namespace AdS5CFT4.Moduli
open MeasureTheory Metric Set Filter
open scoped Interval Topology

def RTballCutoff (L G5 R t : ℝ) : ℝ :=
  sInf (Set.range (ballGraphArea (b:=R*Real.sqrt (1-t^2)) (ε:=R*t) L))/(4*G5)

theorem RTballCutoff_value {L G5 R t : ℝ} (hL : 0<L) (hR : 0<R) (ht : 0<t) :
    RTballCutoff L G5 R t = (Real.pi*L^3/G5)*ballPrimitive (Real.sqrt (1-t^2)/t) := by
  rw [RTballCutoff,(RT_ball_attained_radial_minimum (mul_nonneg hR.le (Real.sqrt_nonneg _))
    (mul_pos hR ht) hL).csInf_eq]
  rw [mul_div_mul_left _ _ hR.ne']
  ring

theorem cutoff_primitive_remainder {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    ballPrimitive (Real.sqrt (1-t^2)/t) - 1/(2*t^2) - Real.log t/2 =
      -1/(2*(1+Real.sqrt (1-t^2))) - Real.log (1+Real.sqrt (1-t^2))/2 := by
  let s := Real.sqrt (1-t^2)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=1-t^2 := Real.sq_sqrt (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht1.le) (add_nonneg zero_le_one ht.le)])
  have hpos : 0<1+s := by positivity
  have hrt : Real.sqrt (1+(s/t)^2) = 1/t := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    field_simp
    nlinarith only [hs2]
  have hlog : Real.arsinh (s/t) = Real.log (1+s) - Real.log t := by
    rw [Real.arsinh,hrt,show s/t+1/t=(1+s)/t by ring,Real.log_div hpos.ne' ht.ne']
  have he : (s-1)/t^2 = -1/(1+s) := by
    field_simp
    nlinarith only [hs2]
  change ballPrimitive (s/t) - 1/(2*t^2) - Real.log t/2 = _
  rw [ballPrimitive,hrt,hlog]
  calc
    _ = (((s-1)/t^2) - Real.log (1+s))/2 := by ring
    _ = _ := by rw [he]; change _ = -1/(2*(1+s))-Real.log (1+s)/2; field_simp

/-- The regulator-independent logarithmic coefficient accompanies log(ε/R).
Its sign is *negative* when the logarithm is instead written log(R/ε). -/
theorem RTball_universal_log {L G5 R : ℝ} (hL : 0<L) (hR : 0<R) :
    Tendsto (fun t : ℝ ↦ RTballCutoff L G5 R t -
      (Real.pi*L^3/G5)/(2*t^2) - (Real.pi*L^3/(2*G5))*Real.log t) (𝓝[>] 0)
      (𝓝 ((Real.pi*L^3/G5)*(-1/4-Real.log 2/2))) := by
  let k := Real.pi*L^3/G5
  let f := fun t : ℝ ↦ k*(-1/(2*(1+Real.sqrt (1-t^2))) - Real.log (1+Real.sqrt (1-t^2))/2)
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have e : (fun t : ℝ ↦ RTballCutoff L G5 R t - (Real.pi*L^3/G5)/(2*t^2) -
      (Real.pi*L^3/(2*G5))*Real.log t) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin, ((eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with t ht ht1
    rw [RTballCutoff_value hL hR ht]
    unfold f k
    linear_combination (Real.pi*L^3/G5)*cutoff_primitive_remainder ht ht1
  have ht := (hc.continuousWithinAt (s:=Set.Ioi (0:ℝ))).tendsto.congr' e.symm
  norm_num [f,k] at ht ⊢
  exact ht

/-- The UV logarithm in the classical spherical RT prescription, normalized
by the independently measured D3 charge. No N⁰ supergravity-loop term or
finite-N exact anomaly is included here. -/
theorem D3_RTball_log_charge {gs α L G10 G5 R r : ℝ} (hg : 0<gs) (hα : 0<α)
    (hL : 0<L) (h10 : 0<G10) (h5 : 0<G5) (hR : 0<R) (hr : 0<r) (N : ℕ)
    (quantized : magneticFiveFlux gs 1 (L^4) r = (2*Real.pi)^4*α^2*N)
    (iib : 16*Real.pi*G10 = (2*Real.pi)^7*gs^2*α^4)
    (reduced : EHZeroModeMatches L G10 G5) :
    Tendsto (fun t : ℝ ↦ RTballCutoff L G5 R t - (N:ℝ)^2/t^2 - (N:ℝ)^2*Real.log t)
      (𝓝[>] 0) (𝓝 (-(N:ℝ)^2*(1/2+Real.log 2))) := by
  have ch := D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  have h1 : Real.pi*L^3/G5 = 2*(N:ℝ)^2 := by linear_combination 8*ch
  have h2 : Real.pi*L^3/(2*G5) = (N:ℝ)^2 := by linear_combination 4*ch
  have lim := RTball_universal_log (G5:=G5) hL hR
  rw [h1,h2] at lim
  convert lim using 2
  · ring
  · ring

#print axioms RTball_universal_log
#print axioms D3_RTball_log_charge
end AdS5CFT4.Moduli
