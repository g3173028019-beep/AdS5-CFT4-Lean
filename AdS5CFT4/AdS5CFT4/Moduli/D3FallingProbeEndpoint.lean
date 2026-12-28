import AdS5CFT4.Moduli.D3FallingProbeClock
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! On the actual falling trajectory the coordinate clock diverges
although the induced proper clock has finite remaining duration.
The bound uses the original radial null travel scale, not an
assumed inaccessible endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Real Set Filter
open scoped Topology Interval

theorem optical_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    HasDerivAt (fun s=>L^2/radius L E s)
      (-L^2*radialPrime L E τ/(radius L E τ)^2) τ:=by
  apply ((hasDerivAt_const τ (L^2)).div (physical_radial_jet lp ep tp)
    (radius_pos lp ep tp).ne').congr_deriv
  ring

theorem physical_clock_bound {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    timePrime L E τ≤ -L^2*radialPrime L E τ/(radius L E τ)^2:=by
  have P:=radius_pos lp ep tp
  have H:=h_pos lp P
  have Q:L*radialPrime L E τ/radius L E τ≤1+h L (radius L E τ)*E:=by
    apply (sq_le_sq₀ (by positivity [radialPrime_pos lp ep tp]) (by positivity)).mp
    rw [div_pow,mul_pow,physical_radial_speed_sq lp ep tp]
    unfold h
    field_simp [P.ne']
    nlinarith [sq_nonneg ((radius L E τ)^4)]
  have R:=mul_le_mul_of_nonneg_left Q (show 0≤L/radius L E τ by positivity)
  unfold timePrime
  have X:(L/radius L E τ)*(L*radialPrime L E τ/radius L E τ)=
    L^2*radialPrime L E τ/(radius L E τ)^2:=by ring
  rw [X] at R
  simpa only [neg_div,neg_mul] using neg_le_neg R

theorem true_clock_delay {L E τ0 τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(tt:τ≤τ0):
    L^2/radius L E τ-L^2/radius L E τ0≤boundaryClock L E τ0 τ:=by
  have t0:=tp.trans_le tt
  let F:=fun s=>boundaryClock L E τ0 s-L^2/radius L E s
  have J(s:ℝ)(sp:0<s):HasDerivAt F
    (timePrime L E s-(-L^2*radialPrime L E s/(radius L E s)^2)) s:=
    (actual_time_jet lp ep t0 sp).sub (optical_jet lp ep sp)
  have A:AntitoneOn F (Ioi 0):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro s hs;exact (J s hs).continuousAt.continuousWithinAt
    · intro s hs
      have H:0<s:=by simpa using hs
      exact (J s H).differentiableAt.differentiableWithinAt
    · intro s hs
      have H:0<s:=by simpa using hs
      rw [(J s H).deriv]
      linarith [physical_clock_bound lp ep H]
  have B:=A (show τ∈Ioi (0:ℝ) from tp) (show τ0∈Ioi (0:ℝ) from t0) tt
  change boundaryClock L E τ0 τ0-L^2/radius L E τ0≤boundaryClock L E τ0 τ-L^2/radius L E τ at B
  rw [show boundaryClock L E τ0 τ0=0 by simp [boundaryClock] ] at B
  linarith

theorem actual_radius_tip {L E:ℝ}(lp:0<L)(ep:0<E):
    Tendsto (radius L E) (𝓝[>] 0) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have C:ContinuousAt (radius L E) 0:=by unfold radius radius4;fun_prop
    simpa [radius,radius4] using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with τ tp
    exact radius_pos lp ep tp

theorem actual_boundary_infinite {L E τ0:ℝ}(lp:0<L)(ep:0<E)(t0:0<τ0):
    Tendsto (boundaryClock L E τ0) (𝓝[>] 0) atTop:=by
  have R:=(tendsto_inv_nhdsGT_zero.comp (actual_radius_tip lp ep)).const_mul_atTop
    (show 0<L^2 by positivity)
  have G:=tendsto_atTop_add_const_right _ (-(L^2/radius L E τ0)) R
  have A:Tendsto (fun τ=>L^2/radius L E τ-L^2/radius L E τ0) (𝓝[>]0) atTop:=by
    exact G.congr (fun τ=>by simp only [Function.comp_apply,div_eq_mul_inv];ring)
  apply tendsto_atTop_mono' _ _ A
  filter_upwards [Ioo_mem_nhdsGT t0] with τ hz
  exact true_clock_delay lp ep hz.1 hz.2.le

theorem proper_time_elapsed {τ0 τ:ℝ}(tp:0≤τ)(tt:τ≤τ0):0≤τ0-τ ∧ τ0-τ≤τ0:=by
  exact ⟨sub_nonneg.mpr tt,sub_le_self _ tp⟩

#print axioms physical_clock_bound
#print axioms true_clock_delay
#print axioms actual_boundary_infinite
end AdS5CFT4.Moduli.FallingProbe
