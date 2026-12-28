import AdS5CFT4.Moduli.D3FallingProbeProfile
import AdS5CFT4.Moduli.D3Throat

/-! Actual pullback of the near-throat ten-dimensional metric along
the selected rolling probe, including a genuine differentiable
boundary-time embedding. The intrinsic clock is proper time,
oriented outward from the endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Matrix Real MeasureTheory Set Filter
open scoped Interval Topology BigOperators

def boundaryClock(L E τ0 τ:ℝ):ℝ:=∫s in τ0..τ,timePrime L E s
def scale(L E τ:ℝ):ℝ:=radius L E τ/L

theorem timePrime_cont {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    ContinuousAt (timePrime L E) τ:=by
  have P:=radius_pos lp ep tp
  have R:ContinuousAt (radius L E) τ:=by unfold radius radius4;fun_prop
  have H:ContinuousAt (fun τ=>h L (radius L E τ)) τ:=by
    unfold h;exact continuousAt_const.div (R.pow 4) (pow_ne_zero 4 P.ne')
  unfold timePrime
  exact ((continuousAt_const.div R P.ne').mul ((H.mul_const E).const_add 1))

theorem actual_time_jet {L E τ0 τ:ℝ}(lp:0<L)(ep:0<E)(t0:0<τ0)(tp:0<τ):
    HasDerivAt (boundaryClock L E τ0) (timePrime L E τ) τ:=by
  have M:Measurable (timePrime L E):=by unfold timePrime h radius radius4;fun_prop
  have I:IntervalIntegrable (timePrime L E) volume τ0 τ:=by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    have sp:0<s:=(lt_min t0 tp).trans_le hs.1
    exact (timePrime_cont lp ep sp).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I M.stronglyMeasurable.stronglyMeasurableAtFilter (timePrime_cont lp ep tp)

theorem throat_sqrt {L r:ℝ}(lp:0<L)(rp:0<r):sqrt (h L r)=L^2/r^2:=by
  unfold h;exact throat_warp_sqrt lp rp

theorem proper_clock_normalized {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    -(sqrt (h L (radius L E τ)))⁻¹*(timePrime L E τ)^2+
      sqrt (h L (radius L E τ))*(radialPrime L E τ)^2= -1:=by
  have P:=radius_pos lp ep tp
  rw [throat_sqrt lp P,physical_radial_speed_sq lp ep tp]
  unfold timePrime h
  field_simp [lp.ne',P.ne']
  ring

def parallelTangent(t:ℝ)(i:Fin 4):FourTangent:=
    fun j=>if i=j then if i=0 then t else 1 else 0
def transverseTangent(u:ℝ)(n:FiveSphere)(i:Fin 4):D3Transverse:=
    if i=0 then u • (n:D3Transverse) else 0

def actualInduced(L E τ:ℝ)(n:FiveSphere):Matrix (Fin 4) (Fin 4) ℝ:=
    fun i j=>d3MetricPair (h L (radius L E τ))
      (parallelTangent (timePrime L E τ) i) (parallelTangent (timePrime L E τ) j)
      (transverseTangent (radialPrime L E τ) n i) (transverseTangent (radialPrime L E τ) n j)

theorem actual_transverse_jet {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(n:FiveSphere):
    HasDerivAt (fun s=>radius L E s • (n:D3Transverse)) (radialPrime L E τ • (n:D3Transverse)) τ:=
    (physical_radial_jet lp ep tp).smul_const _

theorem actual_harmonic_warp {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(n:FiveSphere):
    radialH 0 (L^4) (radius L E τ • (n:D3Transverse))=h L (radius L E τ):=by
  unfold radialH h
  rw [transverseSq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (radius_pos lp ep tp),norm_eq_of_mem_sphere,mul_one]
  ring

theorem actual_induced_FRW {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(n:FiveSphere):
    actualInduced L E τ n=Matrix.diagonal (fun i=>if i=0 then -1 else (scale L E τ)^2):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [actualInduced,d3MetricPair,parallelTangent,transverseTangent,Matrix.diagonal_apply,minkowski4,
      Fin.sum_univ_four,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  · rw [←proper_clock_normalized lp ep tp]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (radialPrime_pos lp ep tp),norm_eq_of_mem_sphere,mul_one]
    ring
  all_goals
    rw [throat_sqrt lp (radius_pos lp ep tp)]
    unfold scale
    field_simp [lp.ne',(radius_pos lp ep tp).ne'] <;>ring

#print axioms actual_time_jet
#print axioms actual_transverse_jet
#print axioms actual_induced_FRW
end AdS5CFT4.Moduli.FallingProbe
