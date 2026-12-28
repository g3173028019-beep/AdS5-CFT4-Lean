import AdS5CFT4.Moduli.D3FallingProbeIntrinsic
import AdS5CFT4.Moduli.D3IIBProduct
import AdS5CFT4.Moduli.D3MovingEMCone

/-! Distinguish the divergent induced curvature and the smooth
constant-radius ambient throat by their actual separate metrics.
The previously derived eight bosonic local cones on the same
probe narrow in the physical boundary clock. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Real Filter Set
open scoped Topology BigOperators
open AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Moduli.IIB (FI)

def ambientSign : FI→ℝ
  | .inl i=>if i=0 then -1 else 1
  | .inr _=>1
def ambientScalar(L z:ℝ)(x:Four)(n:FiveSphere):ℝ:=
    ∑i:FI,ambientSign i*IIB.tenRicci L z x n i i

theorem true_ambient_scalar {L z:ℝ}(lp:0<L)(zp:0<z)(x:Four)(n:FiveSphere):
    ambientScalar L z x n=0:=by
  unfold ambientScalar
  simp_rw [IIB.tensor_Einstein lp zp]
  rw [Fintype.sum_sum_type]
  simp only [ambientSign,IIB.left_src,IIB.right_src,IIB.flat5]
  norm_num [Fin.sum_univ_succ]
  ring

theorem ambient_on_falling {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(x:Four)(n:FiveSphere):
    ambientScalar L (L^2/radius L E τ) x n=0:=
    true_ambient_scalar lp (div_pos (sq_pos_of_ne_zero lp.ne') (radius_pos lp ep tp)) x n

def clockSpeed(L E τ:ℝ):ℝ:=sqrt (branch L (radius L E τ) (velocity L E τ))
def scaledMoment(L τ:ℝ):ℝ:=4*τ/L+8*τ^2/L^2

theorem actual_clock_speed {L E τ:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ):
    clockSpeed L E τ=scaledMoment L τ/(1+scaledMoment L τ):=by
  have H:=h_pos lp (radius_pos lp ep tp)
  have D:0<scaledMoment L τ:=by unfold scaledMoment;positivity
  have Q:h L (radius L E τ)*E=1/scaledMoment L τ:=by
    unfold h
    rw [literal_radius4 lp ep tp]
    unfold radius4 scaledMoment
    field_simp [lp.ne',ep.ne',tp.ne',show L+2*τ≠0 by positivity] <;>ring
  unfold clockSpeed
  rw [actual_branch lp ep tp,sqrt_sq (by positivity),Q]
  field_simp [D.ne',show 1+scaledMoment L τ≠0 by positivity]
  ring

theorem boundary_speed_rate {L E:ℝ}(lp:0<L)(ep:0<E):
    Tendsto (fun τ=>clockSpeed L E τ/τ) (𝓝[>]0) (𝓝 (4/L)):=by
  let G:=fun τ:ℝ=>(4/L+8*τ/L^2)/(1+scaledMoment L τ)
  have C:ContinuousAt G 0:=by unfold G scaledMoment;fun_prop (disch:=simp)
  have G0:G 0=4/L:=by simp [G,scaledMoment]
  rw [←G0]
  apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with τ tp
  have P:0<τ:=tp
  rw [actual_clock_speed lp ep P]
  unfold G scaledMoment
  field_simp [lp.ne',P.ne',show 1+(4*τ/L+8*τ^2/L^2)≠0 by positivity] <;>ring

theorem falling_scalar_cone {L E τ T:ℝ}(lp:0<L)(ep:0<E)(tp:0<τ)(Tp:0<T)
    (ω:ℝ)(k:Fin 3→ℝ)(A:Fin 6→ℝ)(an:A≠0):
    MovingScalar.kineticQuad T (h L (radius L E τ)) (velocity L E τ)
       (MovingScalar.planeGradient ω k A)=0 ↔
      ω^2=clockSpeed L E τ^2*MovingScalar.spatialMomentum k:=by
  have B:=actual_branch_pos lp ep tp
  rw [MovingScalar.common_actual_scalar_cone Tp B ω k A an]
  unfold MovingScalar.slowFactor clockSpeed
  rw [sq_sqrt B.le]
  rfl

#print axioms true_ambient_scalar
#print axioms actual_clock_speed
#print axioms boundary_speed_rate
#print axioms falling_scalar_cone
end AdS5CFT4.Moduli.FallingProbe
