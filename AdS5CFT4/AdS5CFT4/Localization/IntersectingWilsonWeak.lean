import AdS5CFT4.Localization.IntersectingWilsonWeakPair
import AdS5CFT4.Localization.SurfaceWilsonPhysical
/-! Original finite-N one-crossing physical weak-coupling slope,
from the actual pair-integral limit and independently evaluated
finite-rank doubly-wound Laguerre boundary. The figure-eight
lobes are related by A1=A−l,A2=r (Giombi--Komatsu Eq.3.32).
The resulting leading polynomial is their Eq.3.47, now from
the actual finite-rank characteristic formula. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.IntersectingWilson

def physical(N:ℕ)(A h d lam:ℝ):ℝ:=crossed N A h lam (sqrt (lam/N)) d
theorem wound_limit(N:ℕ)[NeZero N]{A h:ℝ}(A0:0<A)(H:0≤h)(J:h≤A):
    Tendsto (fun lam:ℝ↦(wound N A h lam-1)/lam) (𝓝[>] 0)
      (𝓝 (2*h*(A-h)/A^2)):=by
  have N0:0<N:=Nat.pos_of_ne_zero (NeZero.ne N)
  have NZ:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
  let c:=4*h*(A-h)/(N*A^2)
  have S:HasDerivAt (sourceLoop N) ((N:ℝ)/2) (c*0):=by
    simpa only [mul_zero] using SurfaceWilson.source_weak_deriv N0
  have T:=S.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_mul c)
  have CD:(N:ℝ)/2*c=2*h*(A-h)/A^2:=by unfold c;field_simp [NZ,A0.ne'];ring
  simp only [mul_one] at T
  rw [CD] at T
  have U:=T.tendsto_slope_zero_right
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with lam L
  have L0:0<lam:=L
  have P:0≤16*lam*h*(A-h)/A^2:=by positivity
  have Q:sourceLoop N (c*0)=1:=by
    simp [sourceLoop,assoc_at_zero N0,NZ]
  unfold wound
  rw [circleU_eq _ P]
  have R:16*lam*h*(A-h)/A^2/(4*N)=c*lam:=by unfold c;field_simp [NZ,A0.ne'];ring
  rw [R]
  simp only [Function.comp_apply,smul_eq_mul,zero_add,Q,inv_mul_eq_div]

theorem physical_weak(N:ℕ)[NeZero N]{A h d:ℝ}(A0:0<A)(H:0≤h)(J:h≤A)
    (D:0≤d)(E:d≤maxSeparate A h):
    Tendsto (fun lam:ℝ↦(physical N A h d lam-1)/lam) (𝓝[>] 0)
      (𝓝 (2*h*(A-h)/A^2-d/(2*A))):=by
  have C:Continuous (fun lam:ℝ↦sqrt (lam/N)):=by fun_prop
  have G:Tendsto (fun lam:ℝ↦sqrt (lam/N)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:= (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [zero_div,sqrt_zero] using H
  have P:=
    ((true_primitive_limit N A0 D E).comp G).div_const (2*A)
  have T:=(wound_limit N A0 H J).sub P
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with lam L
  have L0:0<lam:=L
  unfold physical crossed
  simp only [Function.comp_apply]
  field_simp [A0.ne',L0.ne']
  ring

def figureEight(N:ℕ)(A l r lam:ℝ):ℝ:=physical N A ((A-l+r)/2) (A-l-r) lam
theorem figure_eight_weak(N:ℕ)[NeZero N]{A l r:ℝ}(A0:0<A)(L:0≤l)(R:0≤r)(B:l+r≤A):
    Tendsto (fun lam:ℝ↦(figureEight N A l r lam-1)/lam) (𝓝[>] 0)
      (𝓝 ((A*(l+r)-(l-r)^2)/(2*A^2))):=by
  have E:A-l-r≤maxSeparate A ((A-l+r)/2):=by
    unfold maxSeparate
    have Q:(A-l-r)/2≤min ((A-l+r)/2) (A-(A-l+r)/2):=(le_min (by linarith) (by linarith))
    linarith
  have T:=physical_weak N A0 (h:=(A-l+r)/2) (by linarith) (by linarith)
    (d:=A-l-r) (by linarith) E
  have Q:2*((A-l+r)/2)*(A-(A-l+r)/2)/A^2-(A-l-r)/(2*A)=
       (A*(l+r)-(l-r)^2)/(2*A^2):=by field_simp [A0.ne'];ring
  rw [Q] at T
  exact T
#print axioms physical_weak
#print axioms figure_eight_weak
end AdS5CFT4.Localization.IntersectingWilson
