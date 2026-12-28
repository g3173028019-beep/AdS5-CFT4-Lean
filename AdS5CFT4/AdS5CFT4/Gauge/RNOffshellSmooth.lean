import AdS5CFT4.Gauge.RNOffshellElectric
/-! Smooth bolt, positive disk center and smooth sphere
radius, independent from the conical on-shell family.
Physical gauge potential coefficient already proved smooth. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNOffshell
open Real
theorem disk_metric_smooth {L h a K:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(kp:0<K)(U V:ℝ):
    ContDiffAt ℝ ⊤ (fun xy:ℝ×ℝ=>cart L h a K xy.1 xy.2 U V) (0,0):=by
  have H: h^2≠0:=pow_ne_zero _ hp.ne'
  have K0:K^2≠0:=pow_ne_zero _ kp.ne'
  have d0neq:=T.ne'
  have D:d L h a 0≠0:=by simpa using (d_pos lp hp T (s:=0) le_rfl).ne'
  have S:ContDiffAt ℝ ⊤ (fun xy:ℝ×ℝ=>xy.1^2+xy.2^2) (0,0):=by fun_prop
  have A:ContDiffAt ℝ ⊤ (radialA L h a) 0:=by
    unfold radialA d
    fun_prop (disch:=first | exact H | exact lp.ne' | exact d0neq | exact D | positivity)
  have B:ContDiffAt ℝ ⊤ (angularB L h a K) 0:=by
    unfold angularB d n0
    fun_prop (disch:=first | exact H | exact lp.ne' | exact d0neq | exact D | exact K0 | positivity)
  have C:ContDiffAt ℝ ⊤ (radialC L h a K) 0:=by
    unfold radialC angularCorrection d1 n1 n0
    have Dsmooth:ContDiffAt ℝ ⊤ (d L h a) 0:=by
      unfold d;fun_prop (disch:=first | exact H | exact lp.ne' | positivity)
    fun_prop (disch:=first | exact H | exact lp.ne' | exact d0neq | exact D | exact K0 | positivity)
  have B0:ContDiffAt ℝ ⊤ (angularB L h a K) ((fun xy:ℝ×ℝ=>xy.1^2+xy.2^2) (0,0)):=by simpa using B
  have C0:ContDiffAt ℝ ⊤ (radialC L h a K) ((fun xy:ℝ×ℝ=>xy.1^2+xy.2^2) (0,0)):=by simpa using C
  have Q:ContDiffAt ℝ ⊤ (fun xy:ℝ×ℝ=>(xy.1*U+xy.2*V)^2) (0,0):=by fun_prop
  unfold cart
  exact ((B0.comp (0,0) S).mul contDiffAt_const).add ((C0.comp (0,0) S).mul Q)
theorem center_positive{L h a K:ℝ}(lp:0<L)(hp:0<h)(T:0<d0 L h a)(kp:0<K){U V:ℝ}
    (H:0<U^2+V^2):0<cart L h a K 0 0 U V:=by
  have B:=actual_balance lp hp T kp (s:=0) le_rfl
  simp only [zero_mul,add_zero] at B
  unfold cart
  simp only [zero_pow (by decide:2≠0),zero_add,zero_mul,mul_zero,add_zero]
  rw [B]
  unfold radialA
  exact mul_pos (one_div_pos.mpr (d_pos lp hp T (s:=0) le_rfl)) H
theorem sphere_smooth(h:ℝ):
    ContDiff ℝ ⊤ (fun xy:ℝ×ℝ=>h^2+xy.1^2+xy.2^2):=by fun_prop
#print axioms disk_metric_smooth
#print axioms center_positive
end AdS5CFT4.Gauge.RNOffshell
