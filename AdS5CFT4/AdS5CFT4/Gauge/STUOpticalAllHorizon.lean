import AdS5CFT4.Gauge.STUOpticalAllOperators
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor
theorem opt_hor_first(Q:Charge)(h:ℝ)(s:ℂ)(v:OState)(i:Fin 3):
    (optHorOp Q h s 0 v).1 i= -s/(optB Q h 1:ℂ)*v.1 i-1/((optB Q h 1:ℂ)*(α Q h 1 i:ℂ))*v.2 i:=by
  rw [optHorOp,optical_op_read]
  simp [optHorCoeff,opticalApply] <;>ring
theorem opt_hor_second{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(v:OState)(i:Fin 3):
    (optHorOp Q h s 0 v).2 i=s*(α Q h 1 i:ℂ)*(optHorOp Q h s 0 v).1 i:=by
  rw [opt_hor_first,optHorOp,optical_op_read]
  have B0:(optB Q h 1:ℂ)≠0:=ofReal_ne_zero.mpr (optB_pos hp qp temp (by norm_num)).ne'
  have A0:(α Q h 1 i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp (by norm_num) i).ne'
  simp [optHorCoeff,opticalApply]
  field_simp [B0,A0] <;>ring
def optHorSeed(Q:Charge)(h:ℝ)(s:ℂ)(c:CVec):OState:=(c,fun i=> -s*(α Q h 1 i:ℂ)*c i)
theorem opt_hor_seed_zero{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(c:CVec):
    optHorOp Q h s 0 (optHorSeed Q h s c)=0:=by
  have E(i:Fin 3):(optHorOp Q h s 0 (optHorSeed Q h s c)).1 i=0:=by
    rw [opt_hor_first]
    have B0:(optB Q h 1:ℂ)≠0:=ofReal_ne_zero.mpr (optB_pos hp qp temp (by norm_num)).ne'
    have A0:(α Q h 1 i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp (by norm_num) i).ne'
    simp only [optHorSeed]
    field_simp [B0,A0] <;>ring
  apply Prod.ext
  · funext i;exact E i
  · funext i;rw [opt_hor_second hp qp temp,E,mul_zero];rfl
theorem opt_hor_shift_unit{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(n:ℕ)(hn:1≤n):
    IsUnit (FuchsTaylor.shift (optHorOp Q h s 0) n):=by
  let A:=optHorOp Q h s 0
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n0:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have bp:=optB_pos hp qp temp (u:=1) (by norm_num)
  have B0:(optB Q h 1:ℂ)≠0:=ofReal_ne_zero.mpr bp.ne'
  have C0:(n:ℂ)+2*s/(optB Q h 1:ℂ)≠0:=by
    intro E
    have H:(n:ℂ)*(optB Q h 1:ℂ)+2*s=0:=by
      calc
        _=((n:ℂ)+2*s/(optB Q h 1:ℂ))*(optB Q h 1:ℂ):=by field_simp [B0] <;>ring
        _=0:=by rw [E,zero_mul]
    have V:=congrArg Complex.re H
    norm_num [Complex.add_re,Complex.mul_re] at V
    linarith [mul_pos np bp]
  have Zero(v:OState)(Z:FuchsTaylor.shift A n v=0):v=0:=by
    change (n:ℂ) • v-A v=0 at Z
    have Z0:(n:ℂ) • v=A v:=sub_eq_zero.mp Z
    have F(i:Fin 3):(n:ℂ)*v.1 i=(A v).1 i:=congrArg (fun w:OState=>w.1 i) Z0
    have G(i:Fin 3):(n:ℂ)*v.2 i=(A v).2 i:=congrArg (fun w:OState=>w.2 i) Z0
    have P(i:Fin 3):v.2 i=s*(α Q h 1 i:ℂ)*v.1 i:=by
      apply mul_left_cancel₀ n0
      calc
        _=(A v).2 i:=G i
        _=s*(α Q h 1 i:ℂ)*(n:ℂ)*v.1 i:=by unfold A;rw [opt_hor_second hp qp temp,←F];ring
        _=_:=by ring
    have U(i:Fin 3):v.1 i=0:=by
      have A0:(α Q h 1 i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp (by norm_num) i).ne'
      have V:(A v).1 i=-(2*s/(optB Q h 1:ℂ))*v.1 i:=by unfold A;rw [opt_hor_first,P];field_simp [A0,B0] <;>ring
      have Z':((n:ℂ)+2*s/(optB Q h 1:ℂ))*v.1 i=0:=by have H:=F i;rw [V] at H;linear_combination H
      exact (mul_eq_zero.mp Z').resolve_left C0
    apply Prod.ext
    · funext i;exact U i
    · funext i;rw [P,U,mul_zero];rfl
  apply end_unit_of_injective
  intro v w E
  exact sub_eq_zero.mp (Zero (v-w) (by rw [map_sub,E,sub_self]))
theorem actual_opt_hor_germ{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re)(c:CVec):
    ∃v dv:ℝ→OState,AnalyticAt ℝ v 0∧v 0=optHorSeed Q h s c∧∃δ>0,
      ∀x:ℝ,‖x‖<δ→HasDerivAt v (dv x) x∧x • dv x=optHorOp Q h s x (v x):=by
  obtain ⟨v,dv,A,V,δ,dp,J⟩:=actual_fuchs_analytic_solution (opt_horizon_analytic hp qp temp s)
    (fun n hn=>opt_hor_shift_unit hp qp temp hs n hn) (optHorSeed Q h s c) (opt_hor_seed_zero hp qp temp s c)
  exact ⟨v,dv,A,V,δ,dp,fun x H=>by simpa only [zero_add] using J x H⟩
#print axioms opt_hor_shift_unit
#print axioms actual_opt_hor_germ
end AdS5CFT4.Gauge.STUOpticalAll
