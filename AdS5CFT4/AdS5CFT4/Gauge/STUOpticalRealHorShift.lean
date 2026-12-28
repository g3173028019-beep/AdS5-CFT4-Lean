import AdS5CFT4.Gauge.STUOpticalAllHorizon
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set AdS5CFT4.Moduli.STU
open STURCurrentMode AdS5CFT4.Gauge.FuchsTaylor

theorem opt_hor_residue_square{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(s:ℂ)(v:OState):
    let A:=optHorOp Q h s 0
    A (A v)=(-(2*s/(optB Q h 1:ℂ))) • A v:=by
  dsimp only
  let A:=optHorOp Q h s 0
  let b:ℂ:=optB Q h 1
  have B0:b≠0:=ofReal_ne_zero.mpr (optB_pos hp qp temp (by norm_num)).ne'
  have E (i:Fin 3):(A (A v)).1 i=(-(2*s/b))*(A v).1 i:=by
    have F:=opt_hor_first Q h s (A v) i
    have G:=opt_hor_second hp qp temp s v i
    change (A v).2 i=s*(α Q h 1 i:ℂ)*(A v).1 i at G
    change (A (A v)).1 i= -s/b*(A v).1 i-1/(b*(α Q h 1 i:ℂ))*(A v).2 i at F
    rw [F,G]
    have A0:(α Q h 1 i:ℂ)≠0:=ofReal_ne_zero.mpr (optAlpha_pos hp qp (by norm_num) i).ne'
    field_simp [B0,A0] <;>ring
  apply Prod.ext
  · funext i;exact E i
  · funext i
    change (A (A v)).2 i=(-(2*s/b))*(A v).2 i
    have F:=opt_hor_second hp qp temp s (A v) i
    have G:=opt_hor_second hp qp temp s v i
    change (A (A v)).2 i=s*(α Q h 1 i:ℂ)*(A (A v)).1 i at F
    change (A v).2 i=s*(α Q h 1 i:ℂ)*(A v).1 i at G
    rw [F,E,G];ring

theorem opt_hor_shift_unit_nonnegative{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0≤s.re)(n:ℕ)(hn:1≤n):
    IsUnit (FuchsTaylor.shift (optHorOp Q h s 0) n):=by
  let A:=optHorOp Q h s 0
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have n0:(n:ℂ)≠0:=by exact_mod_cast (show n≠0 by omega)
  have bp:=optB_pos hp qp temp (u:=1) (by norm_num)
  have B0:(optB Q h 1:ℂ)≠0:=ofReal_ne_zero.mpr bp.ne'
  have C0:(n:ℂ)+2*s/(optB Q h 1:ℂ)≠0:=by
    intro F
    have H:(n:ℂ)*(optB Q h 1:ℂ)+2*s=0:=by
      calc
        _=((n:ℂ)+2*s/(optB Q h 1:ℂ))*(optB Q h 1:ℂ):=by field_simp [B0] <;>ring
        _=0:=by rw [F,zero_mul]
    have R:=congrArg Complex.re H
    norm_num [Complex.add_re,Complex.mul_re] at R
    linarith [mul_pos np bp]
  have Z(v:OState)(H:FuchsTaylor.shift A n v=0):v=0:=by
    change (n:ℂ) • v-A v=0 at H
    have V:(n:ℂ) • v=A v:=sub_eq_zero.mp H
    have E:(n:ℂ) • A v=A (A v):=by
      calc
        _=A ((n:ℂ) • v):=(map_smul A _ _).symm
        _=_:=congrArg A V
    have R:A (A v)=(-(2*s/(optB Q h 1:ℂ))) • A v:=opt_hor_residue_square hp qp temp s v
    rw [R] at E
    have B:((n:ℂ)+2*s/(optB Q h 1:ℂ)) • A v=0:=by rw [add_smul,E,neg_smul,neg_add_cancel]
    have A0:A v=0:=(smul_eq_zero.mp B).resolve_left C0
    exact (smul_eq_zero.mp (V.trans A0)).resolve_left n0
  apply end_unit_of_injective
  intro v w E
  exact sub_eq_zero.mp (Z (v-w) (by rw [map_sub,E,sub_self]))
#print axioms opt_hor_residue_square
#print axioms opt_hor_shift_unit_nonnegative
end AdS5CFT4.Gauge.STUOpticalAll
