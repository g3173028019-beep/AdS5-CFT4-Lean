import AdS5CFT4.Moduli.D3StaticLoveGeometry

/-! ℓ=2 resonance in the actual static full D3 scalar radial equation.
Use a logarithmic tail in physical r (not a formal index relabel).
Every derivative of the finite ansatz is the literal real derivative
on the positive radial domain and is tied to the geometric KG flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.FullBlackD3.StaticLove
open Real Filter Set Complex
open scoped Topology

def logAnsatz (a b c r:ℝ):ℝ:=r^2+a/r^2+(b*Real.log r+c)/r^6
def logSlope (a b c r:ℝ):ℝ:=2*r-2*a/r^3+(b-6*(b*Real.log r+c))/r^7
def logSecond (a b c r:ℝ):ℝ:=2+6*a/r^4+(-13*b+42*(b*Real.log r+c))/r^8

theorem log_jet (a b c:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (logAnsatz a b c) (logSlope a b c r) r:=by
  have J:=((Real.hasDerivAt_log rp.ne').const_mul b).add_const c
  have A:=(hasDerivAt_const r a).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 rp.ne')
  have B:=J.div (hasDerivAt_pow 6 r) (pow_ne_zero 6 rp.ne')
  apply (((hasDerivAt_pow 2 r).add A).add B).congr_deriv
  unfold logSlope
  field_simp [rp.ne']
  ring

theorem log_slope_jet (a b c:ℝ){r:ℝ}(rp:0<r):
    HasDerivAt (logSlope a b c) (logSecond a b c r) r:=by
  have J:=((Real.hasDerivAt_log rp.ne').const_mul b).add_const c
  have A:=(hasDerivAt_const r (2*a)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 rp.ne')
  have B:=((hasDerivAt_const r b).sub (J.const_mul 6)).div
    (hasDerivAt_pow 7 r) (pow_ne_zero 7 rp.ne')
  apply ((((hasDerivAt_id r).const_mul 2).sub A).add B).congr_deriv
  unfold logSecond
  simp only [Pi.sub_apply]
  field_simp [rp.ne']
  ring

def scalarOp2(B r u v w:ℝ):ℝ:=p B r*w+(5*r^4-B)*v-12*r^3*u

theorem actual_scalarOp2 (B:ℝ)(u v:ℝ→ℝ){r w:ℝ}(rp:0<r)
    (U:∀s>0,HasDerivAt u (v s) s)(V:HasDerivAt v w r):
    residual 2 B (fun s=>(u s:ℂ)) r=(scalarOp2 B r (u r) (v r) w:ℂ):=by
  have E: (fun s=>(p B s:ℂ)*deriv (fun s=>(u s:ℂ)) s)=ᶠ[𝓝 r]
      (fun s=>((p B s*v s:ℝ):ℂ)):=by
    filter_upwards [Ioi_mem_nhds rp] with s hs
    rw [(U s hs).ofReal_comp.deriv]
    push_cast
    rfl
  have P:HasDerivAt (p B) (5*r^4-B) r:=by
    unfold p
    convert (hasDerivAt_pow 5 r).sub ((hasDerivAt_id r).const_mul B) using 1
    <;>norm_num [Pi.sub_apply]
    funext s;rfl
  have F:=(P.mul V).ofReal_comp
  change HasDerivAt (fun s=>((p B s*v s:ℝ):ℂ)) (((5*r^4-B)*v r+p B r*w:ℝ):ℂ) r at F
  unfold residual scalarOp2
  rw [E.deriv_eq,F.deriv]
  push_cast
  ring

theorem log_true_residual (B a b c:ℝ){r:ℝ}(rp:0<r):
    scalarOp2 B r (logAnsatz a b c r) (logSlope a b c r) (logSecond a b c r)=
      (-4*B-16*a)*r+(-4*B*a-8*b)/r^3+
      B*(12*b-36*c-36*b*Real.log r)/r^7:=by
  unfold scalarOp2 p logAnsatz logSlope logSecond
  field_simp [rp.ne']
  ring

theorem actual_log_kg (B a b c:ℝ){r:ℝ}(rp:0<r):
    residual 2 B (fun s=>(logAnsatz a b c s:ℂ)) r=
      (((-4*B-16*a)*r+(-4*B*a-8*b)/r^3+
      B*(12*b-36*c-36*b*Real.log r)/r^7:ℝ):ℂ):=by
  rw [actual_scalarOp2 B _ _ rp (fun s hs=>log_jet a b c hs) (log_slope_jet a b c rp),
    log_true_residual B a b c rp]

#print axioms log_jet
#print axioms log_slope_jet
#print axioms actual_log_kg
end AdS5CFT4.Moduli.FullBlackD3.StaticLove
