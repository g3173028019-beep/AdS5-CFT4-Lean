import AdS5CFT4.Gauge.GPPZInertModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Original five-dimensional inert scalar covariant wave equation.
The actual GPPZ metric inverse and true Christoffel symbols from
the independent wall geometry are used to contract the ordinary
second derivatives of the rest-frame scalar mode. The selected
η=0 background has no linear stress/mixed potential source
(previous leaf), unlike the active scalar channel. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real AdS5CFT4.Moduli.RGWall AdS5CFT4.Moduli.RGWall.GPPZ
open AdS5CFT4.Moduli.RGWall.Ix

def ω(n:ℕ)(L:ℝ):ℝ:=2*Real.sqrt ((n:ℝ)*((n:ℝ)+3))/L

theorem frequency_square(n:ℕ){L:ℝ}(hl:0<L):ω n L^2=mass2 n L:=by
  unfold ω mass2
  have S:Real.sqrt ((n:ℝ)*((n:ℝ)+3))^2=(n:ℝ)*((n:ℝ)+3):=Real.sq_sqrt (by positivity)
  field_simp [hl.ne']
  nlinarith only [S]

def restMode(n:ℕ)(L u t:ℝ):ℝ:=η n L u*cos (ω n L*t)
def modeR(n:ℕ)(L u t:ℝ):ℝ:=η1 n L u*cos (ω n L*t)
def modeT(n:ℕ)(L u t:ℝ):ℝ:= -ω n L*η n L u*sin (ω n L*t)

theorem actual_radial_jet(n:ℕ)(L u t:ℝ):
    HasDerivAt (fun s=>restMode n L s t) (modeR n L u t) u:=
  (η_jet n L u).mul_const _
theorem actual_time_jet(n:ℕ)(L u t:ℝ):
    HasDerivAt (restMode n L u) (modeT n L u t) t:=by
  have D:=((hasDerivAt_id' t).const_mul (ω n L)).cos
  unfold restMode modeT
  apply (D.const_mul (η n L u)).congr_deriv
  ring
theorem actual_radial_second(n:ℕ)(L u t:ℝ):
    HasDerivAt (fun s=>modeR n L s t) (η2 n L u*cos (ω n L*t)) u:=
  (η1_jet n L u).mul_const _
theorem actual_time_second(n:ℕ)(L u t:ℝ):
    HasDerivAt (modeT n L u) (-ω n L^2*restMode n L u t) t:=by
  unfold modeT restMode
  apply (((hasDerivAt_id' t).const_mul (ω n L)).sin.const_mul (-ω n L*η n L u)).congr_deriv
  ring

def grad(n:ℕ)(L u t:ℝ)(i:Ix):ℝ:=match i with
  | r=>modeR n L u t
  | b i=>if i=0 then modeT n L u t else 0
def second(n:ℕ)(L u t:ℝ)(i j:Ix):ℝ:=match i,j with
  | r,r=>η2 n L u*cos (ω n L*t)
  | b i,b j=>if i=0 ∧ j=0 then -ω n L^2*restMode n L u t else 0
  | r,b i | b i,r=>if i=0 then -ω n L*η1 n L u*sin (ω n L*t) else 0

theorem actual_mixed_time(n:ℕ)(L u t:ℝ):
    HasDerivAt (modeR n L u) (-ω n L*η1 n L u*sin (ω n L*t)) t:=by
  unfold modeR
  apply (((hasDerivAt_id' t).const_mul (ω n L)).cos.const_mul (η1 n L u)).congr_deriv
  ring
theorem actual_mixed_radial(n:ℕ)(L u t:ℝ):
    HasDerivAt (fun s=>modeT n L s t) (-ω n L*η1 n L u*sin (ω n L*t)) u:=by
  unfold modeT
  apply (((η_jet n L u).const_mul (-ω n L)).mul_const (sin (ω n L*t))).congr_deriv
  ring

def originalWave(n:ℕ)(L u t:ℝ):ℝ:=
  sum5 (fun a=>sum5 (fun b=>inverse (warp L u) a b*
    (second n L u t a b-sum5 (fun c=>christoffel (warp L) u c a b*grad n L u t c))))

theorem actual_wave_contraction {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ)(t:ℝ):
    originalWave n L u t=η2 n L u*cos (ω n L*t)+4*D L u*modeR n L u t+
      exp (-2*warp L u)*ω n L^2*restMode n L u t:=by
  unfold originalWave
  simp_rw [genuine_symbols (warp_jet hl hu)]
  norm_num [sum5,inverse,symbols,second,grad,AdS5CFT4.Moduli.RGWall.eta,Fin.sum_univ_four]
  have E:exp (-2*warp L u)*exp (2*warp L u)=1:=by rw [←exp_add,show -2*warp L u+2*warp L u=0 by ring,exp_zero]
  ring_nf
  -- the diagonal boundary trace reduces four identical connection rows
  have F:exp (-(warp L u*2)) * exp (warp L u*2)=1:=by convert E using 1 <;>ring
  linear_combination 4*D L u*modeR n L u t*F

theorem actual_inert_KG {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ)(t:ℝ):
    originalWave n L u t-inertMass L u*restMode n L u t=0:=by
  rw [actual_wave_contraction hl hu,frequency_square n hl]
  unfold restMode modeR
  linear_combination cos (ω n L*t)*actual_radial_equation hl hu n
#print axioms actual_radial_jet
#print axioms actual_time_second
#print axioms actual_wave_contraction
#print axioms actual_inert_KG
end AdS5CFT4.Gauge.GPPZInert
