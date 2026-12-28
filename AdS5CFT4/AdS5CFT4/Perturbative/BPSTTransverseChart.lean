import AdS5CFT4.Perturbative.BPSTHyperbolicModes
import AdS5CFT4.Protected.ShearChordEquation
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Transverse propagator on the actual Poincaré impact-parameter chart

Use the AdS₅ project's independent spin-two chord and its component jets.
For every smooth radial profile, the actual two horizontal derivatives
and the Poincaré-depth derivatives reduce to the intrinsic H³ radial
equation. The other endpoint has arbitrary positive depth and horizontal
separation; this is not a forward, zero-horizontal-momentum ansatz. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.H3
open Real Filter Set AdS5CFT4.Protected.Witten.ShearChord
open scoped Topology
set_option linter.unusedSimpArgs false

abbrev Field:=ℝ→ℝ→ℝ→ℝ
def spaceOp (g:Field) (z x y:ℝ) :=
  z^2*(deriv (deriv (fun w=>g w x y)) z+deriv (deriv (fun t=>g z t y)) x+
    deriv (deriv (g z x)) y)-z*deriv (fun w=>g w x y) z
def inChart (f:ℝ→ℝ) (b:ℝ) : Field:=fun z x y=>f (arcosh (chord z b x y))
def reg (f:ℝ→ℝ) (b:ℝ):=∀x>b,ContDiffAt ℝ 2 f x

theorem chain2 {f:ℝ→ℝ} (C:reg f 1) {p v:ℝ→ℝ} {x j:ℝ} (H:1<p x)
    (P:∀ᶠ t in 𝓝 x, HasDerivAt p (v t) t) (D:HasDerivAt v j x):
    deriv (fun t=>f (p t)) x=deriv f (p x)*v x ∧
    deriv (deriv (fun t=>f (p t))) x=deriv (deriv f) (p x)*v x^2+deriv f (p x)*j:=by
  have A:∀ᶠ t in 𝓝 x,1<p t:=P.self_of_nhds.continuousAt (lt_mem_nhds H)
  have E:(deriv (fun t=>f (p t)))=ᶠ[𝓝 x] fun t=>deriv f (p t)*v t:=by
    filter_upwards [P,A] with t B Y
    exact (((C _ Y).differentiableAt (by norm_num)).hasDerivAt.comp t B).deriv
  have F:=E.self_of_nhds
  have U:ContDiffAt ℝ 1 (deriv f) (p x):=(C _ H).derivWithin (by decide)
  have J:=((U.differentiableAt (by norm_num)).hasDerivAt.comp x P.self_of_nhds).fun_mul D
  refine ⟨F,?_⟩;rw [E.deriv_eq];convert J.deriv using 1 <;>first | rfl | (simp only [Function.comp_apply];ring)

theorem chord_op {f:ℝ→ℝ} (C:reg f 1) {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ)
    (A:0<(z-b)^2+x^2+y^2):
    spaceOp (fun z x y=>f (chord z b x y)) z x y=
      (chord z b x y^2-1)*deriv (deriv f) (chord z b x y)+3*chord z b x y*deriv f (chord z b x y):=by
  have H:=chord_pos Z B A
  have U:=chain2 C (p:=fun t=>chord t b x y) H ((lt_mem_nhds Z).mono (fun t h=>zderiv h B x y)) (zsecond Z B x y)
  have V:=chain2 C (p:=fun t=>chord z b t y) H (Eventually.of_forall (fun t=>xderiv Z B t y)) (xsecond z b x)
  have V':=chain2 C (p:=fun t=>chord z b t x) (show 1<chord z b y x by simpa only [symmetry z b y x] using H)
    (Eventually.of_forall (fun t=>xderiv Z B t x)) (xsecond z b y)
  simp only [fun t=>symmetry z b t x] at V'
  unfold spaceOp;rw [U.1,U.2,V.2,V'.2,←chord_gradient Z B,←chord_hessian Z B];ring

theorem radial_cosh {f:ℝ→ℝ} (C:reg f 1) {r:ℝ} (R:0<r):
    lap (fun s=>f (cosh s)) r=(cosh r^2-1)*deriv (deriv f) (cosh r)+3*cosh r*deriv f (cosh r):=by
  have H:1<cosh r:=one_lt_cosh.mpr R.ne'
  have E:(fun t=>sinh t^2*deriv (fun v=>f (cosh v)) t)=ᶠ[𝓝 r] fun t=>sinh t^3*deriv f (cosh t):=by
    filter_upwards [lt_mem_nhds R] with t T
    have K:=((C _ (one_lt_cosh.mpr T.ne')).differentiableAt (by norm_num)).hasDerivAt.comp t (hasDerivAt_cosh t)
    change sinh t^2*deriv (f ∘ cosh) t=_;rw [K.deriv];ring
  have U:ContDiffAt ℝ 1 (deriv f) (cosh r):=(C _ H).derivWithin (by decide)
  have D:=((hasDerivAt_sinh r).pow 3).fun_mul ((U.differentiableAt (by norm_num)).hasDerivAt.comp r (hasDerivAt_cosh r))
  unfold lap;rw [E.deriv_eq];change deriv (fun t=>sinh t^3*(deriv f ∘ cosh) t) r/_=_
  simp only [Pi.pow_apply] at D
  rw [D.deriv];simp only [Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub]
  rw [show cosh r^2-1=sinh r^2 by linarith [cosh_sq_sub_sinh_sq r] ];field_simp [(sinh_pos_iff.mpr R).ne'] <;> ring

theorem geometric_lap {f:ℝ→ℝ} (C:reg f 0) {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
    spaceOp (inChart f b) z x y=lap f (arcosh (chord z b x y)):=by
  let F:=fun s=>f (arcosh s)
  have S:reg F 1:=fun s h=>(C _ (arcosh_pos h)).comp s (contDiffAt_arcosh h)
  let d:=arcosh (chord z b x y);have H:=chord_pos Z B A;have D:0<d:=arcosh_pos H
  have U:=radial_cosh S D;rw [show cosh d=chord z b x y from cosh_arcosh H.le] at U
  change spaceOp (fun z x y=>F (chord z b x y)) z x y=lap f d
  rw [chord_op S Z B x y A,←U];unfold lap
  have E:(fun t=>F (cosh t))=ᶠ[𝓝 d] f:=by filter_upwards [lt_mem_nhds D] with t h;exact congrArg f (arcosh_cosh h.le)
  have J:(fun t=>sinh t^2*deriv (fun s=>F (cosh s)) t)=ᶠ[𝓝 d] (fun t=>sinh t^2*deriv f t):=by
    filter_upwards [E.deriv] with t h;rw [h]
  rw [J.deriv_eq]

theorem smooth_wave (ν:ℝ):reg (wave ν) 0:=by
  intro r R;unfold wave lift;apply ContDiffAt.div _ (by fun_prop) (sinh_pos_iff.mpr R).ne'
  by_cases X:ν=0
  · subst ν;rw [show incoming 0=id by funext t;simp [incoming] ];fun_prop
  · rw [show incoming ν=fun t=>sin (ν*t)/ν by funext t;simp [incoming,X] ];fun_prop
theorem smooth_green (μ:ℝ):reg (resolvent μ) 0:=by
  intro r R;unfold resolvent;fun_prop (disch:=first | positivity | exact (sinh_pos_iff.mpr R).ne' | exact mul_ne_zero (by positivity) (sinh_pos_iff.mpr R).ne')
theorem chart_green (μ:ℝ) {z b:ℝ} (Z:0<z) (B:0<b) (x y:ℝ) (A:0<(z-b)^2+x^2+y^2):
    spaceOp (inChart (resolvent μ) b) z x y=(μ^2-1)*inChart (resolvent μ) b z x y:=by
  rw [geometric_lap (smooth_green μ) Z B x y A,resolvent_equation _ (arcosh_pos (chord_pos Z B A))];rfl

end AdS5CFT4.Perturbative.Regge.H3
#print axioms AdS5CFT4.Perturbative.Regge.H3.chart_green
