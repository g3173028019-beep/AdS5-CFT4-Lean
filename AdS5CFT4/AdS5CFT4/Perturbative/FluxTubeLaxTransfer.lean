import AdS5CFT4.Perturbative.FluxTubeLaxRawJets
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Source Lax numerator: diagonal wSpec±iJ0, upper right −iJ+,
lower left iJ− (SVW 1208.0841 Eqs.47,50,53). The 0,∞ small
solutions select the upper-left entry of the ordered two-site
monodromy. We work with this numerator, before dividing each
site by sqrt(wSpec²+1/4); its exact physical partial derivatives are
the operators defined below, not commuting dummy variables. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Lax
open Complex Filter Matrix
open scoped Topology Matrix

def left00(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=wSpec*f x y+I*J0x s f x y
def left01(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:= -I*Jplusx s f x y
def right00(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=wSpec*f x y+I*J0y s f x y
def right10(f:FieldFn)(x y:ℂ):ℂ:=I*Jminusy f x y
def transfer(s wSpec:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=
    left00 s wSpec (right00 s wSpec f) x y+left01 s (right10 f) x y

def sZero:Fin 2→ℂ:=![0,1]
def sInfinity:Fin 2→ℂ:=![1,0]
def epsilon:Matrix (Fin 2) (Fin 2) ℂ:=!![0,1;-1,0]

theorem actual_boundary_projection(M:Matrix (Fin 2) (Fin 2) ℂ):
    dotProduct (sZero ᵥ*epsilon) (M *ᵥ sInfinity)/
      dotProduct (sZero ᵥ*epsilon) sInfinity=M 0 0:=by
  simp [sZero,sInfinity,epsilon,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

def rightRadial0(s wSpec β:ℂ)(f:ℂ→ℂ)(r:ℂ):ℂ:=
    (wSpec+I*(β+s))*f r-I*radial f r
def rightRadial1(β:ℂ)(f:ℂ→ℂ)(r:ℂ):ℂ:=I*(β*f r-radial f r)

theorem right00_raw(s wSpec α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    right00 s wSpec (raw α β f) x y=raw α β (rightRadial0 s wSpec β f) x y:=by
  unfold right00;rw [J0y_raw s α β f X Y F]
  unfold raw rightRadial0;ring
theorem right10_raw(α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    right10 (raw α β f) x y=raw α (β-1) (rightRadial1 β f) x y:=by
  unfold right10;rw [Jminusy_raw α β f X Y F]
  unfold raw rightRadial1;ring

theorem left00_raw(s wSpec α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    left00 s wSpec (raw α β f) x y=
      raw α β (fun r=>(wSpec+I*(α+s))*f r+I*radial f r) x y:=by
  unfold left00;rw [J0x_raw s α β f X Y F];unfold raw;ring
theorem left01_raw(s α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈slitPlane)(Y:y∈slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    left01 s (raw α β f) x y=
      raw (α+1) β (fun r=> -I*((α+2*s)*f r+radial f r)) x y:=by
  unfold left01;rw [Jplusx_raw s α β f X Y F];unfold raw;ring

theorem left00_congr(s wSpec:ℂ){f h:FieldFn}{x y:ℂ}
    (E:(fun t=>f t y)=ᶠ[𝓝 x] (fun t=>h t y)):
    left00 s wSpec f x y=left00 s wSpec h x y:=by
  have V:=E.eq_of_nhds
  unfold left00 J0x;rw [E.deriv_eq,V]

theorem left01_congr(s:ℂ){f h:FieldFn}{x y:ℂ}
    (E:(fun t=>f t y)=ᶠ[𝓝 x] (fun t=>h t y)):
    left01 s f x y=left01 s h x y:=by
  have V:=E.eq_of_nhds
  unfold left01 Jplusx;rw [E.deriv_eq,V]

theorem derivative_radial0(s wSpec β:ℂ){f:ℂ→ℂ}{r:ℂ}
    (F:DifferentiableAt ℂ f r)(G:DifferentiableAt ℂ (deriv f) r):
    HasDerivAt (rightRadial0 s wSpec β f)
      ((wSpec+I*(β+s))*deriv f r-I*(deriv f r+r*deriv (deriv f) r)) r:=by
  unfold rightRadial0 radial
  convert (F.hasDerivAt.const_mul (wSpec+I*(β+s))).sub
      (((hasDerivAt_id r).mul G.hasDerivAt).const_mul I) using 1
  · funext t;simp [Pi.sub_apply] <;>ring
  · simp

theorem derivative_radial1(β:ℂ){f:ℂ→ℂ}{r:ℂ}
    (F:DifferentiableAt ℂ f r)(G:DifferentiableAt ℂ (deriv f) r):
    HasDerivAt (rightRadial1 β f)
      (I*(β*deriv f r-(deriv f r+r*deriv (deriv f) r))) r:=by
  unfold rightRadial1 radial
  convert ((F.hasDerivAt.const_mul β).sub
      ((hasDerivAt_id r).mul G.hasDerivAt)).const_mul I using 1 <;>simp <;>ring

def powerU(u:ℝ):ℂ:= -(1/2)+I*(u:ℂ)
def gaussResidual(u v:ℝ)(f:ℂ→ℂ)(r:ℂ):ℂ:=
    r*(1-r)*deriv (deriv f) r+
      (1+I*((u:ℂ)-v)-(2+I*((u:ℂ)-v))*r)*deriv f r-
      (1/2+I*(u:ℂ))*(1/2-I*(v:ℂ))*f r

theorem actual_transfer_reduction(wSpec:ℂ)(u v:ℝ)(f:ℂ→ℂ){x y:ℂ}
    (X:x∈slitPlane)(Y:y∈slitPlane)
    (F:DifferentiableAt ℂ f (x/y))(G:DifferentiableAt ℂ (deriv f) (x/y))
    (K:∀ᶠ r in 𝓝 (x/y),DifferentiableAt ℂ f r):
    transfer (1/2) wSpec (raw (powerU u) (powerU v) f) x y=
      raw (powerU u) (powerU v)
        (fun r=>(wSpec-(u:ℂ))*(wSpec-(v:ℂ))*f r+r*gaussResidual u v f r) x y:=by
  let α:=powerU u
  let β:=powerU v
  let g0:=rightRadial0 (1/2) wSpec β f
  let g1:=rightRadial1 β f
  have C:ContinuousAt (fun t:ℂ=>t/y) x:=by fun_prop
  have E0:(fun t=>right00 (1/2) wSpec (raw α β f) t y)=ᶠ[𝓝 x] (fun t=>raw α β g0 t y):=by
    filter_upwards [isOpen_slitPlane.mem_nhds X,C.tendsto.eventually K] with t T D
    exact right00_raw (1/2) wSpec α β f T Y D
  have E1:(fun t=>right10 (raw α β f) t y)=ᶠ[𝓝 x] (fun t=>raw α (β-1) g1 t y):=by
    filter_upwards [isOpen_slitPlane.mem_nhds X,C.tendsto.eventually K] with t T D
    exact right10_raw α β f T Y D
  have D0:=derivative_radial0 (1/2) wSpec β F G
  have D1:=derivative_radial1 β F G
  change left00 (1/2) wSpec (right00 (1/2) wSpec (raw α β f)) x y+
    left01 (1/2) (right10 (raw α β f)) x y=_
  rw [left00_congr (1/2) wSpec E0,left01_congr (1/2) E1,
    left00_raw (1/2) wSpec α β g0 X Y D0.differentiableAt,
    left01_raw (1/2) α (β-1) g1 X Y D1.differentiableAt]
  unfold raw radial
  change _=x^α*y^β*((wSpec-(u:ℂ))*(wSpec-(v:ℂ))*f (x/y)+(x/y)*gaussResidual u v f (x/y))
  rw [power_up (slitPlane_ne_zero X),←power_down (slitPlane_ne_zero Y) β]
  unfold g0 g1
  simp only [D0.deriv,D1.deriv]
  unfold rightRadial0 rightRadial1 radial gaussResidual α β powerU
  field_simp [slitPlane_ne_zero Y]
  ring_nf
  simp [I_sq] <;>ring

#print axioms actual_transfer_reduction
end AdS5CFT4.Perturbative.FluxTube.Lax
