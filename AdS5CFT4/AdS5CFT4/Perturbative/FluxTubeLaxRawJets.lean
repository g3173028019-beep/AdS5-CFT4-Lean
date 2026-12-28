import AdS5CFT4.Perturbative.FluxTubeCollisionSource
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Actual noncompact spin-one-half holomorphic coordinate
realization of Sever--Vieira--Wang arXiv:1208.0841 (47),(50).
Prove the real-physics raw homogeneous ansatz's partial derivatives
as genuine complex derivatives on the positive-coordinate slit
patch, prior to forming the ordered two-site transfer. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Lax
open Complex Filter
open scoped Topology

abbrev FieldFn:=ℂ→ℂ→ℂ
def raw(α β:ℂ)(f:ℂ→ℂ)(x y:ℂ):ℂ:=x^α*y^β*f (x/y)
def radial(f:ℂ→ℂ)(r:ℂ):ℂ:=r*deriv f r

theorem power_down {x:ℂ}(X:x≠0)(a:ℂ):x*x^(a-1)=x^a:=by
  calc
    _=x^(1:ℂ)*x^(a-1):=by rw [cpow_one]
    _=x^(1+(a-1)):= (Complex.cpow_add _ _ X).symm
    _=_:=by congr 1;ring

theorem power_up {x:ℂ}(X:x≠0)(a:ℂ):x^(a+1)=x*x^a:=by
  rw [Complex.cpow_add _ _ X,cpow_one];ring

theorem dx_raw(α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)
    (Y:y∈Complex.slitPlane)(F:DifferentiableAt ℂ f (x/y)):
    HasDerivAt (fun w=>raw α β f w y)
      (raw (α-1) β (fun r=>α*f r+radial f r) x y) x:=by
  have X0:=Complex.slitPlane_ne_zero X
  have Y0:=Complex.slitPlane_ne_zero Y
  have P:=((hasDerivAt_id x).cpow_const (c:=α) X).mul_const (y^β)
  have D:=F.hasDerivAt.comp x ((hasDerivAt_id x).div_const y)
  apply (P.mul D).congr_deriv
  unfold raw radial
  simp only [id_eq,mul_one,one_div,Function.comp_apply]
  rw [←power_down X0 α]
  ring

theorem dy_raw(α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)
    (Y:y∈Complex.slitPlane)(F:DifferentiableAt ℂ f (x/y)):
    HasDerivAt (fun w=>raw α β f x w)
      (raw α (β-1) (fun r=>β*f r-radial f r) x y) y:=by
  have Y0:=Complex.slitPlane_ne_zero Y
  have P:=((hasDerivAt_id y).cpow_const (c:=β) Y).const_mul (x^α)
  have R:HasDerivAt (fun w:ℂ=>x/w) (-x/y^2) y:=by
    have E:(fun w:ℂ=>x/w)=((fun _:ℂ=>x)/id):=by funext w;rfl
    rw [E]
    simpa only [id_eq,zero_mul,mul_one,zero_sub] using
      (hasDerivAt_const y x).div (hasDerivAt_id y) Y0
  have D:=F.hasDerivAt.comp y R
  apply (P.mul D).congr_deriv
  unfold raw radial
  simp only [id_eq,mul_one,Function.comp_apply]
  rw [←power_down Y0 β]
  field_simp [Y0] <;>ring

def J0x(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=x*deriv (fun t=>f t y) x+s*f x y
def J0y(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=y*deriv (fun t=>f x t) y+s*f x y
def Jplusx(s:ℂ)(f:FieldFn)(x y:ℂ):ℂ:=x^2*deriv (fun t=>f t y) x+2*s*x*f x y
def Jminusy(f:FieldFn)(x y:ℂ):ℂ:=deriv (fun t=>f x t) y

theorem J0x_raw(s α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)(Y:y∈Complex.slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    J0x s (raw α β f) x y=raw α β (fun r=>(α+s)*f r+radial f r) x y:=by
  unfold J0x;rw [(dx_raw α β f X Y F).deriv]
  unfold raw
  rw [←power_down (Complex.slitPlane_ne_zero X) α];ring

theorem J0y_raw(s α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)(Y:y∈Complex.slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    J0y s (raw α β f) x y=raw α β (fun r=>(β+s)*f r-radial f r) x y:=by
  unfold J0y;rw [(dy_raw α β f X Y F).deriv]
  unfold raw
  rw [←power_down (Complex.slitPlane_ne_zero Y) β];ring

theorem Jplusx_raw(s α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)(Y:y∈Complex.slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    Jplusx s (raw α β f) x y=raw (α+1) β (fun r=>(α+2*s)*f r+radial f r) x y:=by
  unfold Jplusx;rw [(dx_raw α β f X Y F).deriv]
  unfold raw
  rw [power_up (Complex.slitPlane_ne_zero X),←power_down (Complex.slitPlane_ne_zero X) α];ring

theorem Jminusy_raw(α β:ℂ)(f:ℂ→ℂ){x y:ℂ}(X:x∈Complex.slitPlane)(Y:y∈Complex.slitPlane)
    (F:DifferentiableAt ℂ f (x/y)):
    Jminusy (raw α β f) x y=raw α (β-1) (fun r=>β*f r-radial f r) x y:=
  (dy_raw α β f X Y F).deriv

#print axioms dx_raw
#print axioms dy_raw
#print axioms Jplusx_raw
end AdS5CFT4.Perturbative.FluxTube.Lax
