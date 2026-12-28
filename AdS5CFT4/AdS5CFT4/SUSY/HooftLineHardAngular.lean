import AdS5CFT4.SUSY.HooftLineHardLinear
/-! Linear polynomial hard-mode components, full complex
north gauge equation. Independent true u flux divergence
and covariant φ²; not an assigned eigenvalue of vector labels. -/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
def fullLin(p m:ℤ)(c d u φ:ℝ):ℂ:=(linEnv p m c d u:ℂ)*phase m φ
def hardL2(p:ℤ)(f:ℝ→ℝ→ℂ)(u φ:ℝ):ℂ:=
 -deriv (fun x=>(w x:ℂ)*deriv (fun y=>f y φ) x) u-
 (1/(4*(w u:ℂ)))*covφ (north p u) (covφ (north p u) (f u)) φ+
 ((p:ℂ)^2/4)*f u φ
theorem actual_lin_u_flux(p m:ℤ)(c d:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 deriv (fun x=>(w x:ℂ)*deriv (fun y=>fullLin p m c d y φ) x) u=
 ((w u*deriv (deriv (linEnv p m c d)) u+(1-2*u)*deriv (linEnv p m c d) u:ℝ):ℂ)*phase m φ:=by
 let f:=linEnv p m c d
 have DD:HasDerivAt (deriv f) (deriv (deriv f) u) u:=
  (actual_linDD p m c d hu hv).congr_deriv (actual_linDD p m c d hu hv).deriv.symm
 have G:=((w_derivative u).mul DD).ofReal_comp.mul_const (phase m φ)
 have E:(fun x=>(w x:ℂ)*deriv (fun y=>fullLin p m c d y φ) x)=ᶠ[𝓝 u]
  fun x=>(w x*deriv f x:ℝ)*phase m φ:=by
   filter_upwards [isOpen_Ioo.mem_nhds (show u∈Set.Ioo (0:ℝ) 1 from ⟨hu,hv⟩)] with x hx
   have D:HasDerivAt f (deriv f x) x:=(actual_linD p m c d hx.1 hx.2).congr_deriv (actual_linD p m c d hx.1 hx.2).deriv.symm
   have H:HasDerivAt (fun y=>fullLin p m c d y φ) (((deriv f x:ℝ):ℂ)*phase m φ) x:=by
    exact D.ofReal_comp.mul_const (phase m φ)
   rw [H.deriv]
   push_cast;ring
 have H:=G.congr_of_eventuallyEq E
 rw [H.deriv]
 dsimp [f];push_cast;ring
theorem actual_lin_L2(p m:ℤ)(c d:ℝ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 hardL2 p (fullLin p m c d) u φ=((envelope p m u*linShift p m c d u:ℝ):ℂ)*phase m φ:=by
 unfold hardL2
 rw [actual_lin_u_flux p m c d hu hv φ]
 have E:fullLin p m c d u=fun x=>(linEnv p m c d u:ℂ)*phase m x:=rfl
 rw [E,actual_φ_square_scaled]
 have H:=congrArg Complex.ofReal (actual_lin_angular p m c d hu hv)
 unfold angularJet at H
 push_cast at H
 unfold north
 push_cast
 have W:(w u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (wpos hu hv).ne'
 field_simp [W] at H ⊢
 linear_combination (phase m φ)*H
#print axioms actual_lin_u_flux
#print axioms actual_lin_L2
end AdS5CFT4.SUSY.HooftLine
