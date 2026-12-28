import AdS5CFT4.SUSY.HooftLineAngularMode
import AdS5CFT4.SUSY.HooftLinePatch
/-! Actual full complex charged separated angular function, with
the independently measured north-patch gauge connection and
actual metric Laplace divergence in u and φ. The physical
monopole eigenvalue is j(j+1)−p²/4 before the scalar Hessian. -/
noncomputable section
open Filter
open scoped Topology
namespace AdS5CFT4.SUSY.HooftLine
def fullMode(p m:ℤ)(n:ℕ)(u φ:ℝ):ℂ:=(azimuthMode p m n u:ℂ)*phase m φ
lemma w_derivative(u:ℝ):HasDerivAt w (1-2*u) u:=by
 unfold w
 convert (hasDerivAt_id u).mul ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)) using 1
 · rfl
 · simp;ring
set_option maxHeartbeats 600000 in
theorem actual_u_flux_derivative(p m:ℤ)(n:ℕ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 deriv (fun x=>(w x:ℂ)*deriv (fun y=>fullMode p m n y φ) x) u=
 ((w u*deriv (deriv (azimuthMode p m n)) u+(1-2*u)*deriv (azimuthMode p m n) u:ℝ):ℂ)*phase m φ:=by
 let f:=azimuthMode p m n
 have DD:HasDerivAt (deriv f) (deriv (deriv f) u) u:=
   (actual_mode_second p m n hu hv).congr_deriv (actual_mode_second p m n hu hv).deriv.symm
 have G:=((w_derivative u).mul DD).ofReal_comp.mul_const (phase m φ)
 have Eq:(fun x=>(w x:ℂ)*deriv (fun y=>fullMode p m n y φ) x)=ᶠ[𝓝 u]
   fun x=>(w x*deriv f x:ℝ)*phase m φ:=by
  filter_upwards [isOpen_Ioo.mem_nhds (show u∈Set.Ioo (0:ℝ) 1 from ⟨hu,hv⟩)] with x hx
  have D:HasDerivAt f (deriv f x) x:=(actual_mode_derivative p m n hx.1 hx.2).congr_deriv
     (actual_mode_derivative p m n hx.1 hx.2).deriv.symm
  have H:HasDerivAt (fun y=>fullMode p m n y φ) (((deriv f x:ℝ):ℂ)*phase m φ) x:=by
   change HasDerivAt (fun y=>(f y:ℂ)*phase m φ) _ _
   exact D.ofReal_comp.mul_const (phase m φ)
  rw [H.deriv]
  push_cast;ring
 have H:HasDerivAt (fun x=>(w x:ℂ)*deriv (fun y=>fullMode p m n y φ) x)
   ((((1-2*u)*deriv f u+w u*deriv (deriv f) u:ℝ):ℂ)*phase m φ) u:=
   G.congr_of_eventuallyEq Eq
 rw [H.deriv]
 dsimp [f]
 push_cast
 change _=_
 ring
lemma cov_phase_scaled(A:ℝ)(m:ℤ)(c:ℂ)(φ:ℝ):
 covφ A (fun x=>c*phase m x) φ=c*(Complex.I*((m:ℂ)-(A:ℂ))*phase m φ):=by
 have D:HasDerivAt (fun x=>c*phase m x) (c*(Complex.I*(m:ℂ)*phase m φ)) φ:=
   (phase_derivative m φ).const_mul c
 rw [covφ,D.deriv];ring
theorem actual_φ_square_scaled(A:ℝ)(m:ℤ)(c:ℂ)(φ:ℝ):
 covφ A (covφ A (fun x=>c*phase m x)) φ=
 -( ((m:ℂ)-(A:ℂ))^2 )*(c*phase m φ):=by
 have E:covφ A (fun x=>c*phase m x)=
   fun x=>(c*Complex.I*((m:ℂ)-(A:ℂ)))*phase m x:=by
   funext x;rw [cov_phase_scaled];ring
 rw [E,cov_phase_scaled]
 calc
  _=c*(Complex.I*Complex.I)*((m:ℂ)-(A:ℂ))^2*phase m φ:=by ring
  _=_:=by rw [Complex.I_mul_I];ring
def originalAngular(p m:ℤ)(n:ℕ)(u φ:ℝ):ℂ:=
 -deriv (fun x=>(w x:ℂ)*deriv (fun y=>fullMode p m n y φ) x) u-
 (1/(4*(w u:ℂ)))*covφ (north p u) (covφ (north p u) (fullMode p m n u)) φ
theorem actual_complex_angular(p m:ℤ)(n:ℕ){u:ℝ}(hu:0<u)(hv:u<1)(φ:ℝ):
 originalAngular p m n u φ=((j p m n*(j p m n+1)-(p:ℝ)^2/4:ℝ):ℂ)*fullMode p m n u φ:=by
 unfold originalAngular
 rw [actual_u_flux_derivative p m n hu hv φ]
 have E:fullMode p m n u=fun x=>(azimuthMode p m n u:ℂ)*phase m x:=rfl
 rw [E,actual_φ_square_scaled]
 have H:=congrArg Complex.ofReal (actual_angular_spectrum p m n hu hv)
 unfold angularJet at H
 push_cast at H
 unfold north
 push_cast
 have W:(w u:ℂ)≠0:=by exact_mod_cast (wpos hu hv).ne'
 field_simp [W] at H ⊢
 linear_combination (phase m φ)*H
#print axioms actual_u_flux_derivative
#print axioms actual_φ_square_scaled
#print axioms actual_complex_angular
end AdS5CFT4.SUSY.HooftLine
