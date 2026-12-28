import AdS5CFT4.Perturbative.GKPFermionPartners

/-! Exact regular periodic fermionic zero modes at every finite
folded modulus, and the genuine quadratic form on real differentiable
periodic tests. Fermion boundary convention is the periodic rotated
quadratic GS problem of source Eq.(3.28); no det regularization,
gauge zero-mode path-integral measure, or other spin structure assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def zeroWave(p:Modulus)(s x:ℝ):ℝ:=exp (s*rho p x)
def zeroVelocity(p:Modulus)(s x:ℝ):ℝ:=s*radialVelocity p x*zeroWave p s x

theorem zero_wave_jet(p:Modulus)(s x:ℝ):HasDerivAt (zeroWave p s) (zeroVelocity p s x) x:=by
  unfold zeroWave zeroVelocity
  convert ((actual_rho_jet p x).const_mul s).exp using 1
  unfold zeroWave
  ring

theorem zero_wave_second(p:Modulus){s:ℝ}(S:s^2=1)(x:ℝ):
    HasDerivAt (zeroVelocity p s) (fermionV p s x*zeroWave p s x) x:=by
  have D:=((W_jet p x).const_mul s).mul (zero_wave_jet p s x)
  convert D using 1
  · funext y;rfl
  · unfold fermionV zeroVelocity
    ring_nf
    rw [S]
    ring

theorem zero_wave_eigen(p:Modulus){s:ℝ}(S:s^2=1)(x:ℝ):
    -deriv (deriv (zeroWave p s)) x+fermionV p s x*zeroWave p s x=0:=by
  have E:deriv (zeroWave p s)=zeroVelocity p s:=funext (fun y=>(zero_wave_jet p s y).deriv)
  rw [E,(zero_wave_second p S x).deriv]
  ring

theorem zero_wave_period(p:Modulus)(s x:ℝ):zeroWave p s (x+2*π)=zeroWave p s x:=by
  unfold zeroWave
  rw [actual_folded_period]

theorem zero_wave_pos(p:Modulus)(s x:ℝ):0<zeroWave p s x:=exp_pos _

theorem zero_velocity_period(p:Modulus)(s x:ℝ):zeroVelocity p s (x+2*π)=zeroVelocity p s x:=by
  unfold zeroVelocity
  rw [W_full,zero_wave_period]

theorem zero_wave_positive_norm(p:Modulus)(s:ℝ):0<∫x in 0..2*π,(zeroWave p s x)^2:=by
  have C:Continuous (zeroWave p s):=continuous_iff_continuousAt.mpr (fun x=>(zero_wave_jet p s x).continuousAt)
  exact intervalIntegral.integral_pos (by positivity [pi_pos]) (C.pow 2).continuousOn
    (fun _ _=>sq_nonneg _) ⟨0,⟨le_rfl,by positivity [pi_pos]⟩,sq_pos_of_pos (zero_wave_pos p s 0)⟩

def fermionForm(p:Modulus)(s:ℝ)(f v:ℝ→ℝ)(x:ℝ):ℝ:=v x^2+fermionV p s x*f x^2
def fermionSquare(p:Modulus)(s:ℝ)(f v:ℝ→ℝ)(x:ℝ):ℝ:=(v x-s*radialVelocity p x*f x)^2
def fermionBoundary(p:Modulus)(s:ℝ)(f v:ℝ→ℝ)(x:ℝ):ℝ:=
  s*accel p x*f x^2+s*radialVelocity p x*(2*f x*v x)

theorem fermion_boundary_jet(p:Modulus)(s:ℝ){f v:ℝ→ℝ}(F:∀x,HasDerivAt f (v x) x)(x:ℝ):
    HasDerivAt (fun y=>s*radialVelocity p y*f y^2) (fermionBoundary p s f v x) x:=by
  convert ((W_jet p x).const_mul s).mul ((F x).pow 2) using 1
  unfold fermionBoundary
  norm_num

theorem fermion_square_identity(p:Modulus){s:ℝ}(S:s^2=1)(f v:ℝ→ℝ)(x:ℝ):
    fermionForm p s f v x=fermionSquare p s f v x+fermionBoundary p s f v x:=by
  unfold fermionForm fermionV fermionSquare fermionBoundary
  ring_nf
  rw [S]
  ring

theorem fermion_form_identity(p:Modulus){s:ℝ}(S:s^2=1){f v:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:Continuous v)(P:f (2*π)=f 0):
    (∫x in 0..2*π,fermionForm p s f v x)=∫x in 0..2*π,fermionSquare p s f v x:=by
  have C:Continuous f:=continuous_iff_continuousAt.mpr (fun x=>(F x).continuousAt)
  have W:Continuous (radialVelocity p):=continuous_iff_continuousAt.mpr (fun x=>(W_jet p x).continuousAt)
  have A:Continuous (accel p):=by
    unfold accel
    exact (continuous_const.mul (continuous_iff_continuousAt.mpr (fun x=>(sh_jet p x).continuousAt))).mul
      (continuous_iff_continuousAt.mpr (fun x=>(ch_jet p x).continuousAt))
  have J:Continuous (fermionSquare p s f v):=by
    unfold fermionSquare
    exact (V.sub ((W.const_mul s).mul C)).pow 2
  have B:Continuous (fermionBoundary p s f v):=by
    unfold fermionBoundary
    exact ((A.const_mul s).mul (C.pow 2)).add ((W.const_mul s).mul ((C.const_mul 2).mul V))
  simp_rw [fermion_square_identity p S]
  rw [intervalIntegral.integral_add (J.intervalIntegrable _ _) (B.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>fermion_boundary_jet p s F x) (B.intervalIntegrable _ _)]
  have H:=W_full p 0
  rw [zero_add] at H
  rw [H,P,sub_self,add_zero]

theorem fermion_form_nonneg(p:Modulus){s:ℝ}(S:s^2=1){f v:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(V:Continuous v)(P:f (2*π)=f 0):
    0≤∫x in 0..2*π,fermionForm p s f v x:=by
  rw [fermion_form_identity p S F V P]
  exact intervalIntegral.integral_nonneg_of_forall (by positivity [pi_pos]) (fun x=>sq_nonneg _)

theorem zero_wave_saturates(p:Modulus){s:ℝ}(S:s^2=1):
    (∫x in 0..2*π,fermionForm p s (zeroWave p s) (zeroVelocity p s) x)=0:=by
  have V:Continuous (zeroVelocity p s):=continuous_iff_continuousAt.mpr (fun x=>(zero_wave_second p S x).continuousAt)
  have P:=zero_wave_period p s 0
  rw [zero_add] at P
  rw [fermion_form_identity p S (zero_wave_jet p s) V P]
  have E:fermionSquare p s (zeroWave p s) (zeroVelocity p s)=fun _=>0:=by
    funext x;unfold fermionSquare zeroVelocity;ring
  rw [E]
  simp

#print axioms zero_wave_eigen
#print axioms zero_wave_positive_norm
#print axioms fermion_form_nonneg
#print axioms zero_wave_saturates
end AdS5CFT4.Perturbative.GKP.Lame
