import AdS5CFT4.Perturbative.GKPFermionPartners

/-! Actual singular static-gauge longitudinal AdS3 mode of the
finite-modulus folded spinning string (1001.4018v3 Eqs.3.14,3.16).
The exact radial orbit yields a Riccati solution of the zero-frequency
longitudinal equation away from its true fold. This is not a periodic
functional determinant through the singularity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def foldScale(p:Modulus):ℝ:=kappa p*omega p
def foldSum(p:Modulus):ℝ:=kappa p^2+omega p^2
def longV(p:Modulus)(x:ℝ):ℝ:=2*radialVelocity p x^2+2*(foldScale p)^2/(radialVelocity p x)^2

theorem foldScale_pos(p:Modulus):0<foldScale p:=mul_pos (kappa_pos p) (omega_pos p)

theorem W_at_fold(p:Modulus):radialVelocity p 0=0:=by
  unfold radialVelocity
  rw [mul_zero,(jacobi_initial p).1,mul_zero]

theorem accel_at_fold(p:Modulus):accel p 0= -foldScale p:=by
  unfold accel sh ch foldScale kappa
  rw [mul_zero,(jacobi_initial p).2.1,(jacobi_initial p).2.2]
  field_simp [(d0_pos p).ne']
  rw [d0_sq]
  ring

theorem W_energy(p:Modulus)(x:ℝ):
    (accel p x)^2=(radialVelocity p x)^4-foldSum p*(radialVelocity p x)^2+(foldScale p)^2:=by
  unfold accel foldSum foldScale
  have H:ch p x^2=1+sh p x^2:=by linarith [hyperbolic_square p x]
  rw [show ((kappa p^2-omega p^2)*sh p x*ch p x)^2=
    (kappa p^2-omega p^2)^2*sh p x^2*ch p x^2 by ring,H,
    show radialVelocity p x^4=(radialVelocity p x^2)^2 by ring,radial_constraint]
  ring

theorem accel_jet(p:Modulus)(x:ℝ):
    HasDerivAt (accel p) ((2*(radialVelocity p x)^2-foldSum p)*radialVelocity p x) x:=by
  have H:=((sh_jet p x).mul (ch_jet p x)).const_mul (kappa p^2-omega p^2)
  convert H using 1
  · funext y
    unfold accel
    change (kappa p^2-omega p^2)*sh p y*ch p y=(kappa p^2-omega p^2)*(sh p y*ch p y)
    ring
  · unfold foldSum
    have E:ch p x^2=1+sh p x^2:=by linarith [hyperbolic_square p x]
    rw [radial_constraint]
    linear_combination -(kappa p^2-omega p^2)*radialVelocity p x*E

def foldQ(p:Modulus)(x:ℝ):ℝ:=accel p x/radialVelocity p x
def foldQvel(p:Modulus)(x:ℝ):ℝ:=radialVelocity p x^2-(foldScale p)^2/(radialVelocity p x)^2

theorem foldQ_jet(p:Modulus)(x:ℝ)(N:radialVelocity p x≠0):
    HasDerivAt (foldQ p) (foldQvel p x) x:=by
  have D:=(accel_jet p x).div (W_jet p x) N
  convert D using 1
  · rfl
  · unfold foldQvel
    rw [←pow_two (accel p x),W_energy]
    field_simp [N]
    <;>ring

theorem foldQ_second(p:Modulus)(x:ℝ)(N:radialVelocity p x≠0):
    HasDerivAt (foldQvel p) (longV p x*foldQ p x) x:=by
  have D:=((W_jet p x).pow 2).sub
    ((hasDerivAt_const x ((foldScale p)^2)).div ((W_jet p x).pow 2) (pow_ne_zero 2 N))
  convert D using 1
  · rfl
  · unfold longV foldQ
    simp only [Pi.pow_apply,zero_mul,zero_sub,Nat.reduceSub,pow_one]
    field_simp [N]
    <;>ring

theorem W_slope_fold(p:Modulus):
    Tendsto (fun x:ℝ=>radialVelocity p x/x) (𝓝[>] 0) (𝓝 (-foldScale p)):=by
  have D:HasDerivAt (radialVelocity p) (-foldScale p) 0:=by rw [←accel_at_fold];exact W_jet p 0
  simpa only [zero_add,W_at_fold,sub_zero,smul_eq_mul,div_eq_inv_mul] using D.tendsto_slope_zero_right

theorem fold_quotient_limit(p:Modulus):
    Tendsto (fun x:ℝ=>x*foldQ p x) (𝓝[>] 0) (𝓝 1):=by
  have A: Tendsto (accel p) (𝓝[>] 0) (𝓝 (-foldScale p)):=by
    rw [←accel_at_fold]
    exact (accel_jet p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:=A.div (W_slope_fold p) (neg_ne_zero.mpr (foldScale_pos p).ne')
  rw [div_self (neg_ne_zero.mpr (foldScale_pos p).ne')] at D
  apply D.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x X
  change accel p x/(radialVelocity p x/x)=x*(accel p x/radialVelocity p x)
  rw [div_div_eq_mul_div]
  ring

theorem fold_mass_leading(p:Modulus):
    Tendsto (fun x:ℝ=>x^2*longV p x) (𝓝[>] 0) (𝓝 2):=by
  have X:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have W0:Tendsto (radialVelocity p) (𝓝[>] 0) (𝓝 (radialVelocity p 0)):=
    (W_jet p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [W_at_fold] at W0
  have H:=((X.pow 2).mul ((tendsto_const_nhds (x:=2)).mul (W0.pow 2))).add
    ((tendsto_const_nhds (x:=2*(foldScale p)^2)).div ((W_slope_fold p).pow 2)
      (pow_ne_zero _ (neg_ne_zero.mpr (foldScale_pos p).ne')))
  have N:(foldScale p)≠0:=(foldScale_pos p).ne'
  have B:2*(foldScale p)^2/(foldScale p)^2=2:=by field_simp [N]
  rw [zero_pow (by decide:2≠0),zero_mul,zero_add,neg_sq,B] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x X
  change x^2*(2*radialVelocity p x^2)+2*(foldScale p)^2/(radialVelocity p x/x)^2=x^2*longV p x
  unfold longV
  rw [div_pow,div_div_eq_mul_div]
  ring

#print axioms foldQ_second
#print axioms fold_quotient_limit
#print axioms fold_mass_leading
end AdS5CFT4.Perturbative.GKP.Lame
