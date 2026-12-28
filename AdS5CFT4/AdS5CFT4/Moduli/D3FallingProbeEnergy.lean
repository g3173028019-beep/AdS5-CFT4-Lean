import AdS5CFT4.Moduli.D3ProbeQuartic

/-! Actual homogeneous radial D3 probe in the *near-throat* warp
H=L⁴/r⁴. Derive the canonical velocity and energy from the same
original induced DBI determinant and RR zero-force subtraction.
No massive test geodesic replaces the brane equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.FallingProbe
open Real Filter Matrix

def h(L r:ℝ):ℝ:=L^4/r^4
def branch(L r u:ℝ):ℝ:=1-h L r*u^2
def γ(L r u:ℝ):ℝ:=(sqrt (branch L r u))⁻¹
def lag(L r u:ℝ):ℝ:=(1-sqrt (branch L r u))/h L r
def momentum(L r u:ℝ):ℝ:=γ L r u*u
def energy(L r u:ℝ):ℝ:=u*momentum L r u-lag L r u

theorem h_pos {L r:ℝ}(lp:0<L)(rp:0<r):0<h L r:=by unfold h;positivity

theorem original_lag {L r:ℝ}(lp:0<L)(rp:0<r)(u:ℝ):
    Probe4.velLag 1 (h L r) u=lag L r u:=by
  rw [(Probe4.lagrangians (h_pos lp rp) 1 u).2]
  unfold lag branch
  ring

theorem actual_momentum {L r u:ℝ}(lp:0<L)(rp:0<r)(bp:0<branch L r u):
    HasDerivAt (fun u=>lag L r u) (momentum L r u) u:=by
  have B:HasDerivAt (branch L r) (-2*h L r*u) u:=by
    unfold branch
    convert ((hasDerivAt_pow 2 u).const_mul (h L r)).const_sub 1 using 1 <;>norm_num <;>ring
  apply ((B.sqrt bp.ne').const_sub 1).div_const (h L r) |>.congr_deriv
  unfold momentum γ
  field_simp [(sqrt_pos.mpr bp).ne',(h_pos lp rp).ne'] <;>ring

theorem true_energy {L r u:ℝ}(lp:0<L)(rp:0<r)(bp:0<branch L r u):
    energy L r u=(γ L r u-1)/h L r:=by
  let q:=sqrt (branch L r u)
  have A:q^2=branch L r u:=sq_sqrt bp.le
  have qp:0<q:=sqrt_pos.mpr bp
  unfold energy momentum γ lag
  change u*(q⁻¹*u)-(1-q)/h L r=(q⁻¹-1)/h L r
  field_simp [qp.ne',(h_pos lp rp).ne']
  unfold branch at A
  linear_combination A

theorem true_first_integral {L r u E:ℝ}(lp:0<L)(rp:0<r)(bp:0<branch L r u)
    (e:energy L r u=E):
    γ L r u=1+h L r*E ∧ (1+h L r*E)^2*u^2=2*E+h L r*E^2:=by
  have A:=true_energy lp rp bp
  rw [e] at A
  have G:γ L r u=1+h L r*E:=by field_simp [(h_pos lp rp).ne'] at A;linarith
  have B:(γ L r u)^2*branch L r u=1:=by
    unfold γ;rw [inv_pow,sq_sqrt bp.le,inv_mul_cancel₀ bp.ne']
  rw [G] at B
  unfold branch at B
  refine ⟨G,?_⟩
  apply mul_left_cancel₀ (h_pos lp rp).ne'
  linear_combination -B

def hPrime(L r:ℝ):ℝ:= -4*L^4/r^5
def force(L r u:ℝ):ℝ:=
    -(hPrime L r)*(1-sqrt (branch L r u))/(h L r)^2+
    hPrime L r*u^2/(2*h L r*sqrt (branch L r u))

theorem h_jet {L r:ℝ}(rp:0<r):HasDerivAt (h L) (hPrime L r) r:=by
  apply ((hasDerivAt_const r (L^4)).div (hasDerivAt_pow 4 r) (pow_ne_zero 4 rp.ne')).congr_deriv
  unfold hPrime
  field_simp [rp.ne']
  ring

theorem actual_lag_jet {L t dr du:ℝ}{R U:ℝ→ℝ}(lp:0<L)(rp:0<R t)(bp:0<branch L (R t) (U t))
    (hr:HasDerivAt R dr t)(hu:HasDerivAt U du t):
    HasDerivAt (fun t=>lag L (R t) (U t))
      (force L (R t) (U t)*dr+momentum L (R t) (U t)*du) t:=by
  have H:HasDerivAt (fun t=>h L (R t)) (hPrime L (R t)*dr) t:=(h_jet (L:=L) rp).comp t hr
  have B:HasDerivAt (fun t=>branch L (R t) (U t))
      (-(hPrime L (R t)*dr*(U t)^2+h L (R t)*(2*U t*du))) t:=by
    convert (H.mul (hu.pow 2)).const_sub 1 using 1
    <;>norm_num [Pi.mul_apply,Pi.pow_apply] <;>ring
    funext s;rfl
  have J:=((B.sqrt bp.ne').const_sub 1).div H (h_pos lp rp).ne'
  apply J.congr_deriv
  unfold force momentum γ
  field_simp [(sqrt_pos.mpr bp).ne',(h_pos lp rp).ne'] <;>ring

/-- Derive the actual momentum equation from constant canonical
energy in any differentiable reparametrized trajectory with nonzero
coordinate radial velocity. The physical clock enters through dr/u. -/
theorem energy_to_EL {L t dr du dp:ℝ}{R U:ℝ→ℝ}
    (lp:0<L)(rp:0<R t)(bp:0<branch L (R t) (U t))(un:U t≠0)
    (hr:HasDerivAt R dr t)(hu:HasDerivAt U du t)
    (hp:HasDerivAt (fun t=>momentum L (R t) (U t)) dp t)
    (he:HasDerivAt (fun t=>energy L (R t) (U t)) 0 t):
    dp=dr/U t*force L (R t) (U t):=by
  have J:HasDerivAt (fun t=>energy L (R t) (U t))
      (du*momentum L (R t) (U t)+U t*dp-
        (force L (R t) (U t)*dr+momentum L (R t) (U t)*du)) t:=
    (hu.mul hp).sub (actual_lag_jet lp rp bp hr hu)
  have E:=J.unique he
  field_simp [un]
  linear_combination E

#print axioms actual_momentum
#print axioms true_first_integral
#print axioms energy_to_EL
end AdS5CFT4.Moduli.FallingProbe
