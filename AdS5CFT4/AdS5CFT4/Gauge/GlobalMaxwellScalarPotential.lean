import AdS5CFT4.Gauge.GlobalMaxwellJacobi
/-! Reconstruct the actual gauge potential from the longitudinal
charge polynomial, not just a scalar auxiliary master wave.
For a nonconstant scalar harmonic Y with Δ_{S³}Y=−λY use
Aτ=−E_t(x) cos(ωτ)Y, A_x=E_x(x) sin(ωτ)Y, A_a=0.
Their genuine electric components are Fτa=E_t cos(ωτ)dY,
Fxa=−E_x sin(ωτ)dY, Fτx=(E_t′+ωE_x)cos(ωτ)Y.
The three Maxwell rows with the measured densities reduce to the
Gauss law, radial constraint, and angular gradient equation below. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Set Filter
open scoped Topology

def Et (L lam:ℝ)(Q:ℝ→ℝ)(x:ℝ):ℝ:=deriv Q x/(lam*electricAngular L x)
def Ex (L ω lam:ℝ)(Q:ℝ→ℝ)(x:ℝ):ℝ:=ω*Q x/(lam*magneticRadial L x)
def potentialT (L ω lam:ℝ)(Q:ℝ→ℝ)(t x Y:ℝ):ℝ:= -Et L lam Q x*cos (ω*t)*Y
def potentialX (L ω lam:ℝ)(Q:ℝ→ℝ)(t x Y:ℝ):ℝ:=Ex L ω lam Q x*sin (ω*t)*Y
def rawElectric (L ω lam:ℝ)(Q:ℝ→ℝ)(t x Y:ℝ):ℝ:=
    deriv (fun a=>potentialX L ω lam Q a x Y) t-
       deriv (fun a=>potentialT L ω lam Q t a Y) x

theorem actual_Et {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xh:x<1)(Q:ℝ→ℝ):
    Et L lam Q x=2*(1-x)*deriv Q x/(lam*L):=by
  unfold Et electricAngular
  field_simp [lp.ne',hp.ne',(sub_pos.mpr xh).ne'] <;>ring
theorem actual_Ex {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xp:0<x)(ω:ℝ)(Q:ℝ→ℝ):
    magneticRadial L x*Ex L ω lam Q x=ω*Q x/lam:=by
  unfold Ex magneticRadial
  field_simp [lp.ne',hp.ne',xp.ne'] <;>ring

theorem actual_Et_deriv {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xh:x<1)
    {Q:ℝ→ℝ}{dd:ℝ}(hh:HasDerivAt (deriv Q) dd x):
    HasDerivAt (Et L lam Q) (2*((1-x)*dd-deriv Q x)/(lam*L)) x:=by
  have F:HasDerivAt (fun z:ℝ=>1-z) (-1) x:=by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | simp
  have H:=((F.fun_mul hh).const_mul 2).div_const (lam*L)
  have D:HasDerivAt (fun z=>2*(1-z)*deriv Q z/(lam*L))
      (2*((1-x)*dd-deriv Q x)/(lam*L)) x:=by
    convert H using 1 <;> first | rfl | (funext z; ring) | ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds xh] with z hz
  exact actual_Et lp hp hz Q

theorem actual_charge_relation {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xp:0<x)(xh:x<1)
    (ω:ℝ){Q:ℝ→ℝ}{d dd:ℝ}(h:HasDerivAt Q d x)(hh:HasDerivAt (deriv Q) dd x)
    (sol:scalarResidual L ω lam Q x=0):
    deriv (Et L lam Q) x+ω*Ex L ω lam Q x=Q x/electricRadial L x:=by
  have S:=actual_scalar_radial lp xp xh ω lam h hh
  rw [sol] at S
  have J:scalarJet ω lam x (Q x) d dd=0:=by
    exact (mul_eq_zero.mp S.symm).resolve_left (by positivity)
  rw [(actual_Et_deriv lp hp xh hh).deriv,h.deriv]
  unfold Ex electricRadial magneticRadial
  unfold scalarJet at J
  field_simp [lp.ne',hp.ne',xp.ne'] at J ⊢
  first | linear_combination J | linear_combination (2:ℝ)*J | linear_combination J/2

theorem actual_raw_electric {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xp:0<x)(xh:x<1)
    (ω t Y:ℝ){Q:ℝ→ℝ}{d dd:ℝ}(h:HasDerivAt Q d x)(hh:HasDerivAt (deriv Q) dd x)
    (sol:scalarResidual L ω lam Q x=0):
    rawElectric L ω lam Q t x Y=(Q x/electricRadial L x)*cos (ω*t)*Y:=by
  have A:HasDerivAt (fun a=>potentialX L ω lam Q a x Y)
      (Ex L ω lam Q x*(ω*cos (ω*t))*Y) t:=by
    have H:=(((hasDerivAt_id t).const_mul ω).sin.const_mul (Ex L ω lam Q x)).mul_const Y
    convert H using 1 <;> first | rfl | (simp [potentialX,id_eq] <;>ring <;> simp)
  have B:HasDerivAt (fun a=>potentialT L ω lam Q t a Y)
      (-(deriv (Et L lam Q) x)*cos (ω*t)*Y) x:=by
    have H:HasDerivAt (Et L lam Q) (deriv (Et L lam Q) x) x:=
      (actual_Et_deriv lp hp xh hh).differentiableAt.hasDerivAt
    exact ((H.neg).mul_const (cos (ω*t))).mul_const Y
  rw [rawElectric,A.deriv,B.deriv]
  have Z:=actual_charge_relation lp hp xp xh ω h hh sol
  linear_combination cos (ω*t)*Y*Z

/-- Gauss, radial constraint and angular gradient row of the original
Maxwell equations after dropping common angular/time factors. -/
theorem actual_scalar_maxwell_rows {L lam x:ℝ}(lp:0<L)(hp:0<lam)(xp:0<x)(xh:x<1)
    (ω:ℝ){Q:ℝ→ℝ}{d:ℝ}(h:HasDerivAt Q d x):
    deriv Q x-lam*electricAngular L x*Et L lam Q x=0 ∧
    ω*Q x-lam*magneticRadial L x*Ex L ω lam Q x=0 ∧
    ω*electricAngular L x*Et L lam Q x-
      deriv (fun a=>magneticRadial L a*Ex L ω lam Q a) x=0:=by
  have b:0<electricAngular L x:=(positive_weights lp xp xh).2.1
  have C:=actual_Ex lp hp xp ω Q
  have D:HasDerivAt (fun a=>magneticRadial L a*Ex L ω lam Q a) (ω*d/lam) x:=by
    apply ((h.const_mul ω).div_const lam).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds xp] with z hz
    exact actual_Ex lp hp hz ω Q
  rw [D.deriv,h.deriv]
  constructor
  · unfold Et
    rw [h.deriv]
    field_simp [hp.ne',b.ne'];ring
  constructor
  · have E:=congrArg (fun z:ℝ=>lam*z) C
    field_simp [hp.ne'] at E
    linear_combination -E
  · unfold Et
    rw [h.deriv]
    field_simp [hp.ne',b.ne'];ring

theorem actual_longitudinal_potential_tower {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(l n:ℕ)
    (hl:1≤l)(t Y:ℝ):
    let ω:=frequency true l n
    let lam:=angularEigen true l
    let Q:=mode true l n
    rawElectric L ω lam Q t x Y=Q x/electricRadial L x*cos (ω*t)*Y ∧
    deriv Q x-lam*electricAngular L x*Et L lam Q x=0 ∧
    ω*Q x-lam*magneticRadial L x*Ex L ω lam Q x=0 ∧
    ω*electricAngular L x*Et L lam Q x-
       deriv (fun a=>magneticRadial L a*Ex L ω lam Q a) x=0:=by
  dsimp only
  have hp:0<angularEigen true l:=by
    simp [angularEigen]
    have P:0<(l:ℝ):=by exact_mod_cast (show 0<l by omega)
    positivity
  exact ⟨actual_raw_electric lp hp xp xh _ _ _ (actual_mode_first true l n xp xh)
      (actual_mode_second true l n xp xh) (actual_scalar_tower lp xp xh l n),
    actual_scalar_maxwell_rows lp hp xp xh _ (actual_mode_first true l n xp xh)⟩
#print axioms actual_raw_electric
#print axioms actual_scalar_maxwell_rows
#print axioms actual_longitudinal_potential_tower
end AdS5CFT4.Gauge.GlobalMaxwell
