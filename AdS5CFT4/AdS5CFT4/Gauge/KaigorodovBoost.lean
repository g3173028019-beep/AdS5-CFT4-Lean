import AdS5CFT4.Moduli.D3BoundaryFluid
import AdS5CFT4.Gauge.NullWaveStress
/-! Actual infinite-boost near-extremal planar black D3 double scaling.
Use the *same* measured ingoing EF metric. At finite boost, local
static time has dv=dt+dr/F, then r=L²/z and ordinary Lorentz
lightcone boost dt=(e^b dx⁺+e^-b dx⁻)/√2. Horizon scale is H⁴=
2μ e^-2b L⁸, holding the limiting null momentum density fixed.
No assertion of global horizon continuity or a finite-T thermal state
for the limiting plane wave. -/
noncomputable section
namespace AdS5CFT4.Gauge.Kaigorodov
open Real Filter Set AdS5CFT4.Moduli
open scoped Topology BigOperators
abbrev X:=Fin 5→ℝ
def boostScale(b:ℝ):ℝ:=exp (-2*b)
def h(L μ b:ℝ):ℝ:=L^2*sqrt (sqrt (2*μ*boostScale b))
def r(L z:ℝ):ℝ:=L^2/z
def f(μ e z:ℝ):ℝ:=1-2*μ*e*z^4

theorem h_positive {L μ:ℝ}(lp:0<L)(mp:0<μ)(b:ℝ):0<h L μ b:=by unfold h boostScale;positivity
theorem measured_mass {μ:ℝ}(mp:0<μ)(L b:ℝ):h L μ b^4=2*μ*boostScale b*L^8:=by
  have P:0≤2*μ*boostScale b:=by unfold boostScale;positivity
  unfold h
  rw [mul_pow,show (L^2)^4=L^8 by ring,show (sqrt (sqrt (2*μ*boostScale b)))^4=
    ((sqrt (sqrt (2*μ*boostScale b)))^2)^2 by ring,sq_sqrt (sqrt_nonneg _),sq_sqrt P]
  ring

theorem actual_lapse {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(b:ℝ):
    Black.lapse L (h L μ b) (r L z)=L^2/z^2*f μ (boostScale b) z:=by
  unfold Black.lapse r
  rw [measured_mass mp]
  unfold f
  field_simp [lp.ne',zp.ne'] <;>ring

def dr(L z:ℝ)(a:X):ℝ:= -L^2/z^2*a 0
def dt(b:ℝ)(a:X):ℝ:=(exp b*a 1+exp (-b)*a 2)/sqrt 2
def dx(b:ℝ)(a:X):ℝ:=(exp b*a 1-exp (-b)*a 2)/sqrt 2

theorem actual_radial_coordinate {L z:ℝ}(zp:0<z):HasDerivAt (r L) (-L^2/z^2) z:=by
  convert (hasDerivAt_const z (L^2)).div (hasDerivAt_id' z) zp.ne' using 1
  · rfl
  · ring

/-- Real tangent to the *original* EF chart; local time primitive
exists on any exterior interval F>0. -/
def efTangent(L H z b:ℝ)(a:X):Black.Ix→ℝ
  | .v=>dt b a+dr L z a/Black.lapse L H (r L z)
  | .r=>dr L z a
  | .x i=>if i=0 then dx b a else if i=1 then a 3 else a 4

def originalNorm(L H z b:ℝ)(a:X):ℝ:=Black.sum5 (fun i=>Black.sum5 (fun j=>
    Black.metric L (r L z) (Black.lapse L H (r L z)) i j*efTangent L H z b a i*efTangent L H z b a j))

theorem original_contraction(L H z b:ℝ)(a:X):
    originalNorm L H z b a=
    -(Black.lapse L H (r L z))*(dt b a+dr L z a/Black.lapse L H (r L z))^2+
      2*(dt b a+dr L z a/Black.lapse L H (r L z))*dr L z a+
      (r L z)^2/L^2*((dx b a)^2+(a 3)^2+(a 4)^2):=by
  unfold originalNorm Black.sum5
  norm_num [Black.metric,efTangent,Fin.sum_univ_three]
  ring

theorem lorentz_norm (b:ℝ)(a:X): -(dt b a)^2+(dx b a)^2= -2*a 1*a 2:=by
  have S:(sqrt (2:ℝ))^2=2:=by norm_num
  have E:exp b*exp (-b)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  unfold dt dx
  field_simp [show sqrt (2:ℝ)≠0 by positivity]
  rw [S]
  linear_combination -4*a 1*a 2*E

def boostNorm(L μ e z:ℝ)(a:X):ℝ:=L^2/z^2*((a 0)^2/f μ e z-
      2*a 1*a 2+(a 3)^2+(a 4)^2+μ*z^4*(a 1+e*a 2)^2)

theorem physical_boost_norm {L μ z:ℝ}(lp:0<L)(mp:0<μ)(zp:0<z)(b:ℝ)
    (ex:0<f μ (boostScale b) z)(a:X):
    originalNorm L (h L μ b) z b a=boostNorm L μ (boostScale b) z a:=by
  rw [original_contraction,actual_lapse lp mp zp]
  have D:L^2/z^2*f μ (boostScale b) z≠0:=by positivity
  have C:(r L z)^2/L^2=L^2/z^2:=by unfold r;field_simp [zp.ne',lp.ne']
  rw [C]
  have S:(sqrt (2:ℝ))^2=2:=by norm_num
  have E:exp b*exp (-b)=1:=by rw [←exp_add,add_neg_cancel,exp_zero]
  have U:boostScale b=(exp (-b))^2:=by unfold boostScale;rw [pow_two,←exp_add];congr 1;ring
  have W:boostScale b*(dt b a)^2=(a 1+boostScale b*a 2)^2/2:=by
    unfold dt;rw [U]
    field_simp [show sqrt (2:ℝ)≠0 by positivity]
    rw [S]
    -- group the exact reciprocal boost factors
    have X:exp (-b)*(exp b*a 1+exp (-b)*a 2)=a 1+(exp (-b))^2*a 2:=by
      linear_combination a 1*E
    linear_combination 2*(exp (-b)*(exp b*a 1+exp (-b)*a 2)+a 1+(exp (-b))^2*a 2)*X
  have Q:=lorentz_norm b a
  have T: -(L^2/z^2*f μ (boostScale b) z)*(dt b a)^2+(dr L z a)^2/(L^2/z^2*f μ (boostScale b) z)+
      L^2/z^2*((dx b a)^2+(a 3)^2+(a 4)^2)=boostNorm L μ (boostScale b) z a:=by
    have rr:(dr L z a)^2/(L^2/z^2*f μ (boostScale b) z)=L^2/z^2*((a 0)^2/f μ (boostScale b) z):=by
      unfold dr;field_simp [lp.ne',zp.ne',ex.ne'] <;>ring
    rw [rr]
    unfold boostNorm
    -- Keep the wave denominator separate from the finite tangent boost.
    unfold f
    linear_combination (L^2/z^2)*(Q+2*μ*z^4*W)
  rw [←T]
  field_simp [D] <;>ring
#print axioms original_contraction
#print axioms physical_boost_norm
end AdS5CFT4.Gauge.Kaigorodov
