import AdS5CFT4.Gauge.CoulombDiskCurrentWeight
import AdS5CFT4.Gauge.FLRWMaxwellSource
/-! Actual coordinate Maxwell equation on the original five-dimensional
conformal wall, retaining an arbitrary variable positive gauge kinetic
function. Indices 0=z,1=t,2=y. The real standing rest-frame transverse
mode is A_y=Q(z)cos(ωt); original curl, actual two metric raises and
Lorentzian volume are computed before the radial equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.IIBLinear.GL.Static (diag_inv)
abbrev Ix:=Fin 5
abbrev Point:=Ix→ℝ

def deltaShift(x:Point)(i:Ix)(s:ℝ):Point:=fun j=>if j=i then x j+s else x j
def part(f:Point→ℝ)(x:Point)(i:Ix):ℝ:=deriv (fun s=>f (deltaShift x i s)) 0
def sign(i:Ix):ℝ:=if i=1 then -1 else 1
def gdiag(S:ℝ→ℝ)(x:Point)(i:Ix):ℝ:=S (x 0)^2*sign i
def metric(S:ℝ→ℝ)(x:Point):Matrix Ix Ix ℝ:=diagonal (gdiag S x)
def volume(S:ℝ→ℝ)(x:Point):ℝ:=sqrt (-(metric S x).det)

theorem true_volume {S:ℝ→ℝ}{x:Point}(hp:0<S (x 0)):
    volume S x=S (x 0)^5:=by
  unfold volume metric
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ,gdiag,sign]
  rw [←sqrt_sq (show 0≤S (x 0)^5 by positivity)]
  congr 1
  ring

theorem true_inverse {S:ℝ→ℝ}{x:Point}(hp:0<S (x 0)):
    (metric S x)⁻¹=diagonal (fun i=>sign i/(S (x 0)^2)):=by
  have hn(i:Ix):gdiag S x i≠0:=by by_cases h:i=1 <;>simp [gdiag,sign,h,hp.ne']
  change (AdS5CFT4.Gauge.IIBLinear.GL.Static.diagField (gdiag S) x)⁻¹=_
  rw [diag_inv _ _ hn]
  apply congrArg diagonal
  funext i
  by_cases h:i=1 <;>simp [gdiag,sign,h,div_eq_mul_inv]

def profile(Q:ℝ→ℝ)(ω:ℝ)(x:Point):ℝ:=Q (x 0)*cos (ω*x 1)
def potential(Q:ℝ→ℝ)(ω:ℝ)(x:Point)(i:Ix):ℝ:=if i=2 then profile Q ω x else 0
def modePart(Q P:ℝ→ℝ)(ω:ℝ)(x:Point)(i:Ix):ℝ:=
  if i=0 then P (x 0)*cos (ω*x 1)
  else if i=1 then -ω*Q (x 0)*sin (ω*x 1) else 0
def curl(Q:ℝ→ℝ)(ω:ℝ)(x:Point)(i j:Ix):ℝ:=
  part (fun y=>potential Q ω y j) x i-part (fun y=>potential Q ω y i) x j

theorem actual_profile_part {Q P:ℝ→ℝ}(d:∀z,HasDerivAt Q (P z) z)
    (ω:ℝ)(x:Point)(i:Ix):part (profile Q ω) x i=modePart Q P ω x i:=by
  have H:deriv (fun s:ℝ=>Q (x 0+s)*cos (ω*x 1)) 0=P (x 0)*cos (ω*x 1):=by
    have E:HasDerivAt Q (P (x 0)) (x 0+0):=by simpa using d (x 0)
    exact ((E.comp_const_add (x 0) 0).mul_const _).deriv
  have T:deriv (fun s:ℝ=>Q (x 0)*cos (ω*(x 1+s))) 0= -ω*Q (x 0)*sin (ω*x 1):=by
    have E:=(((((hasDerivAt_id' (0:ℝ)).const_add (x 1)).const_mul ω).cos).const_mul (Q (x 0)))
    apply Eq.trans E.deriv
    simp only [add_zero,mul_one]
    ring
  fin_cases i <;>simp [part,profile,deltaShift,modePart,H,T]

theorem actual_curl {Q P:ℝ→ℝ}(d:∀z,HasDerivAt Q (P z) z)
    (ω:ℝ)(x:Point)(i j:Ix):
    curl Q ω x i j=(if j=2 then modePart Q P ω x i else 0)-
      (if i=2 then modePart Q P ω x j else 0):=by
  have E(i j:Ix):part (fun y=>potential Q ω y j) x i=if j=2 then modePart Q P ω x i else 0:=by
    by_cases H:j=2
    · simp only [potential,H,if_true];exact actual_profile_part d ω x i
    · simp [potential,H,part]
  rw [curl,E,E]

def raised(S Q:ℝ→ℝ)(ω:ℝ)(x:Point)(i j:Ix):ℝ:=
  ∑l:Ix,∑m:Ix,(metric S x)⁻¹ i l*(metric S x)⁻¹ j m*curl Q ω x l m
def density(S K Q:ℝ→ℝ)(ω:ℝ)(x:Point)(i j:Ix):ℝ:=
  volume S x*K (x 0)*raised S Q ω x i j
def densityModel(W Q P:ℝ→ℝ)(ω:ℝ)(x:Point)(i j:Ix):ℝ:=
  if i=0∧j=2 then W (x 0)*P (x 0)*cos (ω*x 1)
  else if i=2∧j=0 then -W (x 0)*P (x 0)*cos (ω*x 1)
  else if i=1∧j=2 then ω*W (x 0)*Q (x 0)*sin (ω*x 1)
  else if i=2∧j=1 then -ω*W (x 0)*Q (x 0)*sin (ω*x 1) else 0

theorem actual_density {S K Q P:ℝ→ℝ}{x:Point}(hp:0<S (x 0))
    (d:∀z,HasDerivAt Q (P z) z)(ω:ℝ)(i j:Ix):
    density S K Q ω x i j=densityModel (fun z=>S z*K z) Q P ω x i j:=by
  unfold density raised
  rw [true_volume hp,true_inverse hp]
  simp_rw [actual_curl d]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_succ,Matrix.diagonal_apply,sign,modePart,densityModel] <;>
    field_simp [hp.ne'] <;>ring

#print axioms true_volume
#print axioms true_inverse
#print axioms actual_curl
#print axioms actual_density
end AdS5CFT4.Gauge.CoulombDiskCurrent
