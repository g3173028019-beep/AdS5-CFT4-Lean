import AdS5CFT4.Moduli.D3EllipsoidBallChart
import AdS5CFT4.Moduli.D3BallRT
/-! A true regulated spherical hemisphere trial in the original six
axis wall. The parameter z is the exterior area coordinate; all
metric Gram entries are evaluated with the actual chart velocity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Matrix MeasureTheory Set Filter
open scoped BigOperators Interval Topology

def areaBz (L:ℝ)(a:R6)(z:ℝ):ℝ:=radialB a (areaRadius L a z)
def hemiRho (R z:ℝ):ℝ:=sqrt (R^2-z^2)

theorem hemiRho_jet {R z:ℝ}(zp:0<z)(lt:z<R):
    HasDerivAt (hemiRho R) (-z/hemiRho R z) z:=by
  have D:=((hasDerivAt_const z (R^2)).fun_sub (hasDerivAt_pow 2 z))
  have p:0<R^2-z^2:=by nlinarith
  have E:HasDerivAt (fun x:ℝ=>R^2-x^2) (-2*z) z:=by simpa using D
  apply (E.sqrt p.ne').congr_deriv
  unfold hemiRho
  field_simp [(sqrt_pos.2 p).ne'] <;>ring

def hemiTangents (ρ d:ℝ):Fin 3→FourTangent:=
    ![![0,d,0,0],![0,0,ρ,0],![0,0,0,ρ] ]

def actualAreaGram (L:ℝ)(a:R6)(z ρ d:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  Matrix.of (fun i j=>metric5 L a (areaRadius L a z) (hemiTangents ρ d i) (hemiTangents ρ d j)
    (if i=0 then deriv (areaRadius L a) z else 0)
    (if j=0 then deriv (areaRadius L a) z else 0))

theorem actual_hemisphere_gram {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(ρ d:ℝ):
    actualAreaGram L a z ρ d=
      Matrix.diagonal ![L^2/z^2*(areaBz L a z+d^2),L^2/z^2*ρ^2,L^2/z^2*ρ^2]:=by
  have rp:=(areaRadius_spec Lp an az zp).1
  have g:deriv (areaZ L a) (areaRadius L a z)≠0:=(areaZ_strict_jet Lp an rp).ne
  ext i j
  unfold actualAreaGram
  rw [Matrix.of_apply,actual_area_coordinate_pullback Lp an rp,(areaRadius_spec Lp an az zp).2,
    (areaRadius_jet Lp an az zp).deriv]
  fin_cases i <;>fin_cases j <;>
    simp [minkowski4,hemiTangents,Fin.sum_univ_succ,areaBz,g,Matrix.diagonal] <;>ring_nf <;>simp

def warpBallDensity (L R:ℝ)(a:R6)(z:ℝ):ℝ:=
    hemiRho R z/z^3*sqrt (areaBz L a z*(R^2-z^2)+z^2)
def vacBallDensity (R z:ℝ):ℝ:=hemiRho R z/z^3*R

theorem actual_hemisphere_density {L R z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(lt:z<R):
    sqrt (actualAreaGram L a z (hemiRho R z) (deriv (hemiRho R) z)).det =
      L^3*warpBallDensity L R a z:=by
  have p:0<R^2-z^2:=by nlinarith
  have h:0<hemiRho R z:=sqrt_pos.2 p
  have B:0<areaBz L a z:=(actual_radialB an (areaRadius_spec Lp an az zp).1).1
  rw [(hemiRho_jet zp lt).deriv,actual_hemisphere_gram Lp an az zp,Matrix.det_diagonal,Fin.prod_univ_three]
  change sqrt ((L^2/z^2*(areaBz L a z+(-z/hemiRho R z)^2))*
    (L^2/z^2*(hemiRho R z)^2)*(L^2/z^2*(hemiRho R z)^2))=_
  unfold warpBallDensity
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)]
  have q:(hemiRho R z)^2=R^2-z^2:=sq_sqrt p.le
  have q':areaBz L a z*(R^2-z^2)+z^2=areaBz L a z*(hemiRho R z)^2+z^2:=by rw [q]
  rw [q']
  field_simp [zp.ne',h.ne'] <;>ring

theorem warpBallDensity_le {L R z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (zp:0<z)(lt:z≤R):
    warpBallDensity L R a z≤vacBallDensity R z:=by
  have p:0≤R^2-z^2:=by nlinarith [zp.le,lt]
  have B:areaBz L a z≤1:=(actual_radialB an (areaRadius_spec Lp an az zp).1).2
  unfold warpBallDensity vacBallDensity
  have h:0≤hemiRho R z:=sqrt_nonneg _
  apply mul_le_mul_of_nonneg_left _ (div_nonneg h (by positivity))
  calc
    _≤sqrt (R^2):=sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_right B p])
    _=R:=sqrt_sq (zp.le.trans lt)

theorem strict_warpBallDensity {L R z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)
    (neq:∃i j,a i≠a j)(zp:0<z)(lt:z<R):
    warpBallDensity L R a z<vacBallDensity R z:=by
  have p:0<R^2-z^2:=by nlinarith
  have B:areaBz L a z<1:=strict_radialB an (areaRadius_spec Lp an az zp).1 neq
  unfold warpBallDensity vacBallDensity
  have h:0<hemiRho R z:=sqrt_pos.2 p
  have Bp:0<areaBz L a z:=(actual_radialB an (areaRadius_spec Lp an az zp).1).1
  apply mul_lt_mul_of_pos_left _ (div_pos h (by positivity))
  calc
    _<sqrt (R^2):=sqrt_lt_sqrt (by positivity) (by nlinarith [mul_lt_mul_of_pos_right B p])
    _=R:=sqrt_sq (zp.le.trans lt.le)

#print axioms actual_hemisphere_gram
#print axioms actual_hemisphere_density
#print axioms strict_warpBallDensity
end AdS5CFT4.Moduli.Ellipsoid
