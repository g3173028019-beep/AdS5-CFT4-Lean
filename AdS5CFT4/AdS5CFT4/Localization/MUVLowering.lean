import AdS5CFT4.Localization.MUVSeed
/-! # True modular lowering of the raised weight one correlator
This is the Casimir in a composed first-order representation. It
uses the actual derivatives of the convergent weight-one lattice
sum, not a second formal derivative of the original theta series.
No claim of unrestricted interchange of mixed partials is needed.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial

theorem chi_lower(m n t x y:ℝ)(Y:0 < y):
    y*(chiY m n t x y-I*chiX m n t x y)=-star (L m n t x y):=by
  unfold chiY chiX chi L scale plus minus
  simp only [star_mul',star_div₀,star_pow,Complex.star_def, map_add,map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
  field_simp [Complex.ofReal_ne_zero.mpr Y.ne'] <;>ring
theorem L_lower(m n t x y:ℝ)(Y:0 < y):
    y*(LY m n t x y-I*LX m n t x y)=L m n t x y-2*chi m n t x y:=by
  unfold LY LX chi L scale plus minus
  field_simp [Complex.ofReal_ne_zero.mpr Y.ne'] <;>ring
theorem conjugate_product(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    L m n t x y*star (L m n t x y)=chi m n t x y^2:=by
  change L m n t x y*conj (L m n t x y)=_
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,L_norm m n t x y T Y,actual_chi,Complex.ofReal_pow]
theorem lower_one(m n t x y:ℝ)(T:0 ≤ t)(Y:0 < y):
    y*(jetY 1 m n t x y-I*jetX 1 m n t x y)-cell 1 m n t x y=
      (chi m n t x y^2-2*chi m n t x y)*cell 0 m n t x y:=by
  have A:=chi_lower m n t x y Y
  have B:=L_lower m n t x y Y
  unfold jetX jetY jet cell
  simp only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,pow_one]
  calc
    _=(y*(LY m n t x y-I*LX m n t x y)-L m n t x y-
      L m n t x y*(y*(chiY m n t x y-I*chiX m n t x y)))*Complex.exp (-chi m n t x y):=by ring
    _=(L m n t x y*star (L m n t x y)-2*chi m n t x y)*Complex.exp (-chi m n t x y):=by rw [A,B];ring
    _=_:=by rw [conjugate_product m n t x y T Y]

def down(w:ℕ)(F:ℝ→ℝ→ℂ)(x y:ℝ):ℂ:=
    y*(deriv (F x) y-I*deriv (fun a↦F a y) x)-w*F x y

theorem down_weight_one {n:ℕ}(N:2≤n)(x y:ℝ)(Y:0 < y):
    down 1 (raise 0 (Wxy n 0)) x y=
    down 1 (Wxy n 1) x y:=by
  have X:(fun a↦raise 0 (Wxy n 0) a y)=(fun a↦Wxy n 1 a y):=
    funext (fun a↦actual_raising_sum N 0 a y Y)
  have U:(raise 0 (Wxy n 0) x)=ᶠ[𝓝 y](Wxy n 1 x):=by
    filter_upwards [lt_mem_nhds Y] with t T
    exact actual_raising_sum N 0 x t T
  unfold down
  rw [X,U.deriv_eq,show raise 0 (Wxy n 0) x y=Wxy n 1 x y from actual_raising_sum N 0 x y Y]

def localDown(n:ℕ)(v:Lattice)(x y:ℝ):ℂ:=
    y*(radialY n 1 v x y-I*radialX n 1 v x y)-radialXY n 1 v x y

theorem local_down_integral {n:ℕ}(N:2≤n)(v:Lattice)(x y:ℝ)(Y:0 < y):
    localDown n v x y=∫t in Ioi (0:ℝ),(B n t:ℂ)*
      (chi (v 1) (v 0) t x y^2-2*chi (v 1) (v 0) t x y)*cell 0 (v 1) (v 0) t x y:=by
  have X:=x_int N 1 v x y x Y (by simpa using (show 0<y/2 by positivity))
  have Y0:=y_int N 1 v x y y Y (by simpa using (show 0<y/2 by positivity))
  have Z:=xy_int N 1 v x y Y
  unfold localDown radialY radialX radialXY
  rw [←integral_const_mul,←integral_sub Y0 (X.const_mul _),←integral_const_mul]
  have A:IntegrableOn (fun t↦(y:ℂ)*((B n t:ℂ)*jetY 1 (v 1) (v 0) t x y-I*((B n t:ℂ)*jetX 1 (v 1) (v 0) t x y))) (Ioi (0:ℝ)):=
    (Y0.sub (X.const_mul (Complex.I))).const_mul (y:ℂ)
  rw [←integral_sub A Z]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  have E:=lower_one (v 1) (v 0) t x y T.out.le Y
  calc
    _=(B n t:ℂ)*(y*(jetY 1 (v 1) (v 0) t x y-I*jetX 1 (v 1) (v 0) t x y)-cell 1 (v 1) (v 0) t x y):=by ring
    _=_:=by rw [E];ring

theorem true_sum_down {n:ℕ}(N:2≤n)(x y:ℝ)(Y:0 < y):
    down 1 (Wxy n 1) x y=1/2*∑'v,localDown n v x y:=by
  unfold down
  rw [(actual_x N 1 x y Y).deriv,(actual_y N 1 x y Y).deriv]
  unfold Xsum Ysum Wxy
  have X:=X_abs N 1 x y Y
  have Y0:=Y_abs N 1 x y Y
  have Z:Summable (fun v:Lattice↦radialXY n 1 v x y):=(xy_abs N 1 x y Y).of_norm
  calc
    _=1/2*(y*((∑'v,radialY n 1 v x y)-I*(∑'v,radialX n 1 v x y))-(∑'v,radialXY n 1 v x y)):=by ring
    _=1/2*(∑'v,localDown n v x y):=by
      unfold localDown
      rw [←tsum_mul_left,←Summable.tsum_sub Y0 (X.mul_left _),←tsum_mul_left,
        ←Summable.tsum_sub ((Y0.sub (X.mul_left _)).mul_left _) Z]
#print axioms lower_one
#print axioms local_down_integral
#print axioms true_sum_down
end AdS5CFT4.Localization.MUV
