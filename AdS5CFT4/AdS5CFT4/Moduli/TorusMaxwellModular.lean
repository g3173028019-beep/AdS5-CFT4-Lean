import AdS5CFT4.Moduli.TorusMaxwellPoisson

/-! Exact modular transformations of the actual compact harmonic
U(1) flux factor. Three complementary oriented plane pairs give
the full six-flux product. The optional y^(3/2) normalization is
separate; no Maxwell oscillator determinant or non-Abelian
partition function is constructed by these equalities. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusMaxwell
open Complex Real
open scoped Topology

def denom(x y:ℝ):ℝ:=x^2+y^2
def sx(x y:ℝ):ℝ:= -x/denom x y
def sy(x y:ℝ):ℝ:=y/denom x y

theorem denom_pos (x:ℝ){y:ℝ}(yp:0<y):0<denom x y:=by unfold denom;positivity

def quarterTurn:Pair≃Pair where
  toFun p:=(p.2,-p.1)
  invFun p:=(-p.2,p.1)
  left_inv p:=by simp
  right_inv p:=by simp

theorem gaussian_S(x:ℝ){y:ℝ}(yp:0<y)(p:Pair):
    gaussianPair (sx x y) (sy x y) p=gaussianPair x y (quarterTurn p):=by
  unfold gaussianPair sx sy quarterTurn denom
  congr 1
  have E:0<x^2+y^2:=denom_pos x yp
  simp only [Equiv.coe_fn_mk,Int.cast_neg]
  field_simp [yp.ne',E.ne'] <;>ring

theorem lattice_S(x:ℝ){y:ℝ}(yp:0<y):
    latticeTheta (sx x y) (sy x y)=latticeTheta x y:=by
  unfold latticeTheta
  simp_rw [gaussian_S x yp]
  exact quarterTurn.tsum_eq _

theorem thetaPair_S(x:ℝ){y:ℝ}(yp:0<y):
    thetaPair (sx x y) (sy x y)=(Real.sqrt (denom x y):ℂ)*thetaPair x y:=by
  have D:=denom_pos x yp
  have Y:0<sy x y:=div_pos yp D
  rw [poisson_pair (sx x y) Y,poisson_pair x yp,lattice_S x yp]
  unfold sy
  rw [sqrt_div yp.le]
  push_cast
  field_simp [(sqrt_pos.2 yp).ne',(sqrt_pos.2 D).ne'] <;>ring

theorem pairWeight_T(x y:ℝ)(m n:ℤ):pairWeight (x+1) y m n=pairWeight x y m n:=by
  unfold pairWeight
  have E:((-π*y*((m:ℝ)^2+(n:ℝ)^2):ℝ):ℂ)+2*π*Complex.I*((x+1:ℝ):ℂ)*m*n=
     ((-π*y*((m:ℝ)^2+(n:ℝ)^2):ℝ):ℂ)+2*π*Complex.I*(x:ℂ)*m*n+
      ((m*n:ℤ):ℂ)*(2*π*Complex.I):=by push_cast;ring
  rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem thetaPair_T(x y:ℝ):thetaPair (x+1) y=thetaPair x y:=by
  unfold thetaPair
  simp_rw [pairWeight_T]

/-- The factorized harmonic flux sum for the three independent two-plane
pairs in the verified six-component T4 flux lattice. -/
def harmonicTheta(x y:ℝ):ℂ:=(thetaPair x y)^3

theorem harmonic_S(x:ℝ){y:ℝ}(yp:0<y):
    harmonicTheta (sx x y) (sy x y)=
      ((Real.sqrt (denom x y))^3:ℝ)*harmonicTheta x y:=by
  unfold harmonicTheta
  simp [thetaPair_S x yp,mul_pow]

theorem harmonic_T(x y:ℝ):harmonicTheta (x+1) y=harmonicTheta x y:=by
  simp [harmonicTheta,thetaPair_T]

/-- Optional zero-mode normalization y^(3/2): the resulting normalized
harmonic sum is invariant, with no assertion that the full Maxwell
measure has this normalization unless independently constructed. -/
def normalizedTheta (x y:ℝ):ℂ:=((Real.sqrt y)^3:ℝ)*harmonicTheta x y

theorem normalized_S(x:ℝ){y:ℝ}(yp:0<y):
    normalizedTheta (sx x y) (sy x y)=normalizedTheta x y:=by
  unfold normalizedTheta
  rw [harmonic_S x yp]
  unfold sy
  rw [sqrt_div yp.le]
  push_cast
  field_simp [(sqrt_pos.2 (denom_pos x yp)).ne'] <;>ring

theorem normalized_T(x y:ℝ):normalizedTheta (x+1) y=normalizedTheta x y:=by
  simp [normalizedTheta,harmonic_T]

#print axioms thetaPair_S
#print axioms thetaPair_T
#print axioms harmonic_S
#print axioms normalized_S
end AdS5CFT4.Moduli.TorusMaxwell
