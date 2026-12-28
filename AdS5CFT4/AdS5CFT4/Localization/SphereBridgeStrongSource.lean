import AdS5CFT4.Localization.SphereBridgeExpDictionary
import AdS5CFT4.Localization.SphereBridgeProjectorGeometry
import AdS5CFT4.Localization.SphereBridgeGaussianLaplace
import AdS5CFT4.Localization.SphereBridgeWilsonSpectral
/-! # Exact finite-dimensional correlated source norm
For two signed matrix sources the actual dual Gaussian coefficient
is a linear combination of their real Hermitian rank-one projector
coordinates. Its norm² depends on the projector overlap, which
lies in [0,1]. Hence the optimal norm for same sign is attained by
coincident colour eigenprojectors, and for opposite sign (N≥2)
by orthogonal colour eigenprojectors.
-/
noncomputable section
open Finset Complex Real
open scoped Matrix Matrix.Norms.Operator
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected.WickReal.Herm DGWGapGaussian
def actualCoeff{m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(j:Fin m):ℝ:=t*(g/Real.sqrt (totalArea d))*coeff d i j
def actualCoordinate{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):Edge N→ℝ:=
    fun e↦∑j,actualCoeff g t d i j*z e j
theorem source_real_material{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    sourceMatrix g t d i z=material (actualCoordinate g t d i z):=by
  have E(e:Edge N):actualCoordinate g t d i z e=t*(g/Real.sqrt (totalArea d)*bridge d i (z e)):=by
    unfold actualCoordinate actualCoeff bridge lin
    simp_rw [mul_sum,mul_assoc]
  unfold sourceMatrix matrixBridge colourBridge
  ext j k
  rw [Matrix.smul_apply]
  unfold material
  simp_rw [E,Complex.ofReal_mul,smul_eq_mul]
  split_ifs <;> ring
def coefSq{m:ℕ}(a:Fin m→ℝ):ℝ:=∑j,a j^2
def coefCross{m:ℕ}(a b:Fin m→ℝ):ℝ:=∑j,a j*b j
def optV{m:ℕ}(a b:Fin m→ℝ):ℝ:=coefSq a+coefSq b+2*max (coefCross a b) 0
theorem optV_nonneg{m:ℕ}(a b:Fin m→ℝ):0≤optV a b:=by
  unfold optV coefSq;positivity
def dualColour{N m:ℕ}(a b:Fin m→ℝ)(u v:Edge N→ℝ):ColourState N m:=fun e j↦a j*u e+b j*v e
theorem dual_norm_sq{N m:ℕ}(a b:Fin m→ℝ)(u v:Edge N→ℝ):
    colourSq (dualColour a b u v)=coefSq a*realDot u u+coefSq b*realDot v v+2*coefCross a b*realDot u v:=by
  unfold colourSq dualColour coefSq coefCross realDot
  have E(e:Edge N)(j:Fin m):(a j*u e+b j*v e)^2=(a j^2)*(u e*u e)+(b j^2)*(v e*v e)+2*(a j*b j)*(u e*v e):=by ring
  simp_rw [E,sum_add_distrib,←sum_mul]
  simp_rw [←mul_sum]
theorem projector_dual_upper{N m:ℕ}(a b:Fin m→ℝ)(v w:EuclideanSpace ℂ (Fin N))(V:‖v‖=1)(W:‖w‖=1):
    colourSq (dualColour a b (projectorCoord v) (projectorCoord w))≤optV a b:=by
  rw [dual_norm_sq,unit_projector_square v V,unit_projector_square w W,mul_one,mul_one]
  have H:=unit_projector_overlap v w V W
  unfold optV
  rcases le_total 0 (coefCross a b) with P|P
  · rw [max_eq_left P]
    have K:=mul_le_mul_of_nonneg_left H.2 P
    nlinarith
  · rw [max_eq_right P]
    have K:=mul_nonpos_of_nonpos_of_nonneg P H.1
    linarith
def diagCoord{N:ℕ}(i:Fin N):Edge N→ℝ:=fun e↦if e=(i,i) then 1 else 0
theorem diag_coord_dot{N:ℕ}(i k:Fin N):
    realDot (diagCoord i) (diagCoord k)=if i=k then 1 else 0:=by
  unfold realDot diagCoord
  rw [sum_eq_single (i,i)]
  · by_cases H:i=k
    · subst k;simp
    · simp [Prod.ext_iff,H]
  · intro e _ E
    simp [E]
  · simp
theorem diagonal_dual_opt{N m:ℕ}(a b:Fin m→ℝ)(i k:Fin N)
    (S:if 0≤coefCross a b then i=k else i≠k):
    colourSq (dualColour a b (diagCoord i) (diagCoord k))=optV a b:=by
  rw [dual_norm_sq,diag_coord_dot,diag_coord_dot,diag_coord_dot,if_pos rfl,if_pos rfl,mul_one,mul_one]
  unfold optV
  by_cases P:0≤coefCross a b
  · rw [if_pos P] at S
    rw [if_pos S,max_eq_left P,mul_one]
  · rw [if_neg P] at S
    rw [if_neg S,max_eq_right (le_of_not_ge P),mul_zero,mul_zero]
theorem dual_pair_read{N m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(i k:ℕ)(z:ColourState N m)(u v:Edge N→ℝ):
    realDot (actualCoordinate g t d i z) u+realDot (actualCoordinate g s d k z) v=
      colourDot (dualColour (actualCoeff g t d i) (actualCoeff g s d k) u v) z:=by
  unfold realDot actualCoordinate colourDot dualColour
  simp_rw [sum_mul,add_mul,sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro e _ <;> apply sum_congr rfl <;> intro j _ <;> ring
theorem diagonal_read{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m)(j:Fin N):
    (sourceMatrix g t d i z j j).re=realDot (actualCoordinate g t d i z) (diagCoord j):=by
  rw [source_real_material]
  unfold material realDot diagCoord
  simp only [if_pos rfl,Complex.ofReal_re]
  rw [sum_eq_single (j,j)]
  · simp
  · intro e _ E;simp [E]
  · simp
theorem eigen_source_read{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m)
    (H:(sourceMatrix g t d i z).IsHermitian)(j:Fin N):
    H.eigenvalues j=realDot (actualCoordinate g t d i z) (projectorCoord (H.eigenvectorBasis j)):=by
  rw [eigenprojector_value _ H,←projector_read]
  generalize projectorCoord (H.eigenvectorBasis j).ofLp=u
  rw [source_real_material,trace_material_pair,Complex.ofReal_re]
theorem source_hermitian{N m:ℕ}(g t:ℝ)(d:Fin m→ℝ)(i:ℕ)(z:ColourState N m):
    (sourceMatrix g t d i z).IsHermitian:=by rw [source_real_material];exact hermitian _
theorem source_opt_area{m:ℕ}(g t s:ℝ)(d:Fin m→ℝ)(D:∀j,0≤d j)(A:0<totalArea d)(i k:ℕ)(I:i≤k):
    optV (actualCoeff g t d i) (actualCoeff g s d k)=
      (g/Real.sqrt (totalArea d))^2*(t^2*green (totalArea d) (area d i) (area d i)+
        s^2*green (totalArea d) (area d k) (area d k)+
        2*max (t*s*green (totalArea d) (area d i) (area d k)) 0):=by
  unfold optV coefSq coefCross actualCoeff
  have E(i:ℕ)(t:ℝ):(∑j:Fin m,(t*(g/Real.sqrt (totalArea d))*coeff d i j)^2)=
      (g/Real.sqrt (totalArea d))^2*t^2*green (totalArea d) (area d i) (area d i):=by
    simp_rw [mul_pow,←mul_sum]
    have H:(∑j:Fin m,(coeff d i j)^2)=green (totalArea d) (area d i) (area d i):=by
      simp only [pow_two,bridge_coeff_dot d D A.ne' i i le_rfl,green,min_self]
    rw [H];ring
  -- rewritten below with the exact rank-one covariance, not fitted moments.
  rw [E,E]
  have F:(∑j:Fin m,t*(g/Real.sqrt (totalArea d))*coeff d i j*(s*(g/Real.sqrt (totalArea d))*coeff d k j))=
    (g/Real.sqrt (totalArea d))^2*(t*s*green (totalArea d) (area d i) (area d k)):=by
    rw [show (∑j:Fin m,t*(g/Real.sqrt (totalArea d))*coeff d i j*(s*(g/Real.sqrt (totalArea d))*coeff d k j))=
      (g/Real.sqrt (totalArea d))^2*(t*s)*(∑j,coeff d i j*coeff d k j) by rw [mul_sum];apply sum_congr rfl;intro j _;ring]
    rw [bridge_coeff_dot d D A.ne' i k I,green,min_eq_left (area_mono D I)]
    ring
  rw [F]
  have J: (g/Real.sqrt (totalArea d))^2*max (t*s*green (totalArea d) (area d i) (area d k)) 0=
      max ((g/Real.sqrt (totalArea d))^2*(t*s*green (totalArea d) (area d i) (area d k))) 0:=by
    rw [mul_max_of_nonneg _ _ (sq_nonneg _),mul_zero]
  rw [←J];ring
#print axioms projector_dual_upper
#print axioms eigen_source_read
#print axioms source_opt_area
end AdS5CFT4.Localization.SphereBridge
