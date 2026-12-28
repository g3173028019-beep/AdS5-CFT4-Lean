import AdS5CFT4.Protected.PBHHessian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual finite boundary Weyl transformation g̃=e^{2tσ}g₀.
Coordinate metric derivatives are differentiated before inserting
in Christoffel formula; true inverse scale and finite contractions
give Γ̃=Γ+tC exactly at every coordinate point. This is the
standard Levi-Civita coordinate formula, not an assumed Weyl
variation table. The subsequent curvature check uses the same
actual spatial derivatives of C. -/
noncomputable section
namespace AdS5CFT4.Protected.PBH
open Real Matrix Finset
open scoped BigOperators

def delta(i j:B):ℝ:=if i=j then 1 else 0
def wMetric(D:LocalFG)(t:ℝ)(x:X):M:=fun i j=>exp (2*t*D.sigma x)*g₀ D x i j
def wInverse(D:LocalFG)(t:ℝ)(x:X):M:=fun i j=>exp (-2*t*D.sigma x)*inv₀ D x i j
lemma exp_pair(t σ:ℝ):exp (-2*t*σ)*exp (2*t*σ)=1:=by rw [←exp_add,show (-2*t*σ+2*t*σ)=0 by ring,exp_zero]
theorem actual_weyl_inverse(D:LocalFG)(t:ℝ)(x:X):wMetric D t x*wInverse D t x=1:=by
  ext i j
  rw [Matrix.mul_apply]
  unfold wMetric wInverse
  have E:(∑k:B,exp (2*t*D.sigma x)*g₀ D x i k*(exp (-2*t*D.sigma x)*inv₀ D x k j))=∑k:B,g₀ D x i k*inv₀ D x k j:=by
    apply sum_congr rfl;intro k _
    calc _=(exp (-2*t*D.sigma x)*exp (2*t*D.sigma x))*(g₀ D x i k*inv₀ D x k j):=by ring
         _=_:=by rw [exp_pair,one_mul]
  rw [E]
  change (D.g 0 x*D.inv 0 x) i j=_
  rw [D.inverse]
lemma actual_wMetric_spatial_jet(D:LocalFG)(t:ℝ)(x:X)(k i j:B):
    HasDerivAt (fun s=>wMetric D t (shift x k s) i j)
      (exp (2*t*D.sigma x)*(dg₀ D x k i j+2*t*Dx D.sigma x k*g₀ D x i j)) 0:=by
  have A:=((D.sigma_diff x k).hasDerivAt.const_mul (2*t)).exp
  have B:=(D.spatial_diff 0 x i j k).hasDerivAt
  convert A.mul B using 1
  · rfl
  · simp [wMetric,g₀,dg₀,Dx,shift_zero];ring
lemma wMetric_spatial(D:LocalFG)(t:ℝ)(x:X)(k i j:B):
    Dx (fun y=>wMetric D t y i j) x k=exp (2*t*D.sigma x)*(dg₀ D x k i j+2*t*Dx D.sigma x k*g₀ D x i j):=
  (actual_wMetric_spatial_jet D t x k i j).deriv

def connectionDelta(D:LocalFG)(x:X)(k i j:B):ℝ:=delta k j*Dx D.sigma x i+delta k i*Dx D.sigma x j-g₀ D x i j*grad D 0 x k
def CLower(D:LocalFG)(x:X)(l i j:B):ℝ:=Dx D.sigma x i*g₀ D x l j+Dx D.sigma x j*g₀ D x i l-Dx D.sigma x l*g₀ D x i j
def wGamma(D:LocalFG)(t:ℝ)(x:X)(k i j:B):ℝ:=∑l:B,wInverse D t x k l*
    ((Dx (fun y=>wMetric D t y l j) x i+Dx (fun y=>wMetric D t y i l) x j-Dx (fun y=>wMetric D t y i j) x l)/2)
lemma C_lower_read(D:LocalFG)(x:X)(k i j:B):
    (∑l:B,inv₀ D x k l*CLower D x l i j)=connectionDelta D x k i j:=by
  unfold CLower connectionDelta delta
  have Z:(∑l:B,inv₀ D x k l*(Dx D.sigma x i*g₀ D x l j+Dx D.sigma x j*g₀ D x i l-Dx D.sigma x l*g₀ D x i j))=
    (∑l:B,Dx D.sigma x i*(inv₀ D x k l*g₀ D x l j))+(∑l:B,Dx D.sigma x j*(inv₀ D x k l*g₀ D x l i))-
    (∑l:B,g₀ D x i j*(inv₀ D x k l*Dx D.sigma x l)):=by
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl;intro l _;rw [show g₀ D x i l=g₀ D x l i from D.symmetric 0 x i l];ring
  rw [Z,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,inv_left D x k j,inv_left D x k i]
  unfold grad inv₀;ring

theorem actual_weyl_connection(D:LocalFG)(t:ℝ)(x:X)(k i j:B):
    wGamma D t x k i j=gamma D x k i j+t*connectionDelta D x k i j:=by
  unfold wGamma
  simp_rw [wMetric_spatial,wInverse]
  calc
    _=∑l:B,inv₀ D x k l*(lowGamma D x l i j+t*CLower D x l i j):=by
      apply sum_congr rfl;intro l _
      have H:=exp_pair t (D.sigma x)
      unfold lowGamma CLower
      calc
        _=(exp (-2*t*D.sigma x)*exp (2*t*D.sigma x))*(inv₀ D x k l*
          ((dg₀ D x i l j+dg₀ D x j i l-dg₀ D x l i j)/2+t*(Dx D.sigma x i*g₀ D x l j+Dx D.sigma x j*g₀ D x i l-Dx D.sigma x l*g₀ D x i j))):=by ring
        _=_:=by rw [H,one_mul]
    _=gamma D x k i j+t*(∑l:B,inv₀ D x k l*CLower D x l i j):=by
      unfold gamma
      rw [Finset.mul_sum,←sum_add_distrib]
      apply sum_congr rfl;intro l _;ring
    _=_:=by rw [C_lower_read]

def Cjet(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(d k i j:B):ℝ:=
    delta k j*S.hess x d i+delta k i*S.hess x d j-dg₀ D x d i j*grad D 0 x k-g₀ D x i j*H.G 0 x k d

theorem actual_connectionDelta_spatial(D:LocalFG)(H:GradRegular D)(S:HessRegular D)(x:X)(d k i j:B):
    HasDerivAt (fun t=>connectionDelta D (shift x d t) k i j) (Cjet D H S x d k i j) 0:=by
  have P:=(S.actual x d i).const_mul (delta k j)
  have Q:=(S.actual x d j).const_mul (delta k i)
  have G:=(D.spatial_diff 0 x i j d).hasDerivAt
  have V:=H.actual 0 x k d 0
  convert (P.add Q).sub (G.mul V) using 1
  · rfl
  · simp [connectionDelta,Cjet,g₀,dg₀,Dx,shift_zero] <;>ring
#print axioms actual_weyl_inverse
#print axioms actual_wMetric_spatial_jet
#print axioms actual_weyl_connection
#print axioms actual_connectionDelta_spatial
end AdS5CFT4.Protected.PBH
