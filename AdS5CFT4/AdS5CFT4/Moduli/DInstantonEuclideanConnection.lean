import AdS5CFT4.Moduli.DInstantonDualScale
/-! Actual Euclidean conformal ten-metric of the localized D-instanton
chart. Derive all metric and Christoffel derivatives directly from
metric=L²/s δ, where s is just the six transverse Cartesian squares.
No use of Lorentzian signature as a substitute for this computation. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanMetric
open Real Filter Set Finset Matrix
open scoped BigOperators Topology
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian

def cd(i j:I):ℝ:=if i=j then 1 else 0
def physInv(L:ℝ)(x:X):Matrix I I ℝ:=Matrix.diagonal (fun _=>s x/L^2)
def du(x:X)(i:I):ℝ:= -ds x i/(2*s x)
def hu(x:X)(i j:I):ℝ:= -w i*cd i j/s x+ds x i*ds x j/(2*s x^2)

theorem eu_inverse {L:ℝ}{x:X}(lp:0<L)(S:0<s x):physicalMetric L x*physInv L x=1:=by
  rw [physicalMetric,physInv,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j <;>simp [h,Matrix.diagonal_apply,Matrix.one_apply] <;>field_simp [lp.ne',S.ne']

theorem metric_jet {L:ℝ}{x:X}(S:0<s x)(l i j:I):
    derivative l (fun x=>physicalMetric L x i j) x=cd i j*(-L^2*ds x l/s x^2):=by
  by_cases h:i=j
  · subst j
    have H:=((hasDerivAt_const (0:ℝ) (L^2)).div (s_D x l) (by simpa using S.ne'))
    unfold derivative physicalMetric
    simp only [Matrix.diagonal_apply_eq,cd,if_pos rfl,one_mul]
    change deriv (((fun _:ℝ=>L^2)/(fun t=>s (line x l t)))) 0=_
    rw [H.deriv]
    simp only [line0,ite_true,one_mul,zero_mul,zero_sub]
    <;>ring
  · simp [derivative,physicalMetric,cd,Matrix.diagonal_apply,h]

def actualGamma(L:ℝ)(x:X)(k i j:I):ℝ:=∑p,physInv L x k p/2*
  (derivative i (fun y=>physicalMetric L y p j) x+derivative j (fun y=>physicalMetric L y p i) x-
    derivative p (fun y=>physicalMetric L y i j) x)
def gamma(x:X)(k i j:I):ℝ:=cd k j*du x i+cd k i*du x j-cd i j*du x k

theorem gamma_actual {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(k i j:I):actualGamma L x k i j=gamma x k i j:=by
  unfold actualGamma
  simp_rw [metric_jet S,physInv,Matrix.diagonal_apply,ite_div,ite_mul,zero_div,zero_mul]
  rw [Finset.sum_ite_eq]
  simp [gamma,du,mem_univ]
  field_simp [lp.ne',S.ne']
  <;>ring

theorem ds_mixed_jet(x:X)(i j:I):HasDerivAt (fun t=>ds (line x j t) i) (2*w i*cd i j) 0:=by
  by_cases h:i=j
  · subst j
    simpa [cd] using ds_D x i
  · have e:(fun t:ℝ=>ds (line x j t) i)=fun _=>ds x i:=by funext t;simp [line,ds,h]
    rw [e]
    simpa [cd,h] using hasDerivAt_const (0:ℝ) (ds x i)

theorem du_jet {x:X}(S:0<s x)(i j:I):HasDerivAt (fun t=>du (line x j t) i) (hu x i j) 0:=by
  unfold du
  apply (((ds_mixed_jet x i j).neg.div ((s_D x j).const_mul 2) (by simpa using (mul_pos (by norm_num:0<(2:ℝ)) S).ne'))).congr_deriv
  simp only [Pi.neg_apply,line0]
  unfold hu
  field_simp [S.ne']
  ring

def gammaD(x:X)(l k i j:I):ℝ:=cd k j*hu x i l+cd k i*hu x j l-cd i j*hu x k l

theorem true_gamma_jet {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(l k i j:I):
    HasDerivAt (fun t=>actualGamma L (line x l t) k i j) (gammaD x l k i j) 0:=by
  have ev:(fun t=>actualGamma L (line x l t) k i j)=ᶠ[𝓝 0] (fun t=>gamma (line x l t) k i j):=by
    have ss:∀ᶠt in 𝓝 (0:ℝ),0<s (line x l t):=(s_D x l).continuousAt.eventually_const_lt (by simpa using S)
    filter_upwards [ss] with t ht
    exact gamma_actual lp ht k i j
  have g:=(((du_jet S i l).const_mul (cd k j)).add ((du_jet S j l).const_mul (cd k i))).sub
    ((du_jet S k l).const_mul (cd i j))
  exact g.congr_of_eventuallyEq ev

theorem actual_GammaD {L:ℝ}{x:X}(lp:0<L)(S:0<s x)(l k i j:I):
    derivative l (fun x=>actualGamma L x k i j) x=gammaD x l k i j:=(true_gamma_jet lp S l k i j).deriv
#print axioms eu_inverse
#print axioms actual_GammaD
end AdS5CFT4.Moduli.IIB.DualInstanton.EuclideanMetric
