import AdS5CFT4.Gauge.TTTRadialVertex
/-! Genuine tangential metric derivatives and Einstein Gamma-Gamma
cubic at an arbitrary FG boundary-tangent jet. The input is the
standard EH first-derivative representative modulo the explicitly
discarded tangential divergence, not an all-correlator statement.
The inverse-weight and both Christoffel variations are differentiated
from the original metric, retaining arbitrary noncommuting fields. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Matrix Real Filter
open scoped Topology BigOperators

def lowerGamma (D:I→M)(k i j:I):ℝ:=(D i k j+D j k i-D k i j)/2
def tangentMetric (H:M)(D:I→M)(t:ℝ)(i:I)(s:ℝ):M:=metric H t+(t*s)•D i

theorem actual_tangent_jet(H:M)(D:I→M)(t:ℝ)(i a b:I):
    HasDerivAt (fun s=>tangentMetric H D t i s a b) (t*D i a b) 0:=by
  have J:=(((hasDerivAt_id' (0:ℝ)).const_mul t).mul_const (D i a b)).const_add (metric H t a b)
  simpa only [tangentMetric,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_one] using J

def gammaN (H:M)(D:I→M)(t:ℝ)(k i j:I):ℝ:=
  ∑a:I,inv H t k a*lowerGamma D a i j
def gamma1 (H:M)(D:I→M)(k i j:I):ℝ:=
  ∑a:I,(-H k a)*lowerGamma D a i j
def rawGamma (H:M)(D:I→M)(t:ℝ)(k i j:I):ℝ:=
  ∑a:I,inv H t k a*
    (deriv (fun s=>tangentMetric H D t i s a j) 0+
      deriv (fun s=>tangentMetric H D t j s a i) 0-
      deriv (fun s=>tangentMetric H D t a s i j) 0)/2

theorem original_gamma (H:M)(D:I→M)(t:ℝ)(k i j:I):
    rawGamma H D t k i j=t*gammaN H D t k i j:=by
  unfold rawGamma gammaN lowerGamma
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [(actual_tangent_jet H D t i a j).deriv,(actual_tangent_jet H D t j a i).deriv,
    (actual_tangent_jet H D t a i j).deriv]
  ring

@[simp] theorem gamma_zero(H:M)(D:I→M)(k i j:I):gammaN H D 0 k i j=lowerGamma D k i j:=by
  simp [gammaN,Matrix.one_apply]

theorem gamma_jet(H:M)(D:I→M)(k i j:I):
    HasDerivAt (fun t=>gammaN H D t k i j) (gamma1 H D k i j) 0:=by
  unfold gammaN gamma1
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>(actual_inverse_jet H k a).mul_const (lowerGamma D a i j))

def gammaPair (G:I→I→I→ℝ)(i j k l:I):ℝ:=
  G k i l*G l j k-G k i j*G l k l
def gammaPair1 (G G1:I→I→I→ℝ)(i j k l:I):ℝ:=
  G1 k i l*G l j k+G k i l*G1 l j k-
    (G1 k i j*G l k l+G k i j*G1 l k l)

theorem gamma_pair_jet(H:M)(D:I→M)(i j k l:I):
    HasDerivAt (fun t=>gammaPair (gammaN H D t) i j k l)
      (gammaPair1 (lowerGamma D) (gamma1 H D) i j k l) 0:=by
  have E:=((gamma_jet H D k i l).fun_mul (gamma_jet H D l j k)).fun_sub
    ((gamma_jet H D k i j).fun_mul (gamma_jet H D l k l))
  simpa only [gamma_zero,gammaPair,gammaPair1] using E

def tangentCell (H:M)(D:I→M)(t:ℝ)(i j k l:I):ℝ:=
  inv H t i j*gammaPair (gammaN H D t) i j k l
def tangentCell1 (H:M)(D:I→M)(i j k l:I):ℝ:=
  (-H i j)*gammaPair (lowerGamma D) i j k l+
  (1:M) i j*gammaPair1 (lowerGamma D) (gamma1 H D) i j k l

theorem tangent_cell_jet(H:M)(D:I→M)(i j k l:I):
    HasDerivAt (fun t=>tangentCell H D t i j k l) (tangentCell1 H D i j k l) 0:=by
  have E:=(actual_inverse_jet H i j).fun_mul (gamma_pair_jet H D i j k l)
  simpa only [inv_zero,gammaPair,gamma_zero,tangentCell1,tangentCell] using E

def tangentFactor (H:M)(D:I→M)(t:ℝ):ℝ:=
  vol H t*(∑i:I,∑j:I,∑k:I,∑l:I,tangentCell H D t i j k l)
def tangentCubic (H:M)(D:I→M):ℝ:=
  ∑i:I,∑j:I,∑k:I,∑l:I,tangentCell1 H D i j k l

theorem actual_tangent_cubic(H:M)(D:I→M)(h0:H.trace=0):
    HasDerivAt (tangentFactor H D) (tangentCubic H D) 0:=by
  have S:HasDerivAt (fun t=>∑i:I,∑j:I,∑k:I,∑l:I,tangentCell H D t i j k l)
      (tangentCubic H D) 0:=
    HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>HasDerivAt.fun_sum (u:=Finset.univ)
      (fun j _=>HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>HasDerivAt.fun_sum (u:=Finset.univ)
        (fun l _=>tangent_cell_jet H D i j k l))))
  have V:=volume_jet H
  rw [h0,zero_div] at V
  have J:=V.fun_mul S
  rw [vol_zero,zero_mul,zero_add,one_mul] at J
  exact J

def actualGammaGamma (H:M)(D:I→M)(t:ℝ):ℝ:=
  vol H t*(∑i:I,∑j:I,∑k:I,∑l:I,inv H t i j*gammaPair (rawGamma H D t) i j k l)
theorem exact_gammaGamma_scaling(H:M)(D:I→M)(t:ℝ):
    actualGammaGamma H D t=t^2*tangentFactor H D t:=by
  have E:(∑i:I,∑j:I,∑k:I,∑l:I,inv H t i j*gammaPair (rawGamma H D t) i j k l)=
      t^2*(∑i:I,∑j:I,∑k:I,∑l:I,tangentCell H D t i j k l):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro k _
    apply Finset.sum_congr rfl;intro l _
    unfold tangentCell gammaPair
    simp_rw [original_gamma]
    ring
  unfold actualGammaGamma tangentFactor
  rw [E]
  ring

#print axioms actual_tangent_jet
#print axioms original_gamma
#print axioms actual_tangent_cubic
#print axioms exact_gammaGamma_scaling
end AdS5CFT4.Gauge.GravitonCubic
