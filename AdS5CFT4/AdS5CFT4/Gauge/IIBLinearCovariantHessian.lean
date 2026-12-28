import AdS5CFT4.Gauge.IIBLinearPalatini
import AdS5CFT4.Gauge.IIBLinearActualRicci
/-! Connect the normal-point Hessian and curvature jets to literal
covariant derivatives of a symmetric tensor on a varying metric.
The metric and tensor coordinate derivatives are actual real
derivatives; only the connection at the selected normal event is
zero. Its derivatives, and hence the Riemann tensor, remain. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real
open scoped BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def covPart(g h:Coord ι→Mat ι)(x:Coord ι)(b i j:ι):ℝ:=
  metricPart h x b i j-∑p:ι,(actualGamma g x p b i*h x p j+actualGamma g x p b j*h x i p)

def covHessian(g h:Coord ι→Mat ι)(x:Coord ι):DDMat ι:=
  fun a b i j=>deriv (fun t=>covPart g h (shift x a t) b i j) 0-
    ∑p:ι,(actualGamma g x p a b*covPart g h x p i j+
      actualGamma g x p a i*covPart g h x b p j+
      actualGamma g x p a j*covPart g h x b i p)

theorem actual_normal_connection_jet {g:Coord ι→Mat ι}(h1:Smooth1 g)(h2:Smooth2 g)
    (x:Coord ι)(hn:(g x).det≠0)(normal:metricPart g x=0)(a p b i:ι):
    HasDerivAt (fun t=>actualGamma g (shift x a t) p b i)
      (normalC (g x) (metricSecond g x) a p b i) 0:=by
  have G:EntryJet (fun t=>g (shift x a t)) (metricPart g x a) 0:=
    fun i j=>(h1 x a i j).hasDerivAt
  have D(d:ι):EntryJet (fun t=>metricPart g (shift x a t) d) (metricSecond g x a d) 0:=
    fun i j=>(h2 x a d i j).hasDerivAt
  have T:=actual_christoffel_variation G (by simpa using hn) D p b i
  rw [shift0,normal] at T
  simpa only [actualGamma,gammaVariation,low_zero,Pi.zero_apply,mul_zero,zero_add,normalC,gamma] using T

theorem actual_normal_hessian {g h:Coord ι→Mat ι}
    (g1:Smooth1 g)(g2:Smooth2 g)(h1:Smooth1 h)(h2:Smooth2 h)
    (x:Coord ι)(hn:(g x).det≠0)(normal:metricPart g x=0)(a b i j:ι):
    covHessian g h x a b i j=normalHessian (g x) (h x) (metricSecond g x) (metricSecond h x) a b i j:=by
  have Z(k l m:ι):actualGamma g x k l m=0:=by simp [actualGamma,normal]
  have P(p:ι):HasDerivAt (fun t=>actualGamma g (shift x a t) p b i*h (shift x a t) p j+
      actualGamma g (shift x a t) p b j*h (shift x a t) i p)
      (normalC (g x) (metricSecond g x) a p b i*h x p j+
        normalC (g x) (metricSecond g x) a p b j*h x i p) 0:=by
    have A:=(actual_normal_connection_jet g1 g2 x hn normal a p b i).fun_mul (h1 x a p j).hasDerivAt
    have B:=(actual_normal_connection_jet g1 g2 x hn normal a p b j).fun_mul (h1 x a i p).hasDerivAt
    simpa only [shift0,Z,zero_mul,add_zero] using A.fun_add B
  have K:HasDerivAt (fun t=>covPart g h (shift x a t) b i j)
      (normalHessian (g x) (h x) (metricSecond g x) (metricSecond h x) a b i j) 0:=by
    exact ((h2 x a b i j).hasDerivAt).fun_sub (HasDerivAt.fun_sum (fun p _=>P p))
  simp only [covHessian,Z,zero_mul,add_zero,Finset.sum_const_zero,sub_zero]
  exact K.deriv

def coordinateRiemann(g:Coord ι→Mat ι)(x:Coord ι)(p i a b:ι):ℝ:=
  actualGammaPart g x a p b i-actualGammaPart g x b p a i+
    ∑k:ι,(actualGamma g x p a k*actualGamma g x k b i-
      actualGamma g x p b k*actualGamma g x k a i)

theorem actual_normal_Riemann {g:Coord ι→Mat ι}(g1:Smooth1 g)(g2:Smooth2 g)
    (x:Coord ι)(hn:(g x).det≠0)(normal:metricPart g x=0)(p i a b:ι):
    coordinateRiemann g x p i a b=normalRiemann (g x) (metricSecond g x) p i a b:=by
  have Z(k l m:ι):actualGamma g x k l m=0:=by simp [actualGamma,normal]
  have P(a p b i:ι):actualGammaPart g x a p b i=normalC (g x) (metricSecond g x) a p b i:=
    (actual_normal_connection_jet g1 g2 x hn normal a p b i).deriv
  simp [coordinateRiemann,Z,P,normalRiemann]

theorem actual_covariant_Palatini {g h:Coord ι→Mat ι}
    (g1:Smooth1 g)(g2:Smooth2 g)(h1:Smooth1 h)(h2:Smooth2 h)
    (x:Coord ι)(hn:(g x).det≠0)(normal:metricPart g x=0)
    (symE:∀a b i j,metricSecond g x a b i j=metricSecond g x a b j i)
    (symH:∀i j,h x i j=h x j i)(i j:ι):
    HasDerivAt (fun t=>coordinateRicci (perturb g h t) x i j)
      (∑k:ι,∑l:ι,(g x)⁻¹ k l*(low (covHessian g h x k) l i j-
        low (covHessian g h x j) l i k)) 0:=by
  have A:=actual_normal_Ricci_linearization g1 h1 g2 h2 x hn normal i j
  apply A.congr_deriv
  rw [covariant_linearRicci _ _ _ _ symE symH]
  unfold low
  simp_rw [actual_normal_hessian g1 g2 h1 h2 x hn normal]

#print axioms actual_normal_hessian
#print axioms actual_normal_Riemann
#print axioms actual_covariant_Palatini
end AdS5CFT4.Gauge.IIBLinear
