import AdS5CFT4.Protected.HighSpinLongInversion

/-! Actual scalar two-point Laplacians away from coincident points.
The d=4 conformal primary structure Q^−Δ obeys □Q^−Δ =
4Δ(Δ−1)Q^−Δ−1 and □_x□_yQ^−Δ =
16Δ²(Δ²−1)Q^−Δ−2, using genuine real local derivatives.
Only at Δ=1 is the scalar free shortening realized. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open Finset Filter
open scoped Topology BigOperators
def scalarGrad(x:R4)(d:ℝ)(i:Fin 4):ℂ:=-2*(d:ℂ)*cx x i*weight x (d+1)
lemma actual_scalarGrad(x:R4)(h:0<qR x)(d:ℝ)(i:Fin 4):
    HasDerivAt (fun t=>weight (step x i t) d) (scalarGrad x d i) 0:=by
  convert weight_jet x h d i using 1
  unfold scalarGrad;rw [weight_succ x h];ring
def scalarHess(x:R4)(d:ℝ)(i:Fin 4):ℂ:=
  -2*(d:ℂ)*(weight x (d+1)-2*((d:ℂ)+1)*(cx x i)^2/Q x*weight x (d+1))
lemma scalarHess_jet(x:R4)(h:0<qR x)(d:ℝ)(i:Fin 4):
    HasDerivAt (fun t=>scalarGrad (step x i t) d i) (scalarHess x d i) 0:=by
  have E:=(((coord_jet x i i).fun_mul (weight_jet x h (d+1) i)).const_mul (-2*(d:ℂ)))
  convert E using 1
  · funext t;unfold scalarGrad;ring
  · simp only [scalarHess,de,ite_true,step0,Complex.ofReal_add,Complex.ofReal_one,one_mul];ring
def lapActual(f:R4→ℂ)(x:R4):ℂ:=∑i:Fin 4,deriv (fun t=>deriv (fun u=>f (step (step x i t) i u)) 0) 0
lemma local_weight_pos(x:R4)(h:0<qR x)(i:Fin 4):
    ∀ᶠ t in 𝓝 (0:ℝ),0<qR (step x i t):=by
  have E:ContinuousAt (fun t=>qR (step x i t)) 0:=(qR_jet x i).continuousAt
  have J:0<qR (step x i 0):=by rwa [step0]
  exact E.eventually (lt_mem_nhds J)
lemma actual_second_derivative(x:R4)(h:0<qR x)(d:ℝ)(i:Fin 4):
    deriv (fun t=>deriv (fun u=>weight (step (step x i t) i u) d) 0) 0=scalarHess x d i:=by
  have E:(fun t=>deriv (fun u=>weight (step (step x i t) i u) d) 0)=ᶠ[𝓝 (0:ℝ)] (fun t=>scalarGrad (step x i t) d i):=by
    filter_upwards [local_weight_pos x h i] with t ht
    exact (actual_scalarGrad (step x i t) ht d i).deriv
  exact ((scalarHess_jet x h d i).congr_of_eventuallyEq E).deriv
theorem scalar_laplacian(x:R4)(h:0<qR x)(d:ℝ):
    lapActual (fun y=>weight y d) x=4*(d:ℂ)*((d:ℂ)-1)*weight x (d+1):=by
  unfold lapActual
  simp_rw [actual_second_derivative x h d,scalarHess,←mul_sum,sum_sub_distrib]
  have E(i:Fin 4):2*((d:ℂ)+1)*(cx x i)^2/Q x*weight x (d+1)=
      (2*((d:ℂ)+1)/Q x*weight x (d+1))*(cx x i*cx x i):=by ring
  simp_rw [E,←mul_sum]
  rw [show (∑i:Fin 4,cx x i*cx x i)=dot (cx x) (cx x) from rfl,q_dot]
  simp [Fintype.card_fin]
  field_simp [Q_ne x h]
  ring
theorem scalar_free_null(x:R4)(h:0<qR x):
    lapActual (fun y=>weight y 1) x=0:=by rw [scalar_laplacian x h];norm_num
/-- Actual second Laplacian at noncoincident point. The first
Laplacian read equals its scalar power expression on an open
neighborhood, so both levels of local differentiation may use
that identity without differentiating a pointwise equality only. -/
theorem scalar_double_laplacian(x:R4)(h:0<qR x)(d:ℝ):
    lapActual (fun y=>lapActual (fun q=>weight q d) y) x=
      16*(d:ℂ)^2*((d:ℂ)^2-1)*weight x (d+2):=by
  let F:=fun y:R4=>lapActual (fun q=>weight q d) y
  let c:ℂ:=4*(d:ℂ)*((d:ℂ)-1)
  let G:=fun y:R4=>c*weight y (d+1)
  have H(y:R4)(hy:0<qR y):F y=G y:=scalar_laplacian y hy d
  have A(i:Fin 4):(fun t=>deriv (fun u=>F (step (step x i t) i u)) 0)=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv (fun u=>G (step (step x i t) i u)) 0):=by
    filter_upwards [local_weight_pos x h i] with t ht
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [local_weight_pos (step x i t) ht i] with u hu
    exact H _ hu
  change lapActual F x=_
  unfold lapActual
  have B(i:Fin 4):deriv (fun t=>deriv (fun u=>F (step (step x i t) i u)) 0) 0=
      c*deriv (fun t=>deriv (fun u=>weight (step (step x i t) i u) (d+1)) 0) 0:=by
    rw [(A i).deriv_eq]
    unfold G
    -- use genuine constant linearity of the real derivative
    simp_rw [deriv_const_mul_field]
  simp_rw [B,←mul_sum]
  rw [show (∑i:Fin 4,deriv (fun t=>deriv (fun u=>weight (step (step x i t) i u) (d+1)) 0) 0)=lapActual (fun q=>weight q (d+1)) x from rfl,
    scalar_laplacian x h]
  unfold c
  rw [show d+1+1=d+2 by ring]
  push_cast
  ring
#print axioms scalar_laplacian
#print axioms scalar_free_null
#print axioms scalar_double_laplacian
end AdS5CFT4.Protected.HighSpin.Long
