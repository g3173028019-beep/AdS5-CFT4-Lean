import AdS5CFT4.Gauge.TTTWardCTFourier
import AdS5CFT4.Gauge.EinsteinWeyl
/-! Actual intrinsic leading curvature of two independent shared
transverse tensor perturbations. For the orthogonal plane
momenta, the true Riemann-squared mixed coefficient is zero,
while Ricci-squared is p²q² uv. This independently distinguishes
Weyl² and Euler mixed coefficients before applying a=c. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix Filter
open AdS5CFT4.Gauge.IIBLinear (gammaPart gamma)
open scoped BigOperators Topology

def riemN(H:M)(D:I→M)(E:DD)(t:ℝ)(i j k l:I):ℝ:=
  ∑a:I,metric H t i a*(gammaPartN H D E t k a j l-gammaPartN H D E t l a j k+
    t*(∑b:I,(gammaN H D t a k b*gammaN H D t b j l-gammaN H D t a l b*gammaN H D t b j k)))
def riemRaw(G:M)(D:I→M)(E:DD)(i j k l:I):ℝ:=
  ∑a:I,G i a*(gammaPart G D E k a j l-gammaPart G D E l a j k+
    (∑b:I,(gamma G D a k b*gamma G D b j l-gamma G D a l b*gamma G D b j k)))
def riem1(E:DD)(i j k l:I):ℝ:=gammaPart0 E k i j l-gammaPart0 E l i j k

theorem actual_riem_factor(H:M)(D:I→M)(E:DD)(t:ℝ)(i j k l:I):
    riemRaw (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) i j k l=
      t*riemN H D E t i j k l:=by
  unfold riemRaw riemN
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [actual_gammaPart_scale,actual_gammaPart_scale]
  have B:(∑b:I,(gamma (metric H t) (fun a=>t•D a) a k b*
      gamma (metric H t) (fun a=>t•D a) b j l-gamma (metric H t) (fun a=>t•D a) a l b*
      gamma (metric H t) (fun a=>t•D a) b j k))=
      t*t*(∑b:I,(gammaN H D t a k b*gammaN H D t b j l-
        gammaN H D t a l b*gammaN H D t b j k)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [gamma_scale,gamma_scale,gamma_scale,gamma_scale]
    ring
  rw [B]
  ring
theorem actual_riemN_zero(H:M)(D:I→M)(E:DD)(i j k l:I):
    riemN H D E 0 i j k l=riem1 E i j k l:=by
  simp [riemN,metric,Matrix.one_apply,riem1,gammaPartN_zero]
theorem actual_riemN_cont(H:M)(D:I→M)(E:DD)(i j k l:I):
    ContinuousAt (fun t=>riemN H D E t i j k l) 0:=by
  have A (a k i j:I):ContinuousAt (fun t=>gammaPartN H D E t a k i j) 0:=
    (gammaPartN_jet H D E a k i j).continuousAt
  have B (a k i:I):ContinuousAt (fun t=>gammaN H D t a k i) 0:=(gamma_jet H D a k i).continuousAt
  unfold riemN metric
  simp only [Fin.sum_univ_four,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop
theorem actual_Riemann_first_jet(H:M)(D:I→M)(E:DD)(i j k l:I):
    HasDerivAt (fun t=>riemRaw (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) i j k l)
      (riem1 E i j k l) 0:=by
  simp_rw [actual_riem_factor]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have J:Tendsto (fun t=>riemN H D E t i j k l) (𝓝[≠] 0) (𝓝 (riemN H D E 0 i j k l)):=
    (actual_riemN_cont H D E i j k l).tendsto.mono_left nhdsWithin_le_nhds
  rw [actual_riemN_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht
  simp only [zero_add,zero_mul,sub_zero,smul_eq_mul]
  field_simp [show t≠0 from ht]

def pHess(p u:ℝ):DD:=hess 0 0 0 0 0 0 (-p^2*u) 0 0
def qHess(q v:ℝ):DD:=hess 0 0 0 0 0 0 0 0 (-q^2*v)
def riemPair(E F:DD):ℝ:=∑i:I,∑j:I,∑k:I,∑l:I,riem1 E i j k l*riem1 F i j k l
def ricPair(E F:DD):ℝ:=∑i:I,∑j:I,ricci1 E i j*ricci1 F j i

set_option maxHeartbeats 550000 in
theorem orthogonal_riem_pair(p q u v:ℝ):riemPair (pHess p u) (qHess q v)=0:=by
  unfold riemPair pHess qHess
  norm_num [riem1,gammaPart0,lowerGamma,hess,grad,block,Fin.sum_univ_four]
theorem actual_ricci_pair(p q u v:ℝ):ricPair (pHess p u) (qHess q v)=p^2*q^2*u*v/2:=by
  unfold ricPair pHess qHess
  simp_rw [actual_ricci_first_block]
  norm_num [ricciFirstBlock,Matrix.diagonal_apply,Fin.sum_univ_four]
  ring
theorem two_tt_trace_zero(p q u v:ℝ):trace0 (pHess p u)=0 ∧ trace0 (qHess q v)=0:=by
  unfold trace0 pHess qHess
  simp_rw [actual_ricci_first_block]
  norm_num [ricciFirstBlock,Matrix.diagonal_apply,Fin.sum_univ_four]
  constructor <;> ring

def weylMixed(E F:DD):ℝ:=2*(riemPair E F-2*ricPair E F+trace0 E*trace0 F/3)
def eulerMixed(E F:DD):ℝ:=2*(riemPair E F-4*ricPair E F+trace0 E*trace0 F)
theorem actual_selected_invariants(p q u v:ℝ):
    weylMixed (pHess p u) (qHess q v)= -2*p^2*q^2*u*v ∧
      eulerMixed (pHess p u) (qHess q v)= -4*p^2*q^2*u*v:=by
  obtain ⟨P,Q⟩:=two_tt_trace_zero p q u v
  unfold weylMixed eulerMixed
  rw [orthogonal_riem_pair,actual_ricci_pair,P,Q]
  constructor <;>ring
#print axioms actual_Riemann_first_jet
#print axioms orthogonal_riem_pair
#print axioms actual_selected_invariants
end AdS5CFT4.Gauge.TTTWard
