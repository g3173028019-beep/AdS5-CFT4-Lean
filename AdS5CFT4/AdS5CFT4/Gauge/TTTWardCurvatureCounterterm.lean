import AdS5CFT4.Gauge.TTTWardRicciBlock
/-! Genuine four-dimensional curvature-square density
√g (Rᵢⱼ Rⁱʲ − R²/3), used for the logarithmic Einstein AdS5
counterterm modulo Euler density. It is formed from actual
coordinate-derived Ricci, raised with the true inverse metric.
The cubic is its literal third-order amplitude coefficient. -/
noncomputable section
namespace AdS5CFT4.Gauge.TTTWard
open AdS5CFT4.Gauge.GravitonCubic Matrix Filter Real
open AdS5CFT4.Gauge.IIBLinear (ricciJet)
open scoped BigOperators Topology

def raisedN(H:M)(D:I→M)(E:DD)(t:ℝ)(i j:I):ℝ:=
    ∑k:I,GravitonCubic.inv H t i k*ricciN H D E t k j
def raised1(H:M)(D:I→M)(E:DD)(i j:I):ℝ:=
    ricci2 H D E i j-∑k:I,H i k*ricci1 E k j
theorem raisedN_zero(H:M)(D:I→M)(E:DD)(i j:I):
    raisedN H D E 0 i j=ricci1 E i j:=by
  simp [raisedN,actual_ricciN_zero,Matrix.one_apply]

theorem raisedN_jet(H:M)(D:I→M)(E:DD)(i j:I):
    HasDerivAt (fun t=>raisedN H D E t i j) (raised1 H D E i j) 0:=by
  unfold raisedN
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>
    (actual_inverse_jet H i k).fun_mul (actual_ricciN_jet H D E k j))
  apply J.congr_deriv
  simp only [inv_zero,actual_ricciN_zero,neg_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  simp [Matrix.one_apply,raised1]
  ring

def pairN(H:M)(D:I→M)(E:DD)(t:ℝ):ℝ:=∑i:I,∑j:I,raisedN H D E t i j*raisedN H D E t j i
def traceN(H:M)(D:I→M)(E:DD)(t:ℝ):ℝ:=∑i:I,raisedN H D E t i i
def pair1(H:M)(D:I→M)(E:DD):ℝ:=
    ∑i:I,∑j:I,(raised1 H D E i j*ricci1 E j i+ricci1 E i j*raised1 H D E j i)
def trace1(H:M)(D:I→M)(E:DD):ℝ:=∑i:I,raised1 H D E i i
def trace0(E:DD):ℝ:=∑i:I,ricci1 E i i
def ctN(H:M)(D:I→M)(E:DD)(t:ℝ):ℝ:=vol H t*(pairN H D E t-(traceN H D E t)^2/3)
def ctCubic(H:M)(D:I→M)(E:DD):ℝ:=pair1 H D E-2*trace0 E*trace1 H D E/3

theorem pairN_jet(H:M)(D:I→M)(E:DD):
    HasDerivAt (pairN H D E) (pair1 H D E) 0:=by
  unfold pairN pair1
  have J:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>
    HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>
    (raisedN_jet H D E i j).fun_mul (raisedN_jet H D E j i)))
  simpa only [raisedN_zero] using J

theorem traceN_jet(H:M)(D:I→M)(E:DD):
    HasDerivAt (traceN H D E) (trace1 H D E) 0:=
  HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>raisedN_jet H D E i i)

theorem traceN_zero(H:M)(D:I→M)(E:DD):traceN H D E 0=trace0 E:=by simp [traceN,trace0,raisedN_zero]

theorem actual_ct_jet(H:M)(D:I→M)(E:DD)(h0:H.trace=0):
    HasDerivAt (ctN H D E) (ctCubic H D E) 0:=by
  have J:=(pairN_jet H D E).fun_sub (((traceN_jet H D E).pow 2).div_const 3)
  have N:=volume_jet H
  rw [h0,zero_div] at N
  apply (N.fun_mul J).congr_deriv
  simp only [vol_zero,zero_mul,zero_add,one_mul,traceN_zero,ctCubic]
  ring

def rawRaised(G:M)(D:I→M)(E:DD)(i j:I):ℝ:=∑k:I,G⁻¹ i k*ricciJet G D E k j
def originalCT(G:M)(D:I→M)(E:DD):ℝ:=sqrt G.det*
    ((∑i:I,∑j:I,rawRaised G D E i j*rawRaised G D E j i)-(∑i:I,rawRaised G D E i i)^2/3)

theorem actual_rawRaised_factor(H:M)(D:I→M)(E:DD)(t:ℝ)(i j:I):
    rawRaised (metric H t) (fun a=>t•D a) (fun a b=>t•E a b) i j=t*raisedN H D E t i j:=by
  unfold rawRaised raisedN GravitonCubic.inv
  simp_rw [actual_Ricci_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem originalCT_factor(H:M)(D:I→M)(E:DD)(t:ℝ):
    originalCT (metric H t) (fun a=>t•D a) (fun a b=>t•E a b)=t^2*ctN H D E t:=by
  unfold originalCT ctN traceN pairN vol
  simp_rw [actual_rawRaised_factor,←Finset.mul_sum]
  have A:(∑i:I,∑j:I,(t*raisedN H D E t i j)*(t*raisedN H D E t j i))=
      t^2*(∑i:I,∑j:I,raisedN H D E t i j*raisedN H D E t j i):=by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [A]
  ring

theorem actual_CT_cubic_limit(H:M)(D:I→M)(E:DD)(h0:H.trace=0):
    Tendsto (fun t:ℝ=>(originalCT (metric H t) (fun a=>t•D a) (fun a b=>t•E a b)-t^2*ctN H D E 0)/t^3)
      (𝓝[≠] 0) (𝓝 (ctCubic H D E)):=by
  have J:=(actual_ct_jet H D E h0).tendsto_slope_zero
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with t ht
  rw [originalCT_factor]
  simp only [zero_add,smul_eq_mul]
  field_simp [show t≠0 from ht]
  <;>ring
#print axioms actual_ct_jet
#print axioms originalCT_factor
#print axioms actual_CT_cubic_limit
end AdS5CFT4.Gauge.TTTWard
