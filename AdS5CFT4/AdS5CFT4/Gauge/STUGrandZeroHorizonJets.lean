import AdS5CFT4.Gauge.STUGrandZeroUV
import AdS5CFT4.Moduli.STUElectric
/-! Actual all-component EF tangent on horizon-fixed R≥0.
All differentiations occur in original STU fields, including
three scalar and electric directions. No division by horizon D. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUGrandZero
open Real Set Filter
open scoped Topology
namespace Horizon
open AdS5CFT4.Moduli.STU
def rDot(K:ℝ)(x z:Charge):ℝ:= -h K x*S x z/2
def bDot(K R:ℝ)(x z:Charge)(i:Fin 3):ℝ:=2*r K R x*rDot K x z+qDot K x z i
def B0(K R:ℝ)(x:Charge)(i:Fin 3):ℝ:=AdS5CFT4.Moduli.STU.B (Q K x) (r K R x) i
def P0(K R:ℝ)(x:Charge):ℝ:=P (Q K x) (r K R x)
def Ldot(K R:ℝ)(x z:Charge):ℝ:=
  bDot K R x z 0/B0 K R x 0+bDot K R x z 1/B0 K R x 1+bDot K R x z 2/B0 K R x 2
def pDot(K R:ℝ)(x z:Charge):ℝ:=P0 K R x*Ldot K R x z
def D0(K R:ℝ)(x:Charge):ℝ:=AdS5CFT4.Moduli.STU.D (Q K x) (M K) (r K R x)
def dDot(K R:ℝ)(x z:Charge):ℝ:=pDot K R x z-M K*(2*r K R x*rDot K x z)
def root(K R:ℝ)(x:Charge):ℝ:=rootP (Q K x) (r K R x)
def rootDot(K R:ℝ)(x z:Charge):ℝ:=root K R x*Ldot K R x z/6
def xDot(K R:ℝ)(x z:Charge):ℝ:=2*root K R x*rootDot K R x z
def cDot(K R:ℝ)(x z:Charge):ℝ:=(rDot K x z*root K R x-r K R x*rootDot K R x z)/root K R x^2
def fDot(K R:ℝ)(x z:Charge):ℝ:=dDot K R x z/root K R x^4-
  D0 K R x*4*rootDot K R x z/root K R x^5
def scalarDot(K R:ℝ)(x z:Charge)(i:Fin 3):ℝ:=Ldot K R x z/3-bDot K R x z i/B0 K R x i
def aDot(K R:ℝ)(x z:Charge)(i:Fin 3):ℝ:=
  scale K x*STUGrandZero.B x z i/den x i-JDot K x z i/B0 K R x i+
    J K x i*bDot K R x z i/B0 K R x i^2
theorem r_pos {K R:ℝ}(hK:0<K)(hR:0≤R)(x:Charge):0<r K R x:=by
  unfold r;linarith [h_pos hK x]
theorem B0_pos{K R:ℝ}(hK:0<K)(hR:0≤R)(x:Charge)(i:Fin 3):0<B0 K R x i:=
  Bpos (r_pos hK hR x) (Q_nn K x) i
theorem P0_pos{K R:ℝ}(hK:0<K)(hR:0≤R)(x:Charge):0<P0 K R x:=
  Ppos (r_pos hK hR x) (Q_nn K x)
theorem r_jet(K R:ℝ)(x z:Charge):
    HasDerivAt (fun t=>r K R (path x z t)) (rDot K x z) 0:=(h_jet K x z).add_const R
theorem B0_jet(K R:ℝ)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>B0 K R (path x z t) i) (bDot K R x z i) 0:=by
  unfold B0 AdS5CFT4.Moduli.STU.B bDot
  apply (((r_jet K R x z).pow 2).add (Q_jet K x z i)).congr_deriv
  rw [path0];ring
theorem P0_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>P0 K R (path x z t)) (pDot K R x z) 0:=by
  unfold pDot Ldot P0 P
  apply (((B0_jet K R x z 0).fun_mul (B0_jet K R x z 1)).fun_mul
    (B0_jet K R x z 2)).congr_deriv
  rw [path0]
  field_simp [(B0_pos hK hR x 0).ne',(B0_pos hK hR x 1).ne',(B0_pos hK hR x 2).ne']
  unfold B0
  ring
theorem logP_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>log (P0 K R (path x z t))) (Ldot K R x z) 0:=by
  apply ((P0_jet hK hR x z).log (P0_pos hK hR _).ne').congr_deriv
  rw [path0];unfold pDot;field_simp [(P0_pos hK hR x).ne']
theorem root_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>root K R (path x z t)) (rootDot K R x z) 0:=by
  unfold rootDot root rootP
  apply ((logP_jet hK hR x z).div_const 6).exp.congr_deriv
  rw [path0];unfold P0;ring
theorem D0_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>D0 K R (path x z t)) (dDot K R x z) 0:=by
  unfold D0 AdS5CFT4.Moduli.STU.D dDot
  apply ((P0_jet hK hR x z).sub (((r_jet K R x z).pow 2).const_mul (M K))).congr_deriv
  rw [path0];ring
theorem actual_xEF_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>xEF (Q K (path x z t)) 1 (r K R (path x z t))) (xDot K R x z) 0:=by
  simp only [xEF,one_pow,div_one]
  apply ((root_jet hK hR x z).pow 2).congr_deriv
  rw [path0];unfold xDot;ring
theorem actual_cEF_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>cEF (Q K (path x z t)) (r K R (path x z t))) (cDot K R x z) 0:=by
  have N:root K R (path x z 0)≠0:=(root_pos _ _).ne'
  unfold cEF cDot
  apply ((r_jet K R x z).div (root_jet hK hR x z) N).congr_deriv
  rw [path0]
theorem actual_fEF_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge):
    HasDerivAt (fun t=>fEF (Q K (path x z t)) (M K) 1 (r K R (path x z t))) (fDot K R x z) 0:=by
  have N:root K R (path x z 0)≠0:=(root_pos _ _).ne'
  simp only [fEF,one_pow,one_mul]
  apply ((D0_jet hK hR x z).div ((root_jet hK hR x z).pow 4) (pow_ne_zero _ N)).congr_deriv
  simp only [Pi.pow_apply,path0]
  unfold fDot
  have M0:root K R x≠0:=(root_pos _ _).ne'
  field_simp [M0]
  ring
theorem actual_scalar_jet{K R:ℝ}(hK:0<K)(hR:0≤R)(x z:Charge)(i:Fin 3):
    HasDerivAt (fun t=>lX (Q K (path x z t)) i (r K R (path x z t))) (scalarDot K R x z i) 0:=by
  unfold lX scalarDot
  apply (((logP_jet hK hR x z).div_const 3).sub
    ((B0_jet K R x z i).log (B0_pos hK hR _ i).ne')).congr_deriv
  rw [path0]
theorem original_A{K R:ℝ}(hK:0<K){x:Charge}(hx:∀i,0≤x i)(i:Fin 3):
    A0 (Q K x) (M K) 1 (h K x) i (r K R x)=mu K x i-J K x i/B0 K R x i:=by
  unfold A0 w J
  rw [raw_charge hK hx,div_one,←actual_mu hK hx]
  unfold chem j0
  rw [horizon_M hK,raw_charge hK hx,one_mul]
  unfold B0;ring
theorem eventual_positive {x z:Charge}(hx:∀i,0<x i):
    ∀ᶠt in 𝓝 (0:ℝ),∀i,0<path x z t i:=by
  rw [Filter.eventually_all]
  intro i
  exact (path_jet x z i).continuousAt.tendsto.eventually (Ioi_mem_nhds (show 0<path x z 0 i by simpa using hx i))
theorem actual_A_jet{K R:ℝ}(hK:0<K)(hR:0≤R){x z:Charge}(hx:∀i,0<x i)(i:Fin 3):
    HasDerivAt (fun t=>A0 (Q K (path x z t)) (M K) 1 (h K (path x z t)) i (r K R (path x z t)))
      (aDot K R x z i) 0:=by
  have E:=eventual_positive (z:=z) hx
  have F:HasDerivAt (fun t=>mu K (path x z t) i-J K (path x z t) i/B0 K R (path x z t) i)
      (aDot K R x z i) 0:=by
    unfold aDot
    apply ((mu_jet K x z i).sub ((J_jet K x z i).div (B0_jet K R x z i)
      (B0_pos hK hR _ i).ne')).congr_deriv
    rw [path0]
    field_simp [(B0_pos hK hR x i).ne']
    ring
  exact F.congr_of_eventuallyEq (E.mono (fun t H=>original_A (R:=R) hK (fun k=>(H k).le) i))
theorem horizon_zero_tangents{K:ℝ}(hK:0<K){x z:Charge}(hx:∀i,0<x i):
    fDot K 0 x z=0∧∀i,aDot K 0 x z i=0:=by
  have F:(fun t=>fEF (Q K (path x z t)) (M K) 1 (r K 0 (path x z t)))=(fun _=>0):=by
    funext t
    unfold fEF r
    rw [add_zero,actual_horizon_zero hK,zero_div]
  refine ⟨?_,?_⟩
  · rw [←(actual_fEF_jet hK le_rfl x z).deriv,F,deriv_const]
  · intro i
    have A:(fun t=>A0 (Q K (path x z t)) (M K) 1 (h K (path x z t)) i (r K 0 (path x z t)))=(fun _=>0):=by
      funext t
      unfold r
      rw [add_zero,horizon_gauge]
    rw [←(actual_A_jet hK le_rfl hx i).deriv,A,deriv_const]
#print axioms actual_xEF_jet
#print axioms actual_fEF_jet
#print axioms actual_scalar_jet
#print axioms actual_A_jet
#print axioms horizon_zero_tangents
end Horizon
end AdS5CFT4.Gauge.STUGrandZero
