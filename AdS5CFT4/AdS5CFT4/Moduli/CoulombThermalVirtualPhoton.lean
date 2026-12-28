import AdS5CFT4.Moduli.D3ThermalGas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.ThermalVirtualPhoton
open Real MeasureTheory Set Finset Filter
open scoped BigOperators Topology
abbrev V:=Fin 3→ℝ
def sq(v:V):ℝ:=∑i,v i^2
def dot(a b:V):ℝ:=∑i,a i*b i
def quartic(E B:V):ℝ:=(sq B-sq E)^2+4*(dot B E)^2
def lag(c t:ℝ)(E B:V):ℝ:=(sq E-sq B)/2+t*c*quartic E B
def canonicalH(c t:ℝ)(D E B:V):ℝ:=dot D E-lag c t E B
lemma dot_jet(D:V){E:ℝ→V}{x:ℝ}{U:V}(J:∀i,HasDerivAt (fun t=>E t i) (U i) x):
 HasDerivAt (fun t=>dot D (E t)) (dot D U) x:=by
 unfold dot
 exact HasDerivAt.fun_sum (fun i _=>(J i).const_mul (D i))
lemma sq_jet {E:ℝ→V}{x:ℝ}{U:V}(J:∀i,HasDerivAt (fun t=>E t i) (U i) x):
 HasDerivAt (fun t=>sq (E t)) (2*dot (E x) U) x:=by
 have H:HasDerivAt (fun t=>∑i:Fin 3,E t i^2) (∑i:Fin 3,2*E x i*U i) x:=by
  apply HasDerivAt.fun_sum
  intro i _
  apply ((J i).pow 2).congr_deriv
  simp
 apply H.congr_deriv
 unfold dot
 rw [mul_sum]
 apply sum_congr rfl
 intro i _;ring
/-- Actual Legendre expression at fixed D. At zero quartic coupling E=D;
any differentiable constitutive branch has the same first-order Hamiltonian. -/
theorem actual_canonical_first(c:ℝ)(D B:V){E:ℝ→V}{U:V}(E0:E 0=D)
 (J:∀i,HasDerivAt (fun t=>E t i) (U i) 0):
 HasDerivAt (fun t=>canonicalH c t D (E t) B) (-c*quartic D B) 0:=by
 have A:=sq_jet J
 have P:=dot_jet B J
 have Q:=(((A.const_sub (sq B)).pow 2).add ((P.pow 2).const_mul 4))
 have W:=((hasDerivAt_id (0:ℝ)).const_mul c).mul Q
 unfold canonicalH lag
 convert ((dot_jet D J).sub (((A.sub_const (sq B)).div_const 2).add W)) using 1
 · funext t; simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq]; unfold quartic; ring
 · unfold quartic; simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,id_eq]; rw [E0]; ring
-- Literal expansion of Q into the original E and B modes, rather than
-- assigning the thermal expectation of the Lorentz invariant itself.
theorem actual_quartic_expansion(E B:V):quartic E B=
 ∑i:Fin 3,∑j:Fin 3,(B i^2*B j^2+E i^2*E j^2-2*B i^2*E j^2+4*(B i*E i)*(B j*E j)):=by
 unfold quartic sq dot
 norm_num [Fin.sum_univ_succ] <;>ring
-- Angular unit polarization projector for z: P_zz=1−cos²θ.
-- Rotational invariance gives this common Cartesian variance; the mixed
-- electric/magnetic free covariance is odd under momentum reversal.
lemma angular_projector(θ:ℝ):sin θ*(1-cos θ^2)=sin θ^3:=by
 rw [show 1-cos θ^2=sin θ^2 by linarith [Real.sin_sq_add_cos_sq θ]];ring
lemma polarJet(θ:ℝ):HasDerivAt (fun x:ℝ=> -cos x+cos x^3/3) (sin θ^3) θ:=by
 have C:=Real.hasDerivAt_cos θ
 apply (C.neg.add ((C.pow 3).div_const 3)).congr_deriv
 linear_combination (-sin θ)*(Real.sin_sq_add_cos_sq θ)
lemma actual_polar:(∫ θ in (0:ℝ)..π,sin θ^3)=4/3:=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>polarJet θ) ((Real.continuous_sin.pow 3).intervalIntegrable ..)]
 norm_num [Real.cos_pi]

def variance(β:ℝ):ℝ:=(2*π)/(2*π)^3*(∫θ in (0:ℝ)..π,sin θ^3)*(∫p in Ioi (0:ℝ),AdS5CFT4.Moduli.Black.Gas.bose β p)
theorem actual_variance {β:ℝ}(bp:0<β):variance β=π^2/(45*β^4):=by
 unfold variance
 rw [actual_polar,AdS5CFT4.Moduli.Black.Gas.bose_integral bp]
 field_simp [bp.ne',pi_ne_zero] <;>ring
-- Gaussian vacuum-normal-ordered Wick functional at coincident point:
-- covariance S=variance, not an assigned fourth moment. Both physical
-- electric and magnetic sectors have three components.
abbrev Slot:=Fin 2×Fin 3
def cov(s:ℝ)(a b:Slot):ℝ:=if a=b then s else 0
def wick(s:ℝ)(a b c d:Slot):ℝ:=cov s a b*cov s c d+cov s a c*cov s b d+cov s a d*cov s b c
def wickQ(s:ℝ):ℝ:=∑i:Fin 3,∑j:Fin 3,
 (wick s (1,i) (1,i) (1,j) (1,j)+wick s (0,i) (0,i) (0,j) (0,j)-2*wick s (1,i) (1,i) (0,j) (0,j)+4*wick s (1,i) (0,i) (1,j) (0,j))
theorem actual_wick_quartic(s:ℝ):wickQ s=24*s^2:=by
 norm_num [wickQ,wick,cov,Fin.sum_univ_succ] <;>ring
-- e is canonical unit root electric charge, historical W loop gives c.
def Wcoeff(e M:ℝ):ℝ:=e^4/(16*π^2*M^4)
def photonFreeCorrection(e M T:ℝ):ℝ:= -Wcoeff e M*wickQ (variance T⁻¹)
theorem actual_virtual_power_tail {M T:ℝ}(mp:0<M)(tp:0<T)(e:ℝ):
 photonFreeCorrection e M T= -(e^4*π^2*T^8)/(1350*M^4):=by
 unfold photonFreeCorrection Wcoeff
 rw [actual_wick_quartic,actual_variance (inv_pos.mpr tp)]
 field_simp [mp.ne',tp.ne',pi_ne_zero] <;>ring

theorem actual_thermal_attraction {M T e:ℝ}(mp:0<M)(tp:0<T)(ep:e≠0):
 HasDerivAt (fun m=>photonFreeCorrection e m T) (4*e^4*π^2*T^8/(1350*M^5)) M:=by
 have H:=((((hasDerivAt_const M (-(e^4*π^2*T^8))).div ((hasDerivAt_pow 4 M).const_mul 1350) (by positivity:1350*M^4≠0))))
 have Eq:(fun m=>photonFreeCorrection e m T)=ᶠ[𝓝 M] (fun m=> -(e^4*π^2*T^8)/(1350*m^4)):=by
  filter_upwards [lt_mem_nhds mp] with m hm
  exact actual_virtual_power_tail hm tp e
 apply (H.congr_of_eventuallyEq Eq).congr_deriv
 field_simp [mp.ne'] <;>ring
#print axioms actual_canonical_first
#print axioms actual_quartic_expansion
#print axioms actual_variance
#print axioms actual_wick_quartic
#print axioms actual_virtual_power_tail
#print axioms actual_thermal_attraction
end AdS5CFT4.Moduli.ThermalVirtualPhoton
