import AdS5CFT4.SUSY.D7KSEProbeGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! The same actual static D7 in the single-center D3 throat.
At separation m=0 it carries AdS5×S³ of equal radius.
At fixed m>0 its four internal Cartesian coordinates have
smooth positive conformal factor, including their origin;
the polar shrinking S³ is a regular cap, not a boundary
of a singular probe. Probe flavour extension only.
-/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.WarpD3
open Matrix BigOperators Real Filter Set
open scoped Topology ContDiff
open AdS5CFT4.Moduli AdS5CFT4.Moduli.Warp
def throatA(L r:ℝ):ℝ:=log (L^4/r^4)/4
lemma throat_coeff{L r:ℝ}(hL:0<L)(hr:0<r):
 exp (-2*throatA L r)=r^2/L^2∧exp (2*throatA L r)=L^2/r^2:=by
 unfold throatA
 rw [Real.log_div (pow_ne_zero 4 hL.ne') (pow_ne_zero 4 hr.ne'),Real.log_pow,Real.log_pow]
 simp only [Nat.cast_ofNat]
 constructor
 · rw [show -2*((4*log L-4*log r)/4)=2*log r-2*log L by ring,Real.exp_sub,
     show 2*log r=log r+log r by ring,Real.exp_add,Real.exp_log hr,
     show 2*log L=log L+log L by ring,Real.exp_add,Real.exp_log hL]
   ring
 · rw [show 2*((4*log L-4*log r)/4)=2*log L-2*log r by ring,Real.exp_sub,
     show 2*log L=log L+log L by ring,Real.exp_add,Real.exp_log hL,
     show 2*log r=log r+log r by ring,Real.exp_add,Real.exp_log hr]
   ring
def radialSq(m:ℝ)(u:Fin 4→ℝ):ℝ:=m^2+∑i,(u i)^2
def capCoeff(L m:ℝ)(u:Fin 4→ℝ):ℝ:=L^2/radialSq m u
lemma radial_pos{m:ℝ}(hm:0<m)(u:Fin 4→ℝ):0<radialSq m u:=by
 unfold radialSq
 have H:0≤∑i:Fin 4,(u i)^2:=Finset.sum_nonneg fun i _=>sq_nonneg _
 positivity
theorem cap_smooth{L m:ℝ}(hm:0<m):ContDiff ℝ ∞ (capCoeff L m):=by
 have C:ContDiff ℝ ∞ (radialSq m):=by unfold radialSq;fun_prop
 exact contDiff_const.div C (fun u=>(radial_pos hm u).ne')
theorem cap_positive{L m:ℝ}(hL:0<L)(hm:0<m)(u:Fin 4→ℝ):0<capCoeff L m u:=by
 unfold capCoeff
 exact div_pos (sq_pos_of_pos hL) (radial_pos hm u)
theorem at_actual_cap(L m:ℝ)(hL:0<L)(hm:0<m)(u:Fin 4→ℝ):
 exp (2*throatA L (sqrt (radialSq m u)))=capCoeff L m u:=by
 rw [(throat_coeff hL (Real.sqrt_pos.mpr (radial_pos hm u))).2,Real.sq_sqrt (radial_pos hm u).le]
 rfl
def polarU(ρ:ℝ)(n:Fin 4→ℝ):Fin 4→ℝ:=fun i=>ρ*n i
def polarJet(ρ dρ:ℝ)(n w:Fin 4→ℝ):Fin 4→ℝ:=fun i=>dρ*n i+ρ*w i
theorem true_polar_radius(m ρ:ℝ)(n:Fin 4→ℝ)(hn:∑i,(n i)^2=1):
 radialSq m (polarU ρ n)=m^2+ρ^2:=by
 unfold radialSq
 simp only [polarU,mul_pow,←Finset.mul_sum,hn,mul_one]
theorem true_polar_gram(ρ dρ:ℝ)(n w:Fin 4→ℝ)(hn:∑i,(n i)^2=1)
 (hw:∑i,n i*w i=0):
 ∑i,(polarJet ρ dρ n w i)^2=dρ^2+ρ^2*∑i,(w i)^2:=by
 have E:∀i:Fin 4,(polarJet ρ dρ n w i)^2=
   dρ^2*n i^2+(2*dρ*ρ)*(n i*w i)+ρ^2*w i^2:=by intro i;unfold polarJet;ring
 simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum,hn,hw,mul_one,mul_zero,add_zero]
/-- Literal evaluation of the true pulled metric on a tangent:
the source spacetime metric is Lorentzian and the internal
polar derivative is the Euclidean normal-space decomposition. -/
def quadratic(A:ℝ)(v:D7Ix→ℝ):ℝ:=∑i:D7Ix,∑j:D7Ix,d7Metric A i j*v i*v j
theorem metric_eval(A:ℝ)(a b:Fin 4→ℝ):
 quadratic A (Sum.elim a b)=exp (-2*A)*(∑i,Warp.η i*(a i)^2)+exp (2*A)*(∑i,(b i)^2):=by
 unfold quadratic
 rw [actual_d7metric]
 simp [Matrix.diagonal_apply,ite_mul,zero_mul,Fintype.sum_sum_type]
 rw [Finset.mul_sum,Finset.mul_sum]
 congr 1 <;> (apply Finset.sum_congr rfl;intro i _;ring)
theorem actual_massless(L ρ dρ:ℝ)(hL:0<L)(hr:0<ρ)(a n w:Fin 4→ℝ)
 (hn:∑i,(n i)^2=1)(hw:∑i,n i*w i=0):
 quadratic (throatA L ρ) (Sum.elim a (polarJet ρ dρ n w))=
  ρ^2/L^2*(∑i,Warp.η i*(a i)^2)+L^2/ρ^2*dρ^2+L^2*∑i,(w i)^2:=by
 rw [metric_eval,(throat_coeff hL hr).1,(throat_coeff hL hr).2,true_polar_gram _ _ _ _ hn hw]
 field_simp [hL.ne',hr.ne'] <;>ring
def capRadius(L m ρ:ℝ):ℝ:=L*ρ/sqrt (m^2+ρ^2)
def capRadialScale(L m ρ:ℝ):ℝ:=L/sqrt (m^2+ρ^2)
theorem radius_at_cap(L m:ℝ):capRadius L m 0=0:=by simp [capRadius]
theorem radial_at_cap{L m:ℝ}(hm:0<m):
 Tendsto (capRadialScale L m) (𝓝 0) (𝓝 (L/m)):=by
 have C:ContinuousAt (capRadialScale L m) 0:=by unfold capRadialScale;fun_prop (disch:=positivity)
 simpa [capRadialScale,Real.sqrt_sq hm.le] using C.tendsto
theorem cap_ratio(L m ρ:ℝ)(hr:ρ≠0):
 capRadius L m ρ/ρ=capRadialScale L m ρ:=by
 have hs:0<ρ^2:=sq_pos_of_ne_zero hr
 have H:sqrt (m^2+ρ^2)≠0:=by positivity
 unfold capRadius capRadialScale
 field_simp [hr,H]
theorem actual_cap_no_cone{L m:ℝ}(hm:0<m):
 Tendsto (fun ρ=>capRadius L m ρ/ρ) (𝓝[>] 0) (𝓝 (L/m)):=by
 apply ((radial_at_cap (L:=L) hm).mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ρ hρ
 exact (cap_ratio L m ρ hρ.ne').symm
#print axioms throat_coeff
#print axioms cap_smooth
#print axioms actual_massless
#print axioms actual_cap_no_cone
end AdS5CFT4.SUSY.IIBSpin.WarpD3
