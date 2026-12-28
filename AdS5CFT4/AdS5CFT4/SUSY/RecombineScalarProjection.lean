import AdS5CFT4.SUSY.RecombineScalarAtomic
import AdS5CFT4.SUSY.RChannelStressProjection

/-! The physical scalar threshold wave's singlet and [2,0,2]
(84) OPE leading coefficients as genuine R-harmonic
projections. Dolan--Osborn's source harmonics are −1/2 times
our existing shifted-polynomial determinants, so both
coefficients are converted with the same factor −2.
Source: hep-th/0601148v2, (1.2), (1.3), (2.8), (2.9),
(4.36)--(4.38). The calculated 1/10 is a threshold
projection; identifying it with the short-multiplet summand
uses the supplied scalar branching/normalization. -/
noncomputable section
namespace AdS5CFT4.SUSY.Long2222
open RChannel Filter
open scoped Topology

def scalarProj(z w:ℝ)(n m:ℕ):ℝ:=
 -2*(projection n m (fullBody 0 z w (atomic 2 0 z w).re)-
  projection n m (fullBody 0 z w 0))

theorem threshold_singlet(z w:ℝ):
 scalarProj z w 0 0= -2*wardCoeff z w (0,0)*(atomic 2 0 z w).re:=by
 unfold scalarProj
 rw [full_projected _ _ _ _ _ _ (by decide),full_projected _ _ _ _ _ _ (by decide)]
 simp [stressLabels];ring

theorem threshold_R84(z w:ℝ):
 scalarProj z w 2 0= (z*w)*(2*z*w-3*z-3*w+6)/60*(atomic 2 0 z w).re:=by
 unfold scalarProj
 rw [full_projected _ _ _ _ _ _ (by decide),full_projected _ _ _ _ _ _ (by decide)]
 simp [stressLabels,wardCoeff]
 ring

theorem threshold_singlet_radial{x y:ℝ}(hx:x≠0)(hy:y≠0)(hxy:x≠y):
 Tendsto (fun t:ℝ=>scalarProj (t*x) (t*y) 0 0/t^2) (𝓝[>] 0) (𝓝 (x*y)):=by
 have H:=scalar_threshold_real_radial hx hy hxy
 have P:ContinuousAt (fun t:ℝ=> -2*wardCoeff (t*x) (t*y) (0,0)) 0:=by
  simp only [wardCoeff];fun_prop
 have F:Tendsto (fun t:ℝ=> -2*wardCoeff (t*x) (t*y) (0,0)) (𝓝[>] 0)
  (𝓝 (-2*wardCoeff (0*x) (0*y) (0,0))):=P.tendsto.mono_left nhdsWithin_le_nhds
 have E:=F.mul H
 have G:(-2*wardCoeff (0*x) (0*y) (0,0))*(x*y)=x*y:=by norm_num [wardCoeff]
 rw [G] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 rw [threshold_singlet]
 ring

theorem threshold_R84_radial{x y:ℝ}(hx:x≠0)(hy:y≠0)(hxy:x≠y):
 Tendsto (fun t:ℝ=>scalarProj (t*x) (t*y) 2 0/t^4) (𝓝[>] 0)
  (𝓝 ((x*y)^2/10)):=by
 have H:=scalar_threshold_real_radial hx hy hxy
 have P:ContinuousAt (fun t:ℝ=> x*y*(2*(t*x)*(t*y)-3*(t*x)-3*(t*y)+6)/60) 0:=by
  fun_prop
 have E:=(P.tendsto.mono_left nhdsWithin_le_nhds).mul H
 have G:(x*y*(2*(0*x)*(0*y)-3*(0*x)-3*(0*y)+6)/60)*(x*y)=(x*y)^2/10:=by ring
 rw [G] at E
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have htr:0<t:=ht
 rw [threshold_R84]
 field_simp [htr.ne'] <;>ring

/-- Unit scalar primary convention: the two lowest radial
coefficients normalize the parent dimension-two singlet
and the prospective dimension-four [2,0,2] scalar. -/
theorem threshold_ratio{x y:ℝ}(hx:x≠0)(hy:y≠0)(hxy:x≠y):
 Tendsto (fun t:ℝ=>(scalarProj (t*x) (t*y) 2 0/t^4)/
  ((x*y)*(scalarProj (t*x) (t*y) 0 0/t^2))) (𝓝[>] 0) (𝓝 (1/10)):=by
 have H:=threshold_R84_radial hx hy hxy
 have K:=(threshold_singlet_radial hx hy hxy).const_mul (x*y)
 have hn:(x*y)*(x*y)≠0:=mul_ne_zero (mul_ne_zero hx hy) (mul_ne_zero hx hy)
 have E:=H.div K hn
 convert E using 1
 field_simp [hx,hy] <;>ring

/-- Independently read the two low Legendre recurrences
that enter the adjacent semishort combination. These are
normalizations of the true terminating polynomials. -/
theorem low_legendre_steps:
 3*(1-2*Polynomial.X)*leg 1=2*leg 2+leg 0 ∧
 5*(1-2*Polynomial.X)*leg 2=3*leg 3+2*leg 1:=by
 rw [leg_zero_poly,leg_one_poly,leg_two_poly,leg_three_poly]
 constructor <;>ring

theorem scalar_recombination_coefficient:
 (1/3:ℝ)*(3/10)=1/10:=by norm_num

#print axioms threshold_singlet
#print axioms threshold_R84
#print axioms threshold_singlet_radial
#print axioms threshold_R84_radial
#print axioms threshold_ratio
#print axioms low_legendre_steps
end AdS5CFT4.SUSY.Long2222
