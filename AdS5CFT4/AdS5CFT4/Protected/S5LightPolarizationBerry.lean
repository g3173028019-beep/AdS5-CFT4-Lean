import AdS5CFT4.Protected.S5FlavorPacketGram
import AdS5CFT4.Localization.GiantOrientationFlux
/-! A projective line of *ordinary* charge-p finite-rank SPO null
polarizations. Its actual measured color Gram and genuine S⁵
harmonic Gram give the same projective kernel. Reuse the previous
mathematical projective curvature and Cartesian flux calculation,
not the giant-brane determinant or its classical action. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.LightBerry
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange RoundFive.GeneralMoment
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous projected_single_nonzero)
open AdS5CFT4.Protected.WickReal.Frame (pairing)
open Complex Real MeasureTheory
open scoped Classical ComplexConjugate

def pol(w:ℂ):Six:=![1,I,w,I*w,0,0]
lemma actual_null(w:ℂ):scalar (pol w) (pol w)=0:=by
 unfold scalar pol
 simp [Fin.sum_univ_succ]
 ring_nf
 simp [Complex.I_sq]

def nullPol(w:ℂ):Null:=⟨pol w,actual_null w⟩

/-- Both chosen complex planes are actually isotropic for the
bilinear six-dimensional metric and orthogonal Hermitian directions. -/
lemma pair_chart(w v:ℂ):pairing (pol w) (pol v)=2*pairing (AdS5CFT4.Localization.GiantOrientation.chart (w,0)) (AdS5CFT4.Localization.GiantOrientation.chart (v,0)):=by
 simp [pairing,pol,AdS5CFT4.Localization.GiantOrientation.chart,Fin.sum_univ_succ,map_mul,Complex.conj_I]
 ring_nf
 simp [Complex.I_sq];ring

def state(N p:ℕ)(w:ℂ):=weightedLift (pol w) (projectedSingle N p)

theorem light_Gram {N p:ℕ}(hN:p≤N)(hp:2≤p)(w v:ℂ):
 Gaussian.inner (state N p w) (state N p v)=
 pairing (pol w) (pol v)^p*Gaussian.inner (projectedSingle N p) (projectedSingle N p):=
 exact_monic_null_Gram hN hp (nullPol w) (nullPol v)

/-- The same polarization overlap in the actual measured S⁵ layer.
The degree-dependent angular normalization cancels in a ray overlap. -/
theorem sphere_Gram(p:ℕ)(w v:ℂ):
 (∫s:S,conj (eval (real6 s) (lin (pol w)^p))*eval (real6 s) (lin (pol v)^p) ∂angular)=
 (harmonicScale p:ℂ)*(p.factorial:ℂ)*pairing (pol w) (pol v)^p:=by
 have H:∀z:ℂ,(lin (pol z)^p).IsHomogeneous p:=fun z=>by simpa using (lin_hom (pol z)).pow p
 rw [measured_harmonic p _ _ (H w) (H v) (linpow_lap _ _ (actual_null w)),angular_pure_pair]
 ring

def overlap(N p:ℕ)(w v:ℂ)(t:ℝ):ℂ:=
 Gaussian.inner (state N p w) (state N p (w+t*v))/
  Gaussian.inner (state N p w) (state N p w)

/-- This genuine measured light color-state kernel is the chart
kernel of weight p, regardless of N, as long as the primitive exists.
The reused AdS5CFT4.Localization.GiantOrientation.overlap function is only a convenient
previously proved representative of the identical scalar kernel. -/
theorem actual_overlap {N p:ℕ}(hN:p≤N)(hp:2≤p)(w v:ℂ)(t:ℝ):
 overlap N p w v t=AdS5CFT4.Localization.GiantOrientation.overlap p (w,0) (v,0) t:=by
 have C:Gaussian.inner (projectedSingle N p) (projectedSingle N p)≠0:=by
    intro E
    have H:=actual_monic_norm_pos hN hp
    rw [E] at H;simp at H
 have A:(AdS5CFT4.Localization.GiantOrientation.norm2 (w,0):ℂ)≠0:=by exact_mod_cast (AdS5CFT4.Localization.GiantOrientation.positive (w,0)).ne'
 have B:pairing (AdS5CFT4.Localization.GiantOrientation.chart (w,0)) (AdS5CFT4.Localization.GiantOrientation.chart (w+t*v,0))=
   (AdS5CFT4.Localization.GiantOrientation.norm2 (w,0):ℂ)+(t:ℂ)*AdS5CFT4.Localization.GiantOrientation.H (w,0) (v,0):=by
   simpa [AdS5CFT4.Localization.GiantOrientation.shift] using AdS5CFT4.Localization.GiantOrientation.chart_shift (w,0) (v,0) t
 unfold overlap
 rw [light_Gram hN hp,light_Gram hN hp,pair_chart,pair_chart,B,AdS5CFT4.Localization.GiantOrientation.chart_self,AdS5CFT4.Localization.GiantOrientation.overlap_value,mul_pow,mul_pow,div_pow]
 field_simp [C,A,pow_ne_zero p (by norm_num:(2:ℂ)≠0)]

def measuredBerry(N p:ℕ)(w v:ℂ):ℝ:=(deriv (overlap N p w v) 0).im
theorem actual_connection {N p:ℕ}(hN:p≤N)(hp:2≤p)(w v:ℂ):
 measuredBerry N p w v=AdS5CFT4.Localization.GiantOrientation.berry p (w,0) (v,0):=by
 unfold measuredBerry
 rw [show overlap N p w v=AdS5CFT4.Localization.GiantOrientation.overlap p (w,0) (v,0) from funext (actual_overlap hN hp w v),AdS5CFT4.Localization.GiantOrientation.measured_connection]

def curvature(N p:ℕ)(w u v:ℂ):ℝ:=
 deriv (fun t:ℝ=>measuredBerry N p (w+t*u) v) 0-
 deriv (fun t:ℝ=>measuredBerry N p (w+t*v) u) 0

theorem actual_curvature {N p:ℕ}(hN:p≤N)(hp:2≤p)(w u v:ℂ):
 curvature N p w u v=AdS5CFT4.Localization.GiantOrientation.curvature p (w,0) (u,0) (v,0):=by
 unfold curvature AdS5CFT4.Localization.GiantOrientation.curvature
 simp_rw [actual_connection hN hp,AdS5CFT4.Localization.GiantOrientation.shift,mul_zero,add_zero]

theorem actual_FS_density {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ):
 curvature N p w 1 I=2*(p:ℝ)/(1+normSq w)^2:=by
 rw [actual_curvature hN hp]
 exact AdS5CFT4.Localization.GiantOrientation.CP1_point p w

theorem true_projective_flux {N p:ℕ}(hN:p≤N)(hp:2≤p):
 (∫w:ℂ,curvature N p w 1 I)=2*π*p:=by
 rw [←AdS5CFT4.Localization.GiantOrientation.projective_flux p]
 apply integral_congr_ae
 filter_upwards with w
 exact actual_curvature hN hp w 1 I

/-- With the standard projective smooth extension and orientation
the actual integrated curvature has Chern level p, not N. -/
theorem actual_level {N p:ℕ}(hN:p≤N)(hp:2≤p):
 (∫w:ℂ,curvature N p w 1 I)/(2*π)=p:=by
 rw [true_projective_flux hN hp];field_simp [Real.pi_ne_zero]

#print axioms light_Gram
#print axioms sphere_Gram
#print axioms actual_connection
#print axioms actual_curvature
#print axioms actual_level
end AdS5CFT4.Protected.S5Packet.LightBerry
