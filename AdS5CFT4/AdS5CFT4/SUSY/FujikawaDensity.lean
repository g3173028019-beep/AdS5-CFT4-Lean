import AdS5CFT4.SUSY.FujikawaSpinHeat
import AdS5CFT4.Moduli.D3DoubleSchwinger
/-! Two actual magnetic plane heat kernels already independently
constructed by Moduli (magnetic heat PDE, delta initial data and
semigroup). The signed flux convention is F01=B,F23=C; each
diagonal is invariant under reversing that plane's flux and
includes the true free Gaussian when the flux is zero.
Multiply by the new actual 4d chirality spin trace, obtaining
the exact regulated diagonal density for every t>0, not only
a small-t formal heat expansion. Fujikawa's chiral measure
Jacobian is the external physical rule.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Fujikawa
open AdS5CFT4.Moduli.Schwinger Real Filter Set
open scoped Topology
def density(B C s:ℝ):ℝ:=planeTrace B s*planeTrace C s*chTrace B C s
lemma sinh_shc(z:ℝ):sinh z=z*shc z:=by
 by_cases h:z=0
 · simp [h]
 · rw [shc_value h]
   field_simp
theorem exact_regulator(B C s:ℝ)(hs:0<s):
 density B C s=B*C/(4*π^2):=by
 have h1:shc (B*s)≠0:=(lt_of_lt_of_le zero_lt_one (shc_bounds _).1).ne'
 have h2:shc (C*s)≠0:=(lt_of_lt_of_le zero_lt_one (shc_bounds _).1).ne'
 rw [density,plane_trace hs,plane_trace hs,actual_chiral_trace,sinh_shc (B*s),sinh_shc (C*s)]
 generalize E:shc (B*s)=u at *
 generalize F:shc (C*s)=v at *
 field_simp [h1,h2,Real.pi_ne_zero,hs.ne']
 <;>ring
theorem exact_UV(B C:ℝ):
 Tendsto (density B C) (𝓝[>] (0:ℝ)) (𝓝 (B*C/(4*π^2))):=by
 apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
 exact (exact_regulator B C t ht).symm
/-- The actual oriented topological density on the selected
background: ε^{ijkl}F_ijF_kl with standard orientation 0123.
The Levi-Civita sign is the product of the six pair-order
signs for distinct indices (actual permutation inversion
parity, zero when a coordinate repeats).
-/
def orderSign(i j:Fin 4):ℝ:=if i=j then 0 else if i<j then 1 else -1
def epsilon(i j k l:Fin 4):ℝ:=
 orderSign i j*orderSign i k*orderSign i l*orderSign j k*orderSign j l*orderSign k l
def topological(B C:ℝ):ℝ:=
 ∑i:Fin 4,∑j:Fin 4,∑k:Fin 4,∑l:Fin 4,epsilon i j k l*flux B C i j*flux B C k l
/-- Use explicit nonzero selected slots; the remaining
terms vanish because the actual field matrix is zero there. -/
theorem topological_read(B C:ℝ):topological B C=8*B*C:=by
 unfold topological
 simp [Fin.sum_univ_four,flux]
 norm_num [epsilon,orderSign]
 ring
theorem Weyl_density(B C s:ℝ)(hs:0<s):
 density B C s=topological B C/(32*π^2):=by
 rw [exact_regulator B C s hs,topological_read]
 ring
theorem axial_Dirac_density(B C s:ℝ)(hs:0<s):
 2*density B C s=topological B C/(16*π^2):=by
 rw [Weyl_density B C s hs]
 ring
#print axioms exact_regulator
#print axioms exact_UV
#print axioms topological_read
#print axioms Weyl_density
end AdS5CFT4.SUSY.Fujikawa
