import AdS5CFT4.Protected.QuarticOffDiagonalContraction
import AdS5CFT4.Protected.SingleParticleJointKernel

/-! A finite-N physical test which distinguishes the charge-four
short from the universal charge-two short. Long SPO4 and T₂² are
exactly measured orthogonal, yet they have a nonzero cubic matrix
element with the short SPO4 (for N≥4). All three original external
norms included, the coefficient is 48/sqrt[8(N²−1)(N²+1)]. The
finite-rank double-particle external state makes this a different
observable from the all-single-particle planar LMRS 444 vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Real
open AdS5CFT4.Protected.TraceSplit (centerDeriv lap tr)
open AdS5CFT4.Protected.SingleParticle
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma raw_trace_inv(N q:ℕ)(hq:0<q):invariantU (tr N q):=(gram_is_invariant _ (raw_trace_mem N q hq)).2
lemma invariant_center_quad(hN:0<N):invariantU (tTrace N 2):=by
 intro U hu hv A
 rw [t2 hN]
 simp only [map_sub,map_mul,map_pow,eval_C,raw_trace_inv N 2 (by decide) U hu hv A,raw_trace_inv N 1 (by decide) U hu hv A]
lemma invariant_double_quad(hN:0<N):invariantU (double2 N):=by
 intro U hu hv A
 unfold double2
 simp only [map_mul,invariant_center_quad hN U hu hv A]
lemma double2_ground(N:ℕ):centerDeriv (double2 N)=0:=by
 have E:double2 N=Traceless.project N (tr N 2*tr N 2):=by unfold double2 tTrace;rw [map_mul]
 rw [E]
 exact center_project_ground _
lemma double2_hom(N:ℕ):(double2 N).IsHomogeneous 4:=(homogeneous_tTrace N 2).mul (homogeneous_tTrace N 2)
lemma spo4_lap_zero(hN:4≤N):lap (spo4 N)=0:=by
 rw [exact_existing_particle hN]
 exact projected_lap_ground hN (by decide)

def actualTripleUnitOffdiag(N:ℕ):ℂ:=unitSPO4ShortMatrix (spo4 N) (double2 N)/((spo4ShortNorm N:ℂ)*(doubleShortNorm N:ℂ))

lemma actual_spo4_norm_complex(hN:4≤N):Gaussian.inner (spo4 N) (spo4 N)=(spo4ShortNorm N:ℂ)^2:=by
 have A:0<(Gaussian.inner (spo4 N) (spo4 N)).re:=Gaussian.self_pos _ (nonzero_four hN)
 have E:Gaussian.inner (spo4 N) (spo4 N)=((Gaussian.inner (spo4 N) (spo4 N)).re:ℂ):=by
  rw [actual_spo_norm (by omega : 0<N)]
  rw [show 4*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)/((N:ℂ)^2+1)=
    ((4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
 rw [spo4ShortNorm,←Complex.ofReal_pow,sq_sqrt A.le]
 exact E

lemma spo4ShortNorm_pos(hN:4≤N):0<spo4ShortNorm N:=sqrt_pos.2 (Gaussian.self_pos _ (nonzero_four hN))

lemma unit_short_offdiag(hN:4≤N):unitSPO4ShortMatrix (spo4 N) (double2 N)=48*(spo4ShortNorm N:ℂ):=by
 rw [physical_SPO4_residual hN (spo4 N) (double2 N) (ground_spo4 (by omega)) (double2_ground N) (homogeneous_spo4 N)
   (double2_hom N) (invariant_double_quad (by omega)) (by decide) (spo4_lap_zero hN),orthogonal_double (by omega),mul_zero,zero_add,
   actual_alternating_offdiag (by omega),actual_spo4_norm_complex hN,←spo4ShortNorm_actual hN]
 have E:(spo4ShortNorm N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (spo4ShortNorm_pos hN).ne'
 field_simp [E] <;>ring

theorem actual_fully_normalized_offdiag(hN:4≤N):actualTripleUnitOffdiag N=
 48/(sqrt (8*((N:ℝ)^2-1)*((N:ℝ)^2+1)):ℂ):=by
 unfold actualTripleUnitOffdiag
 rw [unit_short_offdiag hN,←doubleShortNorm_actual (by omega : 2≤N)]
 have E:(spo4ShortNorm N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (spo4ShortNorm_pos hN).ne'
 rw [mul_comm 48 (spo4ShortNorm N:ℂ),mul_div_mul_left _ _ E]

theorem actual_offdiag_not_zero(hN:4≤N):actualTripleUnitOffdiag N≠0:=by
 rw [actual_fully_normalized_offdiag hN]
 have H:(4:ℝ)≤N:=by exact_mod_cast hN
 have h:0<8*((N:ℝ)^2-1)*((N:ℝ)^2+1):=mul_pos (mul_pos (by norm_num) (by nlinarith)) (by positivity)
 exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (sqrt_pos.2 h).ne')

#print axioms unit_short_offdiag
#print axioms actual_fully_normalized_offdiag
#print axioms actual_offdiag_not_zero
end AdS5CFT4.Protected.OneBridge
