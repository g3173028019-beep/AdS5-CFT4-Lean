import AdS5CFT4.Protected.QuarticAlternatingCentered

/-! The first fully two-line nonextremal cubic of three identical
finite-rank single-particle protected states (4,4,4). Unlike the
one-bridge theorem, neither incoming multi-trace correction may
be dropped. This uses the actual centered short Hessian and all
three true measured norms. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Real
open AdS5CFT4.Protected.GiantHHL.Color (alternating)
open AdS5CFT4.Protected.SingleParticle
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sub_right inner_add_right)
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma actual_alt_trace4_pair(hN:0<N):
 Gaussian.inner (spo4 N) (alternating (tTrace N 4))=
 (-24/(N:ℂ))*Gaussian.inner (spo4 N) (spo4 N):=by
 calc
  _=Gaussian.inner (Traceless.project N (spo4 N)) (alternating (tTrace N 4)):=by rw [fixed_spo4 hN]
  _=Gaussian.inner (spo4 N) (Traceless.project N (alternating (tTrace N 4))):=centered_self_adjoint N _ _
  _=_:=by rw [true_projected_alt_four hN,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,inner_scalarR,orthogonal_double hN,
    mul_zero,zero_sub,spo4_pair_trace hN];ring

theorem actual_diag_alt_spo4(hN:0<N):
 Gaussian.inner (spo4 N) (alternating (spo4 N))=
 (-24/(N:ℂ)-8*spoCoefficient N)*Gaussian.inner (spo4 N) (spo4 N):=by
 have E:alternating (spo4 N)=alternating (tTrace N 4)-C (spoCoefficient N)*alternating (double2 N):=by
  rw [spo4,alternating_sub,alternating_C]
 rw [E,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,inner_scalarR,actual_alt_trace4_pair hN,actual_alternating_offdiag hN]
 ring

lemma spo4_invariant(hN:4≤N):invariantU (spo4 N):=by
 rw [exact_existing_particle hN]
 exact (gram_is_invariant _ (projected_mem N 4)).2

def actualTripleUnit444(N:ℕ):ℂ:=unitSPO4ShortMatrix (spo4 N) (spo4 N)/(spo4ShortNorm N:ℂ)^2

theorem measured_444(hN:4≤N):actualTripleUnit444 N=
 (16*(N:ℂ)-144/(N:ℂ)-96*spoCoefficient N)/(spo4ShortNorm N:ℂ):=by
 rw [actualTripleUnit444,physical_SPO4_residual hN (spo4 N) (spo4 N) (ground_spo4 (by omega)) (ground_spo4 (by omega))
   (homogeneous_spo4 N) (homogeneous_spo4 N) (spo4_invariant hN) (by decide) (spo4_lap_zero hN),
   actual_diag_alt_spo4 (by omega),actual_spo4_norm_complex hN,←spo4ShortNorm_actual hN]
 have E:(spo4ShortNorm N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (spo4ShortNorm_pos hN).ne'
 field_simp [E,show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega)]
 ring

theorem exact_444(hN:4≤N):actualTripleUnit444 N=
 16*((N:ℂ)^4-20*(N:ℂ)^2+9)/((N:ℂ)*((N:ℂ)^2+1)*(spo4ShortNorm N:ℂ)):=by
 rw [measured_444 hN,spoCoefficient]
 have E:(spo4ShortNorm N:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (spo4ShortNorm_pos hN).ne'
 have P:((N:ℂ)^2+1)≠0:=rank_sum_ne N
 field_simp [E,P,show (N:ℂ)≠0 by exact_mod_cast (show N≠0 by omega)]
 ring

def exact444Real(N:ℕ):ℝ:=16*((N:ℝ)^4-20*(N:ℝ)^2+9)/((N:ℝ)*((N:ℝ)^2+1)*spo4ShortNorm N)

theorem exact_444_real(hN:4≤N):actualTripleUnit444 N=(exact444Real N:ℂ):=by
 rw [exact_444 hN]
 unfold exact444Real
 push_cast
 rfl

theorem exact_444_N4_negative:(actualTripleUnit444 4).re<0:=by
 rw [exact_444_real (by decide),Complex.ofReal_re,exact444Real]
 apply div_neg_of_neg_of_pos
 · norm_num
 · exact mul_pos (by norm_num) (spo4ShortNorm_pos (by decide))

theorem exact_444_N5_pos(hN:5≤N):0<(actualTripleUnit444 N).re:=by
 rw [exact_444_real (by omega),Complex.ofReal_re,exact444Real]
 have A:(5:ℝ)≤N:=by exact_mod_cast hN
 have B:20<(N:ℝ)^2:=by nlinarith
 have H:0<(N:ℝ)^4-20*(N:ℝ)^2+9:=by
  have K:=mul_pos (show 0<(N:ℝ)^2 by positivity) (sub_pos.mpr B)
  nlinarith only [K]
 apply div_pos (mul_pos (by norm_num) H)
 exact mul_pos (by positivity) (spo4ShortNorm_pos (by omega))

#print axioms actual_diag_alt_spo4
#print axioms measured_444
#print axioms exact_444
#print axioms exact_444_N4_negative
#print axioms exact_444_N5_pos
end AdS5CFT4.Protected.OneBridge
