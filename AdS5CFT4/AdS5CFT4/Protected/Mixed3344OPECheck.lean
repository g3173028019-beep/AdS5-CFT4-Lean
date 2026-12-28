import AdS5CFT4.Protected.Mixed3344SelectedCoefficient
import AdS5CFT4.Protected.TracelessFourParticleBridge
import AdS5CFT4.Protected.SingleBridgeAllSPO

/-! Independent check of the selected mixed four-point coefficient against
the genuinely measured monic 334 three-point. At grade three no traceless
multipartition survives: the raw centered trace is exactly the full
finite-rank SPO. This is an actual projection equality, not an appeal to
planar normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Protected.SingleParticle
open scoped Classical

lemma partition_three_has_one(ks:List ℕ)(hp:∀k∈ks,0<k)(hs:ks.sum=3)(hl:2≤ks.length):1∈ks:=by
 by_contra h
 cases ks with
 | nil=>simp at hl
 | cons a ks=>
  cases ks with
  | nil=>simp at hl
  | cons b ks=>
   have A:2≤a:=by
    have h0:=hp a (by simp)
    have h1:a≠1:=by intro E;exact h (by simp [E])
    omega
   have B:2≤b:=by
    have h0:=hp b (by simp)
    have h1:b≠1:=by intro E;exact h (by simp [E])
    omega
   simp only [List.sum_cons] at hs
   omega

lemma centered3_orth{N:ℕ}(hN:0<N)(F:P N)(h:F∈multiSpan N 3):Gaussian.inner (tTrace N 3) F=0:=by
 let G:P N→ₗ[ℂ]ℂ:={
   toFun:=fun F=>Gaussian.inner (tTrace N 3) F
   map_add' F H:=Perturbative.BargmannTransport.inner_add_right _ _ _
   map_smul' c F:=by simpa [smul_eq_C_mul] using AdS5CFT4.Protected.WickReal.Frame.inner_scalarR c (tTrace N 3) F }
 have E:multiSpan N 3≤LinearMap.ker G:=by
  apply Submodule.span_le.mpr
  rintro F ⟨ks,hp,hs,hl,rfl⟩
  change Gaussian.inner (tTrace N 3) (word N ks)=0
  have Q:Traceless.project N (tTrace N 3)=tTrace N 3:=centered_idempotent hN _
  rw [←Q,centered_self_adjoint,projected_word_has_one hN ks (partition_three_has_one ks hp hs hl)]
  simp [Gaussian.inner_coeff]
 exact E h

lemma centered3_residual{N:ℕ}(hN:0<N):tr N 3-tTrace N 3∈multiSpan N 3:=by
 have A:tr N 1*tr N 2∈multiSpan N 3:=by
  apply Submodule.subset_span
  refine ⟨[1,2],?_,by norm_num,by norm_num,?_⟩
  · intro k hk;simp at hk;omega
  · simp [word]
 have B:tr N 1^3∈multiSpan N 3:=by
  apply Submodule.subset_span
  refine ⟨[1,1,1],?_,by norm_num,by norm_num,?_⟩
  · intro k hk;simp at hk;omega
  · simp [word];ring
 have E:tr N 3-tTrace N 3=C (3/(N:ℂ))*(tr N 1*tr N 2)-C (2/(N:ℂ)^2)*tr N 1^3:=by
  rw [expanded_t3 hN];ring
 rw [E,←smul_eq_C_mul,←smul_eq_C_mul]
 exact (multiSpan N 3).sub_mem ((multiSpan N 3).smul_mem _ A) ((multiSpan N 3).smul_mem _ B)

theorem exact_centered3_SPO{N:ℕ}(hN:3≤N):tTrace N 3=projectedSingle N 3:=by
 let d:=tTrace N 3-projectedSingle N 3
 have P:0<N:=by omega
 have E:d=(tr N 3-projectedSingle N 3)-(tr N 3-tTrace N 3):=by unfold d;ring
 have H:d∈multiSpan N 3:=by rw [E];exact (multiSpan N 3).sub_mem (projection_residual_in_multi hN (by norm_num)) (centered3_residual P)
 have A:=centered3_orth P d H
 have B:=projection_orthogonal_span hN d H
 have Z:Gaussian.inner d d=0:=by
  change Gaussian.inner (tTrace N 3-projectedSingle N 3) d=_
  rw [Perturbative.BargmannTransport.inner_sub_left,A,B,sub_self]
 exact sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)

#print axioms exact_centered3_SPO
end AdS5CFT4.Protected.OneBridge

namespace AdS5CFT4.Protected.CubicColor
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.SingleParticle

lemma measured_monic3_real{N:ℕ}(hN:3≤N):monicNorm N 3=3*((N:ℝ)^2-1)*((N:ℝ)^2-4)/N:=by
 unfold monicNorm
 rw [←exact_centered3_SPO hN]
 exact norm3_re (by omega)

lemma measured_monic4_real{N:ℕ}(hN:4≤N):monicNorm N 4=4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):=by
 unfold monicNorm
 rw [←exact_existing_particle hN,actual_spo_norm (by omega)]
 rw [show (4*((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2-9)/((N:ℂ)^2+1))=
  ((4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1):ℝ):ℂ) by push_cast;rfl]
 exact Complex.ofReal_re _

/-- A genuine independent OPE normalization check: the measured 3344
selected coefficient equals one third the square of the independently
measured unit C_{334}. No three-point fit was used to derive the graph. -/
theorem actual_3344_ope_check{N:ℕ}(hN:4≤N):
 (rawSelected N/(norm3 N*norm4monic N)).re=(unitAllSingleBridge N 3 3)^2/3:=by
 rw [actual_3344_selected hN,actual_unit_all_single_bridge (by norm_num:2≤3) (by norm_num:2≤3) (show 3+3-2≤N by omega)]
 have H3:=monicNorm_positive (N:=N) (p:=3) (by norm_num) (show 3≤N by omega)
 have H4:=monicNorm_positive (N:=N) (p:=4) (by norm_num) hN
 norm_num
 rw [←pow_two (Real.sqrt (monicNorm N 3)),Real.sq_sqrt H3.le,div_pow,mul_pow,Real.sq_sqrt H4.le,measured_monic3_real (show 3≤N by omega),measured_monic4_real hN]
 rw [show (12*(N:ℂ)^2*((N:ℂ)^2-9)/(((N:ℂ)^2-1)*((N:ℂ)^2-4)*((N:ℂ)^2+1)))=
   ((12*(N:ℝ)^2*((N:ℝ)^2-9)/(((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2+1)):ℝ):ℂ) by push_cast;rfl,Complex.ofReal_re]
 have H:(4:ℝ)≤N:=by exact_mod_cast hN
 have A:(N:ℝ)≠0:=by linarith
 have B:(N:ℝ)^2-1≠0:=by nlinarith
 have C:(N:ℝ)^2-4≠0:=by nlinarith
 have D:(N:ℝ)^2+1≠0:=by positivity
 field_simp [A,B,C,D];ring

#print axioms measured_monic3_real
#print axioms measured_monic4_real
#print axioms actual_3344_ope_check
end AdS5CFT4.Protected.CubicColor
