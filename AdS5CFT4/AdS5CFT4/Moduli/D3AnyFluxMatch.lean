import AdS5CFT4.Moduli.D3FullQuarticMatch
import AdS5CFT4.Moduli.D3SkewFrame

/-! In an actual orthonormal normal frame for *any* abelian Euclidean
two-form, the Gaussian one-loop determinant is the two-plane determinant
of the preceding module. The full six-entry DBI determinant is evaluated
directly in the original chart; the agreement is independent of the
chosen quaternionic polarization axes. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Quaternion Real Filter
open scoped Topology Quaternion BigOperators

theorem chiral_norms (F:F2) :
    4*‖leftPart F‖^2=F.scalar+2*F.pf ∧ 4*‖rightPart F‖^2=F.scalar-2*F.pf := by
  have l:=Quaternion.normSq_eq_norm_mul_self (leftPart F)
  have r:=Quaternion.normSq_eq_norm_mul_self (rightPart F)
  rw [Quaternion.normSq_def'] at l r
  rw [←sq] at l r
  rw [←l,←r]
  simp [leftPart,rightPart,F2.scalar,F2.pf]; constructor <;> ring

theorem noncanonical_invariant (F:F2) : (freqA F^2-freqB F^2)^2=invariant F := by
  obtain ⟨l,r⟩:=chiral_norms F
  rw [(invariant_squares F).1,←l,←r]; unfold freqA freqB; ring

def weakGeneral (N:ℕ) (p:RealSix) (F:F2) := weakTwoStack N p (freqA F) (freqB F)

theorem all_constant_abelian_flux {gs α C r:ℝ} (hg:0<gs) (hα:0<α) (hr:0<r) (N:ℕ)
    {p:RealSix} (hp:p≠0) (F:F2) (flux:magneticFiveFlux gs 1 C r=(2*π)^4*α^2*N) :
    let M:=sqrt (massSq p)
    let H:=1+C/(2*π*α*M)^4
    (∃U:HP ≃ₗᵢ[ℝ] HP,∀q:HP,actF F (U q)=U (actF (planarF (freqA F) (freqB F)) q)) ∧
    Tendsto (fun z↦(flatSubtracted (tension3 gs α) H (2*π*α) z F-weakGeneral N p F z)/z^4)
      (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun z↦weakGeneral N p F z/z^4) (𝓝[≠] 0)
      (𝓝 ((N:ℝ)*((F.contract F)^2-(F.contract F.hodge)^2)/(64*π^2*M^4))) := by
  dsimp only
  have hM : 0<sqrt (massSq p) := sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg (fun i _↦sq_nonneg (p i))) (massSq_ne_of_nonzero hp).symm)
  have e:=full_probe_limit hg hα hM hr N F flux
  have w:=double_stack_limit (N:=N) hp (freqA F) (freqB F)
  dsimp only at e w
  rw [noncanonical_invariant] at w
  refine ⟨rotation_to_two_planes F,?_,?_⟩
  · simpa [weakGeneral,sub_div] using e.sub w
  · convert w using 1
    congr 1; unfold invariant; ring

theorem all_field_exact_chiral_null (N:ℕ) (p:RealSix) (F:F2) (hn:invariant F=0)
    (z T k H:ℝ) (hH:0<H) : weakGeneral N p F z=0 ∧ flatSubtracted T H k z F=0 := by
  rw [←noncanonical_invariant] at hn
  have q : freqA F^2-freqB F^2=0 := by exact (pow_eq_zero_iff (by norm_num)).mp hn
  have pl : freqB F=freqA F ∨ freqB F= -freqA F := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp q).symm
  refine ⟨(selfdual_no_interaction N p _ _ z pl T k H hH).1,exact_probe_null (by rwa [←noncanonical_invariant]) hH T k z⟩

#print axioms all_constant_abelian_flux
#print axioms all_field_exact_chiral_null
end AdS5CFT4.Moduli.Probe4
