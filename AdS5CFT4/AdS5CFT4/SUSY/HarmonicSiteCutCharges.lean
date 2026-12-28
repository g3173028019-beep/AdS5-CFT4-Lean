import AdS5CFT4.SUSY.HarmonicSiteMark
import AdS5CFT4.SUSY.FullMixedCharge
/-! The exhaustively marked finite density has the true graded
parity, Hermitian measured normalization, and exact oscillator
charge selection. Hence the actual arbitrary-rank normal-ordered
color interaction preserves total oscillator degree, also on
multi-trace states. No individual one-site energy cutoff is
assumed invariant under arbitrary noncompact generators. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarkedAngular
open FullMixed HarmonicPair
open scoped Classical BigOperators

def siteDensity (D:ℕ):PairDensity (evenCount D) (oddCount D):=
    matrixRead (siteMark D) integratedH
theorem site_density_even (D:ℕ):spinEven (fun u v=>siteDensity D u v):=
  measured_density_even (siteMark D) (site_mark_legal D)
theorem site_density_Hermitian (D:ℕ):spinHerm (fun u v=>siteDensity D u v):=
  compressed_spinHerm (siteMark D) (site_mark_orthonormal D)

def totalModeWeight (D:ℕ) (u:Label (evenCount D) (oddCount D)):ℂ:=
    siteDegree (siteLabelRead D u)
lemma actual_pair_grade (D:ℕ) (u:LPair (evenCount D) (oddCount D)):
    pairCharge (totalModeWeight D) u=(degree ((siteMark D).read u):ℂ) := by
  unfold pairCharge totalModeWeight
  change (siteDegree (siteLabelRead D u.1):ℂ)+siteDegree (siteLabelRead D u.2)=
    (degree (pairRead (siteLabelRead D u.1) (siteLabelRead D u.2)):ℂ)
  rw [pair_degree_read,read_left,read_right,Nat.cast_add]

theorem exact_degree_selection (D:ℕ) (u v:LPair (evenCount D) (oddCount D))
    (H:pairCharge (totalModeWeight D) u≠pairCharge (totalModeWeight D) v):
    siteDensity D u v=0 := by
  have E:degree ((siteMark D).read v)≠degree ((siteMark D).read u):=by
    intro J
    apply H
    rw [actual_pair_grade,actual_pair_grade,J]
  change dual (siteMark D) u (integratedH (vector (siteMark D) v))=0
  simp only [dual,vector,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [integrated_degree_preserved _ _ E,mul_zero,mul_zero]

theorem actual_grade_preserved (D N:ℕ) (v:Mix (evenCount D) (oddCount D) N) (e:ℂ)
    (H:chargeOp (totalModeWeight D) v=e • v):
    chargeOp (totalModeWeight D) (FullMixed.H (siteDensity D) v)=
      e • FullMixed.H (siteDensity D) v :=
  sector_preserved _ _ (exact_degree_selection D) v e H

#print axioms site_density_even
#print axioms site_density_Hermitian
#print axioms exact_degree_selection
#print axioms actual_grade_preserved
end AdS5CFT4.SUSY.MarkedAngular
