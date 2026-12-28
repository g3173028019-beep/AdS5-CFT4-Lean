import AdS5CFT4.Localization.SurfaceWilsonOriginalLevi
import AdS5CFT4.Localization.DefectResponse

/-! Eq.(4.97) all finite ranks and Eq.(F.9) small coupling in the
specified complex holonomy convention of arXiv:2406.08541. Their
g²₂d = −g²/(2πR²) = −2g²/(A₁+A₂) (Eq.4.22). The continuation is
performed on the exact entire zero-flux finite polynomial times
exponential, not on a divergent negative-width Lebesgue integral. -/
noncomputable section
open MeasureTheory Finset Matrix Real Complex
namespace AdS5CFT4.Localization.SurfaceWilson
open SphereYMHeat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def continued (n : ι → ℕ) (g A1 A2 : ℝ) (α β : ι → ℝ) : ℂ :=
  ∑l, (n l:ℂ)/(totalRank n:ℂ)*surfacePhase A1 A2 (α l) (β l) *
    analyticZeroLoop (n l) (g*A1*A2/(2*(A1+A2)))

theorem phase_scale {g A B : ℝ} (G : g≠0) (H : A+B≠0) (α β : ℝ) :
    surfacePhase (g*A/4) (g*B/4) α β=surfacePhase A B α β := by
  unfold surfacePhase
  have K : (g*B/4-g*A/4)/(g*A/4+g*B/4)=(B-A)/(A+B) := by
    rw [show g*A/4+g*B/4=g*(A+B)/4 by ring]
    field_simp [G,H] <;>ring
  rw [K]

theorem positive_heat_read {n : ι → ℕ} (hn : ∀l,0<n l)
    {g A1 A2 : ℝ} (G : 0<g) (H1 : 0<A1) (H2 : 0<A2) (α β : ι → ℝ) :
    originalMixed n (g*A1/4) (g*A2/4) α β=continued n g A1 A2 α β := by
  have E : 0<g*A1/4+g*A2/4:=by positivity
  rw [original_to_measured hn E,block_average E hn,continued]
  apply sum_congr rfl;intro l _
  rw [phase_scale G.ne' (add_pos H1 H2).ne']
  have Q : -2*(g*A1/4+g*A2/4)*(g*A2/4/(g*A1/4+g*A2/4))*
    (-(g*A1/4)/(g*A1/4+g*A2/4))=g*A1*A2/(2*(A1+A2)) := by
    rw [show g*A1/4+g*A2/4=g*(A1+A2)/4 by ring]
    field_simp [G.ne',(add_pos H1 H2).ne'] <;>ring
  rw [Q]

def areaFactor (A1 A2 : ℝ) : ℝ := A1*A2/(A1+A2)^2

def physical (n : ι → ℕ) (g4 A1 A2 : ℝ) (α β : ι → ℝ) : ℂ :=
  continued n (-2*g4/(A1+A2)) A1 A2 α β

theorem physical_measured_wilson (n : ι → ℕ) {g4 A1 A2 : ℝ} (G : 0≤g4)
    (H1 : 0<A1) (H2 : 0<A2) (α β : ι → ℝ) :
    physical n g4 A1 A2 α β =
      ∑l,(n l:ℂ)/(totalRank n:ℂ)*surfacePhase A1 A2 (α l) (β l) *
        (wilson (n l) (Real.sqrt (g4*areaFactor A1 A2)):ℂ) := by
  unfold physical continued
  apply sum_congr rfl;intro l _
  have Q : (-2*g4/(A1+A2))*A1*A2/(2*(A1+A2))=-(g4*areaFactor A1 A2) := by unfold areaFactor;field_simp [(add_pos H1 H2).ne'] <;>ring
  have W:=signed_zero_to_4d (n l) (Real.sqrt (g4*areaFactor A1 A2))
  rw [Real.sq_sqrt (show 0≤g4*areaFactor A1 A2 by unfold areaFactor; positivity)] at W
  rw [Q,W]

theorem physical_signed_all (n : ι → ℕ) {g4 A1 A2 : ℝ} (H : A1+A2≠0) (α β : ι → ℝ) :
    physical n g4 A1 A2 α β =
      ∑l,(n l:ℂ)/(totalRank n:ℂ)*surfacePhase A1 A2 (α l) (β l) *
         (sourceLoop (n l) (g4*areaFactor A1 A2):ℂ) := by
  unfold physical continued
  apply sum_congr rfl;intro l _
  have Q : (-2*g4/(A1+A2))*A1*A2/(2*(A1+A2))=-(g4*areaFactor A1 A2) := by unfold areaFactor;field_simp [H] <;>ring
  rw [Q]
  simp only [analyticZeroLoop,neg_neg,orbital_polynomial_sum,sourceLoop,ofReal_mul,ofReal_div,ofReal_natCast]

/-- Differentiated actual finite-rank polynomial, not a formal
Feynman/rainbow expansion. -/
theorem source_weak_deriv {N : ℕ} (H : 0<N) :
    HasDerivAt (sourceLoop N) ((N:ℝ)/2) 0 := by
  have P:=(((hasDerivAt_id' (0:ℝ)).div_const 2).exp.mul (assoc_hasDerivAt N 0)).div_const (N:ℝ)
  have E : ((Real.exp ((0:ℝ)/2)*(1/2)*associatedAtNeg N 0 +
      Real.exp ((0:ℝ)/2)*assocSlope N 0)/N)=(N:ℝ)/2 := by
    rw [assoc_at_zero H,assocSlope_at_zero,Nat.cast_choose_two]
    simp only [zero_div,Real.exp_zero,one_mul]
    have N0:(N:ℝ)≠0:=by exact_mod_cast H.ne'
    field_simp [N0] <;>ring
  rw [←E]
  exact P

theorem weak_derivative {n : ι → ℕ} (hn : ∀l,0<n l) {A1 A2 : ℝ} (H : A1+A2≠0)
    (α β : ι → ℝ) :
    HasDerivAt (fun g ↦ physical n g A1 A2 α β)
      ((areaFactor A1 A2:ℂ)/(2*(totalRank n:ℂ)) *
        ∑l,((n l:ℂ)^2)*surfacePhase A1 A2 (α l) (β l)) 0 := by
  simp_rw [physical_signed_all n H]
  have R (l : ι) :
      HasDerivAt (fun g:ℝ ↦ (n l:ℂ)/(totalRank n:ℂ)*surfacePhase A1 A2 (α l) (β l) *
        (sourceLoop (n l) (g*areaFactor A1 A2):ℂ))
      ((n l:ℂ)/(totalRank n:ℂ)*surfacePhase A1 A2 (α l) (β l) *
         Complex.ofReal ((n l:ℝ)/2*areaFactor A1 A2)) 0 := by
    have S : HasDerivAt (sourceLoop (n l)) ((n l:ℝ)/2) (0*areaFactor A1 A2) := by
      simpa using source_weak_deriv (hn l)
    have B := S.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).mul_const (areaFactor A1 A2))
    simp only [id_eq,zero_mul,one_mul] at B
    exact B.ofReal_comp.const_mul _
  convert (HasDerivAt.fun_sum (u:=univ) (fun l _ ↦ R l)) using 1
  · rw [mul_sum];apply sum_congr rfl;intro l _;push_cast;ring

#print axioms positive_heat_read
#print axioms physical_measured_wilson
#print axioms weak_derivative
end AdS5CFT4.Localization.SurfaceWilson
