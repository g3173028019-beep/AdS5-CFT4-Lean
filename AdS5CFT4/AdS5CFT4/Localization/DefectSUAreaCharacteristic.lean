import AdS5CFT4.Localization.DefectSUAreaReadout
import AdS5CFT4.Localization.DefectFiniteArea
import Mathlib.Probability.Moments.ComplexMGF
/-! Complex source continuation of the genuine positive SU(N)
trace-free finite mixture, hence the original real equatorial area is
an actual characteristic integral. The identity theorem is justified
by the all-real integrable source domain and entire finite polynomial. -/
noncomputable section
open Real Complex Finset MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.DefectSUArea
open AdS5CFT4.Localization DefectFiniteLoop

def Acomplex(N:ℕ)(w:ℂ):ℂ:=∑k∈range N,(N.choose (k+1):ℂ)*w^k/k.factorial
def complexMix(n:ℕ)(z:ℝ)(w:ℂ):ℂ:=∑m∈range (n+1),(pref n m z:ℂ)*∑j:Fin (m+1),complexMGF (component n m z j) (prodLaw m) w
def exactComplex(n:ℕ)(z:ℝ)(w:ℂ):ℂ:=Complex.exp ((c (n+1)*z:ℝ)*w^2)*Acomplex (n+1) ((z:ℂ)*(1+w^2))/(associatedAtNeg (n+1) z:ℂ)

theorem A_cast(N:ℕ)(s:ℝ):Acomplex N (s:ℂ)=(associatedAtNeg N s:ℂ):=by unfold Acomplex associatedAtNeg;push_cast;rfl

theorem closed_real(n:ℕ){z:ℝ}(Z:0<z)(t:ℝ):exactComplex n z (t:ℂ)=(areaSource n z t:ℝ):=by
  have E:Real.exp ((c (n+1)*z)*t^2)*associatedAtNeg (n+1) (z*(1+t^2))/associatedAtNeg (n+1) z=areaSource n z t:=by
    unfold areaSource W
    simp only [DefectFiniteLoop.D,P_eval]
    rw [show c (n+1)*(z*(1+t^2))=c (n+1)*z+(c (n+1)*z)*t^2 by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero, (assoc_positive (show 0<n+1 by omega) Z.le).ne',show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;>ring
  unfold exactComplex
  rw [show (z:ℂ)*(1+(t:ℂ)^2)=((z*(1+t^2):ℝ):ℂ) by push_cast;ring,A_cast]
  exact_mod_cast E

theorem mix_real(n:ℕ){z:ℝ}(Z:0<z)(t:ℝ):
    complexMix n z (t:ℂ)=exactComplex n z (t:ℂ):=by
  rw [closed_real n Z]
  simp_rw [complexMix,complexMGF_ofReal]
  norm_cast
  exact mix_exact n Z t

theorem mix_entire(n:ℕ)(z:ℝ):AnalyticOnNhd ℂ (complexMix n z) univ:=by
  intro w _
  unfold complexMix
  apply Finset.analyticAt_fun_sum
  intro m _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_sum
  intro j _
  exact analyticAt_complexMGF (component_domain n m z w.re j)

theorem exact_entire(n:ℕ)(z:ℝ):AnalyticOnNhd ℂ (exactComplex n z) univ:=by
  intro w _
  unfold exactComplex Acomplex
  apply AnalyticAt.div_const
  apply AnalyticAt.mul
  · exact (analyticAt_const.mul (analyticAt_id.pow 2)).cexp
  · apply Finset.analyticAt_fun_sum
    intro k _
    apply AnalyticAt.div_const
    exact analyticAt_const.mul ((analyticAt_const.mul (analyticAt_const.add (analyticAt_id.pow 2))).pow k)

theorem actual_complex(n:ℕ){z:ℝ}(Z:0<z):complexMix n z=exactComplex n z:=by
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀:=(0:ℂ)) (mix_entire n z) (exact_entire n z)
  have h:∃ᶠ (x:ℝ) in 𝓝[≠] 0,complexMix n z (x:ℂ)=exactComplex n z (x:ℂ):=.of_forall (mix_real n Z)
  rw [frequently_iff_seq_forall] at h ⊢
  obtain ⟨xs,T,E⟩:=h
  refine ⟨fun k↦(xs k:ℂ),?_,E⟩
  rw [tendsto_nhdsWithin_iff] at T ⊢
  exact ⟨by rw [←Complex.ofReal_zero,tendsto_ofReal_iff];exact T.1,by simpa using T.2⟩

theorem physical_area(n:ℕ){z:ℝ}(Z:0<z)(a:ℝ):
    complexMix n z (Complex.I*(a:ℂ)/(2*(Real.pi:ℂ)))=
      (DefectFiniteArea.area (n+1) z a/W (n+1) 0 z:ℝ):=by
  rw [actual_complex n Z]
  have E:Real.exp ((c (n+1)*z)*(-a^2/(4*Real.pi^2)))*associatedAtNeg (n+1) (DefectFiniteArea.Z z a)/associatedAtNeg (n+1) z=
      DefectFiniteArea.area (n+1) z a/W (n+1) 0 z:=by
    unfold DefectFiniteArea.area DefectFiniteArea.Z W
    simp only [DefectFiniteLoop.D,P_eval]
    rw [show c (n+1)*(z*(1-a^2/(4*Real.pi^2)))=c (n+1)*z+(c (n+1)*z)*(-a^2/(4*Real.pi^2)) by ring,Real.exp_add]
    field_simp [Real.exp_ne_zero,(assoc_positive (show 0<n+1 by omega) Z.le).ne',show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;> ring
  unfold exactComplex
  rw [show (Complex.I*(a:ℂ)/(2*(Real.pi:ℂ)))^2= -((a:ℂ)^2)/(4*(Real.pi:ℂ)^2) by rw [div_pow,mul_pow,Complex.I_sq];ring,
      show (z:ℂ)*(1+(-((a:ℂ)^2)/(4*(Real.pi:ℂ)^2)))=(DefectFiniteArea.Z z a:ℂ) by unfold DefectFiniteArea.Z;push_cast;ring,A_cast]
  exact_mod_cast E

#print axioms actual_complex
#print axioms physical_area
end AdS5CFT4.Localization.DefectSUArea
