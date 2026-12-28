import AdS5CFT4.Perturbative.GKPShortIntegrals

/-! # Uniform genuine elliptic-action error, without a Taylor-series input.
For the above-barrier pulsating orbit the momentum is proportional to
sqrt(1-e sin²θ), e=m²/κ². Derive a cubic uniform remainder on 0≤e≤1,
using elementary exact square-root factorization and the previously measured
quarter-period trigonometric integrals. No quantization assumption. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Pulse
open Real Set MeasureTheory
open GKP GKP.Short
set_option linter.unusedSimpArgs false

def sqRem (x : ℝ) := 1-x/2-x^2/8-Real.sqrt (1-x)

theorem sqRem_bound {x : ℝ} (H : 0≤x) (K : x≤1) :
    0≤sqRem x ∧ sqRem x≤x^3/2 := by
  let y:=Real.sqrt (1-x)
  have hy:0≤y:=Real.sqrt_nonneg _
  have hs:y^2=1-x:=Real.sq_sqrt (by linarith)
  have hy1:y≤1:=by
    have e:=Real.sqrt_le_sqrt (show 1-x≤1 by linarith)
    simpa [y] using e
  have hxy:1-y≤x:=by nlinarith [mul_nonneg hy (show 0≤1-y by linarith)]
  have h0:0≤1-y:=by linarith
  have e:sqRem x=(1-y)^3*(y+3)/8:=by
    change 1-x/2-x^2/8-y=_
    rw [show x=1-y^2 by linarith]
    ring
  rw [e]
  constructor
  · positivity
  · have b:(1-y)^3≤x^3:=pow_le_pow_left₀ h0 hxy _
    have u:(y+3)/8≤1/2:=by linarith
    calc
      (1-y)^3*(y+3)/8=(1-y)^3*((y+3)/8):=by ring
      _≤x^3*((y+3)/8):=mul_le_mul_of_nonneg_right b (by positivity)
      _≤x^3*(1/2):=mul_le_mul_of_nonneg_left u (by positivity)
      _=x^3/2:=by ring

def elliptic (e : ℝ) := (2/π)*quarter (fun θ=>Real.sqrt (1-e*sin θ^2))
def angularRem (e θ : ℝ) := sqRem (e*sin θ^2)

theorem angularRem_cont (e : ℝ) : Continuous (angularRem e) := by
  unfold angularRem sqRem;fun_prop

theorem angularRem_bound {e : ℝ} (H:0≤e) (K:e≤1) (θ:ℝ) :
    0≤angularRem e θ ∧ angularRem e θ≤e^3/2 := by
  have hs:sin θ^2≤1:=by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (cos θ)]
  have hi: e*sin θ^2≤e:=by simpa using mul_le_mul_of_nonneg_left hs H
  have hn:0≤e*sin θ^2:=by positivity
  have rem:=sqRem_bound hn (hi.trans K)
  refine ⟨rem.1,rem.2.trans ?_⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hi _) (by norm_num)

theorem integrated_rem (e : ℝ) :
    quarter (angularRem e)=π/2-e*π/8-3*e^2*π/128-quarter (fun θ=>Real.sqrt (1-e*sin θ^2)) := by
  have eq : angularRem e=(fun θ=>1-(e/2)*sin θ^2-(e^2/8)*sin θ^4-Real.sqrt (1-e*sin θ^2)) := by
    funext θ;unfold angularRem sqRem;ring
  rw [eq]
  let F : ℝ→ℝ := fun θ=> (1:ℝ)-(e/2)*sin θ^2
  let G : ℝ→ℝ := fun θ=> (e^2/8)*sin θ^4
  let H : ℝ→ℝ := fun θ=> Real.sqrt (1-e*sin θ^2)
  have fC : Continuous F:=by dsimp [F];fun_prop
  have gC : Continuous G:=by dsimp [G];fun_prop
  have hC : Continuous H:=by dsimp [H];fun_prop
  unfold quarter
  change (∫ θ in 0..π/2,(F-G) θ-H θ)=_
  rw [intervalIntegral.integral_sub ((fC.sub gC).intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
  change (∫ θ in 0..π/2,F θ-G θ)-(∫ θ in 0..π/2,H θ)=_
  rw [intervalIntegral.integral_sub (fC.intervalIntegrable _ _) (gC.intervalIntegrable _ _)]
  dsimp [F,G,H]
  have C : Continuous (fun θ:ℝ=>(e/2)*sin θ^2):=by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (C.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  change _-(e/2)*quarter (fun θ=>sin θ^2)-(e^2/8)*quarter (fun θ=>sin θ^4)-_ =_
  rw [sin2_quarter,sin4_quarter]
  simp <;>ring

theorem exact_elliptic_bound {e:ℝ} (H:0≤e) (K:e≤1) :
    0≤1-e/4-3*e^2/64-elliptic e ∧
      1-e/4-3*e^2/64-elliptic e≤e^3/2 := by
  have b:=quarter_bound (angularRem_cont e) (angularRem_bound H K)
  have eq:(2/π)*quarter (angularRem e)=1-e/4-3*e^2/64-elliptic e:=by
    rw [integrated_rem,elliptic]
    field_simp [Real.pi_ne_zero]
    ring
  rw [←eq]
  refine ⟨mul_nonneg (by positivity) b.1,?_⟩
  calc
    _≤(2/π)*(e^3/2*(π/2)):=mul_le_mul_of_nonneg_left b.2 (by positivity)
    _=e^3/2:=by field_simp [Real.pi_ne_zero]

end AdS5CFT4.Perturbative.Pulse
#print axioms AdS5CFT4.Perturbative.Pulse.exact_elliptic_bound
