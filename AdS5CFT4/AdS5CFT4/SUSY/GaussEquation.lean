import AdS5CFT4.SUSY.GaussJets

/-! # Actual Gauss equation of the ₂F₁ seed on the open unit disk
Nothing is postulated of the function: these are Mathlib's Pochhammer
coefficients and convergent series. Denominator poles are excluded, while
terminating upper parameters, including zero, are admitted. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open FormalMultilinearSeries
open scoped ENNReal

abbrev gauss (a b c : ℂ) := ordinaryHypergeometricSeries ℂ a b c
def Regular (c : ℂ) := ∀n:ℕ,c+(n:ℂ)≠0

theorem gauss_radius (a b c : ℂ) (hc : Regular c) : 1≤(gauss a b c).radius := by
  by_cases ha : ∃n:ℕ,a= -(n:ℂ)
  · obtain ⟨n,rfl⟩:=ha
    rw [gauss,ordinaryHypergeometric_radius_top_of_neg_nat₁]; exact le_top
  by_cases hb : ∃n:ℕ,b= -(n:ℂ)
  · obtain ⟨n,rfl⟩:=hb
    rw [gauss,ordinaryHypergeometric_radius_top_of_neg_nat₂]; exact le_top
  apply le_of_eq; symm; apply ordinaryHypergeometricSeries_radius_eq_one
  intro n
  exact ⟨fun h ↦ ha ⟨n,by linear_combination h⟩,fun h ↦ hb ⟨n,by linear_combination h⟩,
    fun h ↦ hc n (by linear_combination h)⟩

theorem gauss_step (a b c : ℂ) (hc : Regular c) (n : ℕ) :
    ((n:ℂ)+1)*(c+n)*(gauss a b c).coeff (n+1) =
    (a+n)*(b+n)*(gauss a b c).coeff n := by
  have hP : (ascPochhammer ℂ n).eval c≠0 := by
    intro h; obtain ⟨k,_,e⟩:=(ascPochhammer_eval_eq_zero_iff n c).mp h
    apply hc k; linear_combination e
  have hF : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [gauss,ordinaryHypergeometricSeries,coeff_ofScalars,ordinaryHypergeometricCoefficient,
    ascPochhammer_succ_eval,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp [hP,hF,hn,hc n] <;> ring

/-- Gauss' ODE in the actual analytic jet of ₂F₁(A,B;C;x). All cancellations
are coefficientwise consequences of the recurrence under summable series. -/
theorem gauss_ode (a b c : ℂ) (hc : Regular c) {x : ℂ} (rx : ‖x‖ₑ<1) :
    let p:=gauss a b c
    x*(1-x)*(slope (slope p)).sum x +(c-(a+b+1)*x)*(slope p).sum x -
      a*b*p.sum x=0 := by
  let p:=gauss a b c
  have hx : ‖x‖ₑ<p.radius := rx.trans_le (gauss_radius a b c hc)
  have h₁:=euler_sum (slope p) (hx.trans_le (slope_radius p))
  have h₂:=(powers (slope p) (hx.trans_le (slope_radius p))).mul_left c
  have h₃:=euler2_sum p hx
  have h₄:=(euler_sum p hx).mul_left (a+b+1)
  have h₅:=(powers p hx).mul_left (a*b)
  have W : x*(slope (slope p)).sum x+c*(slope p).sum x =
      x^2*(slope (slope p)).sum x+(a+b+1)*(x*(slope p).sum x)+(a*b)*p.sum x := by
    rw [← (h₁.add h₂).tsum_eq,← ((h₃.add h₄).add h₅).tsum_eq]
    apply tsum_congr; intro n
    simp only [slope_coeff]
    change _ = _
    dsimp only [p]
    linear_combination (x^n)*gauss_step a b c hc n
  change x*(1-x)*(slope (slope p)).sum x+(c-(a+b+1)*x)*(slope p).sum x-a*b*p.sum x=0
  linear_combination W

theorem gauss_normalization (a b c : ℂ) : (gauss a b c).sum 0=1 := ordinaryHypergeometric_zero ..

#print axioms gauss_ode
#print axioms gauss_normalization
end AdS5CFT4.SUSY.Blocks
