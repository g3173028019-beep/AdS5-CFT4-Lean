import AdS5CFT4.Gauge.SO6CSCurrent
/-! True coordinate derivative of the Chern–Simons topological current,
with the physical curvature obtained from the actual gauge potential and
its first partial derivative. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators

theorem current_actualJet {A:ℝ→One}{P:ℝ→Two}{Q:Three}{t:ℝ}{a:Ix}
    (hA:∀j,Jet (fun s=>A s j) (P t a j) t)
    (hP:∀j k,Jet (fun s=>P s j k) (Q a j k) t)(i:Ix):
    Jet (fun s=>current (A s) (P s) i) (currentJet (A t) (P t) Q a i) t:=by
  intro k l
  unfold current currentJet alt
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  by_cases h:σ 0=i
  · simp only [h,ite_true]
    exact jet_mul (actual_dF hA hP (σ 1) (σ 2)) (actual_dF hA hP (σ 3) (σ 4)) k l
  · simp only [h,ite_false,Matrix.zero_apply]
    exact hasDerivAt_const t (0:ℂ)
#print axioms current_actualJet
end AdS5CFT4.Gauge.SO6CS
