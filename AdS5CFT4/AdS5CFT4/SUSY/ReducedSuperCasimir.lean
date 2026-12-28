import AdS5CFT4.SUSY.BlockEndpoints

/-! # The four-dimensional 2222 reduced long-sector differential operator
Conjugating the ordinary equal-external Casimir by (z zbar)^2 gives a
specific differential operator, including its first-order and zeroth-order
terms. This is checked on actual analytic functions, not declared as a
formal symbol or a differential equation assumed of a QFT. -/
noncomputable section
namespace AdS5CFT4.SUSY.Blocks
open Filter
open scoped Topology

def reducedC2 (H : ℂ→ℂ→ℂ) (x y:ℂ) :=
  2*(halfCasimir 0 0 H x y +
    4*x*(1-x)*deriv (fun t ↦ H t y) x +4*y*(1-y)*deriv (H x) y-4*(x+y)*H x y)

theorem analyticJet {f:ℂ→ℂ} {x:ℂ} (hf:AnalyticAt ℂ f x) :
    Jet f x (deriv f x) (deriv (deriv f) x) :=
  ⟨hf.differentiableAt.hasDerivAt,hf.deriv.differentiableAt.hasDerivAt,
    Complex.analyticAt_iff_eventually_differentiableAt.mp hf⟩

theorem square_jet (c x:ℂ) : Jet (fun t:ℂ ↦ (t*c)^2) x (2*x*c^2) (2*c^2) := by
  have D (z:ℂ) : HasDerivAt (fun t:ℂ ↦ (t*c)^2) (2*z*c^2) z := by
    apply (((hasDerivAt_id z).mul_const c).pow 2).congr_deriv; simp; ring
  have D2 : HasDerivAt (fun t:ℂ ↦ 2*t*c^2) (2*c^2) x := by simpa using
    (((hasDerivAt_id x).const_mul 2).mul_const (c^2))
  exact ⟨D x,D2.congr_of_eventuallyEq (Eventually.of_forall (fun z ↦ (D z).deriv)),
    Eventually.of_forall (fun z ↦ (D z).differentiableAt)⟩

theorem twisted_casimir (H:ℂ→ℂ→ℂ) {x y:ℂ} (ne:x≠y)
    (X:AnalyticAt ℂ (fun t ↦ H t y) x) (Y:AnalyticAt ℂ (H x) y) :
    2*halfCasimir 0 0 (fun z w ↦ (z*w)^2*H z w) x y=(x*y)^2*reducedC2 H x y := by
  have j:=(square_jet y x).mul (analyticJet X)
  have s : Jet (fun t:ℂ ↦ (x*t)^2) y (2*y*x^2) (2*x^2) := by
    simpa only [mul_comm x] using square_jet x y
  have k:=s.mul (analyticJet Y)
  unfold reducedC2 halfCasimir
  rw [j.first.deriv,j.second.deriv,k.first.deriv,k.second.deriv]
  unfold col; field_simp [sub_ne_zero.mpr ne] <;> ring

theorem casimir_germ {F G:ℂ→ℂ→ℂ} {x y:ℂ}
    (h:(fun t ↦ F t y)=ᶠ[𝓝 x](fun t ↦ G t y)) (k:F x=ᶠ[𝓝 y]G x) :
    halfCasimir 0 0 F x y=halfCasimir 0 0 G x y := by
  unfold halfCasimir
  rw [show F x y=G x y from h.self_of_nhds,h.deriv_eq,h.deriv.deriv_eq,k.deriv_eq,k.deriv.deriv_eq]

theorem analytic_block_x {f g:ℂ→ℂ} {x y:ℂ} (ne:x≠y) (F:AnalyticAt ℂ f x) (G:AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun t ↦ block f g t y) x := by
  apply (diagonal_holomorphic y F G).congr
  filter_upwards [eventually_ne_nhds ne] with t ht using (diagonal_off f g ht)

#print axioms twisted_casimir
end AdS5CFT4.SUSY.Blocks
