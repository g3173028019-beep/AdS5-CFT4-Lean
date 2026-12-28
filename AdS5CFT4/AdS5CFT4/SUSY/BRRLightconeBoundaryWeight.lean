import AdS5CFT4.SUSY.BRRLightconeShortHigh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The actual central-charge-independent long lightcone boundary weight.
Its small-coordinate lower power is proved by literal log derivatives
and real monotonicity, not by a formal asymptotic or cancellation of
protected exchanges inferred from representation labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.PositiveCrossing
open Real Set Filter PositiveLightcone
open scoped Topology

def longBoundary(x:ℝ):ℝ:=x^2/(1-x)^2+2*(3*x+(3-x)*log (1-x))/(1-x)

def edgeNumerator(x:ℝ):ℝ:=6*x-5*x^2+2*(3-4*x+x^2)*log (1-x)
def edgeJet1(x:ℝ):ℝ:=4*((x-2)*log (1-x)-2*x)
def edgeJet2(x:ℝ):ℝ:=4*(log (1-x)+x/(1-x))
def edgeJet3(x:ℝ):ℝ:=4*x/(1-x)^2

lemma actual_edgeNumerator(x:ℝ)(X:x∈UnitOpen):longBoundary x=edgeNumerator x/(1-x)^2:=by
  unfold longBoundary edgeNumerator
  field_simp [show (1:ℝ)-x≠0 by linarith [X.2]]
  ring

lemma actual_brr_long_boundary(x:ℝ)(X:x∈UnitOpen):
    x^2/(1-x)^2*(1-(1-x)^2*shortHighLead x)=longBoundary x:=by
  unfold shortHighLead longBoundary
  have U:1-x≠0:=by linarith [X.2]
  have W:x-1≠0:=by linarith [X.2]
  field_simp [X.1.ne',U,W] <;> ring

lemma actual_edgeJet0(x:ℝ)(X:x<1):HasDerivAt edgeNumerator (edgeJet1 x) x:=by
  have A:=(((hasDerivAt_id x).const_mul (6:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul (5:ℝ)))
  have B:=(((hasDerivAt_const x (3:ℝ)).sub ((hasDerivAt_id x).const_mul (4:ℝ))).add ((hasDerivAt_id x).pow 2)).const_mul (2:ℝ)
  convert A.add (B.mul (actual_log_jet X)) using 1
  · rfl
  · unfold edgeJet1
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq,mul_one,pow_one]
    field_simp [show (1:ℝ)-x≠0 by linarith]
    ring

lemma actual_edgeJet1(x:ℝ)(X:x<1):HasDerivAt edgeJet1 (edgeJet2 x) x:=by
  have A:=(((hasDerivAt_id x).sub_const 2).mul (actual_log_jet X)).sub ((hasDerivAt_id x).const_mul (2:ℝ))
  convert A.const_mul (4:ℝ) using 1
  · funext y;simp [edgeJet1]
  · unfold edgeJet2
    simp only [id_eq,mul_one,one_mul]
    field_simp [show (1:ℝ)-x≠0 by linarith]
    ring

lemma actual_edgeJet2(x:ℝ)(X:x<1):HasDerivAt edgeJet2 (edgeJet3 x) x:=by
  have B:HasDerivAt (fun y:ℝ=>1-y) (-1) x:=(hasDerivAt_id x).const_sub 1
  convert ((actual_log_jet X).add ((hasDerivAt_id x).div B (by linarith))).const_mul (4:ℝ) using 1
  · funext y;simp [edgeJet2]
  · unfold edgeJet3
    simp only [id_eq,mul_one,one_mul,mul_neg]
    field_simp [show (1:ℝ)-x≠0 by linarith] <;> ring

lemma actual_nonneg_from_unit_deriv(f f':ℝ→ℝ)
    (D:∀t<1,HasDerivAt f (f' t) t)(P:∀t∈Ico (0:ℝ) 1,0≤f' t)(Z:f 0=0)
    (x:ℝ)(X:x∈Ico (0:ℝ) 1):0≤f x:=by
  have M:MonotoneOn f (Icc 0 x):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro t ht
      exact (D t (ht.2.trans_lt X.2)).continuousAt.continuousWithinAt
    · intro t ht
      exact (D t ((interior_subset ht).2.trans_lt X.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have H:t∈Icc 0 x:=interior_subset ht
      rw [(D t (H.2.trans_lt X.2)).deriv]
      exact P t ⟨H.1,H.2.trans_lt X.2⟩
  simpa [Z] using M ⟨le_rfl,X.1⟩ ⟨X.1,le_rfl⟩ X.1

theorem actual_edgeNumerator_lower(x:ℝ)(X:x∈Ico (0:ℝ) 1):x^4/6≤edgeNumerator x:=by
  have P3 (y:ℝ)(Y:y∈Ico (0:ℝ) 1):0≤edgeJet3 y-4*y:=by
    unfold edgeJet3
    have A:0<(1-y)^2:=sq_pos_of_pos (by linarith [Y.2])
    have B:(1-y)^2≤1:=by nlinarith [Y.1,Y.2]
    have P:0≤4*y:=by positivity [Y.1]
    exact sub_nonneg.mpr ((le_div_iff₀ A).mpr (mul_le_of_le_one_right P B))
  have D2 (y:ℝ)(Y:y<1):HasDerivAt (fun t=>edgeJet2 t-2*t^2) (edgeJet3 y-4*y) y:=by
    convert (actual_edgeJet2 y Y).sub (((hasDerivAt_id y).pow 2).const_mul (2:ℝ)) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  have P2:=actual_nonneg_from_unit_deriv _ _ D2 P3 (by norm_num [edgeJet2])
  have D1 (y:ℝ)(Y:y<1):HasDerivAt (fun t=>edgeJet1 t-(2/3)*t^3) (edgeJet2 y-2*y^2) y:=by
    convert (actual_edgeJet1 y Y).sub (((hasDerivAt_id y).pow 3).const_mul (2/3:ℝ)) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  have P1:=actual_nonneg_from_unit_deriv _ _ D1 P2 (by norm_num [edgeJet1])
  have D0 (y:ℝ)(Y:y<1):HasDerivAt (fun t=>edgeNumerator t-t^4/6) (edgeJet1 y-(2/3)*y^3) y:=by
    convert (actual_edgeJet0 y Y).sub (((hasDerivAt_id y).pow 4).div_const 6) using 1
    · funext t;simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · norm_num [id_eq];ring
  exact sub_nonneg.mp (actual_nonneg_from_unit_deriv _ _ D0 P1 (by norm_num [edgeNumerator]) x X)

theorem actual_long_boundary_positive(x:ℝ)(X:x∈UnitOpen):x^4/6≤longBoundary x:=by
  have A:=actual_edgeNumerator_lower x ⟨X.1.le,X.2⟩
  have B:(1-x)^2≤1:=by nlinarith [X.1,X.2]
  have E:0< (1-x)^2:=sq_pos_of_pos (by linarith [X.2])
  rw [actual_edgeNumerator x X]
  apply (le_div_iff₀ E).mpr
  exact (mul_le_of_le_one_right (by positivity :0≤x^4/6) B).trans A

#print axioms actual_brr_long_boundary
#print axioms actual_edgeJet2
#print axioms actual_long_boundary_positive
end AdS5CFT4.SUSY.PositiveCrossing
