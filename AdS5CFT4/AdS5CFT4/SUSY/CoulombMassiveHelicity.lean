import AdS5CFT4.SUSY.TensorTorusDiracRead
import AdS5CFT4.SUSY.TensorTorusSpinorRotation
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! Actual chiral and antichiral 6d massless spinor
factorizations restricted to nonzero 4d central charge
η on the Coulomb branch. This is the six-dimensional
(1,1) maximally supersymmetric Yang--Mills spinor-
helicity uplift of the 4d half-BPS W boson, NOT the
distinct chiral (2,0) tensor multiplet dynamics.
Kinematic source: Cheung--O'Connell 0902.0981 App.A;
Dennen--Huang--Siegel 0910.2688 §2; 1405.7248 §7.
Our mostly-plus momentum and Weyl ordering were
independently measured in TensorTorusSpinorClifford.
No additional spacetime in the original 4d Coulomb
branch: an auxiliary signed central-charge momentum
with collinear charges is used to package its amplitudes.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.CoulombHelicity
open AdS5CFT4.SUSY.TensorSpin

abbrev Lambda:=Matrix (Fin 4) (Fin 2) ℂ
def chart(P:Bispinor)(r:ℂ):Lambda:=
 !![r,0;0,r;-P 1 0/r,P 0 0/r;-P 1 1/r,P 0 1/r]
def bracket(L:Lambda):M4:=L*eps2*Lᵀ
theorem actual_chart_factor(P:Bispinor)(r:ℂ)(H:r≠0):
 bracket (chart P r)=skew (r^2) (P 0 0) (P 0 1) (P 1 0) (P 1 1) (P.det/r^2):=by
 unfold bracket
 rw [Matrix.det_fin_two]
 ext a b
 fin_cases a <;>fin_cases b <;>
 simp [chart,eps2,skew,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
 field_simp [H] <;>ring
def dualCross(p:Momentum6):Bispinor:= -(adjPauli p.p)ᵀ
theorem actual_dual_cross(p:Momentum6):dual (z6 p)=
 skew (etaBar p) (dualCross p 0 0) (dualCross p 0 1) (dualCross p 1 0) (dualCross p 1 1) (eta p):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [dual,z6,skew,dualCross,adjPauli]
lemma dual_cross_det(p:Momentum6):(dualCross p).det=(pauli p.p).det:=by
 rw [Matrix.det_fin_two,Matrix.det_fin_two]
 simp [dualCross,adjPauli];ring
theorem actual_chiral_factor(p:Momentum6)(r:ℂ)(R:r^2=eta p)(H:eta p≠0)(N:sq6 p=0):
 bracket (chart (pauli p.p) r)=z6 p:=by
 have U:r≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at R;exact H R.symm
 rw [actual_chart_factor _ r U,R,det_relation p N]
 unfold z6
 rw [mul_div_cancel_left₀ _ H]
theorem actual_antichiral_factor(p:Momentum6)(r:ℂ)(R:r^2=etaBar p)(H:etaBar p≠0)(N:sq6 p=0):
 bracket (chart (dualCross p) r)=dual (z6 p):=by
 have U:r≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at R;exact H R.symm
 rw [actual_chart_factor _ r U,R,dual_cross_det,det_relation p N,actual_dual_cross]
 rw [mul_div_cancel_right₀ _ H]
theorem actual_two_frames(p:Momentum6)(H:eta p≠0)(N:sq6 p=0):
 ∃L T:Lambda,bracket L=z6 p∧bracket T=dual (z6 p):=by
 obtain ⟨r,R⟩:=IsAlgClosed.exists_pow_nat_eq (eta p) (n:=2) (by decide)
 obtain ⟨s,S⟩:=IsAlgClosed.exists_pow_nat_eq (etaBar p) (n:=2) (by decide)
 have B:etaBar p≠0:=by
  rw [conjugate_eta]
  exact star_ne_zero.mpr H
 exact ⟨chart (pauli p.p) r,chart (dualCross p) s,
  actual_chiral_factor p r R H N,actual_antichiral_factor p s S B N⟩
#print axioms actual_chart_factor
#print axioms actual_two_frames
end AdS5CFT4.SUSY.CoulombHelicity
