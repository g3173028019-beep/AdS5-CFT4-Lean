import AdS5CFT4.Localization.RectangleThetaSum
import AdS5CFT4.Localization.DGWRankMass
/-! # Genuine continuous even-periodic SU(2) theta function
Reuse the independently proved weight-zero full-lattice derivative
to obtain continuity, with the literal B₂ mass normalization.
The original absolutely convergent rows give periodicity and
reflection, hence every actual sine projection is zero.
-/
noncomputable section
open Real MeasureTheory Filter Set Function Matrix UpperHalfPlane
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open DGWLattice IIBR4Lattice

def axion(y:ℝ)(Y:0 < y)(x:ℝ):ℝ:=theta (point x y Y)

theorem rank2_theta(z:ℍ):DGWRankLattice.rankTheta 2 z=theta z:=by
  unfold DGWRankLattice.rankTheta theta
  rw [DGWRankMass.mass2]
  have E(v:Lattice):DGWRankLattice.rankCell 2 (cost z v)=cell (cost z v):=by
    unfold DGWRankLattice.rankCell cell
    simp_rw [DGWRankExamples.B2]
  simp_rw [E]
  ring

theorem axion_complex_cont(y:ℝ)(Y:0 < y):Continuous (fun x↦(axion y Y x:ℂ)):=by
  have H:Continuous (fun x↦MUV.Wxy 2 0 x y):=
    continuous_iff_continuousAt.mpr (fun x↦(MUV.actual_x (by decide:2 ≤ (2:ℕ)) 0 x y Y).continuousAt)
  apply H.congr
  intro x
  rw [MUV.W_real 2 0 x y Y,MUV.seed (by decide:2 ≤ (2:ℕ)),rank2_theta]
  rfl

theorem axion_cont(y:ℝ)(Y:0 < y):Continuous (axion y Y):=by
  convert Complex.continuous_re.comp (axion_complex_cont y Y) using 1
  funext x; rfl

theorem axion_rows(y x:ℝ)(Y:0 < y):
    axion y Y x=1/4+1/2*∑'c:ℤ,line y c x:=by
  have S:Summable (fun v:Lattice↦cell (vcost y x Y v)):=
    .of_norm (by simpa only [Real.norm_eq_abs,vcost] using DGWLattice.absolute (point x y Y))
  have A:Summable (fun a:ℤ×ℤ↦cell (vcost y x Y ![a.1,a.2])):=by
    have L:=S.comp_injective (finTwoArrowEquiv ℤ).symm.injective
    simpa only [finTwoArrowEquiv_symm_apply,Function.comp_def] using L
  have E:(∑'v:Lattice,cell (vcost y x Y v))=∑'a:ℤ×ℤ,cell (vcost y x Y ![a.1,a.2]):=by
    have L:=(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v:Lattice↦cell (vcost y x Y v))
    simpa only [finTwoArrowEquiv_symm_apply] using L.symm
  unfold axion theta
  change 1/4+1/2*(∑'v,cell (vcost y x Y v))=_
  rw [E,A.tsum_prod]
  simp_rw [row_cell y x Y]
  rfl

theorem axion_period(y:ℝ)(Y:0 < y):Periodic (axion y Y) 1:=by
  intro x
  rw [axion_rows,axion_rows]
  congr 2
  apply tsum_congr
  intro c
  exact line_period y c x

theorem even_line(y:ℝ)(c:ℤ)(x:ℝ):line y c (-x)=line y c x:=by
  unfold line periodize
  nth_rw 1 [←tsum_comp_neg]
  apply tsum_congr
  intro d
  unfold w hcost
  push_cast
  congr 2 <;>ring

theorem axion_reflected(y x:ℝ)(Y:0 < y):axion y Y (1-x)=axion y Y x:=by
  rw [show 1-x=(-x)+1 by ring,axion_period y Y (-x),axion_rows,axion_rows]
  simp_rw [even_line]

theorem axion_sine_zero(y:ℝ)(Y:0 < y)(n:ℤ):
    (∫x:ℝ,sin (2*π*(n:ℝ)*x)*axion y Y x ∂unit)=0:=by
  let f:=fun x:ℝ↦sin (2*π*(n:ℝ)*x)*axion y Y x
  have R:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  have S(x:ℝ):f (1-x)= -f x:=by
    unfold f
    rw [axion_reflected y x Y,show 2*π*(n:ℝ)*(1-x)=(n:ℝ)*(2*π)-2*π*(n:ℝ)*x by ring,
      sin_int_mul_two_pi_sub]
    ring
  simp_rw [S] at R
  rw [intervalIntegral.integral_neg,sub_self,sub_zero] at R
  change (∫x:ℝ,f x ∂unit)=0
  rw [←intervalIntegral.integral_of_le zero_le_one]
  linarith
#print axioms axion_cont
#print axioms axion_sine_zero
end AdS5CFT4.Localization.RectangleBorel
