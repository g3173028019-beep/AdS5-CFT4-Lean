import AdS5CFT4.Localization.RankThetaChargedExact
import AdS5CFT4.Localization.MUVSeed
/-! # True continuity and reflection of the original arbitrary-rank axion function
The independently verified actual all-rank weight-zero lattice derivative
gives continuity. The original absolute row sum, integer period and true
reflection give zero actual sine projections, not a formal Fourier ansatz.
-/
noncomputable section
open Real MeasureTheory Filter Set Function Matrix UpperHalfPlane
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice DGWLattice IIBR4Lattice

def axion(n:ℕ)(y:ℝ)(Y:0<y)(x:ℝ):ℝ:=rankTheta n (point x y Y)
theorem axion_complex_cont{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):Continuous (fun x↦(axion n y Y x:ℂ)):=by
  have H:Continuous (fun x↦MUV.Wxy n 0 x y):=
    continuous_iff_continuousAt.mpr (fun x↦(MUV.actual_x N 0 x y Y).continuousAt)
  apply H.congr
  intro x
  rw [MUV.W_real n 0 x y Y,MUV.seed N]
  rfl

theorem axion_cont{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):Continuous (axion n y Y):=by
  convert Complex.continuous_re.comp (axion_complex_cont N y Y) using 1
  funext x
  rfl

theorem axion_rows{n:ℕ}(N:2≤n)(y x:ℝ)(Y:0<y):
    axion n y Y x=(1/2)*(∫t in Ioi (0:ℝ),DGWRankPolynomial.B n t)+1/2*∑'c:ℤ,line n y c x:=by
  have S:Summable (fun v:Lattice↦rankCell n (cost (point x y Y) v)):=
    .of_norm (by simpa only [Real.norm_eq_abs] using DGWRankLattice.absolute N (point x y Y))
  have A:Summable (fun a:ℤ×ℤ↦rankCell n (cost (point x y Y) ![a.1,a.2])):=by
    have L:=S.comp_injective (finTwoArrowEquiv ℤ).symm.injective
    simpa only [finTwoArrowEquiv_symm_apply,Function.comp_def] using L
  have E:(∑'v:Lattice,rankCell n (cost (point x y Y) v))=
      ∑'a:ℤ×ℤ,rankCell n (cost (point x y Y) ![a.1,a.2]):=by
    have L:=(finTwoArrowEquiv ℤ).symm.tsum_eq (fun v:Lattice↦rankCell n (cost (point x y Y) v))
    simpa only [finTwoArrowEquiv_symm_apply] using L.symm
  unfold axion rankTheta
  rw [E,A.tsum_prod]
  simp_rw [coordinates n Y x]
  rfl

theorem axion_period{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):Periodic (axion n y Y) 1:=by
  intro x
  rw [axion_rows N,axion_rows N]
  congr 2
  apply tsum_congr
  intro c
  exact line_period n y c x

theorem even_line(n:ℕ)(y:ℝ)(c:ℤ)(x:ℝ):line n y c (-x)=line n y c x:=by
  unfold line periodize
  nth_rw 1 [←tsum_comp_neg]
  apply tsum_congr
  intro d
  unfold w
  push_cast
  congr 2 <;>ring

theorem axion_reflected{n:ℕ}(N:2≤n)(y x:ℝ)(Y:0<y):axion n y Y (1-x)=axion n y Y x:=by
  rw [show 1-x=(-x)+1 by ring,axion_period N y Y (-x),axion_rows N,axion_rows N]
  simp_rw [even_line]

theorem axion_sine_zero{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y)(k:ℤ):
    (∫x:ℝ,sin (2*π*(k:ℝ)*x)*axion n y Y x ∂unit)=0:=by
  let f:=fun x:ℝ↦sin (2*π*(k:ℝ)*x)*axion n y Y x
  have R:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  have S(x:ℝ):f (1-x)= -f x:=by
    unfold f
    rw [axion_reflected N y x Y,show 2*π*(k:ℝ)*(1-x)=(k:ℝ)*(2*π)-2*π*(k:ℝ)*x by ring,sin_int_mul_two_pi_sub]
    ring
  simp_rw [S] at R
  rw [intervalIntegral.integral_neg,sub_self,sub_zero] at R
  change (∫x:ℝ,f x ∂unit)=0
  rw [←intervalIntegral.integral_of_le zero_le_one]
  linarith
#print axioms axion_cont
#print axioms axion_sine_zero
end AdS5CFT4.Localization.RankTheta
