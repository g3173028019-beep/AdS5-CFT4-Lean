import AdS5CFT4.Localization.RankThetaUnfold
import AdS5CFT4.Localization.RankThetaPoisson
/-! # Exact axion zero Fourier mode of the original arbitrary-rank theta candidate
This is the integral over one actual axion period of the entire convergent
signed lattice function, including the literal zero-vector contribution.
The nonhorizontal rows unfold to the exact Gaussian Schwinger partner;
the horizontal row is the true Poisson partner. The independently verified
all-rank perturbative localization measure is recovered at every y>0.
Charged instanton coefficients and the full interacting correlator are
separate physical identification problems.
-/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.RankTheta
open DGWRankLattice JointHermite MassKernel

theorem orbit{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):
    actualMean n y Y=(1/2)*radialMass n+(1/2)*(axis n y+sqrt y*∑'d:ℤ,V n (π*y*(d:ℝ)^2)):=by
  have A(c:ℤ):(∫x,line n y c x ∂unit)=(if c=0 then axis n y else 0)+sqrt y*V n (π*y*(c:ℝ)^2):=by
    by_cases C:c=0
    · subst c
      have E:line n y 0=(fun _↦axis n y):=by funext x;simp [line,axis]
      rw [E]
      simp [V_zero N,unit,IIBR4Constant.unit,Measure.real,Real.volume_Ioc]
    · rw [line_unfold N Y C,if_neg C,zero_add]
  rw [project N y Y,row_group N y Y]
  simp_rw [A,radialMass]
  rw [Summable.tsum_add (hasSum_ite_eq _ _).summable ((V_sum N Y).mul_left _),tsum_ite_eq,tsum_mul_left]

theorem mean_vertical{n:ℕ}(N:2≤n)(y:ℝ)(Y:0<y):
    actualMean n y Y=DGWRankBorelDictionary.vertical n y:=by
  have A:=horizontal N Y
  rw [orbit N y Y]
  unfold DGWRankBorelDictionary.vertical
  have S:(∑'d:ℤ,V n (π*y*(d:ℝ)^2))=2*∑'j:ℕ,V n (π*y*(p j)^2):=by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun d↦by simp) (V_sum N Y)]
    simp only [Int.cast_zero,zero_pow (by decide:2≠0),mul_zero,V_zero N,zero_add,Int.cast_natCast]
    rw [tsum_pnat_eq_tsum_succ (f:=fun k:ℕ↦V n (π*y*(k:ℝ)^2))]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    apply congrArg (fun x:ℝ↦2*x)
    apply tsum_congr
    intro j
    apply congrArg (V n)
    unfold p
    push_cast
    ring
  rw [S] at A ⊢
  linarith only [A]

theorem complete_zero_Fourier(n:ℕ){y:ℝ}(Y:0<y):
    (∫x in (0:ℝ)..1,rankTheta (n+2) (IIBR4Lattice.point x y Y))=
      measuredJ n (1/(2*sqrt (π*y))) := by
  change actualMean (n+2) y Y=_
  rw [mean_vertical (by omega),←GapRank.actual_vertical_Jacobi n Y]

#print axioms orbit
#print axioms complete_zero_Fourier
end AdS5CFT4.Localization.RankTheta
