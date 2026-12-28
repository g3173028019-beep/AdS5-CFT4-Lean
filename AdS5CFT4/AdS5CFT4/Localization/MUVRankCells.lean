import AdS5CFT4.Localization.MUVLowering
import AdS5CFT4.Localization.DGWRankMass
import AdS5CFT4.Localization.DGWRankRadialIBP
/-! # Actual rank transitions N=2 and 3 for the full lattice cell
The degree-independent radial IBP pre-existing theorem is reused;
the contribution at the origin is checked independently.
-/
noncomputable section
open Complex Real UpperHalfPlane Matrix EisensteinSeries MeasureTheory Filter Set
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate
namespace AdS5CFT4.Localization.MUV
open IIBR4Lattice DGWLattice DGWRankLattice DGWRankPolynomial DGWRankHeat DGWRankRadialIBP DGWRankMass

theorem localDown_zero(n:ℕ)(x y:ℝ):localDown n 0 x y=0:=by
  unfold localDown
  rw [radialX_zero,radialY_zero,radial_zero]
  norm_num
theorem localDown_heat{n:ℕ}(N:2≤n)(v:Lattice)(V:v≠0)(x y:ℝ)(Y:0 < y):
    localDown n v x y=(((cost (point x y Y) v)^2*heat n 2 (cost (point x y Y) v)+
      2*(cost (point x y Y) v)*heat n 1 (cost (point x y Y) v)):ℝ):=by
  let u:=cost (point x y Y) v
  have U:=cost_ne (point x y Y) v V
  have F(t:ℝ):chi (v 1) (v 0) t x y=(u*t:ℝ):=by
    rw [actual_chi];have E:=cost_real (point x y Y) v t
    change u*t=Q (v 1) (v 0) t x y at E
    rw [←E]
  rw [local_down_integral N v x y Y]
  have H:IntegrableOn (fun t↦(u^2*DGWRankHeat.integrand n 2 u t)+(2*u)*DGWRankHeat.integrand n 1 u t) (Ioi (0:ℝ)):=
    ((heat_i N 2 U).const_mul _).add ((heat_i N 1 U).const_mul _)
  have E:(∫t in Ioi (0:ℝ),(u^2*DGWRankHeat.integrand n 2 u t)+(2*u)*DGWRankHeat.integrand n 1 u t)=
      u^2*heat n 2 u+2*u*heat n 1 u:=by
    rw [integral_add ((heat_i N 2 U).const_mul _) ((heat_i N 1 U).const_mul _),integral_const_mul,integral_const_mul]
    rfl
  have I:(∫t in Ioi (0:ℝ),(B n t:ℂ)*(chi (v 1) (v 0) t x y^2-2*chi (v 1) (v 0) t x y)*cell 0 (v 1) (v 0) t x y)=
      (∫t in Ioi (0:ℝ),((u^2*DGWRankHeat.integrand n 2 u t+(2*u)*DGWRankHeat.integrand n 1 u t:ℝ):ℂ)):=by
    apply integral_congr_ae;filter_upwards with t
    unfold cell DGWRankHeat.integrand
    simp only [pow_zero,one_mul,F,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_exp]
    norm_num;ring
  rw [I,integral_complex_ofReal,E]

theorem local_rank23(v:Lattice)(x y:ℝ)(Y:0 < y):
    localDown 2 v x y=2*radialXY 3 0 v x y-6*radialXY 2 0 v x y:=by
  by_cases V:v=0
  · subst v;rw [localDown_zero,radial_zero,radial_zero,mass3,mass2];norm_num
  rw [localDown_heat (by decide) v V x y Y,rank23_cell (cost_ne (point x y Y) v V)]
  simp_rw [radial_real _ _ v x y Y,radial_zero_weight]
  simp [V] <;>push_cast <;>ring

theorem local_rank34(v:Lattice)(x y:ℝ)(Y:0 < y):
    localDown 3 v x y=6*radialXY 4 0 v x y-16*radialXY 3 0 v x y+12*radialXY 2 0 v x y:=by
  by_cases V:v=0
  · subst v;rw [localDown_zero,radial_zero,radial_zero,radial_zero,mass4,mass3,mass2];norm_num
  rw [localDown_heat (by decide) v V x y Y,rank34_cell (cost_ne (point x y Y) v V)]
  simp_rw [radial_real _ _ v x y Y,radial_zero_weight]
  simp [V] <;>push_cast <;>ring
#print axioms local_rank23
#print axioms local_rank34
end AdS5CFT4.Localization.MUV
