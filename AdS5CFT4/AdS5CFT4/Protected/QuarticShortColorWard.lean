import AdS5CFT4.Protected.ColorQuarticCasimir

/-! In the genuine finite-rank conjugation-invariant sector, left
and right color Ward generators coincide. For a center-ground
state the contiguous quartic loop is N times the number operator
plus the alternating quartic loop. Thus the short SPO cubic has a
universal part and a genuine operator residue; it is not generally
proportional to the long-state Gram as charge two is. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset Real
open AdS5CFT4.Protected.TraceSplit (centerDeriv lap)
open AdS5CFT4.Protected.GiantHHL.Color (adjacent alternating euler euler_degree)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Protected.SingleParticle (invariantU)
open scoped Classical ComplexConjugate
variable {N p:ℕ}

theorem actual_adjacent_Ward(F:P N)(H:F.IsHomogeneous p)(hInv:invariantU F)(hCenter:centerDeriv F=0):
 adjacent F=C ((N:ℂ)*(p:ℂ))*F+alternating F:=by
 have E:LLColor F=LRColor F:=by
  unfold LLColor LRColor
  simp_rw [actual_color_Ward _ _ F H hInv]
 rw [LLColor_actual,LRColor_actual,hCenter,mul_zero,zero_add,euler_degree F H,smul_smul] at E
 rw [nsmul_eq_mul,show (N*p:ℕ)=N*p by rfl,Nat.cast_mul,show (N:P N)=C (N:ℂ) by simp,show (p:P N)=C (p:ℂ) by simp,←map_mul] at E
 exact E.symm

theorem actual_short_quartic_Ward(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)
 (hd:G.IsHomogeneous p)(hgInv:invariantU G):
 singleShortQuartic F G=4*(N:ℂ)*(p:ℂ)*Gaussian.inner F G+6*Gaussian.inner F (alternating G):=by
 rw [actual_singleShort_operator F G hf hg,actual_adjacent_Ward G hd hgInv hg,
   AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,inner_scalarR]
 ring

theorem physical_SPO4_residual(hN:4≤N)(F G:P N)(hf:centerDeriv F=0)(hg:centerDeriv G=0)
 (hdF:F.IsHomogeneous p)(hdG:G.IsHomogeneous p)(hInv:invariantU G)(hp:0<p)(lf:lap F=0):
 unitSPO4ShortMatrix F G=
 ((4*(N:ℂ)*(p:ℂ)-4*spoCoefficient N*(p:ℂ)*(p-1))*Gaussian.inner F G+
  6*Gaussian.inner F (alternating G))/
  (sqrt (4*((N:ℝ)^2-1)*((N:ℝ)^2-4)*((N:ℝ)^2-9)/((N:ℝ)^2+1)):ℂ):=by
 rw [unitSPO4ShortMatrix,shortSPOQuartic,actual_short_quartic_Ward F G hf hg hdG hInv,
   doubleShort_ground F G hf hg hdF hp lf,spo4ShortNorm_actual hN]
 ring

#print axioms actual_adjacent_Ward
#print axioms actual_short_quartic_Ward
#print axioms physical_SPO4_residual
end AdS5CFT4.Protected.OneBridge
