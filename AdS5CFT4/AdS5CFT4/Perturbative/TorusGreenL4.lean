import AdS5CFT4.Perturbative.TorusGreenFiniteQuartic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
/-! Genuine L4 convergence, even though the original two-dimensional
lattice coefficients are not assumed ℓ¹. The ℓ^(4/3) lattice estimate
and actual finite fourth moments control arbitrary finite tails. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real Complex MeasureTheory Filter Finset EisensteinSeries
open scoped UpperHalfPlane ENNReal Topology

instance : Fact (1 ≤ (4:ℝ≥0∞)):=⟨by norm_num⟩

def realGreenCoeff(z:ℍ)(k:Labels):ℝ:=z.im/(Real.pi*latticeNorm z k^2)

theorem realGreenCoeff_nonneg(z:ℍ)(k:Labels):0≤realGreenCoeff z k:=by
  unfold realGreenCoeff
  positivity

theorem realGreenCoeff_cast(z:ℍ)(k:Labels):(realGreenCoeff z k:ℂ)=greenCoeff z k:=rfl

theorem coeff_four_thirds(z:ℍ)(k:Labels):
    realGreenCoeff z k^(4/3:ℝ)=(z.im/Real.pi)^(4/3:ℝ)*latticeNorm z k^(-(8/3):ℝ):=by
  unfold realGreenCoeff
  rw [div_mul_eq_div_div,Real.div_rpow (by positivity) (by positivity)]
  rw [←Real.rpow_natCast (latticeNorm z k) 2,←Real.rpow_mul (show 0≤latticeNorm z k from norm_nonneg _)]
  norm_num
  rw [Real.rpow_neg (show 0≤latticeNorm z k from norm_nonneg _),div_eq_mul_inv]

theorem coeff_four_thirds_summable(z:ℍ):
    Summable fun k=>realGreenCoeff z k^(4/3:ℝ):=by
  have H:=EisensteinSeries.summable_one_div_norm_rpow (k:=8/3) (by norm_num)
  have D:Summable (fun k:Labels=>(z.im/Real.pi)^(4/3:ℝ)*(r z)^(-(8/3):ℝ)*‖k‖^(-(8/3):ℝ)):=
    H.mul_left _
  apply D.of_nonneg_of_le
  · intro k
    exact Real.rpow_nonneg (realGreenCoeff_nonneg z k) _
  · intro k
    rw [coeff_four_thirds,mul_assoc]
    exact mul_le_mul_of_nonneg_left (summand_bound z (k:=8/3) (by norm_num) k) (Real.rpow_nonneg (by positivity) _)

theorem lp4_norm_pow(f:Lp ℂ 4 cell):
    ‖f‖^4=∫ x,‖f x‖^4 ∂cell:=by
  rw [Lp.norm_def,(Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have H:0≤∫ x,‖f x‖^4 ∂cell:=integral_nonneg (fun x=>by positivity)
  norm_num [ENNReal.toReal_ofNat,Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg H _)]
  rw [←Real.rpow_natCast _ 4,←Real.rpow_mul H]
  norm_num

theorem partial4_norm_bound(z:ℍ)(s:Finset Labels):
    ‖partialAt 4 (realGreenCoeff z) s‖^4≤(∑ k∈s,realGreenCoeff z k^(4/3:ℝ))^3:=by
  rw [lp4_norm_pow]
  exact actual_fourth_bound _ _ (realGreenCoeff_nonneg z)

theorem green_l4_summable(z:ℍ):Summable (fun k=>greenCoeff z k • waveAt 4 k):=by
  rw [summable_iff_vanishing_norm]
  intro ε he
  have H:0<min 1 (ε^4):=lt_min (by norm_num) (pow_pos he _)
  obtain ⟨s,hs⟩:=
    summable_iff_vanishing_norm.mp (coeff_four_thirds_summable z) _ H
  refine ⟨s,?_⟩
  intro t ht
  have T:=hs t ht
  let X:=∑ k∈t,realGreenCoeff z k^(4/3:ℝ)
  have X0:0≤X:=sum_nonneg fun k hk=>Real.rpow_nonneg (realGreenCoeff_nonneg z k) _
  change ‖X‖<min 1 (ε^4) at T
  rw [Real.norm_eq_abs,abs_of_nonneg X0] at T
  have T1:=lt_of_lt_of_le T (min_le_left _ _)
  have T2:=lt_of_lt_of_le T (min_le_right _ _)
  have B:=partial4_norm_bound z t
  change ‖∑ k∈t,greenCoeff z k • waveAt 4 k‖^4≤X^3 at B
  have X3:X^3≤X:=by
    nlinarith [mul_nonneg X0 (mul_nonneg X0 (sub_nonneg.mpr T1.le)),
      mul_nonneg X0 (sub_nonneg.mpr T1.le)]
  by_contra! E
  have P:=pow_le_pow_left₀ he.le E 4
  exact (not_lt_of_ge (P.trans B)) (X3.trans_lt T2)

def green4(z:ℍ):Lp ℂ 4 cell:=∑' k,greenCoeff z k • waveAt 4 k
#print axioms green_l4_summable
end AdS5CFT4.Perturbative.Torus
