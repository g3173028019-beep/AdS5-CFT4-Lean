import AdS5CFT4.Localization.VacuumStripMath
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
open Real Set Filter MeasureTheory Matrix
open scoped Topology
namespace AdS5CFT4.Moduli.DInstantonWilsonExact
open AdS5CFT4.Localization.VacuumStripMath
noncomputable section
/-- a=Q Z⁴ and t=z/Z. Literal worldsheet string-frame scaled Gram. 
Physical source is continued Euclidean complex-axion D3/D(-1).
No quantum confining dynamics asserted. -/
def f(a t:ℝ):ℝ:=sqrt (1+a*t^4)
def Gram(a t p:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=f a t • pullbackMetric t p
def area(a t p:ℝ):ℝ:=sqrt (Gram a t p).det
def bs(a t:ℝ):ℝ:=f a 1*turnSlope t
lemma fp {a:ℝ}(ha:0≤a)(t:ℝ):0<f a t:=by unfold f;positivity
lemma f2 {a:ℝ}(ha:0≤a)(t:ℝ):(f a t)^2=1+a*t^4:=Real.sq_sqrt (by positivity)
theorem actual_area {a t:ℝ}(ha:0≤a)(ht:0<t)(p:ℝ):
 area a t p=f a t*(sqrt (1+p^2)/t^2):=by
 unfold area Gram
 rw [Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (sq_nonneg _),sqrt_sq (fp ha _).le]
 change _*areaDensity t p=_
 rw [induced_area ht]
theorem actual_branch_sqrt{a t:ℝ}(ha:0≤a)(ht:t∈Ioo (0:ℝ) 1):
 sqrt (1+bs a t^2)=f a t/sqrt (1-t^4):=by
 have d:=sqrt_pos.mpr (turnPositive ht)
 apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (fp ha t).le d.le)).mp
 rw [sq_sqrt (by positivity),div_pow,f2 ha,sq_sqrt (turnPositive ht).le]
 unfold bs turnSlope
 rw [mul_pow,div_pow,f2 ha,sq_sqrt (turnPositive ht).le,one_pow,mul_one]
 field_simp [(turnPositive ht).ne'] <;>ring
theorem actual_momentum{a t:ℝ}(ha:0≤a)(ht:t∈Ioo (0:ℝ) 1):
 (f a t/t^2)*bs a t/sqrt (1+bs a t^2)=f a 1:=by
 rw [actual_branch_sqrt ha ht]
 unfold bs turnSlope
 field_simp [(fp ha t).ne',ht.1.ne',(sqrt_pos.mpr (turnPositive ht)).ne'] <;>ring
theorem actual_density_split{a t:ℝ}(ha:0≤a)(ht:t∈Ioo (0:ℝ) 1):
 area a t (bs a t)=areaDensity t (turnSlope t)+a*turnSlope t:=by
 have d:=sqrt_pos.mpr (turnPositive ht)
 have H:=actual_branch_sqrt (a:=0) (by norm_num) ht
 simp [bs,f] at H
 rw [actual_area ha ht.1,actual_branch_sqrt ha ht,induced_area ht.1,H]
 unfold turnSlope
 rw [show f a t*(f a t/sqrt (1-t^4)/t^2)=(f a t)^2/(sqrt (1-t^4)*t^2) by ring,f2 ha]
 field_simp [d.ne',ht.1.ne'] <;>ring
theorem physical_area_scale{Q Z t:ℝ}(Q0:0≤Q)(Zp:0<Z)(tp:0<t)(p:ℝ):
 area Q (Z*t) p=area (Q*Z^4) t p/Z^2:=by
 rw [actual_area Q0 (mul_pos Zp tp),actual_area (show 0≤Q*Z^4 by positivity) tp]
 have H:f Q (Z*t)=f (Q*Z^4) t:=by unfold f;congr 1;ring
 rw [H];field_simp [Zp.ne',tp.ne'] <;>ring
#print axioms actual_area
#print axioms actual_momentum
#print axioms actual_density_split
#print axioms physical_area_scale
end
end AdS5CFT4.Moduli.DInstantonWilsonExact
