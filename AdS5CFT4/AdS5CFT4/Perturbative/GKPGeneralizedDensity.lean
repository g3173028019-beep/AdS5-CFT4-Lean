import AdS5CFT4.Perturbative.GKPGeneralizedModes
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Genuine source graded frequency density, two mixed bosons,
two transverse AdS bosons, four sphere bosons and eight fermions,
with physical GS/ghost mode count from hep-th/0611269 (2.26).
The actual homogeneous determinant's mixed root is used. Prove
pointwise negativity and an explicit integrable ultraviolet bound
without separating divergent vacuum-energy terms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Generalized
open Real MeasureTheory Set
open scoped Interval

def rad(u p:ℝ):ℝ:=√(p^2+4-4*u^2)
def adS(u p:ℝ):ℝ:=√(p^2+2-u^2)
def sphere(u p:ℝ):ℝ:=√(p^2+u^2)
def fermion(p:ℝ):ℝ:=√(p^2+1)
def graded(u p:ℝ):ℝ:=mixedFreq u p+2*adS u p+4*sphere u p-8*fermion p

theorem rad_sq(u p:ℝ)(U:u^2≤1):(rad u p)^2=p^2+4-4*u^2:=
  sq_sqrt (by nlinarith [sq_nonneg p])
theorem adS_sq(u p:ℝ)(U:u^2≤1):(adS u p)^2=p^2+2-u^2:=
  sq_sqrt (by nlinarith [sq_nonneg p])
theorem sphere_sq(u p:ℝ):(sphere u p)^2=p^2+u^2:=sq_sqrt (by positivity)
theorem fermion_sq(p:ℝ):(fermion p)^2=p^2+1:=sq_sqrt (by positivity)

theorem mixed_square(u p:ℝ)(P:0≤p)(U:u^2≤1):
    (mixedFreq u p)^2=2*p^2+4+2*p*rad u p:=by
  rw [mixed_shape _ _ P U,mixedShape,sq_sqrt (by positivity)]
  change 4*u^2+(p+rad u p)^2=_
  nlinarith only [rad_sq u p U]

theorem rad_ge_p(u p:ℝ)(P:0≤p)(U:u^2≤1):p≤rad u p:=by
  apply (sq_le_sq₀ P (sqrt_nonneg _)).mp
  change p^2≤(rad u p)^2
  rw [rad_sq u p U]
  linarith

theorem adS_ge_p(u p:ℝ)(P:0≤p)(U:u^2≤1):p≤adS u p:=by
  apply (sq_le_sq₀ P (sqrt_nonneg _)).mp
  change p^2≤(adS u p)^2
  rw [adS_sq u p U]
  linarith

theorem sphere_ge_p(u p:ℝ)(P:0≤p):p≤sphere u p:=by
  apply (sq_le_sq₀ P (sqrt_nonneg _)).mp
  change p^2≤(sphere u p)^2
  rw [sphere_sq]
  nlinarith [sq_nonneg u]

theorem fermion_ge_p(p:ℝ)(P:0≤p):p≤fermion p:=by
  apply (sq_le_sq₀ P (sqrt_nonneg _)).mp
  change p^2≤(fermion p)^2
  rw [fermion_sq]
  linarith

theorem mixed_le_ads(u p:ℝ)(P:0≤p)(U:u^2≤1):mixedFreq u p≤2*adS u p:=by
  apply (sq_le_sq₀ (by unfold mixedFreq;positivity) (by unfold adS;positivity)).mp
  rw [mixed_square u p P U,mul_pow,adS_sq u p U]
  nlinarith only [sq_nonneg (rad u p-p),rad_sq u p U]

theorem ordinary_concavity(u p:ℝ)(U:u^2≤1):adS u p+sphere u p≤2*fermion p:=by
  apply (sq_le_sq₀ (by unfold adS sphere;positivity) (by unfold fermion;positivity)).mp
  rw [mul_pow,fermion_sq]
  nlinarith only [sq_nonneg (adS u p-sphere u p),adS_sq u p U,sphere_sq u p]

theorem graded_nonpos(u p:ℝ)(P:0≤p)(U:u^2≤1):graded u p≤0:=by
  unfold graded
  linarith [mixed_le_ads u p P U,ordinary_concavity u p U]

theorem rad_diff_bound(u p:ℝ)(P:0<p)(U:u^2≤1):rad u p-p≤2/p:=by
  have A:0≤rad u p-p:=sub_nonneg.mpr (rad_ge_p u p P.le U)
  have R:(rad u p-p)*(rad u p+p)=4-4*u^2:=by nlinarith only [rad_sq u p U]
  have B:=mul_le_mul_of_nonneg_left (show 2*p≤rad u p+p by linarith [rad_ge_p u p P.le U]) A
  apply (le_div_iff₀ P).mpr
  nlinarith only [B,R,sq_nonneg u]

theorem mixed_deficit_bound(u p:ℝ)(P:0<p)(U:u^2≤1):
    2*adS u p-mixedFreq u p≤2/p^3:=by
  let D:=2*adS u p-mixedFreq u p
  have D0:0≤D:=sub_nonneg.mpr (mixed_le_ads u p P.le U)
  have D1:D*(2*adS u p+mixedFreq u p)=(rad u p-p)^2:=by
    unfold D
    nlinarith only [adS_sq u p U,mixed_square u p P.le U,rad_sq u p U]
  have H:2*p≤2*adS u p+mixedFreq u p:=by
    have M:0≤mixedFreq u p:=by unfold mixedFreq;positivity
    linarith [adS_ge_p u p P.le U]
  have R:=pow_le_pow_left₀ (sub_nonneg.mpr (rad_ge_p u p P.le U))
    (rad_diff_bound u p P U) 2
  change D≤_
  calc
    _≤(rad u p-p)^2/(2*p):=by
      apply (le_div_iff₀ (by positivity:0<2*p)).mpr
      rw [←D1]
      exact mul_le_mul_of_nonneg_left H D0
    _≤(2/p)^2/(2*p):=div_le_div_of_nonneg_right R (by positivity)
    _=_:=by field_simp [P.ne'] <;> ring

theorem ordinary_deficit_bound(u p:ℝ)(P:0<p)(U:u^2≤1):
    2*fermion p-adS u p-sphere u p≤1/(2*p^3):=by
  let A:=adS u p
  let B:=sphere u p
  let C:=fermion p
  let D:=2*C-A-B
  have AB:0≤A-B:=by
    apply sub_nonneg.mpr
    apply (sq_le_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp
    change (sphere u p)^2≤(adS u p)^2
    rw [sphere_sq,adS_sq u p U]
    linarith
  have J:(A-B)*(A+B)=2-2*u^2:=by unfold A B;nlinarith only [sphere_sq u p,adS_sq u p U]
  have P1:p≤A:=adS_ge_p u p P.le U
  have P2:p≤B:=sphere_ge_p u p P.le
  have P3:p≤C:=fermion_ge_p p P.le
  have R:A-B≤1/p:=by
    apply (le_div_iff₀ P).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (show 2*p≤A+B by linarith) AB,J,sq_nonneg u]
  have D0:0≤D:=by unfold D A B C;linarith [ordinary_concavity u p U]
  have D1:D*(2*C+A+B)=(A-B)^2:=by
    unfold D A B C
    nlinarith only [fermion_sq p,adS_sq u p U,sphere_sq u p]
  change D≤_
  calc
    _≤(A-B)^2/(2*p):=by
      apply (le_div_iff₀ (by positivity:0<2*p)).mpr
      rw [←D1]
      exact mul_le_mul_of_nonneg_left (by linarith) D0
    _≤(1/p)^2/(2*p):=div_le_div_of_nonneg_right (pow_le_pow_left₀ AB R 2) (by positivity)
    _=_:=by field_simp [P.ne'] <;> ring

theorem graded_uv_bound(u p:ℝ)(P:0<p)(U:u^2≤1):
    |graded u p|≤4/p^3:=by
  rw [abs_of_nonpos (graded_nonpos u p P.le U)]
  unfold graded
  have A:=mixed_deficit_bound u p P U
  have B:=ordinary_deficit_bound u p P U
  calc
    _=(2*adS u p-mixedFreq u p)+4*(2*fermion p-adS u p-sphere u p):=by ring
    _≤2/p^3+4*(1/(2*p^3)):=add_le_add A (mul_le_mul_of_nonneg_left B (by norm_num))
    _=_:=by field_simp [P.ne'] <;> ring

theorem graded_cont(u:ℝ):Continuous (graded u):=by
  unfold graded mixedFreq normPlus normMinus adS sphere fermion
  fun_prop

theorem graded_L1(u:ℝ)(U:u^2≤1):IntegrableOn (graded u) (Ioi 0):=by
  have J:IntegrableOn (graded u) (Ioc 0 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num: (0:ℝ)≤1)).mp
      ((graded_cont u).intervalIntegrable 0 1)
  have K:IntegrableOn (graded u) (Ioi 1):=by
    apply ((integrableOn_Ioi_rpow_of_lt (a:=(-3:ℝ)) (by norm_num) zero_lt_one).const_mul (4:ℝ)).mono'
      (graded_cont u).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    have P:0<p:=lt_trans zero_lt_one (mem_Ioi.mp hp)
    rw [Real.norm_eq_abs,Real.rpow_neg P.le]
    exact (graded_uv_bound u p P U).trans_eq (by
      rw [div_eq_mul_inv, show p ^ (3:ℝ) = p ^ (3:ℕ) by exact_mod_cast Real.rpow_natCast p 3])
  rw [show Ioi (0:ℝ)=Ioc 0 1 ∪ Ioi 1 by ext p; simp only [mem_Ioi,mem_union,mem_Ioc];constructor;intro H;by_cases h:p≤1;exact Or.inl ⟨H,h⟩;exact Or.inr (lt_of_not_ge h);rintro (H|H);exact H.1;exact lt_trans zero_lt_one H,
    integrableOn_union]
  exact ⟨J,K⟩

#print axioms graded_nonpos
#print axioms graded_uv_bound
#print axioms graded_L1
end AdS5CFT4.Perturbative.GKP.Generalized
