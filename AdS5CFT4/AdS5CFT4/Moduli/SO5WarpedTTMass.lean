import AdS5CFT4.Moduli.TenS5WarpedTTCurvature
import AdS5CFT4.Moduli.TenS5WarpedHarmonics
noncomputable section
open MvPolynomial Finset Real
open scoped BigOperators
namespace AdS5CFT4.Moduli.SO5WarpedTT
open AdS5CFT4.Moduli.WarpedHarmonics
abbrev I:=Fin 5⊕Unit
abbrev Poly:=MvPolynomial I ℝ
def coeff(a:ℝ):I→ℝ:=Sum.elim (fun _=>a) (fun _=>3*a)
def cas6(F:Poly):Poly:=C (1/2:ℝ)*∑i:I,∑j:I,rot i j (rot i j F)
def cas5(F:Poly):Poly:=C (1/2:ℝ)*∑i:Fin 5,∑j:Fin 5,rot (.inl i) (.inl j) (rot (.inl i) (.inl j) F)
lemma rot_self(i:I)(F:Poly):rot i i (rot i i F)=0:=by simp [rot]
/-- Literal weighted angular operator from inverse tangent metric,
not an arbitrary representation-level assignment. -/
theorem actual_casimir_split(a:ℝ)(F:Poly):
 polyDiv (coeff a) F=C (3*a^2)*cas6 F-C (2*a^2)*cas5 F:=by
 rw [actual_rotation_operator]
 unfold cas6 cas5
 simp only [Fintype.sum_sum_type,Fintype.sum_unique,coeff,Sum.elim_inl,Sum.elim_inr,
   rot_self,mul_zero,add_zero,Finset.sum_add_distrib,←Finset.mul_sum,map_mul,map_pow,map_ofNat]
 ring

def massCoeff(a k l:ℝ):ℝ:=a^2*(3*k*(k+4)-2*l*(l+3))
/-- Round and residual harmonic Casimir eigen-equations from a
selected SO(6)→SO(5) component (ordinary harmonic branching input). -/
theorem actual_mode_mass(a k l:ℝ)(F:Poly)
 (h6:cas6 F= -C (k*(k+4))*F)(h5:cas5 F= -C (l*(l+3))*F):
 polyDiv (coeff a) F= -C (massCoeff a k l)*F:=by
 rw [actual_casimir_split,h6,h5]
 simp only [massCoeff,map_mul,map_sub,map_add,map_pow,map_ofNat]
 ring

def massUnits(k l:ℝ):ℝ:=2*k*(k+4)-4*l*(l+3)/3
theorem actual_radius_units {a:ℝ}(ha:0<a)(k l:ℝ):
 (2/(3*a^2))*massCoeff a k l=massUnits k l:=by
 unfold massCoeff massUnits
 field_simp [ha.ne'] <;>ring
lemma actual_coeff_sum(a:ℝ):∑i:I,coeff a i=8*a:=by simp [coeff,Fintype.sum_sum_type] <;>ring

theorem actual_linear_five(a:ℝ)(i:Fin 5):polyDiv (coeff a) (X (Sum.inl i):Poly)= -C (7*a^2)*X (Sum.inl i):=by
 rw [actual_linear_mass,actual_coeff_sum]
 simp only [coeff,Sum.elim_inl]
 congr 2;ring

theorem actual_linear_one(a:ℝ):polyDiv (coeff a) (X (Sum.inr ()):Poly)= -C (15*a^2)*X (Sum.inr ()):=by
 rw [actual_linear_mass,actual_coeff_sum]
 simp only [coeff,Sum.elim_inr]
 congr 2;ring

theorem actual_gap {k l:ℕ}(hk:0<k)(hl:l≤k):(14/3:ℝ)≤ massUnits (k:ℝ) (l:ℝ):=by
 have K:1≤(k:ℝ):=by exact_mod_cast hk
 have L:(l:ℝ)≤k:=by exact_mod_cast hl
 have T:0≤(l:ℝ):=by positivity
 unfold massUnits
 nlinarith [mul_nonneg (sub_nonneg.mpr L) (show 0≤(k:ℝ)+l+3 by positivity),
  mul_nonneg (sub_nonneg.mpr K) (show 0≤(k:ℝ)+7 by positivity)]
theorem first_gap_exact:massUnits 0 0=0∧massUnits 1 1=14/3∧massUnits 1 0=10:=by norm_num [massUnits]
#print axioms actual_casimir_split
#print axioms actual_mode_mass
#print axioms actual_linear_five
#print axioms actual_linear_one
#print axioms actual_gap
end AdS5CFT4.Moduli.SO5WarpedTT
