import AdS5CFT4.Localization.DInstantonActionFlux
/-! # One integrable majorant near each end of the holographic coordinate
The UV bound is by the BPST density at the physical source size. The
IR bound is by a *broader*, size-z BPST density multiplied by ρ⁴/z⁴.
Both are uniform in the observation orientation on the five-sphere. -/
open Real Finset
noncomputable section
namespace AdS5CFT4.Localization.DInstantonActionBound
open AdS5CFT4.Moduli DInstantonProduct DInstantonBoundary DInstantonActionFlux
theorem cos_le (ω ν:FiveSphere):|cosAngle ω ν|≤1 := by
  have E:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ω.val i) (fun i ↦ν.val i)
  simp only [unit_sq,mul_one] at E
  change |∑i,ω.val i*ν.val i|≤1;apply abs_le.mpr;constructor <;>nlinarith
private theorem major {g c ρ A b z B:ℝ} (G:0<g) (C:0≤c) (B0:0<B) (L:B/2≤den A b z)
    (M:|z*(2*z-2*b)|≤3*B):
    |flux g c ρ A b z|≤(448*c/g)*(ρ^4/B^4) := by
  let q:=den A b z
  have Q:0<q:=(half_pos B0).trans_le L
  have h1:B^4≤16*q^4:=by
    have Z:B≤2*q:=by linarith
    have K:=pow_le_pow_left₀ B0.le Z 4;norm_num [mul_pow] at K;exact K
  have P:profile ρ A b z≤16*(ρ^4/B^4):=by
    unfold profile;change ρ^4/q^4≤_;field_simp [B0.ne',Q.ne']
    nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity:0≤ρ^4)]
  have R:|z*(2*z-2*b)/q|≤6:=by rw [abs_div,abs_of_pos Q,div_le_iff₀ Q];linarith
  have F:|1-z*(2*z-2*b)/q|≤7:=(abs_sub (1:ℝ) _).trans (by norm_num;linarith)
  have pn:0≤profile ρ A b z:=by unfold profile;positivity
  have Hp:g≤H g c ρ A b z:=by unfold H;apply le_add_of_nonneg_right;positivity
  have D:4*c*profile ρ A b z/H g c ρ A b z≤(4*c/g)*(16*(ρ^4/B^4)) := by
    calc _≤4*c*profile ρ A b z/g:=div_le_div_of_nonneg_left (by positivity) G Hp
         _=(4*c/g)*profile ρ A b z:=by ring
         _≤_:=mul_le_mul_of_nonneg_left P (by positivity)
  rw [flux,abs_mul,abs_of_nonneg (div_nonneg (by positivity) (G.trans_le Hp).le)]
  exact (mul_le_mul D F (abs_nonneg _) (by positivity)).trans_eq (by ring)
theorem near {g c ρ z d u:ℝ} (G:0<g) (C:0≤c) (S:0<ρ) (Z:0≤z) (R:z≤ρ/4) (D:0≤d) (U:|u|≤1):
    |flux g c ρ (d+ρ^2) (ρ*u) z|≤(448*c/g)*(ρ^4/(d+ρ^2)^4) := by
  have B:=abs_le.mp U
  have zu:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B.2 S.le) Z
  have zl:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B.1 S.le) Z
  have zr:=mul_le_mul_of_nonneg_right R S.le
  have zz:z^2≤ρ^2:=by nlinarith only [sq_nonneg (ρ-z),mul_nonneg (by linarith : 0≤ρ-z) (add_nonneg S.le Z)]
  apply major G C (by positivity)
  · unfold den;nlinarith only [D,zu,zr,sq_nonneg z]
  · apply abs_le.mpr;constructor <;>nlinarith only [D,zu,zl,zr,zz,sq_nonneg z,sq_nonneg ρ]
theorem far {g c ρ z d u:ℝ} (G:0<g) (C:0≤c) (S:0<ρ) (Z:4*ρ≤z) (D:0≤d) (U:|u|≤1):
    |flux g c ρ (d+ρ^2) (ρ*u) z|≤(448*c/g)*(ρ^4/(d+z^2)^4) := by
  have zp:0<z:=by linarith
  have B:=abs_le.mp U
  have zu:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B.2 S.le) zp.le
  have zl:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left B.1 S.le) zp.le
  have zr:=mul_le_mul_of_nonneg_right Z zp.le
  apply major G C (by positivity)
  · unfold den;nlinarith only [D,zu,zr,sq_nonneg ρ]
  · apply abs_le.mpr;constructor <;>nlinarith only [D,zu,zl,zr,sq_nonneg z]
#print axioms near
#print axioms far
end AdS5CFT4.Localization.DInstantonActionBound

