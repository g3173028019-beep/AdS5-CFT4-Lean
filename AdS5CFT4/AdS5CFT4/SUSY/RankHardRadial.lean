import AdS5CFT4.SUSY.RankHardAdjointSpectrum
import AdS5CFT4.SUSY.RankHardRectangular
/-! Each diagonalized Gaussian hard variable in background
Feynman gauge has scalar-type flat inverse-square radial equation
and the physical rescaling of that scalar kinetic measure to
unit AdS4 gives m² = μ²−2. A_z here is the gauge-fixed scalar-type
component, not an independently gauge-invariant AdS vector.
The BF-selected and alternate boundary conditions remain separate. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Real
def hiBare(l:ℝ):ℝ:=l*(l-1)
def loBare(l:ℝ):ℝ:=(l+1)*(l+2)
def AdSMass(a:ℝ):ℝ:=a-2
theorem high_BF(l:ℝ):(-9/4:ℝ)≤AdSMass (hiBare l):=by
 unfold AdSMass hiBare
 nlinarith [sq_nonneg (l-1/2)]
theorem high_BF_iff(l:ℝ):AdSMass (hiBare l)=-9/4↔l=1/2:=by
 unfold AdSMass hiBare
 constructor
 · intro H
   have E:(l-1/2)^2=0:=by nlinarith
   apply sub_eq_zero.mp
   by_contra N
   exact (pow_ne_zero 2 N) E
 · intro H;rw [H];norm_num
theorem low_BF(l:ℝ)(L:0≤l):(-9/4:ℝ)≤AdSMass (loBare l):=by
 unfold loBare AdSMass
 nlinarith
theorem higher_standard_dimension(l Δ:ℝ)(H:3/2≤Δ):
 Δ*(Δ-3)=AdSMass (hiBare l)↔Δ=3/2+|l-1/2|:=by
 unfold AdSMass hiBare
 have A:0≤Δ-3/2:=sub_nonneg.mpr H
 have B:0≤|l-1/2|:=abs_nonneg _
 have C:|l-1/2|^2=(l-1/2)^2:=sq_abs _
 constructor
 · intro E
   have F:(Δ-3/2)^2=|l-1/2|^2:=by nlinarith
   have G:Δ-3/2=|l-1/2|:=(sq_eq_sq₀ A B).mp F
   linarith
 · intro E;rw [E];nlinarith
theorem lower_standard_dimension(l Δ:ℝ)(L:0≤l)(H:3/2≤Δ):
 Δ*(Δ-3)=AdSMass (loBare l)↔Δ=l+3:=by
 unfold AdSMass loBare
 constructor
 · intro E
   have A:(Δ-l-3)*(Δ+l)=0:=by nlinarith
   have B:0<Δ+l:=by linarith
   linarith [(mul_eq_zero.mp A).resolve_right B.ne']
 · rintro rfl;ring
theorem fundamental_BF(k:ℕ):
 AdSMass (hiBare (((k:ℝ)-1)/2))=-9/4↔k=2:=by
 rw [high_BF_iff]
 constructor
 · intro E
   have H:(k:ℝ)=2:=by linarith
   exact_mod_cast H
 · rintro rfl;norm_num
lemma wave_jet(φ:ℝ→ℝ)(u:ℝ){z:ℝ}(P:0<z)(H:HasDerivAt φ u z):
 HasDerivAt (fun t=>φ t/t) (u/z-φ z/z^2) z:=by
 apply (H.fun_div (hasDerivAt_id' z) P.ne').congr_deriv
 field_simp [P.ne'] <;>ring
theorem original_kinetic_boundary(φ:ℝ→ℝ)(u par μ:ℝ){z:ℝ}(P:0<z)(H:HasDerivAt φ u z):
 HasDerivAt (fun t=> -(φ t^2/t^3))
 ((u/z-φ z/z^2)^2+par/z^2+μ*φ z^2/z^4-
 ((u^2+par)/z^2+(AdSMass μ)*φ z^2/z^4)) z:=by
 have D:HasDerivAt (fun t:ℝ=>t^3) (3*z^2) z:=by simpa using hasDerivAt_pow 3 z
 apply (((H.pow 2).div D (pow_ne_zero 3 P.ne')).neg).congr_deriv
 simp only [Pi.pow_apply]
 unfold AdSMass
 field_simp [P.ne'] <;>ring
#print axioms high_BF
#print axioms fundamental_BF
#print axioms higher_standard_dimension
#print axioms lower_standard_dimension
#print axioms original_kinetic_boundary
end AdS5CFT4.SUSY.RankHard
