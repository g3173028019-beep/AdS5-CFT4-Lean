import AdS5CFT4.Localization.IIBR4Lattice
/-! Dorey hep-th/0010115 Eq.(16),(17): selected highest SO(6)
rank-four tensor coefficient on the rank-one R⁶×T² Coulomb
branch, from actual shifted double lattice. The original
supersymmetry harmonicity/SCFT singularity inputs are not
assumed as mathematical convergence. The actual normalized
area-one lattice shape Imτ controls the tilted periods. -/
noncomputable section
open Complex Real UpperHalfPlane EisensteinSeries Filter
open scoped Topology MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.CoulombTorus
open IIBR4Lattice (Lattice reindex)

def period(τ:ℍ)(v:Lattice):ℂ:=(v 0:ℂ)*(τ:ℂ)+v 1
def den(τ:ℍ)(a b:ℝ)(Z:ℂ)(v:Lattice):ℝ:=a+b*‖Z-period τ v‖^2/τ.im
def term(p:ℕ)(τ:ℍ)(a b:ℝ)(Z:ℂ)(v:Lattice):ℝ:=1/(den τ a b Z v)^p
def sum(p:ℕ)(τ:ℍ)(a b:ℝ)(Z:ℂ):ℝ:=∑'v,term p τ a b Z v

theorem period_nonzero(τ:ℍ){v:Lattice}(H:v≠0):period τ v≠0:=by
  intro E
  have J:=congrArg Complex.im E
  simp [period,Complex.mul_im,Complex.add_im] at J
  have K0:v 0=0:=J.resolve_right τ.im_pos.ne'
  have K1:v 1=0:=by simpa [period,K0] using E
  apply H;ext i;fin_cases i <;> assumption

theorem den_pos(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ)(v:Lattice):0 < den τ a b Z v:=by
  unfold den
  have :=τ.im_pos
  positivity

def majorC(τ:ℍ)(a b:ℝ)(Z:ℂ):ℝ:=2*(‖Z‖^2/a+τ.im/b)
theorem lattice_square_bound(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ)(v:Lattice):
    ‖period τ v‖^2≤majorC τ a b Z*den τ a b Z v:=by
  have Y:=τ.im_pos
  have M:‖period τ v‖≤‖Z‖+‖Z-period τ v‖:=by
    convert norm_sub_le Z (Z-period τ v) using 2
    abel
  have T:=pow_le_pow_left₀ (norm_nonneg _) M 2
  have Q:‖period τ v‖^2≤2*(‖Z‖^2+‖Z-period τ v‖^2):=
    T.trans (by nlinarith [sq_nonneg (‖Z‖-‖Z-period τ v‖)])
  have D1:a≤den τ a b Z v:=by unfold den;exact le_add_of_nonneg_right (by positivity)
  have D2:b*‖Z-period τ v‖^2/τ.im≤den τ a b Z v:=by unfold den;linarith
  have P1:‖Z‖^2≤‖Z‖^2/a*den τ a b Z v:=by
    have H:=mul_le_mul_of_nonneg_left D1 (by positivity:0≤‖Z‖^2/a)
    convert H using 1
    field_simp [A.ne']
  have P2:‖Z-period τ v‖^2≤τ.im/b*den τ a b Z v:=by
    have H:=mul_le_mul_of_nonneg_left D2 (by positivity:0≤τ.im/b)
    convert H using 1
    field_simp [Y.ne',B.ne']
  unfold majorC
  exact Q.trans (by nlinarith)

theorem term_major(p:ℕ)(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ){v:Lattice}(V:v≠0):
    term p τ a b Z v≤majorC τ a b Z^p/‖period τ v‖^(2*p):=by
  have C:0≤majorC τ a b Z:=by unfold majorC;have :=τ.im_pos;positivity
  have D:0 < den τ a b Z v:=den_pos τ A B Z v
  have P:0 < ‖period τ v‖:=norm_pos_iff.mpr (period_nonzero τ V)
  unfold term
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have H:=pow_le_pow_left₀ (sq_nonneg ‖period τ v‖) (lattice_square_bound τ A B Z v) p
  rw [←pow_mul,mul_pow] at H
  simpa [mul_comm] using H

theorem absolute(p:ℕ)(P:2≤p)(τ:ℍ){a b:ℝ}(A:0 < a)(B:0 < b)(Z:ℂ):
    Summable (term p τ a b Z):=by
  have K:3≤(2*(p:ℤ)):=by omega
  have H:Summable (fun v:Lattice=>1/‖period τ v‖^(2*p)):=by
    have S:=summable_norm_eisSummand (k:=2*(p:ℤ)) K τ
    refine S.congr (fun v=>?_)
    unfold eisSummand period
    rw [norm_zpow]
    have G:-(2*(p:ℤ))= -((2*p:ℕ):ℤ):=by push_cast;ring
    rw [G,zpow_neg,zpow_natCast,one_div]
  apply (H.mul_left (majorC τ a b Z^p)).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0:Lattice)] with v V
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold term;have :=den_pos τ A B Z v;positivity)]
  simpa [div_eq_mul_inv,mul_assoc] using term_major p τ A B Z V

theorem periodic(p:ℕ)(τ:ℍ)(a b:ℝ)(Z:ℂ)(w:Lattice):
    sum p τ a b (Z+period τ w)=sum p τ a b Z:=by
  have H(v:Lattice):term p τ a b (Z+period τ w) v=term p τ a b Z (v-w):=by
    unfold term den period
    simp only [Pi.sub_apply,Int.cast_sub]
    congr 3
    ring
  unfold sum
  simp_rw [H]
  exact (Equiv.subRight w).tsum_eq (term p τ a b Z)

#print axioms absolute
#print axioms periodic
end AdS5CFT4.Localization.CoulombTorus
