import AdS5CFT4.Localization.BetaTsTDilaton
import AdS5CFT4.Localization.BetaSuperpotential
/-! # Classical D3 no-force locus of real beta deformation
At fixed internal point the static D3 spans the four Poincare
directions. The external string-frame metric is unchanged by TsT;
the pullback of the angular B is zero, and the chosen electric C₄
gauge gives the original undeformed WZ density. These are the
selected probe inputs of hep-th/0502086 §3.3. Derive the actual
static DBI determinant and prove the exact zero-energy locus.
Independently compare this to the original commuting colour-diagonal
unprojected F-term equations. This is not a classification of all
noncommuting or SU(N)-projected vacua.
-/
open Matrix Real Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaD3Probe
open BetaTsT BetaTsTDilaton

def induced(r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=Matrix.diagonal ![-r^2,r^2,r^2,r^2]
def probe(a b c g r:ℝ):ℝ:=exp (-phi a b c g 0)*sqrt (-(induced r).det)-r^4

theorem determinant(r:ℝ):(induced r).det= -r^8:=by
  unfold induced
  rw [Matrix.det_diagonal,Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ]
  ring

theorem actual {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g r:ℝ):
    probe a b c g r=r^4*(sqrt (den a b c g)-1):=by
  rw [probe,determinant,neg_neg,show r^8=(r^4)^2 by ring,sqrt_sq (by positivity),brane_dilaton A0 B0 C0]
  ring

theorem nonnegative {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g r:ℝ):
    0≤probe a b c g r:=by
  rw [actual A0 B0 C0]
  have E:1≤den a b c g:=by unfold den;exact le_add_of_nonneg_right (by positivity)
  have F:1≤sqrt (den a b c g):=by
    exact (le_sqrt (by norm_num) (by positivity)).2 (by simpa using E)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr F)

theorem no_force {a b c g r:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(G:g≠0)(R:r≠0):
    probe a b c g r=0↔a*b=0 ∧b*c=0 ∧c*a=0:=by
  have D:=den_pos A0 B0 C0 g
  rw [actual A0 B0 C0,mul_eq_zero]
  simp only [pow_ne_zero _ R,false_or,sub_eq_zero]
  constructor
  · intro E
    have H:=sq_sqrt D.le
    rw [E] at H
    have Z:g^2*(a*b+b*c+c*a)=0:=by unfold den at H;linarith
    have F: a*b+b*c+c*a=0:=(mul_eq_zero.mp Z).resolve_left (pow_ne_zero _ G)
    exact ⟨by nlinarith [mul_nonneg A0 B0,mul_nonneg B0 C0,mul_nonneg C0 A0],
      by nlinarith [mul_nonneg A0 B0,mul_nonneg B0 C0,mul_nonneg C0 A0],
      by nlinarith [mul_nonneg A0 B0,mul_nonneg B0 C0,mul_nonneg C0 A0]⟩
  · rintro ⟨H,I,J⟩
    unfold den;rw [H,I,J];simp

def componentF(q x y z:ℂ):ℂ × ℂ × ℂ:=(y*z-q*z*y,z*x-q*x*z,x*y-q*y*x)

theorem original_component {q x y z:ℂ}(Q:q≠1):
    componentF q x y z=0↔x*y=0 ∧y*z=0 ∧z*x=0:=by
  have Q':1-q≠0:=sub_ne_zero.mpr (Ne.symm Q)
  have H(a b:ℂ):a*b-q*b*a=(1-q)*(a*b):=by ring
  unfold componentF
  simp only [Prod.mk_eq_zero, H,mul_eq_zero,Q',false_or]
  tauto

theorem normalized_radii_dictionary {q x y z:ℂ}{g r:ℝ}(Q:q≠1)(G:g≠0)(R:r≠0):
    probe (Complex.normSq x) (Complex.normSq y) (Complex.normSq z) g r=0↔componentF q x y z=0:=by
  rw [no_force (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) G R,original_component Q]
  simp only [←Complex.normSq_mul,Complex.normSq_eq_zero]

#print axioms determinant
#print axioms no_force
#print axioms normalized_radii_dictionary
end AdS5CFT4.Localization.BetaD3Probe
