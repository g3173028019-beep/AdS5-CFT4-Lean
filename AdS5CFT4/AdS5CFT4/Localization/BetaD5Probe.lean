import AdS5CFT4.Localization.BetaWrappedTorus
import AdS5CFT4.Localization.BetaRankObstruction
/-! # Wrapped-D5 rational gamma no-force and colour rank
The unchanged external Poincare volume factor and common D5 tension
are removed. Use the physical RR WZ cancellation C₆−B∧C₄=0 in the
specified gauge as separate input (hep-th/0502086 Eq.3.19–22). The
literal remaining DBI uses g+F−B and its exact determinant from the
actual induced torus; WZ term is the signed flux f. For nondegenerate
area Δ>0, the original real probe density has zero iff γf=1 and
f≥0. In normalized integer charge units f=D3/D5. Positive coprime
γ=m/n permits no-force precisely at D3 multiple of n with the
appropriate D5 integer. This matches the independent gauge
determinant obstruction and actual rational clock branch.
-/
open Matrix Real
noncomputable section
namespace AdS5CFT4.Localization.BetaD5Probe
open BetaTsT BetaTsTDilaton BetaWrappedTorus

def world(a b c g f:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  induced a b c g+f •eps-field a b c g
def action(a b c g f:ℝ):ℝ:=exp (-phi a b c g 0)*sqrt (world a b c g f).det-f

theorem actual_det(a b c g f:ℝ):
    (world a b c g f).det=
      areaSq a b c/(den a b c g)^2+(f-g*areaSq a b c/den a b c g)^2:=by
  unfold world
  rw [induced_gram,field_pullback,original_gram,Matrix.det_fin_two]
  simp [eps,areaSq]
  ring

theorem complete_square {a b c g f:ℝ}(D:den a b c g≠0):
    den a b c g*(world a b c g f).det=f^2+areaSq a b c*(1-g*f)^2:=by
  rw [actual_det]
  field_simp [D]
  unfold den areaSq
  ring

theorem actual_action {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g f:ℝ):
    action a b c g f=sqrt (f^2+areaSq a b c*(1-g*f)^2)-f:=by
  have D:=den_pos A0 B0 C0 g
  rw [action,brane_dilaton A0 B0 C0,←sqrt_mul D.le,complete_square D.ne']

theorem nonnegative {a b c:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(g f:ℝ):
    0≤action a b c g f:=by
  rw [actual_action A0 B0 C0]
  have K:0≤areaSq a b c:=by unfold areaSq;positivity
  have H:sqrt (f^2)≤sqrt (f^2+areaSq a b c*(1-g*f)^2):=
    sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  rw [sqrt_sq_eq_abs] at H
  linarith [le_abs_self f]

theorem zero_force {a b c g f:ℝ}(A0:0≤a)(B0:0≤b)(C0:0≤c)(K:0<areaSq a b c):
    action a b c g f=0↔0≤f ∧ g*f=1:=by
  rw [actual_action A0 B0 C0,sub_eq_zero]
  constructor
  · intro H
    have S:=sqrt_nonneg (f^2+areaSq a b c*(1-g*f)^2)
    have J:=sq_sqrt (show 0≤f^2+areaSq a b c*(1-g*f)^2 by positivity)
    rw [H] at S J
    have F:areaSq a b c*(1-g*f)^2=0:=by linarith
    have E:1-g*f=0:=by
      by_contra H
      exact pow_ne_zero 2 H ((mul_eq_zero.mp F).resolve_left K.ne')
    exact ⟨S,by linarith⟩
  · rintro ⟨F,E⟩
    rw [E,sub_self,zero_pow (by decide:2≠0),mul_zero,add_zero,sqrt_sq F]

def flux(d3 d5:ℕ):ℝ:=(d3:ℝ)/d5
def gamma(m n:ℕ):ℝ:=(m:ℝ)/n

theorem quantized_relation {m n d3 d5:ℕ}(N:0<n)(D:0<d5):
    gamma m n*flux d3 d5=1↔m*d3=n*d5:=by
  have N0:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt N)
  have D0:(d5:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt D)
  unfold gamma flux
  constructor
  · intro H
    field_simp [N0,D0] at H
    exact_mod_cast H
  · intro H
    have J:(m:ℝ)*d3=(n:ℝ)*d5:=by exact_mod_cast H
    field_simp [N0,D0];exact J

theorem rational_force_rank {m n d3 d5:ℕ}{a b c:ℝ}
    (A0:0≤a)(B0:0≤b)(C0:0≤c)(K:0<areaSq a b c)
    (N:0<n)(D:0<d5)(P:Nat.Coprime m n)
    (Z:action a b c (gamma m n) (flux d3 d5)=0):n∣d3:=by
  have H: m*d3=n*d5:=(quantized_relation N D).1 ((zero_force A0 B0 C0 K).1 Z).2
  apply P.symm.dvd_of_dvd_mul_left
  exact H ▸ dvd_mul_right n d5

theorem actual_rational_probe {m n k:ℕ}(M:0<m)(N:0<n)(K:0<k){a b c:ℝ}
    (A0:0≤a)(B0:0≤b)(C0:0≤c)(E:0<areaSq a b c):
    action a b c (gamma m n) (flux (n*k) (m*k))=0:=by
  apply (zero_force A0 B0 C0 E).2
  exact ⟨by unfold flux;positivity,(quantized_relation N (Nat.mul_pos M K)).2 (by ring)⟩

#print axioms actual_det
#print axioms zero_force
#print axioms rational_force_rank
#print axioms actual_rational_probe
end AdS5CFT4.Localization.BetaD5Probe
