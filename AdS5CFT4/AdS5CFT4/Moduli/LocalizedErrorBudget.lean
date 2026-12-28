import AdS5CFT4.Moduli.LocalizedMicrocanonical
import Mathlib.Analysis.Real.Pi.Bounds
/-! A finite error budget for the localization advantage.
The comparison is now at equal *actual energy*, permitting independent
relative errors in the local energy and entropy at fixed local radius.
No assumption that the actual radius coincides with the flat matched
radius. Existence and those bounds for an actual IIB branch are inputs. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real

def upperRadiusSquaredFactor(A:ℝ):ℝ:=128*A/(315*π)
def lowerEntropyFactor(B:ℝ):ℝ:=16*B/105
def toleratedRadiusPower(A B:ℝ):ℝ:=
  lowerEntropyFactor B^2/(π^2*upperRadiusSquaredFactor A^3)
theorem upperRadiusSquared_pos {A:ℝ}(h:0<A):0<upperRadiusSquaredFactor A:=by
  unfold upperRadiusSquaredFactor;positivity
theorem lowerEntropy_pos {B:ℝ}(h:0<B):0<lowerEntropyFactor B:=by
  unfold lowerEntropyFactor;positivity

theorem matched_uniform_radius_bound {x y A:ℝ}(h:epsilon5 x≤A*epsilon10 y):
    x^2≤upperRadiusSquaredFactor A*y^7:=by
  have h0:(3/4:ℝ)*x^2≤epsilon5 x:=by
    unfold epsilon5
    nlinarith [sq_nonneg (x^2)]
  have h1:=h0.trans h
  calc x^2=(4/3)*((3/4)*x^2):=by ring
    _≤(4/3)*(A*epsilon10 y):=mul_le_mul_of_nonneg_left h1 (by norm_num)
    _=upperRadiusSquaredFactor A*y^7:=by unfold upperRadiusSquaredFactor epsilon10;ring

/-- Actual local state at radius y with normalized energy E and entropy S.
A upper-bounds its relative mass and B lower-bounds its relative entropy
with respect to the separately verified flat Tangherlini comparator.
The exact uniform state at energy E has radius x. -/
theorem finite_localized_error_advantage {x y A B E S:ℝ}
    (xp:0<x)(yp:0<y)(Ap:0<A)(Bp:0<B)
    (matchE:epsilon5 x=E)(massErr:E≤A*epsilon10 y)
    (entropyErr:B*entropy10 y≤S)
    (small:y^5<toleratedRadiusPower A B):
    entropy5 x<S:=by
  let C:=upperRadiusSquaredFactor A
  let D:=lowerEntropyFactor B
  have Cp:0<C:=upperRadiusSquared_pos Ap
  have Dp:0<D:=lowerEntropy_pos Bp
  have xr:x^2≤C*y^7:=matched_uniform_radius_bound (matchE.trans_le massErr)
  have p0:(entropy5 x)^2≤π^2*C^3*y^21:=by
    have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) xr 3) (sq_nonneg π)
    unfold entropy5
    convert h using 1 <;>ring
  have hD:0<π^2*C^3:=by positivity
  have h:y^5*(π^2*C^3)<D^2:=(lt_div_iff₀ hD).mp small
  have p1:π^2*C^3*y^21<(D*y^8)^2:=by
    have t:=mul_lt_mul_of_pos_right h (pow_pos yp 16)
    convert t using 1 <;>ring
  have bound:D*y^8≤S:=by
    unfold D lowerEntropyFactor
    unfold entropy10 at entropyErr
    convert entropyErr using 1 <;>ring
  have s0:0<D*y^8:=by positivity
  have p2:(D*y^8)^2≤S^2:=pow_le_pow_left₀ s0.le bound 2
  exact (pow_lt_pow_iff_left₀ (entropy5_pos xp).le (s0.le.trans bound)
    (by decide:2≠0)).mp (p0.trans_lt (p1.trans_le p2))

/-- A concrete conservative error budget: the true energy can be up to
twice its flat value at the given radius, while the entropy can be
as little as half its flat value. For y≤1/2, this still enforces
a strict advantage over the uniform black hole at the actual energy. -/
theorem half_radius_budget:(1/2:ℝ)^5<toleratedRadiusPower 2 (1/2):=by
  have eq:toleratedRadiusPower 2 (1/2)=2835*π/262144:=by
    unfold toleratedRadiusPower upperRadiusSquaredFactor lowerEntropyFactor
    field_simp [pi_ne_zero]
    ring
  rw [eq]
  nlinarith [pi_gt_three]
theorem conservative_localized_advantage {x y E S:ℝ}
    (xp:0<x)(yp:0<y)(yh:y≤1/2)
    (matched:epsilon5 x=E)(energyError:E≤2*epsilon10 y)
    (entropyError:(1/2)*entropy10 y≤S):
    entropy5 x<S:=
  finite_localized_error_advantage xp yp (by norm_num) (by norm_num)
    matched energyError entropyError
    ((pow_le_pow_left₀ yp.le yh 5).trans_lt half_radius_budget)
#print axioms finite_localized_error_advantage
#print axioms conservative_localized_advantage
end AdS5CFT4.Moduli.Localized
