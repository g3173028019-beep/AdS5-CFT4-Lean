import AdS5CFT4.SUSY.TwistSixPositiveCut
import AdS5CFT4.SUSY.BoxEulerContinuation

/-! # The mixed primary cut is a sum of explicit logarithm/dilogarithm tails
All orders of both Casimir solutions are decomposed into four partial
fractions.  Multiplying by (1−V)^8 gives genuine convergent Taylor tails
of −log V, log²V and Li₂(1−V), with the finite subtraction polynomial kept. -/
open Finset Real
noncomputable section
namespace AdS5CFT4.SUSY.MixedCut
open OneLoopLC

def cD (n:ℕ):ℝ:=1/(n:ℝ)^2
def dil (z:ℝ):ℝ:=(BoxPoly.Li₂ (z:ℂ)).re
def piece (a b c:ℝ)(n:ℕ):=a*c2 n+b*c1 n+c*cD n
def pfx (c:ℕ→ℝ)(j:ℕ)(z:ℝ):=∑n∈range j,seq c z n
def tail (j:ℕ)(a b c z:ℝ):=z^(8-j)*(a*((L z)^2-pfx c2 j z)+b*(L z-pfx c1 j z)+c*(dil z-pfx cD j z))
def closed6 (z:ℝ):=tail 5 (-585) 501 (-1080) z+tail 6 5400 (-2556) 6480 z+
  tail 7 (-11070) 2556 (-6480) z+tail 8 6300 0 0 z

theorem coeff_decompose (n:ℕ):co n=piece (-585) 501 (-1080) (n+5)+piece 5400 (-2556) 6480 (n+6)+
    piece (-11070) 2556 (-6480) (n+7)+piece 6300 0 0 (n+8):=by
  unfold co tE tH piece c2 c1 cD
  rw [show n+5-1=n+4 by omega,show n+6-1=n+5 by omega,show n+7-1=n+6 by omega,show n+8-1=n+7 by omega]
  have h7:H (n+7)=H (n+6)+1/(n+7:ℝ):=by rw [show n+7=n+6+1 by omega,H];push_cast;ring
  have h6:H (n+6)=H (n+5)+1/(n+6:ℝ):=by rw [show n+6=n+5+1 by omega,H];push_cast;ring
  have h5:H (n+5)=H (n+4)+1/(n+5:ℝ):=by rw [show n+5=n+4+1 by omega,H];push_cast;ring
  rw [h7,h6,h5];push_cast;field_simp;ring

theorem dil_series {z:ℝ}(p:0≤z)(h:z<1):HasSum (seq cD z) (dil z):=by
  have A:Summable (fun n:ℕ↦z^(n+1)/(n+1:ℝ)^2):=by
    apply Summable.of_nonneg_of_le (fun i↦by positivity) _ ((summable_geometric_of_lt_one p h).comp_injective (fun {a b} H↦Nat.add_right_cancel H:Function.Injective (fun i:ℕ↦i+1)))
    intro i;exact div_le_self (by positivity) (by nlinarith [sq_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) i])
  have C:BoxPoly.Li₂ (z:ℂ)=((∑'n:ℕ,z^(n+1)/(n+1:ℝ)^2):ℝ):=by
    unfold BoxPoly.Li₂;rw [Complex.ofReal_tsum];congr 1;funext n;push_cast;rfl
  unfold dil;rw [C,Complex.ofReal_re,←hasSum_nat_add_iff' 1]
  simp only [pfx,seq,cD,sum_range_one,Nat.cast_zero,zero_pow (by decide:2≠0),div_zero,mul_zero,sub_zero]
  apply A.hasSum.congr_fun;intro n;push_cast;ring

theorem shifted_tail {c:ℕ→ℝ}{z f:ℝ}(h:HasSum (seq c z) f)(j:ℕ):
    HasSum (fun n:ℕ↦z^(n+j)*c (n+j)) (f-pfx c j z):=
  (hasSum_nat_add_iff' j).mpr h

theorem packet {z:ℝ}(p:0≤z)(h:z<1){j:ℕ}(w:j≤8)(a b c:ℝ):
    HasSum (fun n:ℕ↦z^8*(z^n*piece a b c (n+j))) (tail j a b c z):=by
  have A:=shifted_tail (square p h) j;have B:=shifted_tail (lin p h) j;have C:=shifted_tail (dil_series p h) j
  apply ((((A.mul_left a).add (B.mul_left b)).add (C.mul_left c)).mul_left (z^(8-j))).congr_fun
  intro n;unfold piece
  have P:z^8*z^n=z^(8-j)*z^(n+j):=by rw [←pow_add,←pow_add];congr 1;omega
  linear_combination (a*c2 (n+j)+b*c1 (n+j)+c*cD (n+j))*P

theorem represented {z:ℝ}(p:0≤z)(h:z<1):z^8*sum6 z=closed6 z:=by
  have R:=((actual p h).2.mul_left (z^8))
  apply R.unique
  apply ((((packet p h (j:=5) (by decide) (-585) 501 (-1080)).add (packet p h (j:=6) (by decide) 5400 (-2556) 6480)).add
    (packet p h (j:=7) (by decide) (-11070) 2556 (-6480))).add (packet p h (j:=8) (by decide) 6300 0 0)).congr_fun
  intro n;unfold seq;rw [coeff_decompose];ring

#print axioms represented
end AdS5CFT4.SUSY.MixedCut
