import AdS5CFT4.SUSY.ChargeJetTreeInputs
import AdS5CFT4.SUSY.TwistEightChargeCut

/-! # A complete charge-mixing unitarity sum, not a square of a mean
Use the full disconnected singlet two-particle Gram at fixed n,ℓ
(Alday 1812.11783 (15)). Twice the raw OPE logarithmic coefficient is
the matrix element of the first-order dimension operator, so 1/2 times
the inverse-Gram bilinear gives the log²U coefficient. The factor 1/2
is (2²)/8. Do not add SG×D⁶R⁴ to the R⁴×R⁴ cut quoted here. -/
open Finset
namespace AdS5CFT4.SUSY.BlockJet

def gram (n l r:ℕ):ℚ:=
  24*(l+1:ℚ)*Qfac n*(l+2*n+6)*Qfac (n+2)^2*Qfac (l+n+1)*Qfac (l+n+3)^2*
  Qfac (n+r+4)*Qfac (l+n+r+5)/
  ((r+2:ℚ)^2*(r+3)*Qfac (n+4)*Qfac (2*n+4)*Qfac r*Qfac (r+1)^3*
   Qfac (l+n+5)*Qfac (2*l+2*n+6)*Qfac (n-r)*Qfac (l+n-r+1))

theorem gram_pos (n l r:ℕ):0<gram n l r:=by unfold gram;positivity

def ordered (f g:ℕ→ℕ→ℕ→ℚ)(n l:ℕ):ℚ:=
  ∑r∈range (n+1),primary f r n l*primary g r n l/(2*gram n l r)

/-- Parseval in a degenerate subspace: summed raw tree products,
not products of averaged anomalous dimensions. The orthonormal
columns are the explicit GFF completeness input. -/
theorem resolve {n:ℕ}(O:Fin n→Fin n→ℝ)(X Y:Fin n→ℝ)
    (basis:∀a b, (∑p:Fin n,O p a*O p b)=if a=b then 1 else 0):
    (∑p:Fin n,(∑a:Fin n,X a*O p a)*(∑b:Fin n,Y b*O p b))=∑a:Fin n,X a*Y a:=by
  calc
    _ = ∑p:Fin n,∑a:Fin n,∑b:Fin n,X a*Y b*(O p a*O p b):=by
      apply sum_congr rfl;intro p _;rw [sum_mul];apply sum_congr rfl;intro a _;rw [mul_sum];apply sum_congr rfl;intro b _;ring
    _ = ∑a:Fin n,∑b:Fin n,(X a*Y b)*(∑p:Fin n,O p a*O p b):=by
      rw [sum_comm];apply sum_congr rfl;intro a _;rw [sum_comm];simp only [mul_sum]
    _ = _:=by simp_rw [basis];simp

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem twist8_spin2:primary sCoef 0 2 2= -3/2002 ∧ primary sCoef 1 2 2=3/286 ∧
    primary sCoef 2 2 2= -2/143:=by decide +kernel

theorem measured:ordered sCoef sCoef 2 0=523/294 ∧ ordered sCoef sCoef 2 2=3051/220220 ∧
    2*ordered sCoef cCoef 2 0=210000/11 ∧ ordered cCoef cCoef 2 0=567000000/11:=by
  norm_num [ordered,sum_range_succ,twist8_sg.1,twist8_sg.2.1,twist8_sg.2.2,
    twist8_r.1,twist8_r.2.1,twist8_r.2.2,twist8_spin2.1,twist8_spin2.2.1,twist8_spin2.2.2,gram,Nat.factorial]

#print axioms resolve
#print axioms measured
end AdS5CFT4.SUSY.BlockJet
