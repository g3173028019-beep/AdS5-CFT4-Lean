import AdS5CFT4.Protected.TwistTwoFiniteOPE
/-! An exact finite backwards-substitution formula for every even
spin. The right side consists of the actual measured coefficient and
strictly lower spins, so the formula is useful even without reducing
the resulting nested rational sums to a closed harmonic expression. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset

def lowerRow(b:ℕ→ℝ)(m:ℕ):ℝ:=∑r∈range m,treeA (2*r)*(2*b r*block (2*r+1) (2*m-2*r)+
 weightDerivative (2*r+1) (2*harmonic1 (2*r)) (2*m-2*r))

lemma diagPositive(m:ℕ):0<2*treeA (2*m):=by
 unfold treeA
 have H:0<(2*(2*m)).choose (2*m):=Nat.choose_pos (by omega)
 positivity

theorem actual_upward_read(b:ℕ→ℝ)(m:ℕ):
 finiteRow b (2*m)=measuredFinite (2*m) ↔
 b m=(measuredFinite (2*m)-lowerRow b m)/(2*treeA (2*m)):=by
 rw [finite_diagonal,←lowerRow,eq_div_iff (diagPositive m).ne']
 rw [mul_comm (b m)]
 constructor <;> intro H <;> linarith

theorem lower_only (b c:ℕ→ℝ)(m:ℕ)(H:∀ r < m, b r=c r):lowerRow b m=lowerRow c m:=by
 unfold lowerRow
 apply sum_congr rfl
 intro r hr
 rw [H r (mem_range.mp hr)]

#print axioms actual_upward_read
#print axioms lower_only
end AdS5CFT4.Protected.HighSpin.FiniteOPE
