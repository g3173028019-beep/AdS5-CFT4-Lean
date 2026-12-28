import AdS5CFT4.Localization.RankJumpMPPower
/-! Actual monic moving-orbital recurrence in the measured MP
inner product. Scaling the basis by r^n avoids square root norms. -/
noncomputable section
open Finset Polynomial MeasureTheory
namespace AdS5CFT4.Localization.RankJumpMP

def basis(d:ℕ)(r:ℝ)(j:ℕ):ℝ[X]:=C (r^j)*P d j
def op(r:ℝ):ℝ[X]:=C r*X
def down(d:ℕ)(r:ℝ)(j:ℕ):ℝ:=r^2*beta d j

lemma basis_raise(d:ℕ)(r:ℝ)(j:ℕ):
    op r*basis d r (j+1)=basis d r (j+2)+C (down d r (j+1))*basis d r j:=by
  unfold op basis down
  have E:(C r*X)*(C (r^(j+1))*P d (j+1))=C (r^(j+2))*(X*P d (j+1)):=by
    simp only [pow_succ,map_mul]
    ring
  rw [E,recurrence_mul]
  simp only [pow_succ,pow_two,map_add,map_mul,map_one]
  ring <;> simp

def basisNorm(odd:Bool)(m:ℕ)(r:ℝ)(j:ℕ):ℝ:=
    measured odd m (basis (exponent odd m) r j*basis (exponent odd m) r j)

lemma basisNorm_value(odd:Bool)(m:ℕ)(r:ℝ)(j:ℕ):
    basisNorm odd m r j=r^(2*j)*norm odd m j:=by
  unfold basisNorm basis
  have E:(C (r^j)*P (exponent odd m) j)*(C (r^j)*P (exponent odd m) j)=
      C (r^(2*j))*(P (exponent odd m) j*P (exponent odd m) j):=by
    rw [mul_comm 2 j,pow_mul,pow_two,map_mul];ring
  rw [E,measured_scale,gram_norm]

lemma basisNorm_pos(odd:Bool)(m:ℕ){r:ℝ}(R:0 < r)(j:ℕ):0 < basisNorm odd m r j:=by
  rw [basisNorm_value]
  exact mul_pos (pow_pos R _) (norm_pos odd m j)

def entry(odd:Bool)(m:ℕ)(r:ℝ)(p i j:ℕ):ℝ:=
    measured odd m (op r^p*basis (exponent odd m) r i*basis (exponent odd m) r j)/
      basisNorm odd m r j

lemma entry_zero(odd:Bool)(m:ℕ){r:ℝ}(R:0 < r)(i j:ℕ):
    entry odd m r 0 i j=if i=j then 1 else 0:=by
  unfold entry
  rw [pow_zero,one_mul]
  by_cases D:i=j
  · subst j;rw [if_pos rfl,←basisNorm,div_self (basisNorm_pos odd m R i).ne']
  · rw [if_neg D,basis,basis,
      show (C (r^i)*P (exponent odd m) i)*(C (r^j)*P (exponent odd m) j)=
      C (r^i*r^j)*(P (exponent odd m) i*P (exponent odd m) j) by rw [map_mul];ring,
      measured_scale,gram_zero odd m i j D,mul_zero,zero_div]

lemma entry_step(odd:Bool)(m:ℕ)(r:ℝ)(p i j:ℕ):
    entry odd m r (p+1) (i+1) j=entry odd m r p (i+2) j+
      down (exponent odd m) r (i+1)*entry odd m r p i j:=by
  unfold entry
  rw [pow_succ,mul_assoc (op r^p),basis_raise]
  simp only [mul_add,add_mul,measured_add,add_div]
  have H(c:ℝ)(z:ℝ[X]):measured odd m (op r^p*(C c*z)*basis (exponent odd m) r j)/basisNorm odd m r j=
      c*(measured odd m (op r^p*z*basis (exponent odd m) r j)/basisNorm odd m r j):=by
    rw [show op r^p*(C c*z)*basis (exponent odd m) r j=
      C c*(op r^p*z*basis (exponent odd m) r j) by ring,measured_scale,mul_div_assoc]
  rw [H]

theorem measured_diagonal(odd:Bool)(m:ℕ){r:ℝ}(R:0 < r)(p j:ℕ):
    entry odd m r p j j=r^p*orbitalPower odd m j p:=by
  rw [entry,basisNorm_value,orbitalPower]
  unfold basis op
  rw [mul_pow,←map_pow]
  have E:(C (r^p)*X^p*(C (r^j)*P (exponent odd m) j))*(C (r^j)*P (exponent odd m) j)=
      C (r^(2*j))*(C (r^p)*(P (exponent odd m) j*P (exponent odd m) j*X^p)):=by
    rw [mul_comm 2 j,pow_mul,pow_two,map_mul];ring
  rw [E,measured_scale,measured_scale,mul_div_mul_left _ _ (pow_pos R _).ne',mul_div_assoc]

#print axioms entry_step
#print axioms measured_diagonal
end AdS5CFT4.Localization.RankJumpMP
