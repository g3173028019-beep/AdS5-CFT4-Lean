import AdS5CFT4.Protected.HighSpinChiralOPENorm

/-! The selected R-charge-two scalar SL(2) primary has two
*identical* letters Z, unlike the previous neutral Z/bar Z current.
Both permutations of the free normal-ordered Wick contraction must
be retained between Z and its conjugate. Odd spin vanishes by cyclic
symmetry; for even spin the two actual contractions coincide. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Identical
open HighSpin Finset Complex
open scoped Classical

lemma even_coef_symm(m k:ℕ)(hk:k≤2*m):coef (2*m) (2*m-k)=coef (2*m) k:=by
 unfold coef
 rw [Nat.choose_symm hk]
 have H:(-1:ℂ)^(2*m-k)*(-1:ℂ)^k=1:=by rw [←pow_add,show 2*m-k+k=2*m by omega,pow_mul];norm_num
 have E:(-1:ℂ)^k*(-1:ℂ)^k=1:=by rw [←pow_add,←two_mul,pow_mul];norm_num
 have Z:(-1:ℂ)^k≠0:=pow_ne_zero _ (by norm_num)
 rw [show (-1:ℂ)^(2*m-k)=(-1:ℂ)^k from mul_right_cancel₀ Z (H.trans E.symm)]

def directWick(t:ℝ)(ht:t≠0)(κ:ℂ)(s:ℕ):ℂ:=
 ∑k∈range (s+1),∑l∈range (s+1),coef s k*coef s l*crossGreen t ht κ k l*crossGreen t ht κ (s-k) (s-l)
lemma direct_selected(t:ℝ)(ht:t≠0)(κ:ℂ)(s:ℕ):
 directWick t ht κ s=∑k∈range (s+1),coef s k*coef s k*
  (κ*(4:ℂ)^k*(k.factorial:ℂ)^2/(t:ℂ)^(2*(k+1)))*
  (κ*(4:ℂ)^(s-k)*((s-k).factorial:ℂ)^2/(t:ℂ)^(2*(s-k+1))):=by
 unfold directWick
 apply sum_congr rfl;intro k hk
 rw [sum_eq_single k]
 · rw [actual_cross_green,actual_cross_green,if_pos rfl,if_pos rfl]
 · intro l hl H;rw [actual_cross_green t ht κ k l,if_neg (Ne.symm H),mul_zero,zero_mul]
 · intro H;exact (H hk).elim

theorem actual_identical_pairing(t:ℝ)(ht:t≠0)(κ:ℂ)(m:ℕ):
 directWick t ht κ (2*m)=rawWick t ht κ (2*m):=by
 rw [direct_selected,selectedWick]
 apply sum_congr rfl;intro k hk
 rw [even_coef_symm m k (Nat.le_of_lt_succ (mem_range.mp hk))]

def colorRead(d:ℕ):ℂ:=∑i:Fin d,∑j:Fin d,delta d i j*delta d i j
lemma actual_color(d:ℕ):colorRead d=(d:ℂ):=by
 unfold colorRead
 have E(i j:Fin d):delta d i j*delta d i j=delta d i j:=by by_cases h:i=j <;>simp [delta,h]
 simp_rw [E,one_color];simp

/-- The two literal Wick bijections between the two identical legs
use the same color constraints. There are no internal contractions
of the normal-ordered primary. -/
def identicalTwo(d s:ℕ)(t:ℝ)(ht:t≠0)(κ:ℂ):ℂ:=
 colorRead d*((I^s)^2)*(directWick t ht κ s+rawWick t ht κ s)

theorem identical_physical_norm(d m:ℕ)(t:ℝ)(ht:t≠0)(κ:ℂ):
 identicalTwo d (2*m) t ht κ=2*(d:ℂ)*κ^2*(4:ℂ)^(2*m)*((4*m).factorial:ℂ)/(t:ℂ)^(2*(2*m+2)):=by
 rw [identicalTwo,actual_color,actual_identical_pairing,literal_allspin_Wick]
 have H:(I^(2*m))^2=(-1:ℂ)^(2*m):=by rw [←pow_mul,mul_comm,pow_mul,pow_two,I_mul_I]
 rw [H,pow_mul];norm_num
 rw [show 2*(2*m)=4*m by omega]
 ring

def tensorNorm(d s:ℕ)(κ:ℝ):ℝ:=2*spinTwo d s κ
theorem tensorNorm_read(d s:ℕ)(κ:ℝ):tensorNorm d s κ=2*(d:ℝ)*κ^2*(2:ℝ)^s*((2*s).factorial:ℝ):=by rw [tensorNorm,spinTwo_read];ring
theorem true_tensor_norm(d m:ℕ)(κ:ℝ):
 identicalTwo d (2*m) 1 one_ne_zero (κ:ℂ)=(tensorNorm d (2*m) κ:ℂ)*(2:ℂ)^(2*m):=by
 rw [identical_physical_norm,tensorNorm_read]
 simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_one,one_pow,div_one]
 rw [show 2*(2*m)=4*m by omega,show (4:ℂ)^(2*m)=(2:ℂ)^(2*m)*(2:ℂ)^(2*m) by rw [←mul_pow];norm_num]
 ring

#print axioms actual_identical_pairing
#print axioms identical_physical_norm
#print axioms true_tensor_norm
end AdS5CFT4.Protected.HighSpin.Identical
