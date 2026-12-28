import AdS5CFT4.Protected.HiddenTenPairGeneralRows
/-! The 22-family first three columns of the twist-eight spin-zero
singlet moment are independently projected from the actual real
higher rows. The finite triangular inverse only uses dimensions
h=3,4,5,6, and therefore has no large old all-spin closure. -/
open Finset
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.PairShell
set_option maxHeartbeats 1200000
open AdS5CFT4.Protected.HiddenTen.ThreeRow AdS5CFT4.SUSY.Hahn
open AdS5CFT4.SUSY.PositiveBlock

abbrev Qfac(n:ℕ):ℚ:=n.factorial
def qRow(r j m:ℕ):ℚ:=
 -((-1:ℚ)^j*(-1:ℚ)^(j-r)/(Qfac j*Qfac (j-r)))*
  4*((r:ℚ)+2)/Qfac r/(8*((j:ℚ)+1))*Qfac (j+3)*Qfac (j+1)*
   ((m+(j+3)).choose (j+3):ℚ)*Qfac (j+m+2)*Qfac (j+2)/Qfac (2*j+m+5)

theorem exact_coefficients(r j m:ℕ):(qRow r j m:ℝ)=rowCoef r j m:=by
 unfold qRow rowCoef shellScale genericCoef bin mass Qfac
 push_cast
 have T:Real.Gamma ((j:ℝ)+4)=((j+3).factorial:ℝ):=by
   convert gf (j+3) using 1 <;>push_cast <;>ring
 have U:Real.Gamma ((j:ℝ)+2)=((j+1).factorial:ℝ):=by
   convert gf (j+1) using 1 <;>push_cast <;>ring
 have V:Real.Gamma ((j+3+m:ℕ):ℝ)=((j+m+2).factorial:ℝ):=by
   rw [show j+3+m=j+m+2+1 by omega,gf]
 have W:Real.Gamma ((j+3:ℕ):ℝ)=((j+2).factorial:ℝ):=by
   rw [show j+3=j+2+1 by omega,gf]
 have S:Real.Gamma (((j+3+m:ℕ):ℝ)+(j+3:ℕ))=((2*j+m+5).factorial:ℝ):=by
   rw [←Nat.cast_add,show j+3+m+(j+3)=2*j+m+5+1 by omega,gf]
 -- Keep the exact positive Gamma factorial arguments, not approximations.
 rw [T,U]
 have V':Real.Gamma ((j:ℝ)+3+(m:ℝ))=((j+m+2).factorial:ℝ):=by
   convert V using 1 <;>push_cast <;>ring
 have W':Real.Gamma ((j:ℝ)+3)=((j+2).factorial:ℝ):=by convert W using 1 <;>push_cast <;>ring
 have S':Real.Gamma ((j:ℝ)+3+(m:ℝ)+(j+3))=((2*j+m+5).factorial:ℝ):=by convert S using 1 <;>push_cast <;>ring
 rw [V',W',S']
 ring

/-- Exact polynomial expansion of the original 1−V=x+y−xy. -/
lemma binomial{R:Type*}[CommRing R](x y:R)(m:ℕ):
 (x+y-x*y)^m=∑b∈range (m+1),∑i∈range (b+1),
  ((m.choose b:R)*(b.choose i:R)*(-1)^i)*x^(m-b+i)*y^b:=by
 rw [show x+y-x*y=((-x+1)*y)+x by ring,add_pow]
 apply sum_congr rfl;intro b hb
 rw [mul_pow,add_pow]
 simp only [one_pow,mul_one,neg_eq_neg_one_mul x,mul_pow]
 simp only [mul_sum,sum_mul]
 apply sum_congr rfl;intro i hi
 rw [pow_add];ring

def mark(m a b:ℕ):ℚ:=
 if b ≤ m ∧ m-b ≤ a ∧ a ≤ m then
   (m.choose b:ℚ)*(b.choose (a-(m-b)):ℚ)*(-1:ℚ)^(a-(m-b)) else 0

lemma unique_tag(m a b:ℕ):
 (∑k∈range (m+1),∑i∈range (k+1),
   if k=b ∧ m-k+i=a then (m.choose k:ℚ)*(k.choose i:ℚ)*(-1:ℚ)^i else 0)=mark m a b:=by
 classical
 by_cases H:b ≤ m ∧ m-b ≤ a ∧ a ≤ m
 · rw [mark,if_pos H]
   rw [sum_eq_single b]
   · rw [sum_eq_single (a-(m-b))]
     · rw [if_pos (by omega)]
     · intro i hi J;rw [if_neg (by omega)]
     · intro J;exact False.elim (J (mem_range.mpr (by omega)))
   · intro k hk K;apply sum_eq_zero;intro i hi;rw [if_neg (by omega)]
   · intro B;exact False.elim (B (mem_range.mpr (by omega)))
 · rw [mark,if_neg H];apply sum_eq_zero;intro k hk;apply sum_eq_zero;intro i hi
   rw [mem_range] at hk hi;rw [if_neg (by omega)]

def uv(r a b:ℕ):ℚ:=∑j∈range (min a b+1),if r ≤ j then
 ∑m∈range (a+b-2*j+1),qRow r j m*mark m (a-j) (b-j) else 0

def raw(r a b:ℕ):ℚ:=(if a=0 then 0 else uv r (a-1) b)-
 (if b=0 then 0 else uv r a (b-1))

def inv3:Fin 4→ℚ:=![-5/6,20/9,-5/2,1]
def inv2:Fin 3→ℚ:=![9/7,-2,1]
def chiral(a i:ℕ):ℝ:=if i ≤ a then coeff ((i:ℝ)+3) (a-i) else 0

theorem true_inv3(i:Fin 4):
 (∑a:Fin 4,(inv3 a:ℝ)*chiral a i)=if i=(3:Fin 4) then 1 else 0:=by
 fin_cases i <;>norm_num [inv3,chiral,coeff,step,Fin.sum_univ_succ]
theorem true_inv2(i:Fin 3):
 (∑a:Fin 3,(inv2 a:ℝ)*chiral a i)=if i=(2:Fin 3) then 1 else 0:=by
 fin_cases i <;>norm_num [inv2,chiral,coeff,step,Fin.sum_univ_succ]

/-- Genuine two-variable descendant inverse in this exact corner.
On a true candidate chiral-primary coefficient array, the
projector uniquely reads the (3,2) entry, including every lower
first- and second-chiral descendant. -/
theorem inverse_corner(A:Fin 4→Fin 3→ℝ):
 (∑a:Fin 4,∑b:Fin 3,(inv3 a:ℝ)*(inv2 b:ℝ)*
   (∑i:Fin 4,∑j:Fin 3,chiral a i*chiral b j*A i j))=A 3 2:=by
 norm_num [inv3,inv2,chiral,coeff,step,Fin.sum_univ_succ] <;>ring

def primaryEight(r:ℕ):ℚ:=∑a:Fin 4,∑b:Fin 3,inv3 a*inv2 b*raw r a b

theorem measured_first_row:
 primaryEight 0= -1/49 ∧ primaryEight 1=1/7 ∧ primaryEight 2= -4/21:=by decide +kernel

#print axioms exact_coefficients
#print axioms binomial
#print axioms unique_tag
#print axioms inverse_corner
#print axioms measured_first_row
end AdS5CFT4.Protected.HiddenTen.PairShell
