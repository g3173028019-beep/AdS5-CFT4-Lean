import AdS5CFT4.SUSY.SU2TwoLoopRankRelations
import AdS5CFT4.SUSY.SU2TwoLoopRankProbes
import AdS5CFT4.SUSY.SU2TwoLoopFiniteBlock
/-! Full finite-rank quotient of the selected quartic
two-loop block: the actual relations eliminate two dimensions
at N=2 and one at N=3, and independent matrix probes rule out
any further relations. The nonzero Konishi difference supplies
one heavy state; the single linear physical kernel equation
gives respectively one, two, and three independent zero modes. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite (Poly)
set_option backward.isDefEq.respectTransparency false
lemma rank2_A:A4 2=E4 2-(1/2:ℂ) • C4 2:=by
 rw [MvPolynomial.smul_eq_C_mul]
 have H:=actual_rank2_relation.1
 have Q:((C (1/2:ℂ)):Poly 2 2)*2=1:=by
   rw [←map_ofNat C 2,←map_mul];norm_num
 calc
  _=C (1/2:ℂ)*2*A4 2:=by rw [Q,one_mul]
  _=C (1/2:ℂ)*(2*A4 2):=by ring
  _=C (1/2:ℂ)*(2*E4 2-C4 2):=by rw [H]
  _=E4 2-C (1/2:ℂ)*C4 2:=by rw [mul_sub,←mul_assoc,Q,one_mul]
lemma rank2_B:B4 2=(1/2:ℂ) • C4 2:=by
 rw [MvPolynomial.smul_eq_C_mul]
 have Q:((C (1/2:ℂ)):Poly 2 2)*2=1:=by
   rw [←map_ofNat C 2,←map_mul];norm_num
 calc
  _=C (1/2:ℂ)*2*B4 2:=by rw [Q,one_mul]
  _=C (1/2:ℂ)*(2*B4 2):=by ring
  _=C (1/2:ℂ)*C4 2:=by rw [actual_rank2_relation.2]
lemma rank3_E:E4 3=A4 3+(2:ℂ) • B4 3-(1/2:ℂ) • C4 3:=by
 simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
 have H:2*E4 3=2*A4 3+4*B4 3-C4 3:=by linear_combination -actual_rank3_relation
 have Q:((C (1/2:ℂ)):Poly 2 3)*2=1:=by
   rw [←map_ofNat C 2,←map_mul];norm_num
 calc
  _=C (1/2:ℂ)*2*E4 3:=by rw [Q,one_mul]
  _=C (1/2:ℂ)*(2*E4 3):=by ring
  _=C (1/2:ℂ)*(2*A4 3+4*B4 3-C4 3):=by rw [H]
  _=C (1/2:ℂ)*(2*A4 3+2*(2*B4 3)-C4 3):=by ring
  _=A4 3+2*B4 3-C (1/2:ℂ)*C4 3:=by rw [mul_sub,mul_add,←mul_assoc,←mul_assoc,Q,one_mul,one_mul]
theorem rank2_rep(a b c e:ℂ):
 block 2 a b c e=(c+(b-a)/2) • C4 2+(e+a) • E4 2:=by
 rw [block,rank2_A,rank2_B]
 module
theorem rank3_rep(a b c e:ℂ):
 block 3 a b c e=(a+e) • A4 3+(b+2*e) • B4 3+(c-e/2) • C4 3:=by
 rw [block,rank3_E]
 module
theorem kernel_equation{N:ℕ}(hN:2≤N)(a b c e:ℂ):
 D4 (block N a b c e)=0 ↔ 8*(N:ℂ)*a-4*(N:ℂ)*b-16*c+8*e=0:=by
 rw [physical_kernel_same (by omega),D2_read (by omega)]
 have H:(C a*8*(N:Poly 2 N)-C b*4*(N:Poly 2 N)-C c*16+C e*8)=
   C (8*(N:ℂ)*a-4*(N:ℂ)*b-16*c+8*e):=by
   simp only [map_add,map_sub,map_mul,map_natCast,map_ofNat]
   ring
 rw [H,mul_eq_zero]
 simp only [actual_nonzero hN,or_false,C_eq_zero]
theorem zero2(c e:ℂ):D4 (c • C4 2+e • E4 2)=0 ↔ e=2*c:=by
 have H:block 2 0 0 c e=c • C4 2+e • E4 2:=by simp [block]
 rw [←H,kernel_equation (by decide)]
 norm_num
 constructor <;> intro E0
 · linear_combination E0/8
 · linear_combination 8*E0
theorem zero3(a b c:ℂ):D4 (a • A4 3+b • B4 3+c • C4 3)=0 ↔ b=2*a-(4/3)*c:=by
 have H:block 3 a b c 0=a • A4 3+b • B4 3+c • C4 3:=by simp [block]
 rw [←H,kernel_equation (by decide)]
 norm_num
 constructor <;> intro E0
 · linear_combination -E0/12
 · linear_combination -12*E0
theorem zero_ge4{N:ℕ}(hN:4≤N)(a b c e:ℂ):
 D4 (block N a b c e)=0 ↔ b=2*a-(4/(N:ℂ))*c+(2/(N:ℂ))*e:=by
 rw [kernel_equation (by omega)]
 have H:(N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
 constructor <;> intro E0
 · field_simp [H];linear_combination -E0/4
 · field_simp [H] at E0
   linear_combination -4*E0
#print axioms rank2_rep
#print axioms rank3_rep
#print axioms kernel_equation
#print axioms zero2
#print axioms zero3
#print axioms zero_ge4
end AdS5CFT4.SUSY.SU2TwoLoop
