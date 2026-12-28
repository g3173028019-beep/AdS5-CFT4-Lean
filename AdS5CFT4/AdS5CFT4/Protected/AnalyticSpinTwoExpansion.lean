import AdS5CFT4.Protected.AnalyticSpinTwoOdd
/-! Exact fourth-order Berezinian expansion in all four internal odd
variables for the null spin-(1,1) descendant. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open Matrix AdS5CFT4.SUSY
lemma Wcomm(B C:M):W B*W C=W C*W B:=by
 rw [products,products];congr 2;unfold mixedDet;ring
lemma topW (B:M):top*W B=0:=by
 have E:W (1:M)*W (1:M)=(-2:ℂ) • top:=by rw [square,Matrix.det_one,mul_one]
 have F:(-2:ℂ) • (top*W B)=0:=by
   rw [←smul_mul_assoc,←E,mul_assoc,Wcomm (1:M) B,←mul_assoc,Wcomm (1:M) B,mul_assoc,E,mul_smul_comm,Wtop,smul_zero]
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)
lemma top_square:top*top=0:=by
 have E:W (1:M)*W (1:M)=(-2:ℂ) • top:=by rw [square,Matrix.det_one,mul_one]
 have F:(-2:ℂ) • (top*top)=0:=by
   rw [←mul_smul_comm,←E,←mul_assoc,topW,zero_mul]
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)
lemma packet_mul(B C:M)(a b c d:ℂ):
 (1+a • W B+c • top)*(1+b • W C+d • top)=
  1+(a • W B+b • W C)+(c+d-a*b*mixedDet B C) • top:=by
 simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,smul_smul,products,Wtop,topW,top_square,smul_zero,add_zero,zero_add,smul_neg,←neg_smul,←add_smul]
 rw [show c+d-a*b*mixedDet B C=c+d+(-(a*b*mixedDet B C)) by ring]
 rw [add_smul,add_smul,neg_smul]
 simp only [smul_add,smul_neg,mul_smul_comm,smul_smul,neg_mul,mul_neg,neg_smul]
 rw [show b*(a*mixedDet B C)=a*b*mixedDet B C by ring]
 abel
def quadratic(m:ℕ)(a:ℂ)(B:M):G:=1+((m:ℂ)*a) • W B+
 (-(m:ℂ)*((m:ℂ)+1)*a^2*B.det) • top
lemma mixed_self(B:M):mixedDet B B=2*B.det:=by rw [Matrix.det_fin_two];unfold mixedDet;ring
theorem quadratic_power(m:ℕ)(a:ℂ)(B:M):(quadratic 1 a B)^m=quadratic m a B:=by
 induction m with
 | zero=>simp [quadratic]
 | succ m ih=>
   rw [pow_succ,ih]
   unfold quadratic
   rw [packet_mul,mixed_self,←add_smul]
   push_cast
   congr 2 <;>ring
lemma inverse_quadratic (a:ℂ)(B:M):
 (1-a • W B)*quadratic 1 a B=1 ∧ quadratic 1 a B*(1-a • W B)=1:=by
 rw [show (1-a • W B)=1+(-a) • W B+(0:ℂ) • top by simp [sub_eq_add_neg]]
 unfold quadratic
 rw [packet_mul,packet_mul,mixed_self,←add_smul,←add_smul]
 push_cast
 rw [show -a+1*a=0 by ring,show 1*a+ -a=0 by ring]
 rw [show (0:ℂ)+ -(1:ℂ)*(1+1)*a^2*B.det-(-a)*(1*a)*(2*B.det)=0 by ring,
     show -(1:ℂ)*(1+1)*a^2*B.det+0-(1*a)*(-a)*(2*B.det)=0 by ring]
 simp
-- The determinant-normalized inverse, including its actual fourth odd term.
def fullProp(x y:M):G:=(y.det/x.det) • quadratic 1 (x 1 1/x.det) y⁻¹
theorem full_inverse(x y:M)(hx:x.det≠0):
 det2 (fullSchur x y⁻¹)*fullProp x y=A y.det ∧
 fullProp x y*det2 (fullSchur x y⁻¹)=A y.det:=by
 rw [full_determinant,fullProp]
 let a:=x 1 1/x.det
 have E:x.det*a=x 1 1:=by dsimp [a];field_simp
 have D:A x.det-x 1 1 • W y⁻¹=x.det • (1-a • W y⁻¹):=by
    rw [smul_sub,smul_smul,E,Algebra.algebraMap_eq_smul_one]
 rw [D]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 have X:=inverse_quadratic a y⁻¹
 rw [X.1,X.2,Algebra.algebraMap_eq_smul_one]
 have E₁:x.det*(y.det/x.det)=y.det:=by field_simp
 have E₂:(y.det/x.det)*x.det=y.det:=by field_simp
 rw [E₁,E₂];constructor <;>rfl
lemma top_read_unit:topRead (1:G)=0:=by
 unfold topRead read SUSY.insert;rw [CliffordAlgebra.contractLeft_one];simp
lemma top_read_bilinear(i j:Fin 4):topRead (e i*e j)=0:=by
 change topRead (pair (rBasis i) (rBasis j))=0
 unfold topRead
 rw [pair_coeff,map_smul,map_smul,show SUSY.insert (rCovector 2) (1:G)=0 from CliffordAlgebra.contractLeft_one _ _]
 simp
lemma topRead_add(F H:G):topRead (F+H)=topRead F+topRead H:=by unfold topRead read;simp only [map_add]
lemma topRead_smul(c:ℂ)(F:G):topRead (c • F)=c • topRead F:=by unfold topRead read;simp only [map_smul]
lemma top_read_W(B:M):topRead (W B)=0:=by
 unfold W
 simp only [topRead_add,topRead_smul,top_read_bilinear,smul_zero,add_zero]
theorem raw_top(m n:ℕ)(a b:ℂ)(B C:M):
 topRead ((quadratic 1 a B)^m*(quadratic 1 b C)^n)=
 (-(m:ℂ)*((m:ℂ)+1)*a^2*B.det-(n:ℂ)*((n:ℂ)+1)*b^2*C.det-(m:ℂ)*n*a*b*mixedDet B C) • (1:G):=by
 rw [quadratic_power,quadratic_power]
 unfold quadratic
 rw [packet_mul]
 simp only [topRead_add,topRead_smul,top_read_unit,top_read_W,read_top,smul_zero,add_zero,zero_add]
 congr 1
 ring
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.full_inverse
#print axioms AdS5CFT4.Protected.Analytic.raw_top
