import AdS5CFT4.Protected.BKSCommWitnessWordRead
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open scoped Classical BigOperators
variable {N:ℕ}
def ncQW{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=w [0,0,0,1]-w [1,0,0,0]-2•w [0,0,1,0]+2•w [0,1,0,0]
def ncUW{M:Type*}[AddCommGroup M](w:List (Fin 2)→M):M:=w [0,0,1]-w [1,0,0]
lemma nc_trace_cyclic4a{R:Type*}[CommRing R](X Y:Mat N R):trace (Y*(X*(X*X)))=trace (X*(X*(X*Y))):=by rw [Matrix.trace_mul_comm Y (X*(X*X))];simp only [Matrix.mul_assoc]
lemma nc_trace_cyclic4b{R:Type*}[CommRing R](X Y:Mat N R):trace (X*(Y*(X*X)))=trace (X*(X*(X*Y))):=by
 calc
  _=trace (Y*(X*(X*X))):=by rw [Matrix.trace_mul_comm X (Y*(X*X))];simp only [Matrix.mul_assoc]
  _=_:=nc_trace_cyclic4a X Y
lemma nc_trace_cyclic4c{R:Type*}[CommRing R](X Y:Mat N R):trace (X*(X*(Y*X)))=trace (X*(X*(X*Y))):=by
 calc
  _=trace (X*(Y*(X*X))):=by rw [Matrix.trace_mul_comm X (X*(Y*X))];simp only [Matrix.mul_assoc]
  _=_:=nc_trace_cyclic4b X Y
lemma nc_trace_cyclic3{R:Type*}[CommRing R](X Y:Mat N R):trace (Y*(X*X))=trace (X*(X*Y)):=by rw [Matrix.trace_mul_comm Y (X*X),Matrix.mul_assoc]
lemma nc_trace_cyclic3b{R:Type*}[CommRing R](X Y:Mat N R):trace (X*(Y*X))=trace (X*(X*Y)):=Matrix.trace_mul_cycle' X Y X
theorem actual_ncR_low_words:bksLowRead 0 1 (ncR N)=(10*(N:Poly 2 N))•ncQW (ncWord N)-(10*trace (ncX N))•ncUW (ncWord N)+(10*trace (ncX N*ncX N))•ncC N:=by
 simp only [actual_nc_low,ncGrad_RY,ncGrad_RX,ncFY_words,ncFX_words,neg_smul,map_neg,map_smul,two_smul,ncFY,ncFX,map_add,map_sub,map_nsmul,actual_ncLeft_word]
 simp only [ncQW,ncUW,ncC,ncX,ncY,br,ncLeftRead,ncWord_cons,ncWord_nil,Matrix.one_mul,Matrix.mul_one,if_true,if_neg (show (0:Fin 2)≠1 by decide),if_neg (show (1:Fin 2)≠0 by decide),zero_add,add_zero,Matrix.trace_one,Fintype.card_fin,Matrix.mul_assoc]
 simp only [←Nat.cast_smul_eq_nsmul ℂ]
 apply Matrix.ext;intro i j
 simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,MvPolynomial.smul_eq_C_mul,smul_eq_mul,map_natCast,map_ofNat,Matrix.trace_mul_comm (Z (N:=N) (1:Fin 2)) (Z 0),nc_trace_cyclic3,nc_trace_cyclic3b,nc_trace_cyclic4a,nc_trace_cyclic4b,nc_trace_cyclic4c]
 ring
#print axioms actual_ncR_low_words
end AdS5CFT4.Protected.TwoLoopBPS
