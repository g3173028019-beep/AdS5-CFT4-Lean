import AdS5CFT4.SUSY.RankWallOSpAlgebra
/-! Explicit embedding in the earlier actual su(2,2|4)
supertwistor algebra, with its one projective central line.
The null-to-real U is unitary and sends H to iJ.
The real symplectic/orthogonal even blocks both have zero
ordinary trace, so no extra quotient changes the osp carrier.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.Super.RankOSp
open IIBSpin SharedGrading

def U:TMat:=fromBlocks 1 0 0 (Complex.I • (1:Bispinor))
lemma U_unit:Uᴴ*U=1:=by
 simp [U,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
   smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.I_mul_I]
lemma U_unit_right:U*Uᴴ=1:=by
 simp [U,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
  smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.I_mul_I]
lemma U_metric:Uᴴ*H*U=Complex.I • J:=by
 simp [U,H,J,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_smul,
   smul_mul_assoc,mul_smul_comm,smul_smul,Complex.star_def,Complex.I_mul_I,neg_smul]
lemma H_U:H*U=U*(Complex.I • J):=by
 rw [←U_metric]
 calc
  _=(U*Uᴴ)*(H*U):=by rw [U_unit_right,one_mul]
  _=_:=by noncomm_ring
lemma U_H:Uᴴ*H=(Complex.I • J)*Uᴴ:=by
 rw [←U_metric]
 calc
  _=(Uᴴ*H)*(U*Uᴴ):=by rw [U_unit_right,mul_one]
  _=_:=by noncomm_ring

lemma symp_trace(A:TMat)(h:Aᵀ*J+J*A=0):A.trace=0:=by
 have E:=congrArg (fun X:TMat=>X*J) (eq_neg_of_add_eq_zero_left h)
 rw [Matrix.mul_assoc,J_sq,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,neg_inj] at E
 have F:=congrArg Matrix.trace E
 rw [Matrix.trace_transpose,Matrix.trace_mul_comm (J*A) J,←Matrix.mul_assoc,J_sq,Matrix.neg_mul,
   Matrix.one_mul,Matrix.trace_neg] at F
 linear_combination F/2
lemma orth_trace(D:FMat)(h:Dᵀ+D=0):D.trace=0:=by
 have E:=congrArg Matrix.trace (eq_neg_of_add_eq_zero_left h)
 rw [Matrix.trace_transpose,Matrix.trace_neg] at E
 linear_combination E/2

def embA(A:TMat):TMat:=U*A*Uᴴ
def embB(B:SpinFlavor):SpinFlavor:=U*B
lemma embA_trace(A:TMat):(embA A).trace=A.trace:=by
 rw [embA,Matrix.trace_mul_comm (U*A) Uᴴ,←Matrix.mul_assoc,U_unit,Matrix.one_mul]
theorem ambient_even(A:TMat)(D:FMat)(h:OSPEven A D):EvenReal (embA A) D:=by
 constructor
 · rw [embA,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    conjTranspose_of_real A h.1]
   calc
    _=(U*Aᵀ)*(Uᴴ*H)+(H*U)*A*Uᴴ:=by noncomm_ring
    _=(U*Aᵀ)*((Complex.I • J)*Uᴴ)+(U*(Complex.I • J))*A*Uᴴ:=by rw [U_H,H_U]
    _=U*(Aᵀ*(Complex.I • J)+(Complex.I • J)*A)*Uᴴ:=by noncomm_ring
    _=_:=by rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add,h.2.2.1,smul_zero,Matrix.mul_zero,Matrix.zero_mul]
 constructor
 · rw [conjTranspose_of_real D h.2.1,h.2.2.2]
 · rw [embA_trace,symp_trace A h.2.2.1,orth_trace D h.2.2.2]
def ambientRaw(A:TMat)(D:FMat)(h:OSPEven A D):RawEven:=⟨embA A,D,ambient_even A D h⟩

theorem normal_unchanged(A:TMat)(D:FMat)(h:OSPEven A D):
 normal (ambientRaw A D h)=(embA A,D):=by
 simp [normal,traceMean,ambientRaw,orth_trace D h.2.2.2]

lemma ambient_lower(B:SpinFlavor)(hb:entryReal B):
 Complex.I • ((embB B)ᴴ*H)= (-(Bᵀ*J))*Uᴴ:=by
 rw [embB,Matrix.conjTranspose_mul,conjTranspose_of_real B hb,Matrix.mul_assoc,U_H,←Matrix.mul_assoc,
   Matrix.mul_smul,Matrix.smul_mul,smul_smul,Complex.I_mul_I,neg_one_smul,Matrix.neg_mul]

def U8:SMat:=fromBlocks U 0 0 1
def UI8:SMat:=fromBlocks Uᴴ 0 0 1
lemma conjugating_inverse:UI8*U8=1:=by
 simp [U8,UI8,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,U_unit]
lemma conjugating_inverse_right:U8*UI8=1:=by
 simp [U8,UI8,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,U_unit_right]
def emb8(X:SMat):SMat:=U8*X*UI8
lemma emb8_mul(X Y:SMat):emb8 (X*Y)=emb8 X*emb8 Y:=by
 unfold emb8
 calc
  _=(U8*X)*(UI8*U8)*Y*UI8:=by rw [conjugating_inverse,Matrix.mul_one,Matrix.mul_assoc U8 X Y]
  _=_:=by noncomm_ring
lemma emb8_add(X Y:SMat):emb8 (X+Y)=emb8 X+emb8 Y:=by
 unfold emb8;rw [Matrix.mul_add,Matrix.add_mul]
lemma emb8_sub(X Y:SMat):emb8 (X-Y)=emb8 X-emb8 Y:=by
 unfold emb8;rw [Matrix.mul_sub,Matrix.sub_mul]
theorem super_embedding(p q:Bool)(X Y:SMat):
 emb8 (superBracket p q X Y)=superBracket p q (emb8 X) (emb8 Y):=by
 cases p <;>cases q <;>simp [superBracket,emb8_add,emb8_sub,emb8_mul]

theorem actual_even_embedding(A:TMat)(D:FMat):emb8 (evenM A D)=evenM (embA A) D:=by
 simp [emb8,U8,UI8,embA,evenM,Matrix.fromBlocks_multiply]
theorem actual_odd_embedding(B:SpinFlavor)(hb:entryReal B):
 emb8 (OSPRawOdd B)=oddM (embB B):=by
 calc
  _=fromBlocks 0 (U*B) ((-(Bᵀ*J))*Uᴴ) 0:=by
   simp [emb8,U8,UI8,OSPRawOdd,Matrix.fromBlocks_multiply]
  _=_:=by rw [oddM,ambient_lower B hb,embB]

#print axioms U_metric
#print axioms ambient_even
#print axioms normal_unchanged
#print axioms super_embedding
#print axioms actual_odd_embedding
end AdS5CFT4.SUSY.Super.RankOSp
