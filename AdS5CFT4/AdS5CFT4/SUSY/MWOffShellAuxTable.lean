import AdS5CFT4.SUSY.MWOffShellBilinear
/-! Eight concrete spinor directions (one epsilon and seven
candidate auxiliary directions) for a single chosen null
translation. Certificate computed in the already-proved literal
Gaussian-integer Clifford reads; no arbitrary spinor metric is
postulated. The Majorana nature is connected in a separate leaf. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWOffShell
open IIBSpin MWFierz SchurKK ClassicalSYM
def auxFirst:Fin 4→S16:=
 ![p00,p01,(Sum.inr 0,Sum.inr 0),(Sum.inr 0,Sum.inr 1)]
def auxSecond:Fin 4→S16:=
 ![p11,p10,(Sum.inr 1,Sum.inr 1),(Sum.inr 1,Sum.inr 0)]
def auxSign(k:Fin 4):ℤ:=if k=0∨k=2 then 1 else -1
def cA(b:Bool):ZC:=if b then (0,1) else (1,0)
def cB(k:Fin 4)(b:Bool):ZC:=if b then (0,-auxSign k) else (auxSign k,0)
def auxBasis(p:S16):V32:=Pi.single (Sum.inl p) 1
def aux(k:Fin 4)(b:Bool):V32:=ev (cA b) • auxBasis (auxFirst k)+ev (cB k b) • auxBasis (auxSecond k)
lemma aux_primary:aux 0 false=e:=by
 rw [e_read]
 simp [aux,cA,cB,auxSign,auxBasis,auxFirst,auxSecond,ev]
def readCode(i:I10)(p q:S16):ZC:=
 match i with
 | .inl j=>zmul (0,-1) (zmul (tabJS (MWFierz.code p.1) (MWFierz.code q.1))
    (tabA j (MWFierz.code p.2) (MWFierz.code q.2)))
 | .inr j=> -(zmul (tabS j (MWFierz.code p.1) (MWFierz.code q.1))
    (tabJA (MWFierz.code p.2) (MWFierz.code q.2)))
lemma readCode_actual(i:I10)(p q:S16):ev (readCode i p q)=MWFierz.read i p q:=by
 rcases i with j|j
 · rw [readCode,ev_mul,ev_mul,readA,JS_read,A_read]
   have H:ev (0,-1)= -Complex.I:=by norm_num [ev]
   rw [H]
 · rw [readCode,ev_neg,ev_mul,readS,S_read,JA_read]
def pairCode(k l:Fin 4)(b c:Bool)(i:I10):ZC:=
 zmul (zmul (cA b) (cA c)) (readCode i (auxFirst k) (auxFirst l))+
 zmul (zmul (cA b) (cB l c)) (readCode i (auxFirst k) (auxSecond l))+
 zmul (zmul (cB k b) (cA c)) (readCode i (auxSecond k) (auxFirst l))+
 zmul (zmul (cB k b) (cB l c)) (readCode i (auxSecond k) (auxSecond l))
def expected(i:I10):ZC:=if i=timeIdx then (2,0) else if i=(Sum.inr 4:I10) then (-2,0) else 0
/-- Small exact integer certificate of the paired eight basis
directions on each of the ten original Lorentz slots. -/
theorem aux_cert(i:I10)(k:Fin 4)(b:Bool):
 ∀l:Fin 4,∀c:Bool,pairCode k l b c i=if k=l∧b=c then expected i else 0:=by
 rcases i with j|j <;>fin_cases j <;>fin_cases k <;>cases b <;> decide
lemma bil_left_smul'(c:ℂ)(u v:V32)(A:M32):bil (c • u) v A=c*bil u v A:=by
 simp [bil,smul_dotProduct,smul_eq_mul]
lemma bil_right_smul'(c:ℂ)(u v:V32)(A:M32):bil u (c • v) A=c*bil u v A:=by
 simp [bil,dotProduct_smul,Matrix.mulVec_smul,smul_eq_mul]
theorem aux_bilinear_actual(i:I10)(k l:Fin 4)(b c:Bool):
 vectorBil (aux k b) (aux l c) i=ev (pairCode k l b c i):=by
 unfold vectorBil aux pairCode
 simp only [bil_left_add,bil_right_add,bil_left_smul',bil_right_smul',auxBasis,vec_single,ev_add,ev_mul,readCode_actual]
 ring
lemma expected_actual(i:I10):ev (expected i)=vectorBil e e i:=by
 rw [actual_translation_vector]
 unfold expected
 split_ifs <;>norm_num [ev]
theorem aux_gram(i:I10)(k l:Fin 4)(b c:Bool):
 vectorBil (aux k b) (aux l c) i=if k=l∧b=c then vectorBil e e i else 0:=by
 rw [aux_bilinear_actual,aux_cert i k b l c]
 split_ifs
 · exact expected_actual _
 · norm_num [ev]
#print axioms aux_cert
#print axioms aux_bilinear_actual
#print axioms aux_gram
end AdS5CFT4.SUSY.MWOffShell
