import AdS5CFT4.Protected.BKSPurePairSeparatedMeasure
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.SUSY.SU2TwoLoop (joinEight)
open scoped Classical BigOperators
variable {N:ℕ}
def bksOneZ(N:ℕ):Mat N (BKSOne N):=fun i j=>X (i,j)
def bksOneS(N:ℕ):Mat N (BKSOne N):=bksOneZ N-(C (1/(N:ℂ))*trace (bksOneZ N))•1
def bksOneTrace(N p:ℕ):BKSOne N:=trace ((bksOneS N)^p)
def bksOneFirst(N:ℕ)(q:ℕ)(e:Ix N):BKSOne N:=C (1/((q+1:ℕ):ℂ))*pderiv e (bksOneTrace N (q+1))
lemma bksTag_oneZ(a:Fin 2):(bksTag (N:=N) a).toRingHom.mapMatrix (bksOneZ N)=Z a:=by
 apply Matrix.ext;intro i j
 change bksTag a (X (i,j))=X (a,i,j)
 exact bksTag_X a (i,j)
lemma bksTag_oneS(a:Fin 2):(bksTag (N:=N) a).toRingHom.mapMatrix (bksOneS N)=S a:=by
 have H:bksTag a (trace (bksOneZ N))=trace (Z (N:=N) a):=by
   change (bksTag a).toRingHom (trace (bksOneZ N))=_
   rw [map_trace_ring,bksTag_oneZ]
 apply Matrix.ext;intro i j
 change bksTag a (bksOneS N i j)=S a i j
 unfold bksOneS S
 simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,H,bksTag_C]
 by_cases h:i=j <;>simp [Matrix.one_apply,h,bksOneZ,Z,bksTag_X,ic]
theorem bksTag_oneTrace(a:Fin 2)(p:ℕ):bksTag a (bksOneTrace N p)=pureTrace N a p:=by
 unfold bksOneTrace pureTrace
 change (bksTag a).toRingHom (trace ((bksOneS N)^p))=_
 rw [map_trace_ring,map_pow,bksTag_oneS]
lemma bksTag_oneFirst(a:Fin 2)(q:ℕ)(e:Ix N):bksTag a (bksOneFirst N q e)=firstMark a e q:=by
 rw [bksOneFirst,map_mul,bksTag_C,←bksTag_deriv,bksTag_oneTrace,actual_pure_trace_first,nsmul_eq_mul]
 have H:(C (1/((q+1:ℕ):ℂ)):Poly 2 N)*((q+1:ℕ):Poly 2 N)=1:=by
   rw [←map_natCast (C:ℂ→+*Poly 2 N),←map_mul,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero q),map_one]
 rw [←mul_assoc,H,one_mul]
def bksOneJoin(N:ℕ)(j k:ℕ)(e f:Ix N):BKSOne N:=joinEight (E (d f)) (bksOneS N) (br (bksOneS N) (E e)) ((bksOneS N)^j) ((bksOneS N)^k)
lemma bksTag_oneJoin(a:Fin 2)(j k:ℕ)(e f:Ix N):bksTag a (bksOneJoin N j k e f)=joinEight (E (d f)) (S a) (br (S a) (E e)) ((S a)^j) ((S a)^k):=by
 change (bksTag a).toRingHom (bksOneJoin N j k e f)=_
 simp only [bksOneJoin,map_joinEight,map_color_E,map_color_br,map_pow,bksTag_oneS]
def bksOneQuad(N r:ℕ)(e f:Ix N):BKSOne N:=trace (br (bksOneS N) (E e)*br ((bksOneS N)^r) (E (d f)))
lemma bksTag_oneQuad(a:Fin 2)(r:ℕ)(e f:Ix N):bksTag a (bksOneQuad N r e f)=trace (br (S a) (E e)*br ((S a)^r) (E (d f))):=by
 change (bksTag a).toRingHom (bksOneQuad N r e f)=_
 simp only [bksOneQuad,map_trace_ring,map_mul,map_color_br,map_color_E,map_pow,bksTag_oneS]
#print axioms bksTag_oneTrace
#print axioms bksTag_oneFirst
#print axioms bksTag_oneJoin
#print axioms bksTag_oneQuad
end AdS5CFT4.Protected.TwoLoopBPS
