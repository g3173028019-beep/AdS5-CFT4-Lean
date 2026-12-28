import AdS5CFT4.Moduli.TenS5ChiralE6GaugeSignSlots
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
def Zsign(q:SignChoice):M27:=diagonal (fun n=>(sign27 q n:ℝ))
lemma actual_Zdiag(q:SignChoice)(f:Idx→ℝ):Zsign q*diagonal f*Zsign q=diagonal f:=by
 unfold Zsign;rw [diagonal_mul_diagonal,diagonal_mul_diagonal];ext i j
 by_cases h:i=j
 · subst j;simp only [Matrix.diagonal,Matrix.of_apply,if_true]
   have S:((sign27 q i:ℤ):ℝ)^2=1:=by exact_mod_cast cert_sign27_square q i
   linear_combination f i*S
 · simp [Matrix.diagonal,h]
lemma actual_Zsquare(q:SignChoice):Zsign q*Zsign q=1:=by
 have H:=actual_Zdiag q (fun _=>1)
 change Zsign q*(1:M27)*Zsign q=1 at H
 simpa using H
lemma actual_Zprod(q:SignChoice)(A B:M27):Zsign q*(A*B)*Zsign q=(Zsign q*A*Zsign q)*(Zsign q*B*Zsign q):=by
 symm
 calc _=Zsign q*A*(Zsign q*Zsign q)*B*Zsign q:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [actual_Zsquare,mul_one];simp only [Matrix.mul_assoc]
lemma actual_Ztrace(q:SignChoice)(A:M27):(Zsign q*A*Zsign q).trace=A.trace:=by rw [Matrix.trace_mul_cycle,actual_Zsquare,one_mul]
/-- Actual SO(3)×SO(3) sign rotations preserve chiral generator. -/
theorem actual_ZX(q:SignChoice):Zsign q*X*Zsign q=X:=by
 ext i j;unfold Zsign;rw [Matrix.mul_diagonal,Matrix.diagonal_mul];unfold X mono
 by_cases h:i=xPartner j
 · subst i;simp only [if_true];by_cases hx:xSign j=0
   · simp [hx]
   · have E:((sign27 q (xPartner j):ℤ):ℝ)*(sign27 q j:ℝ)=1:=by exact_mod_cast cert_sign_X q j hx
     linear_combination (xSign j:ℝ)*E
 · simp [h]
/-- Actual physical gauge generator transforms by its character. -/
theorem actual_ZJ(q:SignChoice)(g:Pair15):Zsign q*ordinaryJ g*Zsign q=(signGauge q g:ℝ)•ordinaryJ g:=by
 ext i j;unfold Zsign;rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul];unfold ordinaryJ mono
 by_cases h:i=jPartner g j
 · subst i;simp only [if_true];by_cases hj:jSign g j=0
   · simp [hj]
   · have E:((sign27 q (jPartner g j):ℤ):ℝ)*(sign27 q j:ℝ)=(signGauge q g:ℝ):=by exact_mod_cast cert_sign_J g q j hj
     linear_combination (jSign g j:ℝ)*E
 · simp [h]
lemma actual_Zboost(q:SignChoice)(χ:ℝ):Zsign q*boost χ*Zsign q=boost χ:=by
 have HP:Zsign q*P*Zsign q=P:=actual_Zdiag q supportReal
 unfold boost mixMatrix
 simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_smul,Matrix.smul_mul,actual_Zsquare,HP,actual_ZX]
lemma actual_Zupper(q:SignChoice)(d:Vec)(χ:ℝ):Zsign q*upper d χ*Zsign q=upper d χ:=by
 have D:Zsign q*Dmat d*Zsign q=Dmat d:=actual_Zdiag q (Dweight d)
 unfold upper;simp only [actual_Zprod,D,actual_Zboost]
lemma actual_Zlower(q:SignChoice)(d:Vec)(χ:ℝ):Zsign q*lower d χ*Zsign q=lower d χ:=by
 have D:Zsign q*Dinv d*Zsign q=Dinv d:=actual_Zdiag q (fun n=>(Dweight d n)⁻¹)
 unfold lower;simp only [actual_Zprod,D,actual_Zboost]
lemma actual_Zcomm(q:SignChoice)(g:Pair15)(M:M27)(hM:Zsign q*M*Zsign q=M):Zsign q*commM (ordinaryJ g) M*Zsign q=(signGauge q g:ℝ)•commM (ordinaryJ g) M:=by
 unfold commM;simp only [Matrix.mul_sub,Matrix.sub_mul,actual_Zprod,actual_ZJ,hM,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
#print axioms actual_ZX
#print axioms actual_ZJ
#print axioms actual_Zupper
#print axioms actual_Zlower
#print axioms actual_Zcomm
end AdS5CFT4.Moduli.ChiralE6
