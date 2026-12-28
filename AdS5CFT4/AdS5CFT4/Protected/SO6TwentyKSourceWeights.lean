import AdS5CFT4.Protected.SO6TwentyKSourceGram
import AdS5CFT4.Protected.SO6TwentyReducedSpectrum
noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource
open MeasureTheory MvPolynomial Matrix
open scoped Classical ComplexConjugate
open AdS5CFT4.Protected
open AdS5CFT4.Protected.SixSinglet.SmallRank
abbrev P3:=P (Fin 3)
def c:P3:=sourceC 0 1
def e:P3:=sourceE 0 1
def p:P3:=e-C (1/3:ℂ)*c
def v:P3:=c-C (3/5:ℂ)*p
lemma inner_swap(a b:P3):Gaussian.inner b a=conj (Gaussian.inner a b):=by
 unfold Gaussian.inner;rw [←integral_conj];simp [map_mul,mul_comm]
lemma iScalarL(k:ℂ)(a b:P3):Gaussian.inner (C k*a) b=conj k*Gaussian.inner a b:=by
 unfold Gaussian.inner
 have E(x:F×Fin 3→ℂ):conj (eval x (C k*a))*eval x b=conj k*(conj (eval x a)*eval x b):=by simp [map_mul];ring
 simp_rw [E,integral_const_mul]
lemma cc(h:Adj (Fin 3)):Gaussian.inner c c=528:=by unfold c;rw [measured_CC h 0 1 (by decide)];norm_num
lemma ce(h:Adj (Fin 3)):Gaussian.inner c e=336:=by unfold c e;rw [measured_CE h 0 1 (by decide)];norm_num
lemma cp(h:Adj (Fin 3)):Gaussian.inner c p=160:=by unfold p;rw [iSubR,iScalarR,ce h,cc h];norm_num
lemma pc(h:Adj (Fin 3)):Gaussian.inner p c=160:=by rw [inner_swap,cp h];norm_num [map_ofNat]
/-- On actual SU2 quotient HC=48C−24E and HP=0. Hermiticity
of this physical closed one-loop scalar operator means <P,HC>=0.
Only this actual pairing identity is needed, not an assumed EE norm. -/
theorem pp(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):Gaussian.inner p p=800/3:=by
 rw [iSubR,iScalarR,iScalarR,pc h] at hSelf
 change Gaussian.inner p (e-C (1/3:ℂ)*c)=_
 rw [iSubR,iScalarR,pc h]
 linear_combination (-1/24:ℂ)*hSelf
lemma pv(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):Gaussian.inner p v=0:=by unfold v;rw [iSubR,iScalarR,pc h,pp h hSelf];norm_num [map_ofNat]
lemma vp(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):Gaussian.inner v p=0:=by rw [inner_swap,pv h hSelf,map_zero]
theorem long_norm(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):Gaussian.inner v v=432:=by
 unfold v;rw [iSubL,iSubR,iSubR,iScalarR,iScalarL,iScalarL,iScalarR,cc h,cp h,pc h,pp h hSelf];norm_num [map_ofNat]
lemma protected_norm(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):Gaussian.inner (C (3/5:ℂ)*p) (C (3/5:ℂ)*p)=96:=by rw [iScalarL,iScalarR,pp h hSelf];norm_num [map_ofNat]
lemma source_decomposition:c=C (3/5:ℂ)*p+v:=by unfold v;ring
/-- Original trace coordinate binding using the actual orthonormal
traceless color basis: hT is its stated historical pair-trace identity. -/
theorem actual_trace_read(X:F×Fin 3→ℂ)(Y:Fields 2)(hT:∀s t:F,eval X (T (ι:=Fin 3) s t)=(Y s*Y t).trace):eval X c=twC Y ∧ eval X e=twE Y:=by
 constructor
 · unfold c sourceC H;rw [K_trace];simp only [map_mul,map_sum,map_sub,hT]
   unfold twC c20;simp_rw [←Finset.mul_sum];ring
 · unfold e sourceE row twE e20;simp only [map_sub,map_sum,map_mul,hT,pow_two]
/-- Coordinates use the previously verified literal SU2 quotient. -/
theorem original_eigen_coords:
 Twenty.red₂.mulVec ![-1/3,1]=0 ∧ Twenty.red₂.mulVec ![6/5,-3/5]=(40:ℝ) • ![6/5,-3/5]:=by
 constructor <;>funext i <;>fin_cases i <;>norm_num [Twenty.red₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
/-- Bare no-internal-contraction K×(Q00−Q11) tree OPE source. Real
external two-point factors are the actual measured K=36 and H=12. -/
theorem normalized_weights(h:Adj (Fin 3))(hSelf:Gaussian.inner p (C (48:ℂ)*c-C (24:ℂ)*e)=0):
 (Gaussian.inner (C (3/5:ℂ)*p) (C (3/5:ℂ)*p)).re/((Gaussian.inner (K:P3) K).re*(Gaussian.inner (H (ι:=Fin 3) 0 1) (H 0 1)).re)=2/9 ∧
 (Gaussian.inner v v).re/((Gaussian.inner (K:P3) K).re*(Gaussian.inner (H (ι:=Fin 3) 0 1) (H 0 1)).re)=1:=by
 rw [protected_norm h hSelf,long_norm h hSelf,Knorm,Hnorm 0 1 (by decide)];norm_num
#print axioms actual_trace_read
#print axioms original_eigen_coords
#print axioms normalized_weights
end AdS5CFT4.Protected.TwentyKSource
