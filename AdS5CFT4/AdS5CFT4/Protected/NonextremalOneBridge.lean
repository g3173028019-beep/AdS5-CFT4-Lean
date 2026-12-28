import AdS5CFT4.Protected.FlavorCyclicTrace
import AdS5CFT4.Protected.NonextremalOneBridgeMerge
import AdS5CFT4.Protected.PlanarSingleCycle

/-! General nonextremal half-BPS family with one propagator between
the two short traces, and q,r≥1 to the long trace. The contracted
short words are literally Tr(XY^r), Tr(X†Z^q). The long word
is summed over every Y†/Z† placement; unmatched flavors vanish.
Actual three independent complex adjoint Gaussian integrals then
give (r+1)(q+1) times the ORIGINAL unflavored two-point trace
norm at q+r. No new planar assumption or extrapolation from 334. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open AdS5CFT4.Protected.FlavorWick
open AdS5CFT4.Protected.TraceSplit (tr literal_cycle)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open scoped Classical ComplexConjugate

abbrev ZLabel(N:ℕ):=Bool×Edge N
abbrev Joint(N:ℕ):=(ZLabel N→ℂ)×(Edge N→ℂ)
def longTrace{N r q:ℕ}(g:Fin (r+q)→Bool)(z:ZLabel N→ℂ):ℂ:=
 eval z (flavoredTrace g (finRotate (r+q)))
def leftShort{N:ℕ}(r:ℕ)(w:Joint N):ℂ:=
 Matrix.trace (readMatrix N w.2*(matFlavor w.1 false)^r)
def rightShort{N:ℕ}(q:ℕ)(w:Joint N):ℂ:=
 Matrix.trace ((readMatrix N w.2)ᴴ*(matFlavor w.1 true)^q)
def jointDensity{N r q:ℕ}(g:Fin (r+q)→Bool)(w:Joint N):ℂ:=
 conj (longTrace g w.1)*leftShort r w*rightShort q w
def jointLaw(N:ℕ):Measure (Joint N):=(Gaussian.ensemble (ZLabel N)).prod (Gaussian.ensemble (Edge N))

def polyMat(N:ℕ)(b:Bool):Matrix (Fin N) (Fin N) (MvPolynomial (ZLabel N) ℂ):=fun i j=>X (b,i,j)
lemma eval_polyPower{N:ℕ}(b:Bool)(k:ℕ)(i j:Fin N)(z:ZLabel N→ℂ):
 eval z (((polyMat N b)^k) i j)=((matFlavor z b)^k) i j:=by
 have E:RingHom.mapMatrix (eval z) (polyMat N b)=matFlavor z b:=by ext i j;simp [polyMat,matFlavor]
 have H:=(congrArg (fun A:OneBridge.Mat N=>A i j) (map_pow (RingHom.mapMatrix (eval z)) (polyMat N b) k))
 simpa [E] using H

lemma left_read{N:ℕ}(r:ℕ)(w:Joint N):
 leftShort r w=∑e:Edge N,w.2 e*((matFlavor w.1 false)^r) e.2 e.1:=by
 simp [leftShort,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,readMatrix,Fintype.sum_prod_type]
lemma right_read{N:ℕ}(q:ℕ)(w:Joint N):
 rightShort q w=∑e:Edge N,conj (w.2 e)*((matFlavor w.1 true)^q) e.1 e.2:=by
 simp [rightShort,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,readMatrix,Fintype.sum_prod_type,Matrix.conjTranspose_apply]
 exact sum_comm

def zComponent{N r q:ℕ}(g:Fin (r+q)→Bool)(e f:Edge N)(z:ZLabel N→ℂ):ℂ:=
 conj (longTrace g z)*eval z (((polyMat N false)^r) e.2 e.1*((polyMat N true)^q) f.1 f.2)
def xComponent{N:ℕ}(e f:Edge N)(x:Edge N→ℂ):ℂ:=conj (x f)*x e
lemma joint_expand{N r q:ℕ}(g:Fin (r+q)→Bool)(w:Joint N):
 jointDensity g w=∑e:Edge N,∑f:Edge N,zComponent g e f w.1*xComponent e f w.2:=by
 unfold jointDensity
 rw [left_read,right_read]
 simp_rw [Finset.mul_sum,Finset.sum_mul]
 rw [sum_comm]
 apply sum_congr rfl;intro e he
 apply sum_congr rfl;intro f hf
 unfold zComponent xComponent
 rw [map_mul,eval_polyPower,eval_polyPower]
 ring

theorem full_joint_L1{N r q:ℕ}(g:Fin (r+q)→Bool):
 Integrable (jointDensity g) (jointLaw N):=by
 have E:jointDensity g=(fun w:Joint N=>∑e:Edge N,∑f:Edge N,zComponent g e f w.1*xComponent e f w.2):=funext (joint_expand g)
 rw [E]
 apply integrable_finsetSum;intro e he
 apply integrable_finsetSum;intro f hf
 have A:Integrable (zComponent g e f) (Gaussian.ensemble (ZLabel N)):=Gaussian.integrable_pair _ _
 have B:Integrable (xComponent e f) (Gaussian.ensemble (Edge N)):=by
  unfold xComponent
  simpa only [eval_X] using (Gaussian.integrable_pair (X f:P N) (X e:P N))
 exact A.mul_prod B

theorem measured_joint{N r q:ℕ}(h:0<r+q)(g:Fin (r+q)→Bool):
 (∫w,jointDensity g w ∂jointLaw N)=
 Gaussian.inner (flavoredTrace (N:=N) g (finRotate (r+q))) (flavoredTrace (twoLetters r q) (finRotate (r+q))) :=by
 unfold jointLaw
 rw [integral_prod _ (full_joint_L1 g)]
 unfold Gaussian.inner
 apply integral_congr_ae
 filter_upwards [] with z
 have E(x:Edge N→ℂ):jointDensity g (z,x)=conj (longTrace g z)*
  (Matrix.trace (readMatrix N x*(matFlavor z false)^r)*Matrix.trace ((readMatrix N x)ᴴ*(matFlavor z true)^q)):=by
   unfold jointDensity leftShort rightShort;ring
 simp_rw [E]
 rw [integral_const_mul,merged_power_word,←merged_flavor_trace h]
 rfl

lemma short_placement{N:ℕ}(Y X:Mat N)(r:ℕ):
 (∑a∈range (r+1),Matrix.trace (Y^a*X*Y^(r-a)))=(r+1:ℂ)*Matrix.trace (X*Y^r):=by
 have E(a:ℕ)(h:a∈range (r+1)):Matrix.trace (Y^a*X*Y^(r-a))=Matrix.trace (X*Y^r):=by
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,←pow_add]
  rw [show r-a+a=r by have H:=mem_range.mp h;omega]
 rw [sum_congr rfl E]
 simp [nsmul_eq_mul,Nat.cast_add]

def generalizedCoefficient(N r q:ℕ):ℂ:=((r:ℂ)+1)*((q:ℂ)+1)*
 ∑g:Fin (r+q)→Bool,∫w,jointDensity g w ∂jointLaw N

theorem exact_one_bridge{N r q:ℕ}(hr:0<r)(hq:0<q):
 generalizedCoefficient N r q=((r:ℂ)+1)*((q:ℂ)+1)*Gaussian.inner (tr N (r+q)) (tr N (r+q)):=by
 unfold generalizedCoefficient
 have H:0<r+q:=by omega
 simp_rw [measured_joint H]
 rw [measured_flavor_sum, literal_cycle N (r+q) H]

theorem unmatched_pattern_zero{N r q:ℕ}(hr:0<r)(hq:0<q)
 (g:Fin (r+q)→Bool)(h:AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.bag (twoLetters r q)≠
    AdS4CFT3.D4FluxActualFiniteTupleWeylOrbits.bag g):
 (∫w,jointDensity g w ∂jointLaw N)=0:=by
 rw [measured_joint (by omega)]
 exact wrong_flavor_zero _ _ _ _ h

#print axioms full_joint_L1
#print axioms measured_joint
#print axioms exact_one_bridge
#print axioms unmatched_pattern_zero
end AdS5CFT4.Protected.OneBridge
