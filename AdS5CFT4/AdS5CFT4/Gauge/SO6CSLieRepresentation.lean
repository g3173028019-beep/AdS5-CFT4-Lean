import AdS5CFT4.Gauge.SO6CSCurvature
import AdS5CFT4.Protected.RAnomalySpinSix
/-! The chiral 4×4 connection and the actual real angular six are Lie
algebra representations of the *same* infinitesimal rotation. This
retains the spinorial, noncommuting generators, not just the three
commuting planes. The previous explicit physical six is used unchanged. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix AdS5CFT4.SUSY.Scalar
open AdS5CFT4.Protected.RAnomaly
def spin(p:Param):Mat:=Complex.I•four p
def geom(p:Param):R6:= -six p
def lieAction(X M:Mat):Mat:=X*M+M*X.transpose
def embedSix(x:Fin 6→ℝ):Mat:=AdS5CFT4.SUSY.Scalar.pack (complexify x)

theorem realify_complexify_actual(x:Fin 6→ℝ):realify (complexify x)=x:=by
  funext i;fin_cases i <;> rfl
theorem complexify_realify_actual(z:AdS5CFT4.SUSY.Scalar.Three):complexify (realify z)=z:=by
  funext i;fin_cases i <;> apply Complex.ext <;> rfl
theorem embedSix_injective:Function.Injective embedSix:=by
  intro x y H
  have E:=congrArg realify (AdS5CFT4.SUSY.Scalar.pack_injective H)
  simpa only [realify_complexify_actual] using E
theorem embedSix_sub(x y:Fin 6→ℝ):
    embedSix (x-y)=embedSix x-embedSix y:=by
  have E:complexify (x-y)=complexify x-complexify y:=by
    funext i;fin_cases i <;> apply Complex.ext <;> rfl
  unfold embedSix
  rw [E]
  exact scalarEmbedding.map_sub _ _

set_option maxHeartbeats 900000 in
theorem packed_spin(p:Param)(z:AdS5CFT4.SUSY.Scalar.Three):
    AdS5CFT4.SUSY.Scalar.pack (vector (four p) z)=lieAction (spin p) (AdS5CFT4.SUSY.Scalar.pack z):=by
  have E:lieAction (spin p) (AdS5CFT4.SUSY.Scalar.pack z)=Complex.I•(four p*AdS5CFT4.SUSY.Scalar.pack z+AdS5CFT4.SUSY.Scalar.pack z*(four p).transpose):=by
    simp [lieAction,spin,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  rw [E]
  ext i j;fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [vector,AdS5CFT4.SUSY.Scalar.pack,four,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_four,
      Complex.star_def,Complex.mul_re,Complex.mul_im] <;> ring

theorem actual_geom_action(p:Param)(x:Fin 6→ℝ):
    embedSix (geom p*ᵥx)=lieAction (spin p) (embedSix x):=by
  unfold geom embedSix
  rw [Matrix.neg_mulVec,actual_six_action p x,complexify_realify_actual,packed_spin]

private theorem lieAlg {R:Type*}[Ring R](x y xt yt m:R):
    x*(y*m+m*yt)+(y*m+m*yt)*xt-(y*(x*m+m*xt)+(x*m+m*xt)*yt)=
      (x*y-y*x)*m+m*(yt*xt-xt*yt):=by noncomm_ring
theorem action_bracket(X Y M:Mat):
    lieAction X (lieAction Y M)-lieAction Y (lieAction X M)=lieAction (comm X Y) M:=by
  unfold lieAction comm
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
  exact lieAlg X Y X.transpose Y.transpose M

/-- For the physical chiral commutator, the corresponding real six
generators have exactly the same Lie bracket; no diagonalization. -/
theorem actual_angular_bracket(p q r:Param)(h:spin r=comm (spin p) (spin q)):
    geom r=geom p*geom q-geom q*geom p:=by
  apply Matrix.mulVec_injective
  funext x
  apply embedSix_injective
  rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,embedSix_sub]
  simp only [actual_geom_action,action_bracket,h]
/-- Traceless Hermitian parameterization closes under the chiral
commutator. Its real six bracket is not an extra physical assumption. -/
theorem actual_spin_closed(p q:Param):∃r:Param,spin r=comm (spin p) (spin q):=by
  let H:Mat:=Complex.I•comm (four p) (four q)
  have hp: (four p).IsHermitian:=(physical p).1
  have hq: (four q).IsHermitian:=(physical q).1
  have hh:H.IsHermitian:=by
    change Hᴴ=H
    unfold H comm
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp.eq,hq.eq]
    simp only [Complex.star_def,Complex.conj_I,neg_smul,smul_sub]
    abel
  have h0:H.trace=0:=by
    unfold H comm
    rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm (four p) (four q),
      sub_self,smul_zero]
  refine ⟨coordinates H,?_⟩
  unfold spin
  rw [covers hh h0]
  unfold H comm
  simp only [smul_smul,Matrix.smul_mul,Matrix.mul_smul,Complex.I_mul_I,neg_one_smul,smul_sub,neg_sub]
theorem physical_full_bracket(p q:Param):∃r:Param,
    spin r=comm (spin p) (spin q)∧geom r=geom p*geom q-geom q*geom p:=by
  obtain ⟨r,h⟩:=actual_spin_closed p q
  exact ⟨r,h,actual_angular_bracket p q r h⟩
/-- The fifteen independent real skew entries recover the original
three real diagonals and six complex off-diagonal source coordinates.
Thus the chiral connection spans all actual infinitesimal SO(6) rotations. -/
def sixCoordinates(S:R6):Param:=
  ⟨![(S 0 1+S 2 3+S 4 5)/2,(S 0 1-S 2 3-S 4 5)/2,(-S 0 1+S 2 3-S 4 5)/2],
   ![⟨-(S 2 5+S 3 4)/2,(S 2 4-S 3 5)/2⟩,
     ⟨(S 0 5+S 1 4)/2,(S 1 5-S 0 4)/2⟩,
     ⟨-(S 0 3+S 1 2)/2,(S 0 2-S 1 3)/2⟩,
     ⟨(S 0 3-S 1 2)/2,(S 0 2+S 1 3)/2⟩,
     ⟨(S 0 5-S 1 4)/2,(S 0 4+S 1 5)/2⟩,
     ⟨(S 2 5-S 3 4)/2,(S 2 4+S 3 5)/2⟩]⟩
theorem actual_six_covered(S:R6)(h:S.transpose= -S):six (sixCoordinates S)=S:=by
  have sk(i j:Fin 6):S i j= -S j i:=by
    exact congrFun (congrFun h j) i
  have dg(i:Fin 6):S i i=0:=by linarith [sk i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [six,sixCoordinates,dg,sk 1 0,sk 2 0,sk 2 1,sk 3 0,sk 3 1,sk 3 2,
      sk 4 0,sk 4 1,sk 4 2,sk 4 3,sk 5 0,sk 5 1,sk 5 2,sk 5 3,sk 5 4] <;> ring
theorem original_SO6_covered(S:R6)(h:S.transpose= -S):∃p:Param,geom p=S:=by
  have H:(-S).transpose= -(-S):=by rw [Matrix.transpose_neg,h]
  exact ⟨sixCoordinates (-S),by unfold geom;rw [actual_six_covered (-S) H,neg_neg]⟩
#print axioms packed_spin
#print axioms actual_geom_action
#print axioms actual_angular_bracket
#print axioms physical_full_bracket
#print axioms original_SO6_covered
end AdS5CFT4.Gauge.SO6CS
