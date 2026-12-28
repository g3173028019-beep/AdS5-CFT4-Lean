import AdS5CFT4.Protected.KonishiProtectedColorVertex
import AdS5CFT4.Protected.ProtectedGaussianEuler

/-! The actual free Konishi scalar primary is the flavor trace of
the six independent real-scalar adjoint Wick fields. At separated
points the complex Bargmann surrogate realizes the same pairwise
normal-ordered Wick contractions by original unconstrained entries
and the true SU(N) projection. No protected nonrenormalization
hypothesis is made for this singlet. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiVertex
open MvPolynomial Finset RoundFive OneBridge S5Packet KK.Polarization Matrix
open scoped Classical ComplexConjugate
variable {N:ℕ}

def flavorBasis(i:Axis):Six:=Pi.single i 1
def konishi(N:ℕ):Poly (Axis×Edge N):=∑i:Axis,weightedLift (flavorBasis i) (tTrace N 2)

lemma basis_read(i j:Axis):flavorBasis i j=if j=i then 1 else 0:=by simp [flavorBasis,Pi.single_apply]
lemma basis_pair(i j:Axis):WickReal.Frame.pairing (flavorBasis i) (flavorBasis j)=if i=j then 1 else 0:=by
 unfold WickReal.Frame.pairing
 simp_rw [basis_read]
 rw [sum_eq_single i]
 · simp [eq_comm]
 · intro b hb hne;simp [hne]
 · simp

theorem literal_konishi(N:ℕ)(z:Axis×Edge N→ℂ):
 eval z (konishi N)=∑i:Axis,Matrix.trace ((tracelessPart (readMatrix N (fun e=>z (i,e))))^2):=by
 unfold konishi
 simp_rw [map_sum,weighted_eval]
 apply sum_congr rfl;intro i hi
 have E(e:Edge N):(∑j:Axis,flavorBasis i j*z (j,e))=z (i,e):=by
  rw [sum_eq_single i]
  · simp [basis_read]
  · intro j hj hne;simp [basis_read,hne]
  · simp
 simp_rw [E,eval_tTrace]

theorem actual_konishi_norm(hN:0<N):
 Gaussian.inner (konishi N) (konishi N)=12*((N:ℂ)^2-1):=by
 unfold konishi
 simp_rw [Perturbative.BargmannTransport.inner_sum_left,Perturbative.BargmannTransport.inner_sum_right,
  actual_weighted_Gram _ _ _ _ 2 (homogeneous_tTrace N 2),basis_pair]
 have E(i:Axis):(∑j:Axis,(if i=j then 1 else (0:ℂ))^2*Gaussian.inner (tTrace N 2) (tTrace N 2))=Gaussian.inner (tTrace N 2) (tTrace N 2):=by
  rw [sum_eq_single i]
  · simp
  · intro j hj hne;simp [Ne.symm hne]
  · simp
 simp_rw [E,centered_norm2 hN]
 simp [Fintype.card_fin,nsmul_eq_mul];ring

#print axioms literal_konishi
#print axioms actual_konishi_norm
end AdS5CFT4.Protected.KonishiVertex
