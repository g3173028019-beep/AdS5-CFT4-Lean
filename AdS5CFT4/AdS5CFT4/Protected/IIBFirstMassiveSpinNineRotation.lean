import AdS5CFT4.Protected.IIBFirstMassiveSpinNineTrace

/-! Genuine spinorial action of infinitesimal Euclidean rotations.
The commutator of gamma bivectors with each actual gamma matrix is
the vector rotation law. Consequently the gamma-traceless subspace
used for the first massive GS spinor representation is invariant. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

def delta(i j:I9):ℂ:=if i=j then 1 else 0
lemma cliff9delta(i j:I9):gamma9 i*gamma9 j+gamma9 j*gamma9 i=(2*delta i j) • (1:M16):=by
 rw [cliff9]
 unfold delta
 split_ifs <;>simp

def bivector(i j:I9):M16:=(1/4:ℂ) • (gamma9 i*gamma9 j-gamma9 j*gamma9 i)

lemma product_commutator(i j k:I9):
 gamma9 i*gamma9 j*gamma9 k-gamma9 k*(gamma9 i*gamma9 j)=
 (2*delta j k) • gamma9 i-(2*delta i k) • gamma9 j:=by
 calc _=gamma9 i*(gamma9 j*gamma9 k+gamma9 k*gamma9 j)-
       (gamma9 i*gamma9 k+gamma9 k*gamma9 i)*gamma9 j:=by noncomm_ring
      _=_:=by rw [cliff9delta,cliff9delta,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]

theorem vector_rotation(i j k:I9):
 bivector i j*gamma9 k-gamma9 k*bivector i j=
 delta j k • gamma9 i-delta i k • gamma9 j:=by
 unfold bivector
 rw [smul_mul_assoc,mul_smul_comm,←smul_sub]
 rw [show (gamma9 i*gamma9 j-gamma9 j*gamma9 i)*gamma9 k-
       gamma9 k*(gamma9 i*gamma9 j-gamma9 j*gamma9 i)=
   (gamma9 i*gamma9 j*gamma9 k-gamma9 k*(gamma9 i*gamma9 j))-
   (gamma9 j*gamma9 i*gamma9 k-gamma9 k*(gamma9 j*gamma9 i)) by noncomm_ring]
 rw [product_commutator,product_commutator,smul_sub,smul_sub,smul_sub]
 simp only [smul_smul,show ∀x:ℂ,1/4*(2*x)=x/2 from fun x=>by ring]
 rw [show delta j k/2=(1/2:ℂ)*delta j k by ring,show delta i k/2=(1/2:ℂ)*delta i k by ring]
 simp only [←smul_smul]
 rw [←smul_sub,←smul_sub,←smul_sub]
 rw [show delta j k • gamma9 i-delta i k • gamma9 j-(delta i k • gamma9 j-delta j k • gamma9 i)=
   (2:ℂ) • (delta j k • gamma9 i-delta i k • gamma9 j) by rw [two_smul];abel]
 rw [smul_smul]
 norm_num

lemma rotation_antiHermitian(i j:I9):(bivector i j)ᴴ= -bivector i j:=by
 unfold bivector
 rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hermitian9all,hermitian9all]
 simp only [show star (1/4:ℂ)=1/4 by norm_num,←smul_neg,neg_sub]

def vectorSpinRotation(i j:I9)(v:VectorSpinor):VectorSpinor:=
 fun k=>bivector i j*ᵥv k+delta i k • v j-delta j k • v i

lemma sum_delta(i:I9)(v:V16): (∑k:I9,delta i k • (gamma9 k*ᵥv))=gamma9 i*ᵥv:=by
 simp [delta,Finset.sum_ite_eq',eq_comm]

lemma gamma_rotation_slot(i j k:I9)(v:VectorSpinor):
 gamma9 k*ᵥ(bivector i j*ᵥv k)=bivector i j*ᵥ(gamma9 k*ᵥv k)-
  delta j k • (gamma9 i*ᵥv k)+delta i k • (gamma9 j*ᵥv k):=by
 have H:=vector_rotation i j k
 have E:gamma9 k*bivector i j=bivector i j*gamma9 k-delta j k • gamma9 i+delta i k • gamma9 j:=by
  rw [eq_sub_of_add_eq (show gamma9 k*bivector i j+ (delta j k • gamma9 i-delta i k • gamma9 j) =bivector i j*gamma9 k by rw [←H];abel)];abel
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,E,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]

theorem gammaTrace_rotation(i j:I9)(v:VectorSpinor):
 gammaTrace (vectorSpinRotation i j v)=bivector i j*ᵥgammaTrace v:=by
 change (∑k:I9,gamma9 k*ᵥ(bivector i j*ᵥv k+delta i k • v j-delta j k • v i))=_
 simp only [Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,gamma_rotation_slot]
 simp only [sum_sub_distrib,sum_add_distrib,sum_delta]
 have D(i:I9)(m:M16):(∑k:I9,delta i k • (m*ᵥv k))=m*ᵥv i:=by
  simp [delta,Finset.sum_ite_eq',eq_comm]
 rw [D,D]
 change _=bivector i j*ᵥ(∑k:I9,gamma9 k*ᵥv k)
 rw [Matrix.mulVec_sum]
 abel

theorem gamma_traceless_rotation(i j:I9)(v:gammaTraceless):
 gammaTrace (vectorSpinRotation i j v.val)=0:=by
 rw [gammaTrace_rotation,show gammaTrace v.val=0 from v.property,Matrix.mulVec_zero]

#print axioms vector_rotation
#print axioms rotation_antiHermitian
#print axioms gamma_traceless_rotation
end AdS5CFT4.Protected.IIBMassive
