import AdS5CFT4.SUSY.MixedWardResidues

/-! Physical 22pp Ward residues resolved into the actual crossed
scalar/hook/spin-two R tensors. Conventions are literal:
sigma=(Y13 Y24)/(Y12 Y34), tau=(Y14 Y23)/(Y12 Y34).
For the crossed (13)(24) channel the three projectors are
respectively the Ct,S,U structures of Uruchurtu's Eq.(85),(94)
with their physical hook normalization still external. The
coefficients below are residue constraints, not the claim the
independent Witten exchange couplings have already been sewn. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedWardMellin

def crossedScalar {K:Type*}[Field K](p S T:K):K:=
 S+(p-1)*S*T-(p-1)/(p+1)*S^2
def crossedVector {K:Type*}[Field K](p S T:K):K:=
 S-S*T-(p-2)/(p+2)*S^2
def crossedTensor {K:Type*}[Field K](S T:K):K:=S^2

def vectorRead {K:Type*}[Field K](p a:K):K:=p*a-1
def tensorRead {K:Type*}[Field K](p a b c:K):K:=
 b*c-(p-1)^2/(p+1)+(p-2)/(p+2)*(p*a-1)

/-- The three coefficients have exactly spin 0,1,2 polynomial
degrees on the crossed physical residue line. Their actual
relative values are fixed by the Ward remainder once the
overall reduced tree coefficient is supplied. -/
theorem u_spin_channels {K:Type*}[Field K][CharZero K](p a b c S T:K)
 (E:a+c=1)(B:b=a+p-2)(hp1:p+1≠0)(hp2:p+2≠0):
 resD a b c S T=
 -(p-1)*crossedScalar p S T+
 vectorRead p a*crossedVector p S T+
 tensorRead p a b c*crossedTensor S T:=by
 unfold resD crossedScalar crossedVector crossedTensor vectorRead tensorRead
 rw [B,show c=1-a by linear_combination E]
 field_simp [hp1,hp2]
 ring

theorem t_spin_channels {K:Type*}[Field K][CharZero K](p a b d S T:K)
 (E:a+d=1)(B:b=a+p-2)(hp1:p+1≠0)(hp2:p+2≠0):
 resC a b d S T=
 -(p-1)*crossedScalar p T S+
 vectorRead p a*crossedVector p T S+
 tensorRead p a b d*crossedTensor T S:=by
 rw [crossed_residue,u_spin_channels p a b d T S E B hp1 hp2]

/-- Direct spin-one and spin-two coefficients are likewise
read in the actual 20-prime, antisymmetric and singlet channels.
The scalar normalized spherical projector is sigma+tau−1/3;
its physical coupling includes the independent angular norm. -/
theorem s_spin_channels {K:Type*}[Field K][CharZero K](c d S T:K)(E:c+d=1):
 resA c d S T= -(S+T-1/3)-(c-d)*(S-T)+(c*d-1/3):=by
 unfold resA
 rw [show d=1-c by linear_combination E]
 ring

#print axioms u_spin_channels
#print axioms t_spin_channels
#print axioms s_spin_channels
end AdS5CFT4.SUSY.MixedWardMellin
