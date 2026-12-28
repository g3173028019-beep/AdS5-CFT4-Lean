import AdS5CFT4.Localization.BetaMonomial
import AdS5CFT4.Localization.BetaSuperpotential
/-! # Rational real-beta noncommuting three-scalar classical vacua
For q=χ(m) and n finite colours, use the actual clock clock, cyclic
shift S and T=S⁻¹C⁻¹. Construct every scalar multiple of these
matrices; verify all three original q-commutators and all three
ordinary Hermitian moment-map terms vanish. Their traces vanish
for n>1 and nonzero m. Thus these are actual traceless SU(n)
solutions, not just symbolic central monomials. No claim of all
SU(n) vacua or quantum marginality is made.
-/
open Matrix ZMod AddChar Finset
noncomputable section
namespace AdS5CFT4.Localization.BetaClockVacua
open BetaMonomial BetaSuperpotential
variable {n:ℕ} [NeZero n]
def clock(m:ZMod n):Colour n:=mon 0 (fun j ↦χ (m*j))
def S:Colour n:=mon 1 (fun _ ↦1)
def T(m:ZMod n):Colour n:=mon (-1) (fun j ↦χ (-(m*j)))

theorem CS(m:ZMod n):clock m*S=χ m •(S*clock m):=by
  unfold clock S
  rw [product,product,BetaMonomial.scalar]
  simp only [zero_add,add_zero,mul_one,one_mul]
  congr 1;funext j
  rw [mul_add,mul_one,chi_add,mul_comm]

theorem ST(m:ZMod n):S*T m=χ m •(T m*S):=by
  unfold S T
  rw [product,product,BetaMonomial.scalar]
  simp only [add_neg_cancel,neg_add_cancel,mul_one,one_mul]
  congr 1;funext j
  rw [←chi_add]
  congr 1
  ring

theorem TC(m:ZMod n):T m*clock m=χ m •(clock m*T m):=by
  unfold T clock
  rw [product,product,BetaMonomial.scalar]
  simp only [zero_add,add_zero]
  congr 1;funext j
  rw [←chi_add,←chi_add,←chi_add]
  simp
  ring_nf
  simp

theorem Cunit(m:ZMod n):clock m*(clock m)ᴴ=1 ∧ (clock m)ᴴ*clock m=1:=
  unitary (fun j ↦chi_unit (m*j))
theorem Sunit:(S (n:=n))*(S (n:=n))ᴴ=1 ∧ (S (n:=n))ᴴ*S=1:=
  unitary (fun _ ↦by simp)
theorem Tunit(m:ZMod n):T m*(T m)ᴴ=1 ∧ (T m)ᴴ*T m=1:=
  unitary (fun j ↦chi_unit (-(m*j)))

theorem normal_scalar {A:Colour n}(G:A*Aᴴ=1 ∧ Aᴴ*A=1)(z:ℂ):
    BetaSuperpotential.comm (z •A) (z •A)ᴴ=0:=by
  unfold BetaSuperpotential.comm
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul,G.1,G.2,smul_smul,smul_smul,mul_comm z]
  exact sub_self _

theorem scalar_qcomm {A B:Colour n}{q:ℂ}(G:A*B=q •(B*A))(z w:ℂ):
    (z •A)*(w •B)=q •((w •B)*(z •A)):=by
  simp_rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [G,smul_smul,mul_comm w z,mul_comm (z*w) q]

theorem vacuum(m:ZMod n)(a b c:ℂ):
    energy (χ m) (a •clock m) (b •S) (c •T m)=0:=by
  apply (zero_energy _ _ _ _).2
  refine ⟨?_,?_,?_,?_⟩
  · unfold FX;rw [scalar_qcomm (ST m)];exact sub_self _
  · unfold FY;rw [scalar_qcomm (TC m)];exact sub_self _
  · unfold FZ;rw [scalar_qcomm (CS m)];exact sub_self _
  · unfold D
    rw [normal_scalar (Cunit m),normal_scalar Sunit,normal_scalar (Tunit m),zero_add,add_zero]

theorem trace_C(m:ZMod n)(M:m≠0):trace (clock m)=0:=by
  rw [clock,trace_mono,if_pos rfl]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar n M)

theorem trace_S(H:1<n):trace (S (n:=n))=0:=by
  have E:(1:ZMod n)≠0:=by
    intro K
    have J:= (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using K)
    have F:=Nat.le_of_dvd (by decide:0<1) J
    omega
  rw [S,trace_mono,if_neg E]

theorem trace_T(m:ZMod n)(H:1<n):trace (T m)=0:=by
  have E:(-1:ZMod n)≠0:=by
    intro K
    have K':(1:ZMod n)=0:=by simpa using congrArg Neg.neg K
    have J:= (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using K')
    have F:=Nat.le_of_dvd (by decide:0<1) J
    omega
  rw [T,trace_mono,if_neg E]

theorem actual_traceless_vacua(m:ZMod n)(M:m≠0)(H:1<n)(a b c:ℂ):
    energy (χ m) (a •clock m) (b •S) (c •T m)=0 ∧
    trace (a •clock m)=0 ∧trace (b •(S (n:=n)))=0 ∧trace (c •T m)=0:=by
  refine ⟨vacuum m a b c,?_⟩
  simp [Matrix.trace_smul,trace_C m M,trace_S (n:=n) H,trace_T m H]

#print axioms CS
#print axioms ST
#print axioms TC
#print axioms actual_traceless_vacua
end AdS5CFT4.Localization.BetaClockVacua
