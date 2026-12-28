import AdS5CFT4.Localization.CaloronAffineTwist
/-! True local connection jet of the affine center-twisted lift.
D=∂−i A. The seed is static. The transformed spatial derivatives
are literal directional jets of the original static spatial fields,
and the actual compact-coordinate derivative cancels the extra
diagonal connection. All curvature components thus transform by
the adjoint phase, not by removing the physical affine gap. -/
noncomputable section
open Complex Matrix Finset
namespace AdS5CFT4.Localization.Caloron
variable {n:ℕ}
abbrev CMat(n:ℕ):=Matrix (colors n) (colors n) ℂ

def alphaMat(L:ℝ)(d:colors n→ℤ):CMat n:=diagonal (fun i=>(angular L d i:ℂ))
def compactA(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A:CMat n):CMat n:=twist L d t A-alphaMat L d

theorem twist_sub(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A B:CMat n):
    twist L d t (A-B)=twist L d t A-twist L d t B:=by
  ext i j
  change colorPhase L d t i j*(A i j-B i j)=colorPhase L d t i j*A i j-colorPhase L d t i j*B i j
  ring
theorem twist_smul(L:ℝ)(d:colors n→ℤ)(t:ℝ)(z:ℂ)(A:CMat n):
    twist L d t (z • A)=z • twist L d t A:=by
  ext i j
  change colorPhase L d t i j*(z*A i j)=z*(colorPhase L d t i j*A i j)
  ring

theorem compact_jet(L:ℝ)(d:colors n→ℤ)(A:CMat n)(t:ℝ)(i j:colors n):
    HasDerivAt (fun u:ℝ=>twist L d u A i j)
      (-I*((angular L d i:ℂ)-(angular L d j:ℂ))*twist L d t A i j) t:=by
  have H:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
  have D:=((H.const_mul (-I*((angular L d i:ℂ)-(angular L d j:ℂ)))).cexp).mul_const (A i j)
  exact D.congr_deriv (by simp only [twist,colorPhase,mul_one];ring)

theorem spatial_jet(L:ℝ)(d:colors n→ℤ)(A:ℝ→CMat n)(dA:CMat n)(t x:ℝ)
    (H:∀i j:colors n,HasDerivAt (fun u=>A u i j) (dA i j) x)(i j:colors n):
    HasDerivAt (fun u:ℝ=>twist L d t (A u) i j) (twist L d t dA i j) x:=
  (H i j).const_mul _

def comm(A B:CMat n):CMat n:=A*B-B*A
def seedCompactF(A0 Ai derivativeA0:CMat n):CMat n:= -derivativeA0- I • comm A0 Ai

def trueCompactF(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A0 Ai derivativeA0:CMat n):CMat n:=
  Matrix.of (fun i j:colors n=>deriv (fun u:ℝ=>twist L d u Ai i j) t)-twist L d t derivativeA0-
    I • comm (compactA L d t A0) (twist L d t Ai)

theorem alpha_comm(L:ℝ)(d:colors n→ℤ)(A:CMat n)(i j:colors n):
    comm (alphaMat L d) A i j=((angular L d i:ℂ)-(angular L d j:ℂ))*A i j:=by
  simp [comm,alphaMat,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem actual_compact_curvature(L:ℝ)(d:colors n→ℤ)(t:ℝ)(A0 Ai dA0:CMat n):
    trueCompactF L d t A0 Ai dA0=twist L d t (seedCompactF A0 Ai dA0):=by
  have C:comm (compactA L d t A0) (twist L d t Ai)=
      twist L d t (comm A0 Ai)-comm (alphaMat L d) (twist L d t Ai):=by
    unfold compactA comm
    rw [sub_mul,mul_sub,twist_sub,twist_mul,twist_mul]
    abel
  have T:twist L d t (-dA0)= -twist L d t dA0:=by
    ext i j;change colorPhase L d t i j*(-dA0 i j)= -(colorPhase L d t i j*dA0 i j);ring
  unfold trueCompactF seedCompactF
  rw [C,twist_sub,twist_smul,T]
  ext i j
  simp only [Matrix.of_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
    (compact_jet L d Ai t i j).deriv,alpha_comm]
  ring

def seedSpatialF(Ai Aj d_i_Aj d_j_Ai:CMat n):CMat n:=d_i_Aj-d_j_Ai-I • comm Ai Aj
theorem actual_spatial_curvature(L:ℝ)(d:colors n→ℤ)(t:ℝ)(Ai Aj d_i_Aj d_j_Ai:CMat n):
    seedSpatialF (twist L d t Ai) (twist L d t Aj) (twist L d t d_i_Aj) (twist L d t d_j_Ai)=
      twist L d t (seedSpatialF Ai Aj d_i_Aj d_j_Ai):=by
  unfold seedSpatialF comm
  rw [twist_sub,twist_sub,twist_smul,twist_sub,twist_mul,twist_mul]

theorem compact_period{L:ℝ}(H:L≠0)(d:colors n→ℤ)(t:ℝ)(A:CMat n):
    compactA L d (t+L) A=compactA L d t A:=by
  unfold compactA;rw [twist_period H]

theorem original_cartan_boundary{L:ℝ}(H:L≠0)(μ:colors n→ℝ)(d:colors n→ℤ)(t:ℝ):
    compactA L d t (diagonal fun i=>((2*Real.pi/L*lifted μ d i:ℝ):ℂ))=
      diagonal fun i=>((2*Real.pi/L*μ i:ℝ):ℂ):=by
  ext i j
  by_cases E:i=j
  · subst j
    simp only [compactA,twist,phase_diag,one_mul,diagonal_apply_eq,Matrix.sub_apply,alphaMat]
    unfold angular lifted
    push_cast
    ring
  · simp [compactA,twist,alphaMat,diagonal_apply_ne _ E]

#print axioms compact_jet
#print axioms actual_compact_curvature
#print axioms original_cartan_boundary
end AdS5CFT4.Localization.Caloron
