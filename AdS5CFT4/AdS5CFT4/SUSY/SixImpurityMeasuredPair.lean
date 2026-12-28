import AdS5CFT4.SUSY.SixImpurityPhysicalAction
/-! The actual Gaussian pairing in this non-orthogonal three-
trace basis. Finite coordinate continuity follows from the
measured Gram, never from a Euclidean trace-label pairing.
Use the independently kernel-checked BKS symmetry to obtain
the exact two-loop Feynman-Hellmann difference identity. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix MvPolynomial Filter
open scoped BigOperators Topology
open AdS5CFT4.Protected.Gaussian (inner)
open AdS5CFT4.Perturbative.BargmannTransport
open SL2Finite (bra_smul ket_smul Poly)

def activeBasis (N:ℕ)(i:Fin 3):Poly 2 N:=actualState N (Pi.single i 1)
def pairing (N:ℕ)(v w:Fin 3→ℂ):ℂ:=inner (actualState N v) (actualState N w)

lemma state_expand (N:ℕ)(v:Fin 3→ℂ):
    actualState N v=∑i:Fin 3,v i • activeBasis N i:=by
  unfold activeBasis actualState AdS5CFT4.Perturbative.SixMix.state
  simp [Fin.sum_univ_three,Pi.single_apply,MvPolynomial.smul_eq_C_mul,suEval_C]
theorem actual_gram_read (N:ℕ)(v w:Fin 3→ℂ):
    pairing N v w=∑i:Fin 3,∑j:Fin 3,(starRingEnd ℂ) (v i)*w j*inner (activeBasis N i) (activeBasis N j):=by
  unfold pairing
  rw [state_expand N v,state_expand N w]
  simp_rw [inner_sum_left,inner_sum_right,bra_smul,ket_smul,mul_assoc]

theorem pairing_continuous (N:ℕ):
    Continuous (fun p:(Fin 3→ℂ)×(Fin 3→ℂ)=>pairing N p.1 p.2):=by
  have E:(fun p:(Fin 3→ℂ)×(Fin 3→ℂ)=>pairing N p.1 p.2)=
      fun p=>∑i:Fin 3,∑j:Fin 3,(starRingEnd ℂ) (p.1 i)*p.2 j*inner (activeBasis N i) (activeBasis N j):=by
    funext p;exact actual_gram_read N _ _
  rw [E]
  fun_prop

def scaled4Vec (N:ℕ)(v:Fin 3→ℂ):Fin 3→ℂ:=
  (4*(N:ℂ)^2)⁻¹ • (D4Mat (N:ℂ)*ᵥ v)
lemma scaled4_state {N:ℕ}(H:BKSRead N)(v:Fin 3→ℂ):
    scaled4 (actualState N v)=actualState N (scaled4Vec N v):=by
  rw [scaled4,physical_action4 H,scaled4Vec,actualState_smul]

lemma scaled4Vec_cont (N:ℕ):Continuous (scaled4Vec N):=by
  rw [continuous_pi_iff]
  intro i
  unfold scaled4Vec
  simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  fun_prop

theorem exact_measured_difference {N:ℕ}(H:BKSRead N)(x y t:ℝ)(v w:Fin 3→ℂ)
    (E0:pencil (N:ℂ) 0 *ᵥ v=(x:ℂ) • v)
    (Et:pencil (N:ℂ) (t:ℂ) *ᵥ w=(y:ℂ) • w):
    ((y:ℂ)-(x:ℂ))*pairing N v w=(t:ℂ)*pairing N v (scaled4Vec N w):=by
  have R0:=physical_pencil_read H 0 v
  rw [E0,actualState_smul] at R0
  have T0:scaled2 (actualState N v)=(x:ℂ) • actualState N v:=by simpa [physicalPencil] using R0
  have Rt:=physical_pencil_read H (t:ℂ) w
  rw [Et,actualState_smul,physicalPencil] at Rt
  have E:=congrArg (inner (actualState N v)) Rt
  rw [AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,ket_smul,ket_smul,
    ←scaled2_Hermitian,T0,bra_smul,scaled4_state H] at E
  simp only [Complex.star_def,Complex.conj_ofReal] at E
  unfold pairing
  linear_combination -E

theorem physical_pencil_Hermitian {N:ℕ}(t:ℝ)(P Q:Poly 2 N):
    inner (physicalPencil (t:ℂ) P) Q=inner P (physicalPencil (t:ℂ) Q):=by
  simp only [physicalPencil,AdS5CFT4.Perturbative.BargmannTransport.inner_add_left,
    AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,bra_smul,ket_smul,
    scaled2_Hermitian,scaled4_Hermitian,Complex.star_def,Complex.conj_ofReal]
theorem measured_orthogonal {N:ℕ}(t x y:ℝ)(h:x≠y)(P Q:Poly 2 N)
    (A:physicalPencil (t:ℂ) P=(x:ℂ) • P)(B:physicalPencil (t:ℂ) Q=(y:ℂ) • Q):
    inner P Q=0:=by
  have T:=physical_pencil_Hermitian t P Q
  rw [A,B,bra_smul,ket_smul,Complex.conj_ofReal] at T
  have S:((x:ℂ)-(y:ℂ))*inner P Q=0:=by linear_combination T
  exact (mul_eq_zero.mp S).resolve_left (sub_ne_zero.mpr (by exact_mod_cast h))

#print axioms actual_gram_read
#print axioms pairing_continuous
#print axioms exact_measured_difference
#print axioms measured_orthogonal
end AdS5CFT4.SUSY.SixImpurity
