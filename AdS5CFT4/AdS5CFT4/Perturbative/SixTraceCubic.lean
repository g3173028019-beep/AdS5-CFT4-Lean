import AdS5CFT4.Perturbative.SixTraceMixing
import AdS5CFT4.Perturbative.BMNTopology
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-! # Cubic at arbitrary finite rank, before taking actual trace identities

The coefficient matrix is that of the independently evaluated cut/join block.
Its characteristic polynomial in one-loop units, and positive distinct roots
for N≥4, agree with the one-loop part of Eq. (4.10), hep-th/0303060. At low rank
the coefficient vectors need not represent independent operators; in particular
the formal rank-two complex pair must not be interpreted as physical. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SixMix
open Matrix BMN
set_option linter.unusedSimpArgs false

def G {K:Type*} [CommRing K] (N:K) : Matrix (Fin 3) (Fin 3) K :=
  !![4*N,-2*N,4; -2*N,6*N,-12; 4,-2,6*N]

def cubic {K:Type*} [CommRing K] (N x:K) :=
  x^3-16*N*x^2+(80*N^2-40)*x-120*N^3+80*N

theorem literal_cubic {K:Type*} [CommRing K] (N x:K) :
    (Matrix.scalar (Fin 3) x-G N).det=cubic N x := by
  simp [Matrix.det_fin_three,Matrix.scalar_apply,Matrix.diagonal_apply,G,cubic]
  ring

/-- The literature convention measures the one-loop shift in gYM²N/(4π²).
It is exactly our polynomial at x=2Nω after division by (2N)³. -/
theorem literature_cubic (N ω:ℝ) (h:N≠0) :
    cubic N (2*N*ω)/(2*N)^3=ω^3-8*ω^2+(20-10/N^2)*ω-(15-10/N^2) := by
  unfold cubic
  field_simp [h] <;> ring

theorem eigvec_iff {K:Type*} [Field K] (N x:K) :
    (∃v:Fin 3→K,v≠0 ∧ G N *ᵥ v=x • v) ↔ cubic N x=0 := by
  rw [←literal_cubic,←Matrix.exists_mulVec_eq_zero_iff]
  have E (v:Fin 3→K) : (Matrix.scalar (Fin 3) x-G N)*ᵥ v = x • v-G N*ᵥ v := by
    rw [Matrix.sub_mulVec]
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.scalar_apply,Matrix.diagonal_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · rintro ⟨v,h,e⟩
    exact ⟨v,h,by rw [E,e,sub_self]⟩
  · rintro ⟨v,h,e⟩
    rw [E,sub_eq_zero] at e
    exact ⟨v,h,e.symm⟩

def state {ι:Type*} [Fintype ι] [DecidableEq ι] (v:Fin 3→ℂ) : Pol ι ℂ :=
  MvPolynomial.C (v 0)*U + MvPolynomial.C (v 1)*V + MvPolynomial.C (v 2)*W

theorem loop_state {ι:Type*} [Fintype ι] [DecidableEq ι]
    (φ:Pol ι ℂ→+*ℂ) (h:∀f,φ (obs [f])=0)
    (c:∀z:ℂ,φ (MvPolynomial.C z)=z) (v:Fin 3→ℂ) :
    φ (oneLoop (state v)) = φ (state (G (Fintype.card ι:ℂ)*ᵥ v)) := by
  obtain ⟨A,B,C⟩:=actual_closed φ h
  simp only [state,oneLoop_add,loop_scale,map_add,map_mul,c,A,B,C,Matrix.mulVec, dotProduct,Fin.sum_univ_three,G]
  simp
  ring

theorem coefficient_eigen_is_physical {ι:Type*} [Fintype ι] [DecidableEq ι]
    (φ:Pol ι ℂ→+*ℂ) (h:∀f,φ (obs [f])=0)
    (c:∀z:ℂ,φ (MvPolynomial.C z)=z) (v:Fin 3→ℂ) (x:ℂ)
    (E:G (Fintype.card ι:ℂ)*ᵥ v=x • v) :
    φ (oneLoop (state v))=x*φ (state v) := by
  rw [loop_state φ h c,E]
  simp [state,c,Pi.smul_apply,smul_eq_mul]
  ring

theorem cubic_at_2 (x:ℂ) : cubic 2 x=(x-20)*(x^2-12*x+40) := by unfold cubic;ring
theorem cubic_at_3 (x:ℂ) : cubic 3 x=(x-10)*(x^2-38*x+300) := by unfold cubic;ring

theorem positive_roots {N:ℝ} (h:4≤N) :
    ∃ a b c:ℝ,0<a ∧ a<4*N ∧ 4*N<b ∧ b<6*N ∧ 6*N<c ∧ c<10*N ∧
      cubic N a=0 ∧ cubic N b=0 ∧ cubic N c=0 := by
  have n:0<N:=by linarith
  have h2:16≤N^2:=by nlinarith
  have C:Continuous (cubic N):=by unfold cubic;fun_prop
  have e0:cubic N 0= -40*N*(3*N^2-2):=by unfold cubic;ring
  have e4:cubic N (4*N)=8*N*(N^2-10):=by unfold cubic;ring
  have e6:cubic N (6*N)= -160*N:=by unfold cubic;ring
  have e10:cubic N (10*N)=80*N*(N-2)*(N+2):=by unfold cubic;ring
  have A:cubic N 0<0:=by
    rw [e0]
    have p:0<3*N^2-2:=by linarith
    exact mul_neg_of_neg_of_pos (by nlinarith) p
  have B:0<cubic N (4*N):=by
    rw [e4]
    have p:0<N^2-10:=by linarith
    positivity
  have D:cubic N (6*N)<0:=by rw [e6];nlinarith
  have E:0<cubic N (10*N):=by
    rw [e10]
    have p:0<N-2:=by linarith
    positivity
  have root (x y:ℝ) (hxy:x<y) (H:cubic N x<0) (J:0<cubic N y) :
      ∃ z∈Set.Ioo x y,cubic N z=0 :=
    intermediate_value_Ioo hxy.le C.continuousOn ⟨H,J⟩
  have root' (x y:ℝ) (hxy:x<y) (H:0<cubic N x) (J:cubic N y<0) :
      ∃ z∈Set.Ioo x y,cubic N z=0 :=
    intermediate_value_Ioo' hxy.le C.continuousOn ⟨J,H⟩
  obtain ⟨a,ha,ea⟩:=root 0 (4*N) (by positivity) A B
  obtain ⟨b,hb,eb⟩:=root' (4*N) (6*N) (by linarith) B D
  obtain ⟨c,hc,ec⟩:=root (6*N) (10*N) (by linarith) D E
  exact ⟨a,b,c,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,ea,eb,ec⟩

end AdS5CFT4.Perturbative.SixMix
#print axioms AdS5CFT4.Perturbative.SixMix.literal_cubic
#print axioms AdS5CFT4.Perturbative.SixMix.coefficient_eigen_is_physical
#print axioms AdS5CFT4.Perturbative.SixMix.positive_roots
