import AdS5CFT4.Gauge.SO6HiggsKinetic
import AdS5CFT4.Gauge.SO6CriticalClassification
/-! The actual gauge-sector Higgs spectrum at the non-round critical
SO(5) orbit (unlike the scalar 14 BF-unstable spectrum already checked).
A physical vector mass is defined only after the original gauge kinetic
norm and scalar covariant derivative have been evaluated. No claim of
stability of this nonsupersymmetric AdS vacuum. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open Matrix
open scoped BigOperators

def rootMassSq(v:EigenSix)(g:ℝ)(i j:Fin 6):ℝ:=g^2*(v j-v i)^2

theorem skew_entries_upper_injective {A B:Mat}(ha:Aᵀ= -A)(hb:Bᵀ= -B)
    (h:∀i j:Fin 6,i<j→A i j=B i j):A=B:=by
  have as(i j:Fin 6):A j i= -A i j:=congrFun (congrFun ha i) j
  have bs(i j:Fin 6):B j i= -B i j:=congrFun (congrFun hb i) j
  ext i j
  rcases lt_trichotomy i j with e|e|e
  · exact h i j e
  · subst j
    have a:=as i i
    have b:=bs i i
    linarith
  · rw [as j i,bs j i,h j i e]

theorem skew_full_kinetic(v:EigenSix)(hn:∀i,v i≠0)(F:Mat)(sk:Fᵀ= -F):
    gaugeDensity (diagonal v) F=
      -(∑i:Fin 6,∑j:Fin 6,(v i)⁻¹*(v j)⁻¹*(F i j)^2)/8:=by
  unfold gaugeDensity
  rw [true_diag_quadratic v hn,←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have E:F j i= -F i j:=congrFun (congrFun sk i) j
  rw [E]
  ring

theorem full_cov_component(v:EigenSix)(g:ℝ)(A:Mat)(i j:Fin 6):
    cov g A (diagonal v) 0 i j=g*(v j-v i)*A i j:=by
  simp [cov,bracket,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  ring
theorem skew_full_mass(v:EigenSix)(hn:∀i,v i≠0)(g:ℝ)(A:Mat)(sk:Aᵀ= -A):
    scalarDensity (diagonal v) (cov g A (diagonal v) 0)=
      -(∑i:Fin 6,∑j:Fin 6,(v i)⁻¹*(v j)⁻¹*rootMassSq v g i j*(A i j)^2)/4:=by
  unfold scalarDensity
  rw [true_diag_quadratic v hn]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [full_cov_component,full_cov_component]
  have E:A j i= -A i j:=congrFun (congrFun sk i) j
  rw [E]
  unfold rootMassSq
  ring

theorem actual_squash_potential(g b:ℝ):potential g (squashMatrix b)= -18*g^2*b^2:=by
  have tr:(squashMatrix b).trace=8*b:=by unfold squashMatrix;rw [Matrix.trace_diagonal];exact squashVector_trace b
  have tr2:((squashMatrix b)*(squashMatrix b)).trace=14*b^2:=by
    unfold squashMatrix
    rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Fin.sum_univ_succ]
    simp [squashVector]
    ring
  unfold potential
  rw [tr,tr2]
  ring

/-- The constant scalar AdS vacuum Einstein row V=−12/L² is the physical
5d R−V action convention. It fixes the AdS radius independently of
the vector fluctuation spectrum. -/
theorem squash_AdS_radius(g b L:ℝ)(hl:0<L)
    (vac:potential g (squashMatrix b)= -12/L^2):
    g^2*b^2*L^2=2/3:=by
  rw [actual_squash_potential] at vac
  field_simp [hl.ne'] at vac
  linear_combination (-1/18:ℝ)*vac

theorem actual_broken_vector_dimensions(g b L:ℝ)(bp:0<b)(hl:0<L)
    (vac:potential g (squashMatrix b)= -12/L^2)
    (i j:Fin 6)(h:i<j):
    rootMassSq (squashVector b) g i j*L^2=(if i=0 then 8/3 else 0)∧
    (∀a f:ℝ,
      gaugeDensity (squashMatrix b) (plane i j f)= -(canonRoot (squashVector b) i j f)^2/4
      ∧ scalarDensity (squashMatrix b) (cov g (plane i j a) (squashMatrix b) 0)=
        -rootMassSq (squashVector b) g i j*(canonRoot (squashVector b) i j a)^2/2):=by
  have r:=squash_AdS_radius g b L hl vac
  have j0:j≠0:=by omega
  constructor
  · unfold rootMassSq
    by_cases i0:i=0
    · simp [squashVector,i0,j0]
      linear_combination 4*r
    · simp [squashVector,i0,j0]
  · intro a f
    have pos(k:Fin 6):0<squashVector b k:=by
      by_cases e:k=0 <;> simp [squashVector,e,bp]
    exact actual_vector_mass (squashVector b) pos i j (ne_of_lt h) g a f

/-- Count the actual independent skew upper-triangle coordinates.
5 broken (0,j), j>0, and ten within the SO(5) block. Since the full
action is diagonal in these entries and they determine the skew
matrix, no additional vector coordinates have been omitted. -/
theorem actual_plane_counts:
    Fintype.card {p:Fin 6×Fin 6//p.1<p.2}=15∧
    Fintype.card {p:Fin 6×Fin 6//p.1<p.2∧p.1=0}=5∧
    Fintype.card {p:Fin 6×Fin 6//p.1<p.2∧p.1≠0}=10:=by decide
#print axioms skew_entries_upper_injective
#print axioms skew_full_kinetic
#print axioms skew_full_mass
#print axioms actual_broken_vector_dimensions
#print axioms actual_plane_counts
end AdS5CFT4.Gauge.SO6
