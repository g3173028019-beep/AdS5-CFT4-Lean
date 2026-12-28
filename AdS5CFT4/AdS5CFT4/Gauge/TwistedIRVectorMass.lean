import AdS5CFT4.Gauge.TwistedIRVectorRows
/-! Equal-charge magnetic AdS3 vector topological mass matrix from
the actual original five-dimensional Cartan Maxwell-CS exterior rows.
No phenomenological Proca mass or lower-dimensional anomaly fit.
The sign convention is d(*F^i)+F^j∧F^k=0 (previous IIB five-form
derivation); reversing orientation flips all helicities, not masses. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Matrix Real Finset
open scoped BigOperators
abbrev Three:=Fin 3→ℝ
def pair(i:Fin 3):Fin 3×Fin 3:=![(1,2),(2,0),(0,1)] i
def mixing(L:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>if i=j then 0 else 1/L
def massApply(L:ℝ)(x:Three)(i:Fin 3):ℝ:=(mixing L).mulVec x i
theorem actual_mass_sum(L:ℝ)(x:Three)(i:Fin 3):
    massApply L x i=((∑j:Fin 3,x j)-x i)/L:=by
  fin_cases i <;>norm_num [massApply,mixing,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;>ring
theorem actual_mass_pair(L:ℝ)(x:Three)(i:Fin 3):
    massApply L x i=(x (pair i).1+x (pair i).2)/L:=by
  rw [actual_mass_sum]
  fin_cases i <;>norm_num [pair,Fin.sum_univ_three] <;>ring
def row(L:ℝ)(u v:ℝ→Three)(r y:ℝ)(i:Fin 3)(h k l m:Fin 5):ℝ:=
  dStar L (1/3) (fun t=>u t i) (fun t=>v t i) r y h k l m+
    wedge L (1/3) (1/3) (u r (pair i).1) (v r (pair i).1)
      (u r (pair i).2) (v r (pair i).2) y h k l m
theorem actual_original_vector_rows {L r y:ℝ}(hl:0<L)(hy:0<y)
    (u v:ℝ→Three)(du dv:Three)(U:∀i,HasDerivAt (fun t=>u t i) (du i) r)
    (V:∀i,HasDerivAt (fun t=>v t i) (dv i) r)(i:Fin 3):
    row L u v r y i 0 1 3 4= -areaScale L/y^2*(dv i+massApply L (u r) i)∧
    row L u v r y i 0 2 3 4= -areaScale L/y^2*(du i+massApply L (v r) i)∧
    row L u v r y i 0 1 2 3=0∧row L u v r y i 0 1 2 4=0∧row L u v r y i 1 2 3 4=0:=by
  obtain ⟨A,B,C,D,E⟩:=actual_exterior_rows hl hy (1/3) (U i) (V i)
  obtain ⟨F,G,H,J,K⟩:=actual_wedge_rows L (1/3) (1/3)
      (u r (pair i).1) (v r (pair i).1) (u r (pair i).2) (v r (pair i).2) y
  unfold row
  rw [A,B,C,D,E,F,G,H,J,K,actual_mass_pair L (u r),actual_mass_pair L (v r)]
  simp only [add_zero]
  unfold areaScale
  constructor
  · field_simp [hl.ne',hy.ne'];ring
  · constructor
    · field_simp [hl.ne',hy.ne'];ring
    · simp
def allRows(L:ℝ)(u v:ℝ→Three)(r y:ℝ):Prop:=∀i:Fin 3,
    row L u v r y i 0 1 3 4=0∧row L u v r y i 0 2 3 4=0∧
    row L u v r y i 0 1 2 3=0∧row L u v r y i 0 1 2 4=0∧row L u v r y i 1 2 3 4=0
theorem actual_rows_iff {L r y:ℝ}(hl:0<L)(hy:0<y)
    (u v:ℝ→Three)(du dv:Three)(U:∀i,HasDerivAt (fun t=>u t i) (du i) r)
    (V:∀i,HasDerivAt (fun t=>v t i) (dv i) r):
    allRows L u v r y ↔ (∀i,dv i= -massApply L (u r) i∧du i= -massApply L (v r) i):=by
  unfold allRows
  simp_rw [(actual_original_vector_rows hl hy u v du dv U V _).1,
    (actual_original_vector_rows hl hy u v du dv U V _).2.1,
    (actual_original_vector_rows hl hy u v du dv U V _).2.2.1,
    (actual_original_vector_rows hl hy u v du dv U V _).2.2.2.1,
    (actual_original_vector_rows hl hy u v du dv U V _).2.2.2.2]
  simp [Wpos hl |>.ne',hy.ne',mul_eq_zero]
  constructor <;>intro H i
  · exact ⟨by linarith [(H i).1],by linarith [(H i).2]⟩
  · exact ⟨by linarith [(H i).1],by linarith [(H i).2]⟩
def singlet : Three:=fun _=>1
def rel1 : Three:=![1,-1,0]
def rel2 : Three:=![1,1,-2]
theorem actual_singlet_mass(L:ℝ)(i:Fin 3):massApply L singlet i=(2/L)*singlet i:=by
  rw [actual_mass_sum];simp [singlet,Fin.sum_univ_three];ring
theorem actual_tracefree_mass(L:ℝ)(x:Three)(h:∑i:Fin 3,x i=0)(i:Fin 3):
    massApply L x i=(-1/L)*x i:=by rw [actual_mass_sum,h];ring
theorem selected_eigenvectors(L:ℝ)(i:Fin 3):
    massApply L rel1 i=(-1/L)*rel1 i∧massApply L rel2 i=(-1/L)*rel2 i:=by
  constructor <;>apply actual_tracefree_mass <;>norm_num [Fin.sum_univ_three,rel1,rel2]
theorem actual_decomposition(L:ℝ)(x:Three):
    let s:ℝ:=(∑i:Fin 3,x i)/3
    let y:Three:=fun i=>x i-s
    (∑i:Fin 3,y i)=0∧(∀i,massApply L x i=(2/L)*s+(-1/L)*y i):=by
  dsimp
  constructor
  · simp [Fin.sum_univ_three];ring
  · intro i
    rw [actual_mass_sum];ring
def massDimension(L μ:ℝ):ℝ:=1+(abs μ)*ell L
theorem actual_mass_dimensions {L:ℝ}(hl:0<L):
    massDimension L (2/L)=7/3∧massDimension L (-1/L)=5/3:=by
  unfold massDimension ell
  rw [abs_of_nonneg (by positivity:0≤2/L),abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num:(-1:ℝ)≤0) hl.le)]
  constructor <;>field_simp [hl.ne'] <;>ring
#print axioms actual_original_vector_rows
#print axioms actual_rows_iff
#print axioms actual_decomposition
#print axioms actual_mass_dimensions
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
