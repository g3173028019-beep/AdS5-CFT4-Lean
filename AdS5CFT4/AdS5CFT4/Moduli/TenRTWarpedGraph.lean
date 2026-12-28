import AdS5CFT4.Moduli.TenRTWarpedRank
/-! Actual angular-dependent graph in a gauge-free warped uplift
with selected static radial-exterior diagonal external chart. Its
internal tangent metric K is a genuine positive form, possibly
nondiagonal. The determinant-one cofactor condition is kept explicit
and supplied by the generic physical frame theorem. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Real Finset
open scoped Matrix BigOperators
abbrev K5:=Matrix (Fin 5) (Fin 5) ℝ

def exBase(A:ℝ):Gram3:=A • 1
def exGram(A B:ℝ)(p:P3):Gram3:=exBase A+B • Matrix.vecMulVec p p
def graph8(A B Δ L:ℝ)(K:K5)(p:P3)(q:P5):Matrix Ix Ix ℝ:=
  fun i j=>sqrt Δ*(A*(match i,j with | .inl k,.inl l=>if k=l then 1 else 0 | _,_=>0)+
    B*combined p q i*combined p q j)+
    L^2/sqrt Δ*(match i,j with | .inr k,.inr l=>K k l | _,_=>0)

theorem actual_warped_graph(A B Δ L:ℝ)(K:K5)(p:P3)(q:P5):
    graph8 A B Δ L K p q=
    liftGram (exBase A) K Δ L+(sqrt Δ*B) • Matrix.vecMulVec (combined p q) (combined p q):=by
  ext i j
  cases i <;>cases j <;>
    simp [graph8,liftGram,exBase,combined,Matrix.vecMulVec_apply,Matrix.one_apply] <;>
    (try split_ifs) <;>ring

def solution(A Δ L:ℝ)(K:K5)(p:P3)(q:P5):Ix→ℝ:=
  combined ((sqrt Δ*A)⁻¹ • p) ((sqrt Δ/L^2) • K⁻¹.mulVec q)

theorem solution_eq {A Δ L:ℝ}(Ap:0<A)(Dp:0<Δ)(Lp:0<L)
    (K:K5)(hK:K.det=Δ)(p:P3)(q:P5):
    (liftGram (exBase A) K Δ L).mulVec (solution A Δ L K p q)=combined p q:=by
  have H:IsUnit K.det:=isUnit_iff_ne_zero.mpr (by rw [hK];exact Dp.ne')
  have sp:0<sqrt Δ:=sqrt_pos.mpr Dp
  have ext:((sqrt Δ•exBase A):Gram3).mulVec ((sqrt Δ*A)⁻¹ • p)=p:=by
    unfold exBase
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    rw [smul_smul,smul_smul]
    have e:sqrt Δ*(A*(sqrt Δ*A)⁻¹)=1:=by field_simp [sp.ne',Ap.ne']
    rw [show sqrt Δ*A*(sqrt Δ*A)⁻¹=1 from mul_inv_cancel₀ (mul_ne_zero sp.ne' Ap.ne'),one_smul]
  have int:((L^2/sqrt Δ)•K).mulVec ((sqrt Δ/L^2) • K⁻¹.mulVec q)=q:=by
    rw [Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ H,Matrix.one_mulVec,smul_smul]
    rw [show (L^2/sqrt Δ)*(sqrt Δ/L^2)=1 by field_simp [sp.ne',Lp.ne'],one_smul]
  unfold liftGram
  rw [Matrix.fromBlocks_mulVec]
  change Sum.elim (((sqrt Δ•exBase A):Gram3).mulVec ((sqrt Δ*A)⁻¹ • p)+_) (_+((L^2/sqrt Δ)•K).mulVec ((sqrt Δ/L^2) • K⁻¹.mulVec q))=_
  rw [ext,int,Matrix.zero_mulVec,Matrix.zero_mulVec,add_zero,zero_add]
  rfl

theorem solution_dot(A Δ L:ℝ)(K:K5)(p:P3)(q:P5):
    dotProduct (combined p q) (solution A Δ L K p q)=
      (sqrt Δ*A)⁻¹*extSq p+(sqrt Δ/L^2)*dotProduct q (K⁻¹.mulVec q):=by
  unfold dotProduct solution combined extSq
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl;intro i _;ring
  · apply sum_congr rfl;intro i _;ring

theorem graph_det {A B Δ L:ℝ}(Ap:0<A)(Dp:0<Δ)(Lp:0<L)
    (K:K5)(hK:K.det=Δ)(p:P3)(q:P5):
    (graph8 A B Δ L K p q).det=
      L^10*A^3*(1+(B/A)*extSq p+(Δ*B/L^2)*dotProduct q (K⁻¹.mulVec q)):=by
  rw [actual_warped_graph,rank_det_solution _ _ _ _ (solution_eq Ap Dp Lp K hK p q),
    measured_det_five _ K Dp L hK,solution_dot]
  have E:(exBase A).det=A^3:=by unfold exBase;rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]
  rw [E]
  field_simp [(sqrt_pos.mpr Dp).ne',Ap.ne',Lp.ne']
  simp only [sq_sqrt Dp.le]
  ring

theorem external_det {A:ℝ}(Ap:0<A)(B:ℝ)(p:P3):
    (exGram A B p).det=A^3*(1+(B/A)*extSq p):=by
  have D:exBase A=Matrix.diagonal (fun _:Fin 3=>A):=by ext i j;simp [exBase,Matrix.diagonal_apply,Matrix.one_apply] <;>split_ifs <;>ring
  unfold exGram
  rw [D,←rankGram,rank_det _ _ _ (fun _=>Ap.ne')]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [extSq,←Finset.sum_div]
  ring

/-- For a truly positive original internal K, additional angular
height derivatives cannot decrease the local area. This uses the
actual positive inverse quadratic form, not a coordinate guess. -/
theorem graph_area_comparison {A B Δ L:ℝ}(Ap:0<A)(Bp:0<B)(Dp:0<Δ)(Lp:0<L)
    (K:K5)(hK:K.det=Δ)(positive:∀v:P5,v≠0→0<dotProduct v (K.mulVec v))(p:P3)(q:P5):
    L^5*sqrt (exGram A B p).det≤sqrt (graph8 A B Δ L K p q).det:=by
  rw [←sqrt_sq (by positivity:0≤L^5),←sqrt_mul (sq_nonneg (L^5))]
  apply sqrt_le_sqrt
  rw [graph_det Ap Dp Lp K hK,external_det Ap]
  have P:0≤dotProduct q (K⁻¹.mulVec q):=inverse_positive K (isUnit_iff_ne_zero.mpr (by rw [hK];exact Dp.ne')) positive q
  have n:0≤(Δ*B/L^2)*dotProduct q (K⁻¹.mulVec q):=mul_nonneg (by positivity) P
  have E:=mul_nonneg (show 0≤L^10*A^3 by positivity) n
  nlinarith only [E]

#print axioms actual_warped_graph
#print axioms graph_det
#print axioms graph_area_comparison
end AdS5CFT4.Moduli.TenRT.Warped
