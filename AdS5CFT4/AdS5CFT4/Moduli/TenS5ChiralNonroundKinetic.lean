import AdS5CFT4.Moduli.TenS5ChiralNonroundKineticFrame
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundKinetic
open Finset Matrix Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Moduli.ChiralHermitianGram
open AdS5CFT4.Gauge.KKNonAbelian (qWarp tangentQ)
open scoped Matrix BigOperators
/-- Actual lower offdiagonal scalar-dressed internal C2. BHS
1506.01385 Eqs3.36,5.24,5.26: lower block scales as
 sqrt(t_c/(t_a t_b)), inverse warp Δ^-1. In t_i=d_i² diagonal
frame this is d_c/(d_a d_b), verified below. Arbitrary symmetric
D is its orthogonal SO6 covariant expression (geometric input). -/
def dressed(D W:Mat)(z:Vec):Mat:=(zSq z)⁻¹•(D⁻¹*W*D⁻¹)
def dressedR(D:Mat)(A:AData)(y:Vec):Mat:=dressed D (formR A (D*ᵥy)) (D*ᵥy)
def dressedB(D:Mat)(A:AData)(y:Vec):Mat:=dressed D (formB A (D*ᵥy)) (D*ᵥy)
lemma actual_lower_weight(a b c:ℝ)(ha:0<a)(hb:0<b)(hc:0<c):sqrt (c^2/(a^2*b^2))=c/(a*b):=by
 apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
 rw [sq_sqrt (by positivity),div_pow,mul_pow]
lemma actual_diag_inv(d:Vec)(hd:∀i,0<d i):(diagonal d:Mat)⁻¹=diagonal (fun i=>(d i)⁻¹):=by
 have hn:(diagonal d:Mat).det≠0:=by rw [Matrix.det_diagonal];exact prod_ne_zero_iff.mpr (fun i _=>(hd i).ne')
 have H:(diagonal d:Mat)*diagonal (fun i=>(d i)⁻¹)=1:=by
  rw [diagonal_mul_diagonal];ext i j
  by_cases h:i=j
  · subst j;simp [Matrix.diagonal,(hd i).ne']
  · simp [Matrix.diagonal,Matrix.one_apply,h]
 calc _=(diagonal d:Mat)⁻¹*1:=by simp
      _=_:=by rw [←H,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul]
lemma actual_diag_z(d y:Vec)(i:Axis):((diagonal d:Mat)*ᵥy) i=d i*y i:=by simp [Matrix.mulVec,dotProduct,Matrix.diagonal,ite_mul]
abbrev ThreeR:=Axis→Axis→Axis→ℝ
def rawRad(F:ThreeR)(z:Vec):Mat:=fun i j=>∑a:Axis,z a*F a i j
lemma actual_diag_lower(F:ThreeR)(d y:Vec)(hd:∀i,0<d i)(i j:Axis):
 dressed (diagonal d) (rawRad F ((diagonal d:Mat)*ᵥy)) ((diagonal d:Mat)*ᵥy) i j=
 (zSq ((diagonal d:Mat)*ᵥy))⁻¹*(∑c:Axis,sqrt ((d c)^2/((d i)^2*(d j)^2))*y c*F c i j):=by
 unfold dressed;rw [actual_diag_inv d hd]
 simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_diagonal,Matrix.diagonal_mul,rawRad]
 simp_rw [actual_diag_z,actual_lower_weight (d i) (d j) _ (hd i) (hd j) (hd _)]
 have E:(d i)⁻¹*(∑c:Axis,d c*y c*F c i j)*(d j)⁻¹=∑c:Axis,d c/(d i*d j)*y c*F c i j:=by
  rw [mul_sum,sum_mul];apply sum_congr rfl;intro c _;field_simp [(hd i).ne',(hd j).ne'] <;>ring
 rw [E]
lemma actual_QC(D W:Mat)(hn:D.det≠0)(z:Vec)(ht:normP z*W=W):
 (D*normP z*D)*dressed D W z=(zSq z)⁻¹•(D*W*D⁻¹):=by
 have H:=Matrix.mul_nonsing_inv D (isUnit_iff_ne_zero.mpr hn)
 have E:(D*normP z*D)*(D⁻¹*W*D⁻¹)=D*W*D⁻¹:=by
  calc _=D*normP z*(D*D⁻¹)*W*D⁻¹:=by simp only [Matrix.mul_assoc]
       _=_:=by rw [H,mul_one,Matrix.mul_assoc D (normP z) W,ht]
 unfold dressed;rw [Matrix.mul_smul,E]
lemma actual_trace_conj_square(D W:Mat)(hn:D.det≠0):((D*W*D⁻¹)*(D*W*D⁻¹)).trace=(W*W).trace:=by
 have H:=Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hn)
 have E:(D*W*D⁻¹)*(D*W*D⁻¹)=D*(W*W)*D⁻¹:=by
  calc _=D*W*(D⁻¹*D)*W*D⁻¹:=by simp only [Matrix.mul_assoc]
       _=_:=by rw [H,mul_one];simp only [Matrix.mul_assoc]
 rw [E,Matrix.trace_mul_comm (D*(W*W)) D⁻¹,←Matrix.mul_assoc D⁻¹ D (W*W),H,one_mul]
lemma actual_trace_QC(D W:Mat)(hn:D.det≠0)(z:Vec)(ht:normP z*W=W):
 ((D*normP z*D*dressed D W z)*(D*normP z*D*dressed D W z)).trace=((zSq z)⁻¹)^2*(W*W).trace:=by
 rw [actual_QC D W hn z ht]
 simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul]
 rw [actual_trace_conj_square D W hn];ring
/-- Actual tangent matrix form norm using inverse Q, then weight Δ
 from the original two inverse internal metrics (√Δ each). -/
def rawFormNorm(D:Mat)(A:AData)(y:Vec):ℝ:=
 let Q:=tangentQ (D*D) y;
 -(1/2)*(((Q*dressedR D A y)*(Q*dressedR D A y)).trace+((Q*dressedB D A y)*(Q*dressedB D A y)).trace)
def weightedKinetic(D:Mat)(A:AData)(y:Vec):ℝ:=qWarp (D*D) y*rawFormNorm D A y
theorem actual_weighted_kinetic(D:Mat)(hs:Dᵀ=D)(hn:D.det≠0)(A:AData)(y:Vec)(hp:0<qWarp (D*D) y):weightedKinetic D A y=mag2 A:=by
 let z:=D*ᵥy
 have hZ:zSq z≠0:=by unfold z;rw [←actual_delta D hs y];exact hp.ne'
 have hr:=actual_P_preserve z (formR A z) (actual_form_tangent A z).1
 have hb:=actual_P_preserve z (formB A z) (actual_form_tangent A z).2
 unfold weightedKinetic rawFormNorm dressedR dressedB
 simp_rw [actual_Qfactor D hs y,actual_delta D hs y]
 change zSq z*(-(1/2)*(((D*normP z*D*dressed D (formR A z) z)*(D*normP z*D*dressed D (formR A z) z)).trace+((D*normP z*D*dressed D (formB A z) z)*(D*normP z*D*dressed D (formB A z) z)).trace))=_
 rw [actual_trace_QC D _ hn z hr,actual_trace_QC D _ hn z hb,←mul_add,actual_radial_trace_read]
 field_simp [hZ] <;>ring
/-- Actual physical full 10d fixed det-one T volume / round
volume is √Δ (prior cofactor determinant uplift); external inverse
factor (√Δ)^−1 exactly cancels it. Two inverse internal metrics
supply (√Δ)^2. Positive warp and fixed T, selected pure chiral
velocity no DT terms; normalization relative to original EH measure. -/
def physicalWeight(Δ:ℝ):ℝ:=sqrt Δ*(sqrt Δ)⁻¹*(sqrt Δ)^2
lemma actual_volumeWeight(Δ:ℝ)(hp:0<Δ):physicalWeight Δ=Δ:=by
 unfold physicalWeight;rw [mul_inv_cancel₀ (sqrt_pos.2 hp).ne',one_mul,sq_sqrt hp.le]
theorem actual_fixedT_chiralKinetic(D:Mat)(hs:Dᵀ=D)(hn:D.det≠0)(detOne:(D*D).det=1)(A:AData)(y:Vec)(hy:(∑a:Axis,y a^2)=1)(hp:0<qWarp (D*D) y):
 physicalWeight (qWarp (D*D) y)*rawFormNorm D A y=mag2 A:=by
 rw [actual_volumeWeight _ hp];exact actual_weighted_kinetic D hs hn A y hp
#print axioms actual_diag_lower
#print axioms actual_QC
#print axioms actual_trace_QC
#print axioms actual_weighted_kinetic
#print axioms actual_fixedT_chiralKinetic
end AdS5CFT4.Moduli.ChiralNonroundKinetic
