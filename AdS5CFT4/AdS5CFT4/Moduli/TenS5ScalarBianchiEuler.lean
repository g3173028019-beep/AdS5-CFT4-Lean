import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
noncomputable section
namespace AdS5CFT4.Moduli.ScalarBianchiEuler
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open AdS5CFT4.Moduli.ScalarMixedConstraint (qRay)
open scoped Matrix BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Ext:=Fin 5
def eta(i:Ext):ℝ:=if i=0 then -1 else 1
def potMat(T:PMat ι):PMat ι:=(2:ℝ)•(T*T)-T.trace•T
lemma pot_sym(T:PMat ι)(hs:Tᵀ=T):(potMat T)ᵀ=potMat T:=by
 unfold potMat;rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_smul,Matrix.transpose_mul,hs]
def U(T:PMat ι)(y:ι→ℝ):ℝ:=qWarp (potMat T) y
lemma actual_U_jet(T:PMat ι)(hs:Tᵀ=T)(y w:ι→ℝ):
 HasDerivAt (fun s:ℝ=>U T (y+s•w)) (2*(w⬝ᵥ(potMat T*ᵥy))) 0:=by
 unfold U
 simpa only [dotProduct_comm w (potMat T*ᵥy)] using qRay (potMat T) (pot_sym T hs) y w
def gaugeWeight(T F:PMat ι):PMat ι:=T⁻¹*F*T⁻¹
lemma gaugeWeight_skew(T F:PMat ι)(hs:Tᵀ=T)(hf:Fᵀ= -F):
 (gaugeWeight T F)ᵀ= -gaugeWeight T F:=by
 unfold gaugeWeight
 simp only [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,hs,hf,neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
/-- Actual two D²Y=FY wedge slots of d((*F)∧DY∧DY). -/
def rawPair(A F:PMat ι)(y w:ι→ℝ):ℝ:=
 (∑i:ι,∑j:ι,∑k:ι,(A i j*F i k*y k*w j-A i j*F j k*y k*w i))/2
lemma actual_rawPair(A F:PMat ι)(ha:Aᵀ= -A)(y w:ι→ℝ):
 rawPair A F y w= -(w⬝ᵥ((A*F)*ᵥy)):=by
 have skew(i j:ι):A j i= -A i j:=by simpa using congrFun (congrFun ha i) j
 have S:(∑i:ι,∑j:ι,∑k:ι,A i j*F j k*y k*w i)= -(∑i:ι,∑j:ι,∑k:ι,A i j*F i k*y k*w j):=by
   conv_lhs=>rw [sum_comm]
   rw [←sum_neg_distrib]
   apply sum_congr rfl;intro i _
   rw [←sum_neg_distrib];apply sum_congr rfl;intro j _
   rw [←sum_neg_distrib];apply sum_congr rfl;intro k _
   rw [skew i j];ring
 have R:(∑i:ι,∑j:ι,∑k:ι,A i j*F i k*y k*w j)=(A*ᵥw)⬝ᵥ(F*ᵥy):=by
   unfold dotProduct Matrix.mulVec
   apply sum_congr rfl;intro i _
   change (∑j:ι,∑k:ι,A i j*F i k*y k*w j)=(∑j:ι,A i j*w j)*(∑k:ι,F i k*y k)
   rw [sum_mul]
   apply sum_congr rfl;intro j _
   rw [mul_sum]
   apply sum_congr rfl;intro k _;ring
 have Q:(A*ᵥw)⬝ᵥ(F*ᵥy)= -(w⬝ᵥ((A*F)*ᵥy)):=by
   have E:=Matrix.dotProduct_transpose_mulVec A w (F*ᵥy)
   rw [ha,Matrix.neg_mulVec,dotProduct_neg] at E
   rw [←Matrix.mulVec_mulVec,dotProduct_comm (A*ᵥw) (F*ᵥy)]
   linarith
 unfold rawPair
 simp_rw [sum_sub_distrib]
 rw [S,R,Q];ring

/-- Covariant derivative contraction of T^{-1}DT with actual P=DT,
DP=D(DT) by the inverse-derivative Leibniz rule. -/
def kinetic(T:PMat ι)(P DP:Ext→PMat ι):PMat ι:=
  ∑i:Ext,eta i•(T⁻¹*DP i-T⁻¹*P i*T⁻¹*P i)
def gaugeMatter(T:PMat ι)(F:Ext→Ext→PMat ι):PMat ι:=
  ∑i:Ext,∑j:Ext,(eta i*eta j)•(gaugeWeight T (F i j)*F i j)
def rawGauge(L:ℝ)(T:PMat ι)(F:Ext→Ext→PMat ι)(y w:ι→ℝ):ℝ:=
 (L^3/2)*∑i:Ext,∑j:Ext,eta i*eta j*rawPair (gaugeWeight T (F i j)) (F i j) y w
lemma pair_sum {α:Type*}(S:Finset α)(M:α→PMat ι)(y w:ι→ℝ):
 w⬝ᵥ((∑a∈S,M a)*ᵥy)=∑a∈S,w⬝ᵥ(M a*ᵥy):=by
 rw [Matrix.sum_mulVec,dotProduct_sum]
lemma pair_scale(c:ℝ)(M:PMat ι)(y w:ι→ℝ):w⬝ᵥ((c•M)*ᵥy)=c*(w⬝ᵥ(M*ᵥy)):=by
 rw [Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
theorem actual_rawGauge(L:ℝ)(T:PMat ι)(hs:Tᵀ=T)(F:Ext→Ext→PMat ι)(hf:∀i j,(F i j)ᵀ= -F i j)(y w:ι→ℝ):
 rawGauge L T F y w= -(L^3/2)*(w⬝ᵥ(gaugeMatter T F*ᵥy)):=by
 unfold rawGauge gaugeMatter
 simp_rw [actual_rawPair _ _ (gaugeWeight_skew T _ hs (hf _ _)),pair_sum,pair_scale,mul_neg,sum_neg_distrib]
 ring
/-- Fixed project orientation, original electric (5H,1V) dG5:
d_y(+U/L ε5)=−d_yU/L. External complementary Hodge contraction
gives half the ordered sum; the dual bidegrees 0+5,1+4,2+3
cannot reach 5+1 under d, including curvature insertion +2H,−1V.
The exterior decomposition and fixed physical orientation are inputs. -/
def rawBianchi(L:ℝ)(T:PMat ι)(P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι)(y w:ι→ℝ):ℝ:=
  L*(w⬝ᵥ(kinetic T P DP*ᵥy))-deriv (fun s:ℝ=>U T (y+s•w)) 0/L+rawGauge L T F y w
def reducedRow(L:ℝ)(T:PMat ι)(P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι):PMat ι:=
  L•kinetic T P DP-(2/L)•potMat T-(L^3/2)•gaugeMatter T F
theorem actual_Bianchi_row(L:ℝ)(T:PMat ι)(hs:Tᵀ=T)(P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι)
 (hf:∀i j,(F i j)ᵀ= -F i j)(y w:ι→ℝ):
 rawBianchi L T P DP F y w=w⬝ᵥ(reducedRow L T P DP F*ᵥy):=by
  unfold rawBianchi reducedRow
  rw [(actual_U_jet T hs y w).deriv,actual_rawGauge L T hs F hf]
  simp only [Matrix.sub_mulVec,dotProduct_sub,pair_scale];ring

/-- Independent 5d parity-even Euler matrix, F_B dimensionless:
SO6ScalarEquation.scalarRow / gaugeScalarRow / potentialRow, F_A=L F_B. -/
def euler5(L:ℝ)(T:PMat ι)(P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι):PMat ι:=
 (∑i:Ext,(eta i/2)•(T⁻¹*DP i*T⁻¹-T⁻¹*P i*T⁻¹*P i*T⁻¹))+
 (∑i:Ext,∑j:Ext, (-(L^2/4)*(eta i*eta j))•(gaugeWeight T (F i j)*F i j*T⁻¹))-
 (L^2)⁻¹•((2:ℝ)•T-T.trace•(1:PMat ι))
theorem actual_rightEuler {L:ℝ}(lp:0<L)(T:PMat ι)(hn:T.det≠0)(P DP:Ext→PMat ι)(F:Ext→Ext→PMat ι):
 reducedRow L T P DP F=(2*L)•(euler5 L T P DP F*T):=by
  have H:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
  have E(i:Ext):(T⁻¹*DP i*T⁻¹-T⁻¹*P i*T⁻¹*P i*T⁻¹)*T=T⁻¹*DP i-T⁻¹*P i*T⁻¹*P i:=by
    rw [Matrix.sub_mul,Matrix.mul_assoc (T⁻¹*DP i) T⁻¹ T,Matrix.mul_assoc (T⁻¹*P i*T⁻¹*P i) T⁻¹ T,H,mul_one,mul_one]
  have G(i j:Ext):(gaugeWeight T (F i j)*F i j*T⁻¹)*T=gaugeWeight T (F i j)*F i j:=by rw [Matrix.mul_assoc,H,mul_one]
  have V:((2:ℝ)•T-T.trace•(1:PMat ι))*T=potMat T:=by
    unfold potMat;rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul]
  unfold reducedRow euler5
  rw [Matrix.sub_mul,Matrix.add_mul]
  simp_rw [Finset.sum_mul,Matrix.smul_mul,E,G,V,smul_sub,smul_add,Finset.smul_sum,smul_smul]
  have A(i:Ext):2*L*(eta i/2)=L*eta i:=by ring
  have B(i j:Ext):2*L*(-(L^2/4)*(eta i*eta j))=-(L^3/2)*(eta i*eta j):=by ring
  have C:2*L*(L^2)⁻¹=2/L:=by field_simp [lp.ne'] <;>ring
  simp only [A,B,C]
  unfold kinetic gaugeMatter
  simp_rw [Finset.smul_sum,smul_smul]
  simp only [neg_smul,sub_eq_add_neg,←Finset.sum_neg_distrib]
  simp only [smul_add,smul_smul]
  have AA(i:Ext):2*L*(-1*(eta i/2))= -(L*eta i):=by ring
  simp only [A,AA,neg_smul,one_smul,neg_one_smul]
  simp only [smul_add,smul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  simp only [smul_smul,A,neg_one_smul,neg_mul,neg_smul,Finset.sum_neg_distrib]
  abel

/-- All angular tangent tests have exact scalar-matrix annihilator. -/
theorem all_angular_iff_trace (M:PMat (Fin 6)):
 (∀y w:Fin 6→ℝ,y⬝ᵥy=1→y⬝ᵥw=0→w⬝ᵥ(M*ᵥy)=0) ↔ ∃c:ℝ,M=c•1:=by
  constructor
  · intro H
    let e(i:Fin 6):Fin 6→ℝ:=Pi.single i 1
    have E(i j:Fin 6):e i⬝ᵥe j=if i=j then 1 else 0:=by simp [e,Pi.single_apply,eq_comm]
    have Z(i j:Fin 6):e i⬝ᵥ(M*ᵥe j)=M i j:=by simp [e,Matrix.mulVec_single_one,Matrix.col]
    have off(i j:Fin 6)(ij:i≠j):M i j=0:=by
      have Q:=H (e j) (e i) (by simp [E]) (by simp [E,(Ne.symm ij)])
      rw [Z] at Q;exact Q
    have diag(i j:Fin 6):M i i=M j j:=by
      by_cases ij:i=j
      · subst j;rfl
      let y:Fin 6→ℝ:=(sqrt 2)⁻¹•(e i+e j)
      let w:Fin 6→ℝ:=e i-e j
      have yu:y⬝ᵥy=1:=by
        unfold y
        simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul,add_dotProduct,dotProduct_add,E,if_pos rfl,if_neg ij,if_neg (Ne.symm ij)]
        field_simp [(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne'] <;> rw [sq_sqrt (by norm_num:0≤(2:ℝ))] <;> norm_num
      have wt:y⬝ᵥw=0:=by
        simp [y,w,smul_dotProduct,smul_eq_mul,dotProduct_sub,add_dotProduct,E,ij,(Ne.symm ij)]
      have K:=H y w yu wt
      unfold y w at K
      rw [Matrix.mulVec_smul,Matrix.mulVec_add,dotProduct_smul,smul_eq_mul,sub_dotProduct,dotProduct_add,dotProduct_add,Z,Z,Z,Z,off i j ij,off j i (Ne.symm ij),add_zero,zero_add] at K
      exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left (inv_ne_zero (sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ)))))
    refine ⟨M 0 0,?_⟩
    ext i j;by_cases h:i=j
    · subst j;simp [Matrix.smul_apply,Matrix.one_apply,diag i 0]
    · simp [off i j h,Matrix.smul_apply,Matrix.one_apply,h]
  · rintro ⟨c,rfl⟩ y w _ hw
    rw [pair_scale,Matrix.one_mulVec,dotProduct_comm w y,hw,mul_zero]

/-- Actual selected Bianchi scalar projection iff independent Euler trace
constraint. General metric Einstein and remaining bidegrees separate. -/
theorem actual_scalar_EOM {L:ℝ}(lp:0<L)(T:PMat (Fin 6))(hs:Tᵀ=T)(hn:T.det≠0)
 (P DP:Ext→PMat (Fin 6))(F:Ext→Ext→PMat (Fin 6))(hf:∀i j,(F i j)ᵀ= -F i j):
 (∀y w:Fin 6→ℝ,y⬝ᵥy=1→y⬝ᵥw=0→ rawBianchi L T P DP F y w=0)↔
 ∃c:ℝ,euler5 L T P DP F=c•T⁻¹:=by
  simp_rw [actual_Bianchi_row L T hs P DP F hf,actual_rightEuler lp T hn P DP F,pair_scale]
  have q:2*L≠0:=by positivity
  simp only [mul_eq_zero,lp.ne',OfNat.ofNat_ne_zero,false_or]
  rw [all_angular_iff_trace]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨c,?_⟩
    have H:=congrArg (fun M:PMat (Fin 6)=>M*T⁻¹) h
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one,Matrix.smul_mul,one_mul] using H
  · rintro ⟨c,h⟩;exact ⟨c,by rw [h,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)]⟩
#print axioms actual_U_jet
#print axioms actual_rawPair
#print axioms actual_Bianchi_row
#print axioms actual_rightEuler
#print axioms actual_scalar_EOM
end AdS5CFT4.Moduli.ScalarBianchiEuler
