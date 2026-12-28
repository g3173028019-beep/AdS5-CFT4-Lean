import AdS5CFT4.Moduli.TenS5ChiralNonroundGeneralJet
import AdS5CFT4.Gauge.SO6MatrixAction
noncomputable section
namespace AdS5CFT4.Moduli.ChiralNonroundVielbein
open Matrix Finset Real AdS5CFT4.Moduli.ChiralTTGeometry
open AdS5CFT4.Gauge.IIBLinear (EntryJet)
open AdS5CFT4.Gauge.SO6 (productJet)
open scoped BigOperators Matrix
abbrev M6:=Matrix Axis Axis ℝ
def scale(s:Vec)(t:ℝ):M6:=diagonal (fun i=>exp (s i*t))
def Dpath(D:M6)(s:Vec)(t:ℝ):M6:=scale s t*D
def Tpath(D:M6)(s:Vec)(t:ℝ):M6:=(Dpath D s t)ᵀ*Dpath D s t
def strain(D:M6)(s:Vec):M6:=(2:ℝ)•(Dᵀ*diagonal s*D)
lemma actual_scale0(s:Vec):scale s 0=1:=by unfold scale;simp [Matrix.diagonal_one]
lemma actual_D0(D:M6)(s:Vec):Dpath D s 0=D:=by rw [Dpath,actual_scale0,one_mul]
lemma actual_T0(D:M6)(s:Vec):Tpath D s 0=Dᵀ*D:=by rw [Tpath,actual_D0]
lemma actual_scale_det(s:Vec)(tr:∑i:Axis,s i=0)(t:ℝ):(scale s t).det=1:=by
 unfold scale;rw [Matrix.det_diagonal,←exp_sum,←sum_mul,tr,zero_mul,exp_zero]
theorem actual_det_path(D:M6)(s:Vec)(hd:D.det=1)(tr:∑i:Axis,s i=0)(t:ℝ):
 (Dpath D s t).det=1∧(Tpath D s t).det=1:=by
 have H:(Dpath D s t).det=1:=by unfold Dpath;rw [Matrix.det_mul,actual_scale_det s tr,hd,one_mul]
 exact ⟨H,by unfold Tpath;rw [Matrix.det_mul,Matrix.det_transpose,H,one_mul]⟩
lemma actual_scaleJet(s:Vec):EntryJet (scale s) (diagonal s) 0:=by
 intro i j;by_cases ij:i=j
 · subst j
   have H:=ChiralNonroundGeneralJet.actual_djet (fun _=>1) s i
   simpa [ChiralNonroundGeneralJet.dPath,scale,Matrix.diagonal] using H
 · simpa [scale,Matrix.diagonal,ij] using (hasDerivAt_const (0:ℝ) (0:ℝ))
lemma actual_Djet(D:M6)(s:Vec):EntryJet (Dpath D s) (diagonal s*D) 0:=by
 have C:EntryJet (fun _:ℝ=>D) (0:M6) 0:=by intro i j;simpa using hasDerivAt_const (0:ℝ) (D i j)
 have H:=productJet (actual_scaleJet s) C
 intro i j;have J:=H i j;simpa only [Dpath,actual_scale0,mul_zero,add_zero] using J
theorem actual_Tjet(D:M6)(s:Vec):EntryJet (Tpath D s) (strain D s) 0:=by
 have H:=actual_Djet D s
 have J:EntryJet (fun t=>(Dpath D s t)ᵀ) ((diagonal s*D)ᵀ) 0:=fun i j=>H j i
 have K:=productJet J H
 have E:((diagonal s*D)ᵀ)*D+Dᵀ*(diagonal s*D)=strain D s:=by
   unfold strain;simp only [Matrix.transpose_mul,Matrix.diagonal_transpose,Matrix.mul_assoc,two_smul]
 intro i j;have K0:=K i j;rw [actual_D0,E] at K0;exact K0
/-- Arbitrary local physical SL6 vielbein: D′D⁻¹=diagonal s, symmetric.
Thus composite SO6 skew connection is zero on this selected path at 0.
Standard coset covariant scalar-derivative interpretation input. -/
lemma actual_local_connection(D:M6)(hn:D.det≠0)(s:Vec):(diagonal s*D)*D⁻¹=diagonal s:=by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one]
/-- Genuine trace-free scalar derivative in arbitrary noncommuting
frame (D^T D)^-1 P=2 D^-1 diag(s) D. -/
lemma actual_strainTrace(D:M6)(hn:D.det≠0)(s:Vec):
 (((Dᵀ*D)⁻¹)*strain D s).trace=2*(∑i:Axis,s i):=by
 have ht:(Dᵀ).det≠0:=by rw [Matrix.det_transpose];exact hn
 have E:(Dᵀ*D)⁻¹*strain D s=(2:ℝ)•(D⁻¹*diagonal s*D):=by
   unfold strain;rw [Matrix.mul_inv_rev,Matrix.mul_smul]
   have M:(D⁻¹*(Dᵀ)⁻¹)*(Dᵀ*diagonal s*D)=D⁻¹*diagonal s*D:=by
     calc _=D⁻¹*((Dᵀ)⁻¹*Dᵀ)*diagonal s*D:=by simp only [Matrix.mul_assoc]
          _=_:=by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),mul_one]
   rw [M]
 rw [E,Matrix.trace_smul,Matrix.trace_mul_comm (D⁻¹*diagonal s) D,←Matrix.mul_assoc D D⁻¹,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mul,Matrix.trace_diagonal,smul_eq_mul]
/-- Standard SPD square-root and oriented spectral theorem INPUT:
T=Q², Q positive symmetric det-one; R∈SO6 diagonalizes
Q^-1 P Q^-1 /2. This kernel statement verifies actual noncommuting
T,P are represented by D=R Q and trace-free diagonal strain, without
assuming T and P commute or claiming global smooth diagonalization. -/
theorem actual_general_representation(T P Q R:M6)(qs:Qᵀ=Q)(qd:Q.det=1)(r1:Rᵀ*R=1)(rd:R.det=1)
 (t0:T=Q*Q)(s:Vec)(e:R*(Q⁻¹*P*Q⁻¹)*Rᵀ=(2:ℝ)•diagonal s)(tr:(T⁻¹*P).trace=0):
 let D:=R*Q
 Dᵀ*D=T ∧ D.det=1 ∧ strain D s=P ∧ (∑i:Axis,s i=0):=by
 dsimp
 have hn:Q.det≠0:=by rw [qd];norm_num
 have H:(R*Q)ᵀ*(R*Q)=T:=by
   rw [Matrix.transpose_mul,qs,t0]
   calc _=Q*(Rᵀ*R)*Q:=by simp only [Matrix.mul_assoc]
        _=_:=by rw [r1,mul_one]
 have Dd:(R*Q).det=1:=by rw [Matrix.det_mul,rd,qd,mul_one]
 have P0:strain (R*Q) s=P:=by
   unfold strain;rw [Matrix.transpose_mul,qs]
   calc _=Q*Rᵀ*((2:ℝ)•diagonal s)*R*Q:=by simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
        _=Q*(Rᵀ*R)*(Q⁻¹*P*Q⁻¹)*(Rᵀ*R)*Q:=by rw [←e];simp only [Matrix.mul_assoc]
        _=(Q*Q⁻¹)*P*(Q⁻¹*Q):=by rw [r1,mul_one,mul_one];simp only [Matrix.mul_assoc]
        _=_:=by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul,mul_one]
 have J:=actual_strainTrace (R*Q) (by rw [Dd];norm_num) s
 rw [H,P0,tr] at J
 exact ⟨H,Dd,P0,by linarith⟩
#print axioms actual_det_path
#print axioms actual_Tjet
#print axioms actual_local_connection
#print axioms actual_strainTrace
#print axioms actual_general_representation
end AdS5CFT4.Moduli.ChiralNonroundVielbein
