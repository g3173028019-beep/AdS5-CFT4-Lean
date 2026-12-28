import AdS5CFT4.Gauge.STUOpticalMatrixSeed
/-! Actual matrix weight after dividing out the selected static
transfer. The symmetric derivative coupling crucial for a
zero-potential EF system is special to the STU physical α_i. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUOptical
open Real Set Finset Matrix
open scoped BigOperators
def G(P:Params)(u:ℝ):ℝ:=STUTensor.g P.Q P.h u
def GD(P:Params)(u:ℝ):ℝ:=
  2*STUTensor.s1 P.Q P.h*u+4*STUTensor.s2 P.Q P.h*u^3+6*STUTensor.s3 P.Q P.h*u^5
theorem Gpos(P:Params)(u:ℝ):0<G P u:=STUTensor.g_pos P.qp P.h u
theorem Gjet(P:Params)(u:ℝ):HasDerivAt (G P) (GD P u) u:=by
  have E:G P=(fun t:ℝ=>1+STUTensor.s1 P.Q P.h*t^2+STUTensor.s2 P.Q P.h*t^4+STUTensor.s3 P.Q P.h*t^6):=by
    funext t;exact STUTensor.g_expanded P.Q P.h t
  rw [E]
  unfold GD
  apply (((((hasDerivAt_pow 2 u).const_mul (STUTensor.s1 P.Q P.h)).const_add 1).add
    ((hasDerivAt_pow 4 u).const_mul (STUTensor.s2 P.Q P.h))).add
    ((hasDerivAt_pow 6 u).const_mul (STUTensor.s3 P.Q P.h))).congr_deriv
  norm_num;ring
def weightBar(P:Params)(u:ℝ)(i:I):ℝ:=Hb P u i^2/(P.h^3*sqrt (G P u))
def weightBarD(P:Params)(u:ℝ)(i:I):ℝ:=
  4*P.Q i*u*Hb P u i/(P.h^3*sqrt (G P u))-
    Hb P u i^2*GD P u/(2*P.h^3*(sqrt (G P u))^3)
theorem weightBar_actual(P:Params)(u:ℝ)(i:I):
    weightBar P u i=STURCurrentMode.αbar P.Q P.h u i:=by
  unfold weightBar STURCurrentMode.αbar G
  rw [Hrelation]
  field_simp [P.hp.ne',(sqrt_pos.mpr (Gpos P u)).ne'] <;>ring
theorem weightBar_pos(P:Params)(u:ℝ)(i:I):0<weightBar P u i:=by
  unfold weightBar
  exact div_pos (sq_pos_of_pos (Hbpos P u i)) (mul_pos (pow_pos P.hp _) (sqrt_pos.mpr (Gpos P u)))
theorem Hbjet(P:Params)(u:ℝ)(i:I):HasDerivAt (fun t=>Hb P t i) (2*P.Q i*u) u:=by
  unfold Hb
  convert (((hasDerivAt_pow 2 u).const_mul (P.Q i)).const_add (P.h^2)) using 1 <;>ring
theorem weightBar_jet(P:Params)(u:ℝ)(i:I):HasDerivAt (fun t=>weightBar P t i) (weightBarD P u i) u:=by
  have G0:0<sqrt (G P u):=sqrt_pos.mpr (Gpos P u)
  apply (((Hbjet P u i).pow 2).div (((Gjet P u).sqrt (Gpos P u).ne').const_mul (P.h^3))
    (mul_ne_zero (pow_ne_zero _ P.hp.ne') G0.ne')).congr_deriv
  unfold weightBarD
  simp only [Pi.pow_apply]
  field_simp [P.hp.ne',G0.ne'];ring
theorem weightBar_cont(P:Params)(i:I):Continuous (fun u=>weightBar P u i):=
  continuous_iff_continuousAt.mpr (fun u=>(weightBar_jet P u i).continuousAt)
def W(P:Params)(u:ℝ):Mat:=Matrix.diagonal (weightBar P u)
def Winv(P:Params)(u:ℝ):Mat:=Matrix.diagonal (fun i=>(weightBar P u i)⁻¹)
def Abar(P:Params)(u:ℝ):Mat:=(S P u)ᵀ*W P u*S P u
def AbarInv(P:Params)(u:ℝ):Mat:=Sinv P u*Winv P u*(Sinv P u)ᵀ
theorem W_inverse(P:Params)(u:ℝ):W P u*Winv P u=1∧Winv P u*W P u=1:=by
  unfold W Winv
  constructor <;>rw [Matrix.diagonal_mul_diagonal] <;>ext i j <;>by_cases h:i=j <;>simp [Matrix.one_apply,h,(weightBar_pos P u i).ne',(weightBar_pos P u j).ne']
theorem Abar_inverse(P:Params){u:ℝ}(hu:u∈Set.Icc 0 1):
    Abar P u*AbarInv P u=1∧AbarInv P u*Abar P u=1:=by
  obtain ⟨X,Y⟩:=both_inverse P hu
  obtain ⟨A,B⟩:=W_inverse P u
  have T1:(Sinv P u)ᵀ*(S P u)ᵀ=1:=by
    rw [←Matrix.transpose_mul,X,Matrix.transpose_one]
  have T2:(S P u)ᵀ*(Sinv P u)ᵀ=1:=by
    rw [←Matrix.transpose_mul,Y,Matrix.transpose_one]
  unfold Abar AbarInv
  constructor
  · calc
      _=(S P u)ᵀ*(W P u*(S P u*Sinv P u))*Winv P u*(Sinv P u)ᵀ:=by noncomm_ring
      _=1:=by rw [X,mul_one]
              rw [mul_assoc ((S P u)ᵀ) (W P u) (Winv P u),A,mul_one,T2]
  · calc
      _=Sinv P u*(Winv P u*((Sinv P u)ᵀ*(S P u)ᵀ))*W P u*S P u:=by noncomm_ring
      _=1:=by rw [T1,mul_one]
              rw [mul_assoc (Sinv P u) (Winv P u) (W P u),B,mul_one,Y]
theorem Abar_entries(P:Params)(u:ℝ)(i j:I):
    Abar P u i j=∑l:I,S P u l i*weightBar P u l*S P u l j:=by
  unfold Abar W
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Matrix.transpose_apply]
def AbarD(P:Params)(u:ℝ)(i j:I):ℝ:=∑l:I,(
  SD P u l i*weightBar P u l*S P u l j+
  S P u l i*weightBarD P u l*S P u l j+
  S P u l i*weightBar P u l*SD P u l j)
theorem Abar_jet(P:Params)(u:ℝ)(i j:I):
    HasDerivAt (fun t=>Abar P t i j) (AbarD P u i j) u:=by
  have H(l:I):HasDerivAt (fun t=>S P t l i*weightBar P t l*S P t l j)
      (SD P u l i*weightBar P u l*S P u l j+
      S P u l i*weightBarD P u l*S P u l j+
      S P u l i*weightBar P u l*SD P u l j) u:=by
    apply (((S_jet P u l i).fun_mul (weightBar_jet P u l)).fun_mul (S_jet P u l j)).congr_deriv
    ring
  simp_rw [Abar_entries]
  unfold AbarD
  simpa only [Fin.sum_univ_three,Pi.add_def] using ((H 0).add (H 1)).add (H 2)
theorem weighted_SD(P:Params)(u:ℝ)(i j:I):
    weightBar P u i*SD P u i j= -u*b P i*b P j/(P.h*sqrt (G P u)):=by
  unfold weightBar SD
  field_simp [P.hp.ne',(Hbpos P u i).ne',(sqrt_pos.mpr (Gpos P u)).ne'] <;>ring
theorem weighted_static_symmetry(P:Params)(u:ℝ)(i j:I):
    ∑l:I,S P u l i*weightBar P u l*SD P u l j=
      ∑l:I,SD P u l i*weightBar P u l*S P u l j:=by
  have L(l:I):S P u l i*weightBar P u l*SD P u l j=S P u l i*(-u*b P l*b P j/(P.h*sqrt (G P u))):=by
    rw [mul_assoc,weighted_SD]
  have R(l:I):SD P u l i*weightBar P u l*S P u l j=(-u*b P l*b P i/(P.h*sqrt (G P u)))*S P u l j:=by
    rw [mul_comm (SD P u l i),weighted_SD]
  simp_rw [L,R]
  unfold S
  fin_cases i <;>fin_cases j <;>norm_num [Matrix.one_apply,Fin.sum_univ_three] <;>ring
#print axioms Abar_inverse
#print axioms Abar_jet
#print axioms weighted_static_symmetry
end AdS5CFT4.Gauge.STUOptical
